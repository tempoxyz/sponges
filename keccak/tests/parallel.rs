//! Tests for the `parallel` crate feature
#![cfg(feature = "parallel")]
use core::array;
use hybrid_array::Array;
use keccak::{Backend, BackendClosure, State1600};

const N: usize = 50;

/// Test that we get the same result for scalar and parallel functions.
fn test_fn<B: Backend>() {
    let f1600 = B::get_f1600();
    let par_f1600 = B::get_par_f1600();

    let mut buf: [State1600; N] = array::from_fn(|i| array::from_fn(|_| i as u64));
    let expected: [State1600; N] = buf.map(|mut s| {
        f1600(&mut s);
        s
    });

    let (chunks, tail) = Array::slice_as_chunks_mut(&mut buf[..]);

    chunks.iter_mut().for_each(par_f1600);
    tail.iter_mut().for_each(f1600);

    assert_eq!(buf, expected);
}

#[test]
fn keccak_par_f1600() {
    struct Closure;

    impl BackendClosure for Closure {
        fn call_once<B: Backend>(self) {
            test_fn::<B>();
        }
    }

    keccak::Keccak::new().with_backend(Closure);
}

#[test]
fn keccak_par_f1600_slice() {
    struct SliceClosure;

    impl BackendClosure for SliceClosure {
        fn call_once<B: Backend>(self) {
            let f1600 = B::get_f1600();
            let par_slice = B::get_par_f1600_slice();
            for len in 0..=17 {
                let mut buf: Vec<State1600> = (0..len)
                    .map(|i| array::from_fn(|j| (i * 25 + j) as u64))
                    .collect();
                let mut expected = buf.clone();
                expected.iter_mut().for_each(f1600);
                par_slice(&mut buf);
                assert_eq!(buf, expected, "mismatch at len={len}");
            }
        }
    }

    keccak::Keccak::new().with_backend(SliceClosure);
}

#[test]
fn keccak_par_f1600_lanes_and_first_block() {
    struct LanesClosure;

    impl BackendClosure for LanesClosure {
        fn call_once<B: Backend>(self) {
            use hybrid_array::typenum::Unsigned;
            let f1600 = B::get_f1600();
            let par_lanes = B::get_par_f1600_lanes();
            let w = B::ParLanesSize1600::USIZE;

            let mut lanes: keccak::ParLanes1600<B> = array::from_fn(|i| {
                Array::from_fn(|k| {
                    (k as u64 + 1)
                        .wrapping_mul(0x9e37_79b9_7f4a_7c15)
                        .wrapping_add(i as u64)
                })
            });
            let mut expected = vec![[0u64; 25]; w];
            for k in 0..w {
                for i in 0..25 {
                    expected[k][i] = lanes[i][k];
                }
                f1600(&mut expected[k]);
            }
            par_lanes(&mut lanes);
            for k in 0..w {
                for i in 0..25 {
                    assert_eq!(lanes[i][k], expected[k][i], "lanes mismatch at k={k} i={i}");
                }
            }

            // Test first_block for OUT <= 5 (row-0 shortcut) and OUT > 5 (full final round)
            fn check_first_block<B: Backend, const RATE: usize, const OUT: usize>() {
                let f1600 = B::get_f1600();
                let fb = B::get_par_f1600_first_block::<RATE, OUT>();
                let w = B::ParLanesSize1600::USIZE;
                let block: [Array<u64, B::ParLanesSize1600>; RATE] = array::from_fn(|i| {
                    Array::from_fn(|k| {
                        ((k as u64 + 3).wrapping_mul(0x517c_c1b7_2722_0a95)) ^ ((i as u64) * 17)
                    })
                });
                let mut out: [Array<u64, B::ParLanesSize1600>; OUT] =
                    array::from_fn(|_| Array::default());
                fb(&block, &mut out);
                for k in 0..w {
                    let mut st = [0u64; 25];
                    for i in 0..RATE {
                        st[i] = block[i][k];
                    }
                    f1600(&mut st);
                    for i in 0..OUT {
                        assert_eq!(
                            out[i][k], st[i],
                            "first_block<{RATE},{OUT}> mismatch at k={k} i={i}"
                        );
                    }
                }
            }
            check_first_block::<B, 0, 0>();
            check_first_block::<B, 17, 2>();
            check_first_block::<B, 17, 4>();
            check_first_block::<B, 17, 5>();
            check_first_block::<B, 21, 8>();
            check_first_block::<B, 25, 25>();

            fn check_first_block_iter<
                B: Backend,
                const RATE: usize,
                const OUT: usize,
                const AT: usize,
                const CTR: usize,
            >(
                step: u64,
            ) {
                let fb = B::get_par_f1600_first_block::<RATE, OUT>();
                let fbi = B::get_par_f1600_first_block_iter::<RATE, OUT, AT, CTR>();
                for times in [0usize, 1, 5, 15] {
                    let mut got: [Array<u64, B::ParLanesSize1600>; RATE] = array::from_fn(|i| {
                        Array::from_fn(|k| {
                            ((k as u64 + 7).wrapping_mul(0x9e37_79b9_7f4a_7c15)) ^ ((i as u64) * 31)
                        })
                    });
                    let mut expected = got.clone();
                    let mut tmp: [Array<u64, B::ParLanesSize1600>; OUT] =
                        array::from_fn(|_| Array::default());
                    for _ in 0..times {
                        fb(&expected, &mut tmp);
                        expected[AT..AT + OUT].clone_from_slice(&tmp);
                        for w in expected[CTR].iter_mut() {
                            *w = w.wrapping_add(step);
                        }
                    }
                    fbi(&mut got, step, times);
                    assert_eq!(
                        got, expected,
                        "first_block_iter<{RATE},{OUT},{AT},{CTR}> mismatch at times={times}"
                    );
                }
            }
            check_first_block_iter::<B, 17, 0, 17, 0>(u64::MAX);
            check_first_block_iter::<B, 17, 2, 6, 5>(1u64 << 32);
            check_first_block_iter::<B, 17, 4, 6, 5>(1u64);
            check_first_block_iter::<B, 21, 6, 4, 3>(0x100);
            check_first_block_iter::<B, 17, 5, 12, 16>(u64::MAX);
        }
    }

    keccak::Keccak::new().with_backend(LanesClosure);

    // Exercise the default transposition with more than one state, even on
    // hosts where the selected backend implements its own lane permutation.
    struct Fallback;
    impl Backend for Fallback {
        type ParSize1600 = hybrid_array::typenum::U1;
        type ParLanesSize1600 = hybrid_array::typenum::U3;

        fn get_p1600<const ROUNDS: usize>() -> keccak::Fn1600 {
            |state| keccak::Keccak::new().with_p1600::<ROUNDS>(|f| f(state))
        }
    }
    LanesClosure.call_once::<Fallback>();
}
