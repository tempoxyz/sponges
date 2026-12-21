//! x86-64 backends using AVX2 and AVX-512.

use super::soft::keccak_p_inline;
#[cfg(feature = "parallel")]
use crate::consts::F1600_ROUNDS;
use crate::types::{Fn1600, State1600};
#[cfg(feature = "parallel")]
use crate::types::{ParFirstBlockFn1600, ParFirstBlockIterFn1600, ParFn1600, ParLanesFn1600};
#[cfg(feature = "parallel")]
use hybrid_array::{
    Array,
    typenum::{U4, U8},
};

/// Keccak-f1600 on the state `$a` of `$lanes` values whose words from the rate on are zero,
/// leaving its first `OUT` words in `$out`.
///
/// The first round is kept out of the loop so that the operations on zero words fold away, and
/// when the output is within the first row the last round computes that row only. This is a
/// macro so that it expands inside the functions that enable the target features.
#[cfg(feature = "parallel")]
macro_rules! first_block {
    ($lanes:ty, $round:ident, $a:ident, $out:ident) => {{
        use crate::backends::soft::LaneSize;
        use crate::consts::F1600_ROUNDS;

        $a = $round(&$a, <$lanes>::RC[0]);
        let (pairs, rest) = <$lanes>::RC[1..F1600_ROUNDS - 1].as_chunks::<2>();
        for [rc0, rc1] in pairs {
            $a = $round(&$round(&$a, *rc0), *rc1);
        }
        debug_assert!(rest.is_empty());
        let rc = <$lanes>::RC[F1600_ROUNDS - 1];

        if OUT > 5 {
            $a = $round(&$a, rc);
            $out.copy_from_slice(&$a[..OUT]);
        } else {
            let mut c = [<$lanes>::default(); 5];
            for x in 0..5 {
                c[x] = $a[x] ^ $a[x + 5] ^ $a[x + 10] ^ $a[x + 15] ^ $a[x + 20];
            }
            // Row 0 after rho and pi is the diagonal of the state.
            let mut b = [<$lanes>::default(); 5];
            for x in 0..5 {
                let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
                b[x] = ($a[6 * x] ^ d).rotate_left([0, 44, 43, 21, 14][x]);
            }
            for x in 0..OUT {
                $out[x] = b[x] ^ (!b[(x + 1) % 5] & b[(x + 2) % 5]);
            }
            if let Some(first) = $out.first_mut() {
                *first ^= rc;
            }
        }
    }};
}

mod times4;
#[cfg(feature = "parallel")]
mod times8;
#[cfg(all(feature = "parallel", target_arch = "x86_64", unix))]
mod times8_asm;

/// Scalar Keccak-p1600 compiled with BMI1 and BMI2 (andn, rorx).
///
/// # Safety
/// The CPU must support BMI1 and BMI2.
#[target_feature(enable = "bmi1,bmi2")]
unsafe fn p1600_bmi2<const ROUNDS: usize>(state: &mut State1600) {
    keccak_p_inline::<u64, ROUNDS>(state);
}

/// Backend implemented using AVX2, BMI1, and BMI2.
pub(crate) struct Avx2Backend;

impl super::Backend for Avx2Backend {
    #[cfg(feature = "parallel")]
    type ParSize1600 = U4;
    #[cfg(feature = "parallel")]
    type ParLanesSize1600 = U4;

    #[inline]
    fn get_p1600<const ROUNDS: usize>() -> Fn1600 {
        // SAFETY: the backend is used only after required target feature checks
        |state| unsafe { p1600_bmi2::<ROUNDS>(state) }
    }

    #[cfg(feature = "parallel")]
    #[inline]
    fn get_par_p1600<const ROUNDS: usize>() -> ParFn1600<Self> {
        // SAFETY: the backend is used only after required target feature checks
        |Array(state)| unsafe { times4::p1600_avx2::<ROUNDS>(state) }
    }

    #[cfg(feature = "parallel")]
    #[inline]
    fn get_par_f1600_lanes() -> ParLanesFn1600<Self> {
        // SAFETY: the backend is used only after required target feature checks, and
        // Array<u64, U4> has the layout of [u64; 4]
        |lanes| unsafe {
            times4::p1600_avx2_lanes::<{ F1600_ROUNDS }>(
                &mut *core::ptr::from_mut(lanes).cast::<[[u64; 4]; 25]>(),
            );
        }
    }

    #[cfg(feature = "parallel")]
    #[inline]
    fn get_par_f1600_first_block<const RATE: usize, const OUT: usize>()
    -> ParFirstBlockFn1600<Self, RATE, OUT> {
        // SAFETY: the backend is used only after required target feature checks, and
        // Array<u64, U4> has the layout of [u64; 4]
        |block, out| unsafe {
            times4::first_block_avx2(
                &*core::ptr::from_ref(block).cast::<[[u64; 4]; RATE]>(),
                &mut *core::ptr::from_mut(out).cast::<[[u64; 4]; OUT]>(),
            );
        }
    }
}

/// Permute `states` eight at a time, then four at a time, then one at a time.
///
/// # Safety
/// The CPU must support AVX2, AVX-512F and AVX-512VL.
#[cfg(feature = "parallel")]
#[target_feature(enable = "avx2,avx512f,avx512vl")]
unsafe fn par_p1600_avx512_slice<const ROUNDS: usize>(states: &mut [State1600]) {
    let (chunks8, rest) = if states.len() < 8 {
        (Default::default(), states)
    } else {
        states.as_chunks_mut::<8>()
    };
    for chunk in chunks8 {
        // SAFETY: the caller guarantees the required target features
        unsafe { times8::p1600_avx512::<ROUNDS>(chunk) };
    }
    let (chunks4, tail) = rest.as_chunks_mut::<4>();
    for chunk in chunks4 {
        // SAFETY: the caller guarantees the required target features
        unsafe { times4::p1600_avx512::<ROUNDS>(chunk) };
    }
    for state in tail {
        // SAFETY: the caller guarantees the required target features
        unsafe { times4::p1600_avx512_single::<ROUNDS>(state) };
    }
}

/// Backend implemented using AVX-512VL, and AVX-512F for eight states at a time.
pub(crate) struct Avx512Backend;

impl super::Backend for Avx512Backend {
    #[cfg(feature = "parallel")]
    type ParSize1600 = U4;
    #[cfg(feature = "parallel")]
    type ParLanesSize1600 = U8;

    #[inline]
    fn get_p1600<const ROUNDS: usize>() -> Fn1600 {
        // SAFETY: the backend is used only after required target feature checks
        |state| unsafe { times4::p1600_avx512_single::<ROUNDS>(state) }
    }

    #[cfg(feature = "parallel")]
    #[inline]
    fn get_par_p1600<const ROUNDS: usize>() -> ParFn1600<Self> {
        // SAFETY: the backend is used only after required target feature checks
        |Array(state)| unsafe { times4::p1600_avx512::<ROUNDS>(state) }
    }

    #[cfg(feature = "parallel")]
    #[inline]
    fn get_par_p1600_slice<const ROUNDS: usize>() -> fn(&mut [State1600]) {
        // SAFETY: the backend is used only after required target feature checks
        |states| unsafe { par_p1600_avx512_slice::<ROUNDS>(states) }
    }

    #[cfg(feature = "parallel")]
    #[inline]
    fn get_par_f1600_lanes() -> ParLanesFn1600<Self> {
        // SAFETY: the backend is used only after required target feature checks, and
        // Array<u64, U8> has the layout of [u64; 8]
        |lanes| unsafe {
            times8::p1600_avx512_lanes::<{ F1600_ROUNDS }>(
                &mut *core::ptr::from_mut(lanes).cast::<[[u64; 8]; 25]>(),
            );
        }
    }

    #[cfg(feature = "parallel")]
    #[inline]
    fn get_par_f1600_first_block<const RATE: usize, const OUT: usize>()
    -> ParFirstBlockFn1600<Self, RATE, OUT> {
        // SAFETY: the backend is used only after required target feature checks, and
        // Array<u64, U8> has the layout of [u64; 8]
        |block, out| unsafe {
            times8::first_block_avx512(
                &*core::ptr::from_ref(block).cast::<[[u64; 8]; RATE]>(),
                &mut *core::ptr::from_mut(out).cast::<[[u64; 8]; OUT]>(),
            );
        }
    }

    #[cfg(feature = "parallel")]
    #[inline]
    fn get_par_f1600_first_block_iter<
        const RATE: usize,
        const OUT: usize,
        const AT: usize,
        const CTR: usize,
    >() -> ParFirstBlockIterFn1600<Self, RATE> {
        // SAFETY: the backend is used only after required target feature checks, and
        // Array<u64, U8> has the layout of [u64; 8]
        |block, step, times| unsafe {
            times8::first_block_iter_avx512::<RATE, OUT, AT, CTR>(
                &mut *core::ptr::from_mut(block).cast::<[[u64; 8]; RATE]>(),
                step,
                times,
            );
        }
    }
}
