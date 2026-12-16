#![no_std]
#![no_main]

use core::panic::PanicInfo;

#[panic_handler]
fn panic(_: &PanicInfo) -> ! {
    loop {}
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn keccak_f1600_avx512_entry(state: &mut [u64; 25]) {
    keccak::Keccak::new().with_f1600(|f| f(state));
}
