//! Vendor-scheduled 8-way AVX-512 assembly Keccak-f1600 kernels (B3).
//! Keeps all 25 lanes resident in zmm0..zmm24 across all 24 rounds, folding theta's D
//! into the lane XOR via vpternlogq and eliminating pi via register renaming.

use crate::consts::{PLEN, RC};
use core::arch::global_asm;
use core::sync::atomic::{AtomicU8, Ordering};

const VENDOR_UNKNOWN: u8 = 0;
const VENDOR_INTEL: u8 = 1;
const VENDOR_AMD: u8 = 2;

static CPU_VENDOR: AtomicU8 = AtomicU8::new(VENDOR_UNKNOWN);

#[inline]
fn detect_vendor() -> u8 {
    let cached = CPU_VENDOR.load(Ordering::Relaxed);
    if cached != VENDOR_UNKNOWN {
        return cached;
    }
    let res = core::arch::x86_64::__cpuid(0);
    let vendor = if res.ebx == 0x6874_7541 && res.edx == 0x6974_6e65 && res.ecx == 0x444d_4163 {
        VENDOR_AMD
    } else {
        VENDOR_INTEL
    };
    CPU_VENDOR.store(vendor, Ordering::Relaxed);
    vendor
}

global_asm!(
    r#"
.globl keccak_f1600_avx512_lanes_intel
.p2align 5
keccak_f1600_avx512_lanes_intel:
    vmovdqu64 zmm0, [rdi + 0]
    vmovdqu64 zmm1, [rdi + 64]
    vmovdqu64 zmm2, [rdi + 128]
    vmovdqu64 zmm3, [rdi + 192]
    vmovdqu64 zmm4, [rdi + 256]
    vmovdqu64 zmm5, [rdi + 320]
    vmovdqu64 zmm6, [rdi + 384]
    vmovdqu64 zmm7, [rdi + 448]
    vmovdqu64 zmm8, [rdi + 512]
    vmovdqu64 zmm9, [rdi + 576]
    vmovdqu64 zmm10, [rdi + 640]
    vmovdqu64 zmm11, [rdi + 704]
    vmovdqu64 zmm12, [rdi + 768]
    vmovdqu64 zmm13, [rdi + 832]
    vmovdqu64 zmm14, [rdi + 896]
    vmovdqu64 zmm15, [rdi + 960]
    vmovdqu64 zmm16, [rdi + 1024]
    vmovdqu64 zmm17, [rdi + 1088]
    vmovdqu64 zmm18, [rdi + 1152]
    vmovdqu64 zmm19, [rdi + 1216]
    vmovdqu64 zmm20, [rdi + 1280]
    vmovdqu64 zmm21, [rdi + 1344]
    vmovdqu64 zmm22, [rdi + 1408]
    vmovdqu64 zmm23, [rdi + 1472]
    vmovdqu64 zmm24, [rdi + 1536]
    vpxorq zmm25, zmm0, zmm5
    vpxorq zmm26, zmm1, zmm6
    vpxorq zmm27, zmm2, zmm7
    vpxorq zmm28, zmm3, zmm8
    vpxorq zmm29, zmm4, zmm9
    vpternlogq zmm25, zmm10, zmm15, 0x96
    vpternlogq zmm26, zmm11, zmm16, 0x96
    vpternlogq zmm27, zmm12, zmm17, 0x96
    vpternlogq zmm28, zmm13, zmm18, 0x96
    vpternlogq zmm29, zmm14, zmm19, 0x96
    vpxorq zmm25, zmm25, zmm20
    vpxorq zmm26, zmm26, zmm21
    vpxorq zmm27, zmm27, zmm22
    vpxorq zmm28, zmm28, zmm23
    vpxorq zmm29, zmm29, zmm24
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm5, zmm29, zmm30, 0x96
    vprolq zmm5, zmm5, 36
    vpternlogq zmm10, zmm29, zmm30, 0x96
    vprolq zmm10, zmm10, 3
    vpternlogq zmm15, zmm29, zmm30, 0x96
    vprolq zmm15, zmm15, 41
    vpternlogq zmm20, zmm29, zmm30, 0x96
    vprolq zmm20, zmm20, 18
    vprolq zmm30, zmm27, 1
    vpternlogq zmm1, zmm25, zmm30, 0x96
    vprolq zmm1, zmm1, 1
    vpternlogq zmm6, zmm25, zmm30, 0x96
    vprolq zmm6, zmm6, 44
    vpternlogq zmm11, zmm25, zmm30, 0x96
    vprolq zmm11, zmm11, 10
    vpternlogq zmm16, zmm25, zmm30, 0x96
    vprolq zmm16, zmm16, 45
    vpternlogq zmm21, zmm25, zmm30, 0x96
    vprolq zmm21, zmm21, 2
    vprolq zmm30, zmm28, 1
    vpternlogq zmm2, zmm26, zmm30, 0x96
    vprolq zmm2, zmm2, 62
    vpternlogq zmm7, zmm26, zmm30, 0x96
    vprolq zmm7, zmm7, 6
    vpternlogq zmm12, zmm26, zmm30, 0x96
    vprolq zmm12, zmm12, 43
    vpternlogq zmm17, zmm26, zmm30, 0x96
    vprolq zmm17, zmm17, 15
    vpternlogq zmm22, zmm26, zmm30, 0x96
    vprolq zmm22, zmm22, 61
    vprolq zmm30, zmm29, 1
    vpternlogq zmm3, zmm27, zmm30, 0x96
    vprolq zmm3, zmm3, 28
    vpternlogq zmm8, zmm27, zmm30, 0x96
    vprolq zmm8, zmm8, 55
    vpternlogq zmm13, zmm27, zmm30, 0x96
    vprolq zmm13, zmm13, 25
    vpternlogq zmm18, zmm27, zmm30, 0x96
    vprolq zmm18, zmm18, 21
    vpternlogq zmm23, zmm27, zmm30, 0x96
    vprolq zmm23, zmm23, 56
    vprolq zmm30, zmm25, 1
    vpternlogq zmm4, zmm28, zmm30, 0x96
    vprolq zmm4, zmm4, 27
    vpternlogq zmm9, zmm28, zmm30, 0x96
    vprolq zmm9, zmm9, 20
    vpternlogq zmm14, zmm28, zmm30, 0x96
    vprolq zmm14, zmm14, 39
    vpternlogq zmm19, zmm28, zmm30, 0x96
    vprolq zmm19, zmm19, 8
    vpternlogq zmm24, zmm28, zmm30, 0x96
    vprolq zmm24, zmm24, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm6
    vpternlogq zmm0, zmm6, zmm12, 0xd2
    vpternlogq zmm6, zmm12, zmm18, 0xd2
    vpternlogq zmm12, zmm18, zmm24, 0xd2
    vpternlogq zmm18, zmm24, zmm30, 0xd2
    vpternlogq zmm24, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm3
    vmovdqa64 zmm31, zmm9
    vpternlogq zmm3, zmm9, zmm10, 0xd2
    vpternlogq zmm9, zmm10, zmm16, 0xd2
    vpternlogq zmm10, zmm16, zmm22, 0xd2
    vpternlogq zmm16, zmm22, zmm30, 0xd2
    vpternlogq zmm22, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm1
    vmovdqa64 zmm31, zmm7
    vpternlogq zmm1, zmm7, zmm13, 0xd2
    vpternlogq zmm7, zmm13, zmm19, 0xd2
    vpternlogq zmm13, zmm19, zmm20, 0xd2
    vpternlogq zmm19, zmm20, zmm30, 0xd2
    vpternlogq zmm20, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm4
    vmovdqa64 zmm31, zmm5
    vpternlogq zmm4, zmm5, zmm11, 0xd2
    vpternlogq zmm5, zmm11, zmm17, 0xd2
    vpternlogq zmm11, zmm17, zmm23, 0xd2
    vpternlogq zmm17, zmm23, zmm30, 0xd2
    vpternlogq zmm23, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm2
    vmovdqa64 zmm31, zmm8
    vpternlogq zmm2, zmm8, zmm14, 0xd2
    vpternlogq zmm8, zmm14, zmm15, 0xd2
    vpternlogq zmm14, zmm15, zmm21, 0xd2
    vpternlogq zmm15, zmm21, zmm30, 0xd2
    vpternlogq zmm21, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 0]{{1to8}}
    vpxorq zmm25, zmm0, zmm3
    vpxorq zmm26, zmm6, zmm9
    vpxorq zmm27, zmm12, zmm10
    vpxorq zmm28, zmm18, zmm16
    vpxorq zmm29, zmm24, zmm22
    vpternlogq zmm25, zmm1, zmm4, 0x96
    vpternlogq zmm26, zmm7, zmm5, 0x96
    vpternlogq zmm27, zmm13, zmm11, 0x96
    vpternlogq zmm28, zmm19, zmm17, 0x96
    vpternlogq zmm29, zmm20, zmm23, 0x96
    vpxorq zmm25, zmm25, zmm2
    vpxorq zmm26, zmm26, zmm8
    vpxorq zmm27, zmm27, zmm14
    vpxorq zmm28, zmm28, zmm15
    vpxorq zmm29, zmm29, zmm21
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm3, zmm29, zmm30, 0x96
    vprolq zmm3, zmm3, 36
    vpternlogq zmm1, zmm29, zmm30, 0x96
    vprolq zmm1, zmm1, 3
    vpternlogq zmm4, zmm29, zmm30, 0x96
    vprolq zmm4, zmm4, 41
    vpternlogq zmm2, zmm29, zmm30, 0x96
    vprolq zmm2, zmm2, 18
    vprolq zmm30, zmm27, 1
    vpternlogq zmm6, zmm25, zmm30, 0x96
    vprolq zmm6, zmm6, 1
    vpternlogq zmm9, zmm25, zmm30, 0x96
    vprolq zmm9, zmm9, 44
    vpternlogq zmm7, zmm25, zmm30, 0x96
    vprolq zmm7, zmm7, 10
    vpternlogq zmm5, zmm25, zmm30, 0x96
    vprolq zmm5, zmm5, 45
    vpternlogq zmm8, zmm25, zmm30, 0x96
    vprolq zmm8, zmm8, 2
    vprolq zmm30, zmm28, 1
    vpternlogq zmm12, zmm26, zmm30, 0x96
    vprolq zmm12, zmm12, 62
    vpternlogq zmm10, zmm26, zmm30, 0x96
    vprolq zmm10, zmm10, 6
    vpternlogq zmm13, zmm26, zmm30, 0x96
    vprolq zmm13, zmm13, 43
    vpternlogq zmm11, zmm26, zmm30, 0x96
    vprolq zmm11, zmm11, 15
    vpternlogq zmm14, zmm26, zmm30, 0x96
    vprolq zmm14, zmm14, 61
    vprolq zmm30, zmm29, 1
    vpternlogq zmm18, zmm27, zmm30, 0x96
    vprolq zmm18, zmm18, 28
    vpternlogq zmm16, zmm27, zmm30, 0x96
    vprolq zmm16, zmm16, 55
    vpternlogq zmm19, zmm27, zmm30, 0x96
    vprolq zmm19, zmm19, 25
    vpternlogq zmm17, zmm27, zmm30, 0x96
    vprolq zmm17, zmm17, 21
    vpternlogq zmm15, zmm27, zmm30, 0x96
    vprolq zmm15, zmm15, 56
    vprolq zmm30, zmm25, 1
    vpternlogq zmm24, zmm28, zmm30, 0x96
    vprolq zmm24, zmm24, 27
    vpternlogq zmm22, zmm28, zmm30, 0x96
    vprolq zmm22, zmm22, 20
    vpternlogq zmm20, zmm28, zmm30, 0x96
    vprolq zmm20, zmm20, 39
    vpternlogq zmm23, zmm28, zmm30, 0x96
    vprolq zmm23, zmm23, 8
    vpternlogq zmm21, zmm28, zmm30, 0x96
    vprolq zmm21, zmm21, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm9
    vpternlogq zmm0, zmm9, zmm13, 0xd2
    vpternlogq zmm9, zmm13, zmm17, 0xd2
    vpternlogq zmm13, zmm17, zmm21, 0xd2
    vpternlogq zmm17, zmm21, zmm30, 0xd2
    vpternlogq zmm21, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm18
    vmovdqa64 zmm31, zmm22
    vpternlogq zmm18, zmm22, zmm1, 0xd2
    vpternlogq zmm22, zmm1, zmm5, 0xd2
    vpternlogq zmm1, zmm5, zmm14, 0xd2
    vpternlogq zmm5, zmm14, zmm30, 0xd2
    vpternlogq zmm14, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm6
    vmovdqa64 zmm31, zmm10
    vpternlogq zmm6, zmm10, zmm19, 0xd2
    vpternlogq zmm10, zmm19, zmm23, 0xd2
    vpternlogq zmm19, zmm23, zmm2, 0xd2
    vpternlogq zmm23, zmm2, zmm30, 0xd2
    vpternlogq zmm2, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm24
    vmovdqa64 zmm31, zmm3
    vpternlogq zmm24, zmm3, zmm7, 0xd2
    vpternlogq zmm3, zmm7, zmm11, 0xd2
    vpternlogq zmm7, zmm11, zmm15, 0xd2
    vpternlogq zmm11, zmm15, zmm30, 0xd2
    vpternlogq zmm15, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm12
    vmovdqa64 zmm31, zmm16
    vpternlogq zmm12, zmm16, zmm20, 0xd2
    vpternlogq zmm16, zmm20, zmm4, 0xd2
    vpternlogq zmm20, zmm4, zmm8, 0xd2
    vpternlogq zmm4, zmm8, zmm30, 0xd2
    vpternlogq zmm8, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 8]{{1to8}}
    vpxorq zmm25, zmm0, zmm18
    vpxorq zmm26, zmm9, zmm22
    vpxorq zmm27, zmm13, zmm1
    vpxorq zmm28, zmm17, zmm5
    vpxorq zmm29, zmm21, zmm14
    vpternlogq zmm25, zmm6, zmm24, 0x96
    vpternlogq zmm26, zmm10, zmm3, 0x96
    vpternlogq zmm27, zmm19, zmm7, 0x96
    vpternlogq zmm28, zmm23, zmm11, 0x96
    vpternlogq zmm29, zmm2, zmm15, 0x96
    vpxorq zmm25, zmm25, zmm12
    vpxorq zmm26, zmm26, zmm16
    vpxorq zmm27, zmm27, zmm20
    vpxorq zmm28, zmm28, zmm4
    vpxorq zmm29, zmm29, zmm8
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm18, zmm29, zmm30, 0x96
    vprolq zmm18, zmm18, 36
    vpternlogq zmm6, zmm29, zmm30, 0x96
    vprolq zmm6, zmm6, 3
    vpternlogq zmm24, zmm29, zmm30, 0x96
    vprolq zmm24, zmm24, 41
    vpternlogq zmm12, zmm29, zmm30, 0x96
    vprolq zmm12, zmm12, 18
    vprolq zmm30, zmm27, 1
    vpternlogq zmm9, zmm25, zmm30, 0x96
    vprolq zmm9, zmm9, 1
    vpternlogq zmm22, zmm25, zmm30, 0x96
    vprolq zmm22, zmm22, 44
    vpternlogq zmm10, zmm25, zmm30, 0x96
    vprolq zmm10, zmm10, 10
    vpternlogq zmm3, zmm25, zmm30, 0x96
    vprolq zmm3, zmm3, 45
    vpternlogq zmm16, zmm25, zmm30, 0x96
    vprolq zmm16, zmm16, 2
    vprolq zmm30, zmm28, 1
    vpternlogq zmm13, zmm26, zmm30, 0x96
    vprolq zmm13, zmm13, 62
    vpternlogq zmm1, zmm26, zmm30, 0x96
    vprolq zmm1, zmm1, 6
    vpternlogq zmm19, zmm26, zmm30, 0x96
    vprolq zmm19, zmm19, 43
    vpternlogq zmm7, zmm26, zmm30, 0x96
    vprolq zmm7, zmm7, 15
    vpternlogq zmm20, zmm26, zmm30, 0x96
    vprolq zmm20, zmm20, 61
    vprolq zmm30, zmm29, 1
    vpternlogq zmm17, zmm27, zmm30, 0x96
    vprolq zmm17, zmm17, 28
    vpternlogq zmm5, zmm27, zmm30, 0x96
    vprolq zmm5, zmm5, 55
    vpternlogq zmm23, zmm27, zmm30, 0x96
    vprolq zmm23, zmm23, 25
    vpternlogq zmm11, zmm27, zmm30, 0x96
    vprolq zmm11, zmm11, 21
    vpternlogq zmm4, zmm27, zmm30, 0x96
    vprolq zmm4, zmm4, 56
    vprolq zmm30, zmm25, 1
    vpternlogq zmm21, zmm28, zmm30, 0x96
    vprolq zmm21, zmm21, 27
    vpternlogq zmm14, zmm28, zmm30, 0x96
    vprolq zmm14, zmm14, 20
    vpternlogq zmm2, zmm28, zmm30, 0x96
    vprolq zmm2, zmm2, 39
    vpternlogq zmm15, zmm28, zmm30, 0x96
    vprolq zmm15, zmm15, 8
    vpternlogq zmm8, zmm28, zmm30, 0x96
    vprolq zmm8, zmm8, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm22
    vpternlogq zmm0, zmm22, zmm19, 0xd2
    vpternlogq zmm22, zmm19, zmm11, 0xd2
    vpternlogq zmm19, zmm11, zmm8, 0xd2
    vpternlogq zmm11, zmm8, zmm30, 0xd2
    vpternlogq zmm8, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm17
    vmovdqa64 zmm31, zmm14
    vpternlogq zmm17, zmm14, zmm6, 0xd2
    vpternlogq zmm14, zmm6, zmm3, 0xd2
    vpternlogq zmm6, zmm3, zmm20, 0xd2
    vpternlogq zmm3, zmm20, zmm30, 0xd2
    vpternlogq zmm20, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm9
    vmovdqa64 zmm31, zmm1
    vpternlogq zmm9, zmm1, zmm23, 0xd2
    vpternlogq zmm1, zmm23, zmm15, 0xd2
    vpternlogq zmm23, zmm15, zmm12, 0xd2
    vpternlogq zmm15, zmm12, zmm30, 0xd2
    vpternlogq zmm12, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm21
    vmovdqa64 zmm31, zmm18
    vpternlogq zmm21, zmm18, zmm10, 0xd2
    vpternlogq zmm18, zmm10, zmm7, 0xd2
    vpternlogq zmm10, zmm7, zmm4, 0xd2
    vpternlogq zmm7, zmm4, zmm30, 0xd2
    vpternlogq zmm4, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm13
    vmovdqa64 zmm31, zmm5
    vpternlogq zmm13, zmm5, zmm2, 0xd2
    vpternlogq zmm5, zmm2, zmm24, 0xd2
    vpternlogq zmm2, zmm24, zmm16, 0xd2
    vpternlogq zmm24, zmm16, zmm30, 0xd2
    vpternlogq zmm16, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 16]{{1to8}}
    vpxorq zmm25, zmm0, zmm17
    vpxorq zmm26, zmm22, zmm14
    vpxorq zmm27, zmm19, zmm6
    vpxorq zmm28, zmm11, zmm3
    vpxorq zmm29, zmm8, zmm20
    vpternlogq zmm25, zmm9, zmm21, 0x96
    vpternlogq zmm26, zmm1, zmm18, 0x96
    vpternlogq zmm27, zmm23, zmm10, 0x96
    vpternlogq zmm28, zmm15, zmm7, 0x96
    vpternlogq zmm29, zmm12, zmm4, 0x96
    vpxorq zmm25, zmm25, zmm13
    vpxorq zmm26, zmm26, zmm5
    vpxorq zmm27, zmm27, zmm2
    vpxorq zmm28, zmm28, zmm24
    vpxorq zmm29, zmm29, zmm16
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm17, zmm29, zmm30, 0x96
    vprolq zmm17, zmm17, 36
    vpternlogq zmm9, zmm29, zmm30, 0x96
    vprolq zmm9, zmm9, 3
    vpternlogq zmm21, zmm29, zmm30, 0x96
    vprolq zmm21, zmm21, 41
    vpternlogq zmm13, zmm29, zmm30, 0x96
    vprolq zmm13, zmm13, 18
    vprolq zmm30, zmm27, 1
    vpternlogq zmm22, zmm25, zmm30, 0x96
    vprolq zmm22, zmm22, 1
    vpternlogq zmm14, zmm25, zmm30, 0x96
    vprolq zmm14, zmm14, 44
    vpternlogq zmm1, zmm25, zmm30, 0x96
    vprolq zmm1, zmm1, 10
    vpternlogq zmm18, zmm25, zmm30, 0x96
    vprolq zmm18, zmm18, 45
    vpternlogq zmm5, zmm25, zmm30, 0x96
    vprolq zmm5, zmm5, 2
    vprolq zmm30, zmm28, 1
    vpternlogq zmm19, zmm26, zmm30, 0x96
    vprolq zmm19, zmm19, 62
    vpternlogq zmm6, zmm26, zmm30, 0x96
    vprolq zmm6, zmm6, 6
    vpternlogq zmm23, zmm26, zmm30, 0x96
    vprolq zmm23, zmm23, 43
    vpternlogq zmm10, zmm26, zmm30, 0x96
    vprolq zmm10, zmm10, 15
    vpternlogq zmm2, zmm26, zmm30, 0x96
    vprolq zmm2, zmm2, 61
    vprolq zmm30, zmm29, 1
    vpternlogq zmm11, zmm27, zmm30, 0x96
    vprolq zmm11, zmm11, 28
    vpternlogq zmm3, zmm27, zmm30, 0x96
    vprolq zmm3, zmm3, 55
    vpternlogq zmm15, zmm27, zmm30, 0x96
    vprolq zmm15, zmm15, 25
    vpternlogq zmm7, zmm27, zmm30, 0x96
    vprolq zmm7, zmm7, 21
    vpternlogq zmm24, zmm27, zmm30, 0x96
    vprolq zmm24, zmm24, 56
    vprolq zmm30, zmm25, 1
    vpternlogq zmm8, zmm28, zmm30, 0x96
    vprolq zmm8, zmm8, 27
    vpternlogq zmm20, zmm28, zmm30, 0x96
    vprolq zmm20, zmm20, 20
    vpternlogq zmm12, zmm28, zmm30, 0x96
    vprolq zmm12, zmm12, 39
    vpternlogq zmm4, zmm28, zmm30, 0x96
    vprolq zmm4, zmm4, 8
    vpternlogq zmm16, zmm28, zmm30, 0x96
    vprolq zmm16, zmm16, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm14
    vpternlogq zmm0, zmm14, zmm23, 0xd2
    vpternlogq zmm14, zmm23, zmm7, 0xd2
    vpternlogq zmm23, zmm7, zmm16, 0xd2
    vpternlogq zmm7, zmm16, zmm30, 0xd2
    vpternlogq zmm16, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm11
    vmovdqa64 zmm31, zmm20
    vpternlogq zmm11, zmm20, zmm9, 0xd2
    vpternlogq zmm20, zmm9, zmm18, 0xd2
    vpternlogq zmm9, zmm18, zmm2, 0xd2
    vpternlogq zmm18, zmm2, zmm30, 0xd2
    vpternlogq zmm2, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm22
    vmovdqa64 zmm31, zmm6
    vpternlogq zmm22, zmm6, zmm15, 0xd2
    vpternlogq zmm6, zmm15, zmm4, 0xd2
    vpternlogq zmm15, zmm4, zmm13, 0xd2
    vpternlogq zmm4, zmm13, zmm30, 0xd2
    vpternlogq zmm13, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm8
    vmovdqa64 zmm31, zmm17
    vpternlogq zmm8, zmm17, zmm1, 0xd2
    vpternlogq zmm17, zmm1, zmm10, 0xd2
    vpternlogq zmm1, zmm10, zmm24, 0xd2
    vpternlogq zmm10, zmm24, zmm30, 0xd2
    vpternlogq zmm24, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm19
    vmovdqa64 zmm31, zmm3
    vpternlogq zmm19, zmm3, zmm12, 0xd2
    vpternlogq zmm3, zmm12, zmm21, 0xd2
    vpternlogq zmm12, zmm21, zmm5, 0xd2
    vpternlogq zmm21, zmm5, zmm30, 0xd2
    vpternlogq zmm5, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 24]{{1to8}}
    vpxorq zmm25, zmm0, zmm11
    vpxorq zmm26, zmm14, zmm20
    vpxorq zmm27, zmm23, zmm9
    vpxorq zmm28, zmm7, zmm18
    vpxorq zmm29, zmm16, zmm2
    vpternlogq zmm25, zmm22, zmm8, 0x96
    vpternlogq zmm26, zmm6, zmm17, 0x96
    vpternlogq zmm27, zmm15, zmm1, 0x96
    vpternlogq zmm28, zmm4, zmm10, 0x96
    vpternlogq zmm29, zmm13, zmm24, 0x96
    vpxorq zmm25, zmm25, zmm19
    vpxorq zmm26, zmm26, zmm3
    vpxorq zmm27, zmm27, zmm12
    vpxorq zmm28, zmm28, zmm21
    vpxorq zmm29, zmm29, zmm5
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm11, zmm29, zmm30, 0x96
    vprolq zmm11, zmm11, 36
    vpternlogq zmm22, zmm29, zmm30, 0x96
    vprolq zmm22, zmm22, 3
    vpternlogq zmm8, zmm29, zmm30, 0x96
    vprolq zmm8, zmm8, 41
    vpternlogq zmm19, zmm29, zmm30, 0x96
    vprolq zmm19, zmm19, 18
    vprolq zmm30, zmm27, 1
    vpternlogq zmm14, zmm25, zmm30, 0x96
    vprolq zmm14, zmm14, 1
    vpternlogq zmm20, zmm25, zmm30, 0x96
    vprolq zmm20, zmm20, 44
    vpternlogq zmm6, zmm25, zmm30, 0x96
    vprolq zmm6, zmm6, 10
    vpternlogq zmm17, zmm25, zmm30, 0x96
    vprolq zmm17, zmm17, 45
    vpternlogq zmm3, zmm25, zmm30, 0x96
    vprolq zmm3, zmm3, 2
    vprolq zmm30, zmm28, 1
    vpternlogq zmm23, zmm26, zmm30, 0x96
    vprolq zmm23, zmm23, 62
    vpternlogq zmm9, zmm26, zmm30, 0x96
    vprolq zmm9, zmm9, 6
    vpternlogq zmm15, zmm26, zmm30, 0x96
    vprolq zmm15, zmm15, 43
    vpternlogq zmm1, zmm26, zmm30, 0x96
    vprolq zmm1, zmm1, 15
    vpternlogq zmm12, zmm26, zmm30, 0x96
    vprolq zmm12, zmm12, 61
    vprolq zmm30, zmm29, 1
    vpternlogq zmm7, zmm27, zmm30, 0x96
    vprolq zmm7, zmm7, 28
    vpternlogq zmm18, zmm27, zmm30, 0x96
    vprolq zmm18, zmm18, 55
    vpternlogq zmm4, zmm27, zmm30, 0x96
    vprolq zmm4, zmm4, 25
    vpternlogq zmm10, zmm27, zmm30, 0x96
    vprolq zmm10, zmm10, 21
    vpternlogq zmm21, zmm27, zmm30, 0x96
    vprolq zmm21, zmm21, 56
    vprolq zmm30, zmm25, 1
    vpternlogq zmm16, zmm28, zmm30, 0x96
    vprolq zmm16, zmm16, 27
    vpternlogq zmm2, zmm28, zmm30, 0x96
    vprolq zmm2, zmm2, 20
    vpternlogq zmm13, zmm28, zmm30, 0x96
    vprolq zmm13, zmm13, 39
    vpternlogq zmm24, zmm28, zmm30, 0x96
    vprolq zmm24, zmm24, 8
    vpternlogq zmm5, zmm28, zmm30, 0x96
    vprolq zmm5, zmm5, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm20
    vpternlogq zmm0, zmm20, zmm15, 0xd2
    vpternlogq zmm20, zmm15, zmm10, 0xd2
    vpternlogq zmm15, zmm10, zmm5, 0xd2
    vpternlogq zmm10, zmm5, zmm30, 0xd2
    vpternlogq zmm5, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm7
    vmovdqa64 zmm31, zmm2
    vpternlogq zmm7, zmm2, zmm22, 0xd2
    vpternlogq zmm2, zmm22, zmm17, 0xd2
    vpternlogq zmm22, zmm17, zmm12, 0xd2
    vpternlogq zmm17, zmm12, zmm30, 0xd2
    vpternlogq zmm12, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm14
    vmovdqa64 zmm31, zmm9
    vpternlogq zmm14, zmm9, zmm4, 0xd2
    vpternlogq zmm9, zmm4, zmm24, 0xd2
    vpternlogq zmm4, zmm24, zmm19, 0xd2
    vpternlogq zmm24, zmm19, zmm30, 0xd2
    vpternlogq zmm19, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm16
    vmovdqa64 zmm31, zmm11
    vpternlogq zmm16, zmm11, zmm6, 0xd2
    vpternlogq zmm11, zmm6, zmm1, 0xd2
    vpternlogq zmm6, zmm1, zmm21, 0xd2
    vpternlogq zmm1, zmm21, zmm30, 0xd2
    vpternlogq zmm21, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm23
    vmovdqa64 zmm31, zmm18
    vpternlogq zmm23, zmm18, zmm13, 0xd2
    vpternlogq zmm18, zmm13, zmm8, 0xd2
    vpternlogq zmm13, zmm8, zmm3, 0xd2
    vpternlogq zmm8, zmm3, zmm30, 0xd2
    vpternlogq zmm3, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 32]{{1to8}}
    vpxorq zmm25, zmm0, zmm7
    vpxorq zmm26, zmm20, zmm2
    vpxorq zmm27, zmm15, zmm22
    vpxorq zmm28, zmm10, zmm17
    vpxorq zmm29, zmm5, zmm12
    vpternlogq zmm25, zmm14, zmm16, 0x96
    vpternlogq zmm26, zmm9, zmm11, 0x96
    vpternlogq zmm27, zmm4, zmm6, 0x96
    vpternlogq zmm28, zmm24, zmm1, 0x96
    vpternlogq zmm29, zmm19, zmm21, 0x96
    vpxorq zmm25, zmm25, zmm23
    vpxorq zmm26, zmm26, zmm18
    vpxorq zmm27, zmm27, zmm13
    vpxorq zmm28, zmm28, zmm8
    vpxorq zmm29, zmm29, zmm3
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm7, zmm29, zmm30, 0x96
    vprolq zmm7, zmm7, 36
    vpternlogq zmm14, zmm29, zmm30, 0x96
    vprolq zmm14, zmm14, 3
    vpternlogq zmm16, zmm29, zmm30, 0x96
    vprolq zmm16, zmm16, 41
    vpternlogq zmm23, zmm29, zmm30, 0x96
    vprolq zmm23, zmm23, 18
    vprolq zmm30, zmm27, 1
    vpternlogq zmm20, zmm25, zmm30, 0x96
    vprolq zmm20, zmm20, 1
    vpternlogq zmm2, zmm25, zmm30, 0x96
    vprolq zmm2, zmm2, 44
    vpternlogq zmm9, zmm25, zmm30, 0x96
    vprolq zmm9, zmm9, 10
    vpternlogq zmm11, zmm25, zmm30, 0x96
    vprolq zmm11, zmm11, 45
    vpternlogq zmm18, zmm25, zmm30, 0x96
    vprolq zmm18, zmm18, 2
    vprolq zmm30, zmm28, 1
    vpternlogq zmm15, zmm26, zmm30, 0x96
    vprolq zmm15, zmm15, 62
    vpternlogq zmm22, zmm26, zmm30, 0x96
    vprolq zmm22, zmm22, 6
    vpternlogq zmm4, zmm26, zmm30, 0x96
    vprolq zmm4, zmm4, 43
    vpternlogq zmm6, zmm26, zmm30, 0x96
    vprolq zmm6, zmm6, 15
    vpternlogq zmm13, zmm26, zmm30, 0x96
    vprolq zmm13, zmm13, 61
    vprolq zmm30, zmm29, 1
    vpternlogq zmm10, zmm27, zmm30, 0x96
    vprolq zmm10, zmm10, 28
    vpternlogq zmm17, zmm27, zmm30, 0x96
    vprolq zmm17, zmm17, 55
    vpternlogq zmm24, zmm27, zmm30, 0x96
    vprolq zmm24, zmm24, 25
    vpternlogq zmm1, zmm27, zmm30, 0x96
    vprolq zmm1, zmm1, 21
    vpternlogq zmm8, zmm27, zmm30, 0x96
    vprolq zmm8, zmm8, 56
    vprolq zmm30, zmm25, 1
    vpternlogq zmm5, zmm28, zmm30, 0x96
    vprolq zmm5, zmm5, 27
    vpternlogq zmm12, zmm28, zmm30, 0x96
    vprolq zmm12, zmm12, 20
    vpternlogq zmm19, zmm28, zmm30, 0x96
    vprolq zmm19, zmm19, 39
    vpternlogq zmm21, zmm28, zmm30, 0x96
    vprolq zmm21, zmm21, 8
    vpternlogq zmm3, zmm28, zmm30, 0x96
    vprolq zmm3, zmm3, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm2
    vpternlogq zmm0, zmm2, zmm4, 0xd2
    vpternlogq zmm2, zmm4, zmm1, 0xd2
    vpternlogq zmm4, zmm1, zmm3, 0xd2
    vpternlogq zmm1, zmm3, zmm30, 0xd2
    vpternlogq zmm3, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm10
    vmovdqa64 zmm31, zmm12
    vpternlogq zmm10, zmm12, zmm14, 0xd2
    vpternlogq zmm12, zmm14, zmm11, 0xd2
    vpternlogq zmm14, zmm11, zmm13, 0xd2
    vpternlogq zmm11, zmm13, zmm30, 0xd2
    vpternlogq zmm13, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm20
    vmovdqa64 zmm31, zmm22
    vpternlogq zmm20, zmm22, zmm24, 0xd2
    vpternlogq zmm22, zmm24, zmm21, 0xd2
    vpternlogq zmm24, zmm21, zmm23, 0xd2
    vpternlogq zmm21, zmm23, zmm30, 0xd2
    vpternlogq zmm23, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm5
    vmovdqa64 zmm31, zmm7
    vpternlogq zmm5, zmm7, zmm9, 0xd2
    vpternlogq zmm7, zmm9, zmm6, 0xd2
    vpternlogq zmm9, zmm6, zmm8, 0xd2
    vpternlogq zmm6, zmm8, zmm30, 0xd2
    vpternlogq zmm8, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm15
    vmovdqa64 zmm31, zmm17
    vpternlogq zmm15, zmm17, zmm19, 0xd2
    vpternlogq zmm17, zmm19, zmm16, 0xd2
    vpternlogq zmm19, zmm16, zmm18, 0xd2
    vpternlogq zmm16, zmm18, zmm30, 0xd2
    vpternlogq zmm18, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 40]{{1to8}}
    vpxorq zmm25, zmm0, zmm10
    vpxorq zmm26, zmm2, zmm12
    vpxorq zmm27, zmm4, zmm14
    vpxorq zmm28, zmm1, zmm11
    vpxorq zmm29, zmm3, zmm13
    vpternlogq zmm25, zmm20, zmm5, 0x96
    vpternlogq zmm26, zmm22, zmm7, 0x96
    vpternlogq zmm27, zmm24, zmm9, 0x96
    vpternlogq zmm28, zmm21, zmm6, 0x96
    vpternlogq zmm29, zmm23, zmm8, 0x96
    vpxorq zmm25, zmm25, zmm15
    vpxorq zmm26, zmm26, zmm17
    vpxorq zmm27, zmm27, zmm19
    vpxorq zmm28, zmm28, zmm16
    vpxorq zmm29, zmm29, zmm18
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm10, zmm29, zmm30, 0x96
    vprolq zmm10, zmm10, 36
    vpternlogq zmm20, zmm29, zmm30, 0x96
    vprolq zmm20, zmm20, 3
    vpternlogq zmm5, zmm29, zmm30, 0x96
    vprolq zmm5, zmm5, 41
    vpternlogq zmm15, zmm29, zmm30, 0x96
    vprolq zmm15, zmm15, 18
    vprolq zmm30, zmm27, 1
    vpternlogq zmm2, zmm25, zmm30, 0x96
    vprolq zmm2, zmm2, 1
    vpternlogq zmm12, zmm25, zmm30, 0x96
    vprolq zmm12, zmm12, 44
    vpternlogq zmm22, zmm25, zmm30, 0x96
    vprolq zmm22, zmm22, 10
    vpternlogq zmm7, zmm25, zmm30, 0x96
    vprolq zmm7, zmm7, 45
    vpternlogq zmm17, zmm25, zmm30, 0x96
    vprolq zmm17, zmm17, 2
    vprolq zmm30, zmm28, 1
    vpternlogq zmm4, zmm26, zmm30, 0x96
    vprolq zmm4, zmm4, 62
    vpternlogq zmm14, zmm26, zmm30, 0x96
    vprolq zmm14, zmm14, 6
    vpternlogq zmm24, zmm26, zmm30, 0x96
    vprolq zmm24, zmm24, 43
    vpternlogq zmm9, zmm26, zmm30, 0x96
    vprolq zmm9, zmm9, 15
    vpternlogq zmm19, zmm26, zmm30, 0x96
    vprolq zmm19, zmm19, 61
    vprolq zmm30, zmm29, 1
    vpternlogq zmm1, zmm27, zmm30, 0x96
    vprolq zmm1, zmm1, 28
    vpternlogq zmm11, zmm27, zmm30, 0x96
    vprolq zmm11, zmm11, 55
    vpternlogq zmm21, zmm27, zmm30, 0x96
    vprolq zmm21, zmm21, 25
    vpternlogq zmm6, zmm27, zmm30, 0x96
    vprolq zmm6, zmm6, 21
    vpternlogq zmm16, zmm27, zmm30, 0x96
    vprolq zmm16, zmm16, 56
    vprolq zmm30, zmm25, 1
    vpternlogq zmm3, zmm28, zmm30, 0x96
    vprolq zmm3, zmm3, 27
    vpternlogq zmm13, zmm28, zmm30, 0x96
    vprolq zmm13, zmm13, 20
    vpternlogq zmm23, zmm28, zmm30, 0x96
    vprolq zmm23, zmm23, 39
    vpternlogq zmm8, zmm28, zmm30, 0x96
    vprolq zmm8, zmm8, 8
    vpternlogq zmm18, zmm28, zmm30, 0x96
    vprolq zmm18, zmm18, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm12
    vpternlogq zmm0, zmm12, zmm24, 0xd2
    vpternlogq zmm12, zmm24, zmm6, 0xd2
    vpternlogq zmm24, zmm6, zmm18, 0xd2
    vpternlogq zmm6, zmm18, zmm30, 0xd2
    vpternlogq zmm18, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm1
    vmovdqa64 zmm31, zmm13
    vpternlogq zmm1, zmm13, zmm20, 0xd2
    vpternlogq zmm13, zmm20, zmm7, 0xd2
    vpternlogq zmm20, zmm7, zmm19, 0xd2
    vpternlogq zmm7, zmm19, zmm30, 0xd2
    vpternlogq zmm19, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm2
    vmovdqa64 zmm31, zmm14
    vpternlogq zmm2, zmm14, zmm21, 0xd2
    vpternlogq zmm14, zmm21, zmm8, 0xd2
    vpternlogq zmm21, zmm8, zmm15, 0xd2
    vpternlogq zmm8, zmm15, zmm30, 0xd2
    vpternlogq zmm15, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm3
    vmovdqa64 zmm31, zmm10
    vpternlogq zmm3, zmm10, zmm22, 0xd2
    vpternlogq zmm10, zmm22, zmm9, 0xd2
    vpternlogq zmm22, zmm9, zmm16, 0xd2
    vpternlogq zmm9, zmm16, zmm30, 0xd2
    vpternlogq zmm16, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm4
    vmovdqa64 zmm31, zmm11
    vpternlogq zmm4, zmm11, zmm23, 0xd2
    vpternlogq zmm11, zmm23, zmm5, 0xd2
    vpternlogq zmm23, zmm5, zmm17, 0xd2
    vpternlogq zmm5, zmm17, zmm30, 0xd2
    vpternlogq zmm17, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 48]{{1to8}}
    vpxorq zmm25, zmm0, zmm1
    vpxorq zmm26, zmm12, zmm13
    vpxorq zmm27, zmm24, zmm20
    vpxorq zmm28, zmm6, zmm7
    vpxorq zmm29, zmm18, zmm19
    vpternlogq zmm25, zmm2, zmm3, 0x96
    vpternlogq zmm26, zmm14, zmm10, 0x96
    vpternlogq zmm27, zmm21, zmm22, 0x96
    vpternlogq zmm28, zmm8, zmm9, 0x96
    vpternlogq zmm29, zmm15, zmm16, 0x96
    vpxorq zmm25, zmm25, zmm4
    vpxorq zmm26, zmm26, zmm11
    vpxorq zmm27, zmm27, zmm23
    vpxorq zmm28, zmm28, zmm5
    vpxorq zmm29, zmm29, zmm17
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm1, zmm29, zmm30, 0x96
    vprolq zmm1, zmm1, 36
    vpternlogq zmm2, zmm29, zmm30, 0x96
    vprolq zmm2, zmm2, 3
    vpternlogq zmm3, zmm29, zmm30, 0x96
    vprolq zmm3, zmm3, 41
    vpternlogq zmm4, zmm29, zmm30, 0x96
    vprolq zmm4, zmm4, 18
    vprolq zmm30, zmm27, 1
    vpternlogq zmm12, zmm25, zmm30, 0x96
    vprolq zmm12, zmm12, 1
    vpternlogq zmm13, zmm25, zmm30, 0x96
    vprolq zmm13, zmm13, 44
    vpternlogq zmm14, zmm25, zmm30, 0x96
    vprolq zmm14, zmm14, 10
    vpternlogq zmm10, zmm25, zmm30, 0x96
    vprolq zmm10, zmm10, 45
    vpternlogq zmm11, zmm25, zmm30, 0x96
    vprolq zmm11, zmm11, 2
    vprolq zmm30, zmm28, 1
    vpternlogq zmm24, zmm26, zmm30, 0x96
    vprolq zmm24, zmm24, 62
    vpternlogq zmm20, zmm26, zmm30, 0x96
    vprolq zmm20, zmm20, 6
    vpternlogq zmm21, zmm26, zmm30, 0x96
    vprolq zmm21, zmm21, 43
    vpternlogq zmm22, zmm26, zmm30, 0x96
    vprolq zmm22, zmm22, 15
    vpternlogq zmm23, zmm26, zmm30, 0x96
    vprolq zmm23, zmm23, 61
    vprolq zmm30, zmm29, 1
    vpternlogq zmm6, zmm27, zmm30, 0x96
    vprolq zmm6, zmm6, 28
    vpternlogq zmm7, zmm27, zmm30, 0x96
    vprolq zmm7, zmm7, 55
    vpternlogq zmm8, zmm27, zmm30, 0x96
    vprolq zmm8, zmm8, 25
    vpternlogq zmm9, zmm27, zmm30, 0x96
    vprolq zmm9, zmm9, 21
    vpternlogq zmm5, zmm27, zmm30, 0x96
    vprolq zmm5, zmm5, 56
    vprolq zmm30, zmm25, 1
    vpternlogq zmm18, zmm28, zmm30, 0x96
    vprolq zmm18, zmm18, 27
    vpternlogq zmm19, zmm28, zmm30, 0x96
    vprolq zmm19, zmm19, 20
    vpternlogq zmm15, zmm28, zmm30, 0x96
    vprolq zmm15, zmm15, 39
    vpternlogq zmm16, zmm28, zmm30, 0x96
    vprolq zmm16, zmm16, 8
    vpternlogq zmm17, zmm28, zmm30, 0x96
    vprolq zmm17, zmm17, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm13
    vpternlogq zmm0, zmm13, zmm21, 0xd2
    vpternlogq zmm13, zmm21, zmm9, 0xd2
    vpternlogq zmm21, zmm9, zmm17, 0xd2
    vpternlogq zmm9, zmm17, zmm30, 0xd2
    vpternlogq zmm17, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm6
    vmovdqa64 zmm31, zmm19
    vpternlogq zmm6, zmm19, zmm2, 0xd2
    vpternlogq zmm19, zmm2, zmm10, 0xd2
    vpternlogq zmm2, zmm10, zmm23, 0xd2
    vpternlogq zmm10, zmm23, zmm30, 0xd2
    vpternlogq zmm23, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm12
    vmovdqa64 zmm31, zmm20
    vpternlogq zmm12, zmm20, zmm8, 0xd2
    vpternlogq zmm20, zmm8, zmm16, 0xd2
    vpternlogq zmm8, zmm16, zmm4, 0xd2
    vpternlogq zmm16, zmm4, zmm30, 0xd2
    vpternlogq zmm4, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm18
    vmovdqa64 zmm31, zmm1
    vpternlogq zmm18, zmm1, zmm14, 0xd2
    vpternlogq zmm1, zmm14, zmm22, 0xd2
    vpternlogq zmm14, zmm22, zmm5, 0xd2
    vpternlogq zmm22, zmm5, zmm30, 0xd2
    vpternlogq zmm5, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm24
    vmovdqa64 zmm31, zmm7
    vpternlogq zmm24, zmm7, zmm15, 0xd2
    vpternlogq zmm7, zmm15, zmm3, 0xd2
    vpternlogq zmm15, zmm3, zmm11, 0xd2
    vpternlogq zmm3, zmm11, zmm30, 0xd2
    vpternlogq zmm11, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 56]{{1to8}}
    vpxorq zmm25, zmm0, zmm6
    vpxorq zmm26, zmm13, zmm19
    vpxorq zmm27, zmm21, zmm2
    vpxorq zmm28, zmm9, zmm10
    vpxorq zmm29, zmm17, zmm23
    vpternlogq zmm25, zmm12, zmm18, 0x96
    vpternlogq zmm26, zmm20, zmm1, 0x96
    vpternlogq zmm27, zmm8, zmm14, 0x96
    vpternlogq zmm28, zmm16, zmm22, 0x96
    vpternlogq zmm29, zmm4, zmm5, 0x96
    vpxorq zmm25, zmm25, zmm24
    vpxorq zmm26, zmm26, zmm7
    vpxorq zmm27, zmm27, zmm15
    vpxorq zmm28, zmm28, zmm3
    vpxorq zmm29, zmm29, zmm11
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm6, zmm29, zmm30, 0x96
    vprolq zmm6, zmm6, 36
    vpternlogq zmm12, zmm29, zmm30, 0x96
    vprolq zmm12, zmm12, 3
    vpternlogq zmm18, zmm29, zmm30, 0x96
    vprolq zmm18, zmm18, 41
    vpternlogq zmm24, zmm29, zmm30, 0x96
    vprolq zmm24, zmm24, 18
    vprolq zmm30, zmm27, 1
    vpternlogq zmm13, zmm25, zmm30, 0x96
    vprolq zmm13, zmm13, 1
    vpternlogq zmm19, zmm25, zmm30, 0x96
    vprolq zmm19, zmm19, 44
    vpternlogq zmm20, zmm25, zmm30, 0x96
    vprolq zmm20, zmm20, 10
    vpternlogq zmm1, zmm25, zmm30, 0x96
    vprolq zmm1, zmm1, 45
    vpternlogq zmm7, zmm25, zmm30, 0x96
    vprolq zmm7, zmm7, 2
    vprolq zmm30, zmm28, 1
    vpternlogq zmm21, zmm26, zmm30, 0x96
    vprolq zmm21, zmm21, 62
    vpternlogq zmm2, zmm26, zmm30, 0x96
    vprolq zmm2, zmm2, 6
    vpternlogq zmm8, zmm26, zmm30, 0x96
    vprolq zmm8, zmm8, 43
    vpternlogq zmm14, zmm26, zmm30, 0x96
    vprolq zmm14, zmm14, 15
    vpternlogq zmm15, zmm26, zmm30, 0x96
    vprolq zmm15, zmm15, 61
    vprolq zmm30, zmm29, 1
    vpternlogq zmm9, zmm27, zmm30, 0x96
    vprolq zmm9, zmm9, 28
    vpternlogq zmm10, zmm27, zmm30, 0x96
    vprolq zmm10, zmm10, 55
    vpternlogq zmm16, zmm27, zmm30, 0x96
    vprolq zmm16, zmm16, 25
    vpternlogq zmm22, zmm27, zmm30, 0x96
    vprolq zmm22, zmm22, 21
    vpternlogq zmm3, zmm27, zmm30, 0x96
    vprolq zmm3, zmm3, 56
    vprolq zmm30, zmm25, 1
    vpternlogq zmm17, zmm28, zmm30, 0x96
    vprolq zmm17, zmm17, 27
    vpternlogq zmm23, zmm28, zmm30, 0x96
    vprolq zmm23, zmm23, 20
    vpternlogq zmm4, zmm28, zmm30, 0x96
    vprolq zmm4, zmm4, 39
    vpternlogq zmm5, zmm28, zmm30, 0x96
    vprolq zmm5, zmm5, 8
    vpternlogq zmm11, zmm28, zmm30, 0x96
    vprolq zmm11, zmm11, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm19
    vpternlogq zmm0, zmm19, zmm8, 0xd2
    vpternlogq zmm19, zmm8, zmm22, 0xd2
    vpternlogq zmm8, zmm22, zmm11, 0xd2
    vpternlogq zmm22, zmm11, zmm30, 0xd2
    vpternlogq zmm11, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm9
    vmovdqa64 zmm31, zmm23
    vpternlogq zmm9, zmm23, zmm12, 0xd2
    vpternlogq zmm23, zmm12, zmm1, 0xd2
    vpternlogq zmm12, zmm1, zmm15, 0xd2
    vpternlogq zmm1, zmm15, zmm30, 0xd2
    vpternlogq zmm15, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm13
    vmovdqa64 zmm31, zmm2
    vpternlogq zmm13, zmm2, zmm16, 0xd2
    vpternlogq zmm2, zmm16, zmm5, 0xd2
    vpternlogq zmm16, zmm5, zmm24, 0xd2
    vpternlogq zmm5, zmm24, zmm30, 0xd2
    vpternlogq zmm24, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm17
    vmovdqa64 zmm31, zmm6
    vpternlogq zmm17, zmm6, zmm20, 0xd2
    vpternlogq zmm6, zmm20, zmm14, 0xd2
    vpternlogq zmm20, zmm14, zmm3, 0xd2
    vpternlogq zmm14, zmm3, zmm30, 0xd2
    vpternlogq zmm3, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm21
    vmovdqa64 zmm31, zmm10
    vpternlogq zmm21, zmm10, zmm4, 0xd2
    vpternlogq zmm10, zmm4, zmm18, 0xd2
    vpternlogq zmm4, zmm18, zmm7, 0xd2
    vpternlogq zmm18, zmm7, zmm30, 0xd2
    vpternlogq zmm7, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 64]{{1to8}}
    vpxorq zmm25, zmm0, zmm9
    vpxorq zmm26, zmm19, zmm23
    vpxorq zmm27, zmm8, zmm12
    vpxorq zmm28, zmm22, zmm1
    vpxorq zmm29, zmm11, zmm15
    vpternlogq zmm25, zmm13, zmm17, 0x96
    vpternlogq zmm26, zmm2, zmm6, 0x96
    vpternlogq zmm27, zmm16, zmm20, 0x96
    vpternlogq zmm28, zmm5, zmm14, 0x96
    vpternlogq zmm29, zmm24, zmm3, 0x96
    vpxorq zmm25, zmm25, zmm21
    vpxorq zmm26, zmm26, zmm10
    vpxorq zmm27, zmm27, zmm4
    vpxorq zmm28, zmm28, zmm18
    vpxorq zmm29, zmm29, zmm7
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm9, zmm29, zmm30, 0x96
    vprolq zmm9, zmm9, 36
    vpternlogq zmm13, zmm29, zmm30, 0x96
    vprolq zmm13, zmm13, 3
    vpternlogq zmm17, zmm29, zmm30, 0x96
    vprolq zmm17, zmm17, 41
    vpternlogq zmm21, zmm29, zmm30, 0x96
    vprolq zmm21, zmm21, 18
    vprolq zmm30, zmm27, 1
    vpternlogq zmm19, zmm25, zmm30, 0x96
    vprolq zmm19, zmm19, 1
    vpternlogq zmm23, zmm25, zmm30, 0x96
    vprolq zmm23, zmm23, 44
    vpternlogq zmm2, zmm25, zmm30, 0x96
    vprolq zmm2, zmm2, 10
    vpternlogq zmm6, zmm25, zmm30, 0x96
    vprolq zmm6, zmm6, 45
    vpternlogq zmm10, zmm25, zmm30, 0x96
    vprolq zmm10, zmm10, 2
    vprolq zmm30, zmm28, 1
    vpternlogq zmm8, zmm26, zmm30, 0x96
    vprolq zmm8, zmm8, 62
    vpternlogq zmm12, zmm26, zmm30, 0x96
    vprolq zmm12, zmm12, 6
    vpternlogq zmm16, zmm26, zmm30, 0x96
    vprolq zmm16, zmm16, 43
    vpternlogq zmm20, zmm26, zmm30, 0x96
    vprolq zmm20, zmm20, 15
    vpternlogq zmm4, zmm26, zmm30, 0x96
    vprolq zmm4, zmm4, 61
    vprolq zmm30, zmm29, 1
    vpternlogq zmm22, zmm27, zmm30, 0x96
    vprolq zmm22, zmm22, 28
    vpternlogq zmm1, zmm27, zmm30, 0x96
    vprolq zmm1, zmm1, 55
    vpternlogq zmm5, zmm27, zmm30, 0x96
    vprolq zmm5, zmm5, 25
    vpternlogq zmm14, zmm27, zmm30, 0x96
    vprolq zmm14, zmm14, 21
    vpternlogq zmm18, zmm27, zmm30, 0x96
    vprolq zmm18, zmm18, 56
    vprolq zmm30, zmm25, 1
    vpternlogq zmm11, zmm28, zmm30, 0x96
    vprolq zmm11, zmm11, 27
    vpternlogq zmm15, zmm28, zmm30, 0x96
    vprolq zmm15, zmm15, 20
    vpternlogq zmm24, zmm28, zmm30, 0x96
    vprolq zmm24, zmm24, 39
    vpternlogq zmm3, zmm28, zmm30, 0x96
    vprolq zmm3, zmm3, 8
    vpternlogq zmm7, zmm28, zmm30, 0x96
    vprolq zmm7, zmm7, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm23
    vpternlogq zmm0, zmm23, zmm16, 0xd2
    vpternlogq zmm23, zmm16, zmm14, 0xd2
    vpternlogq zmm16, zmm14, zmm7, 0xd2
    vpternlogq zmm14, zmm7, zmm30, 0xd2
    vpternlogq zmm7, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm22
    vmovdqa64 zmm31, zmm15
    vpternlogq zmm22, zmm15, zmm13, 0xd2
    vpternlogq zmm15, zmm13, zmm6, 0xd2
    vpternlogq zmm13, zmm6, zmm4, 0xd2
    vpternlogq zmm6, zmm4, zmm30, 0xd2
    vpternlogq zmm4, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm19
    vmovdqa64 zmm31, zmm12
    vpternlogq zmm19, zmm12, zmm5, 0xd2
    vpternlogq zmm12, zmm5, zmm3, 0xd2
    vpternlogq zmm5, zmm3, zmm21, 0xd2
    vpternlogq zmm3, zmm21, zmm30, 0xd2
    vpternlogq zmm21, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm11
    vmovdqa64 zmm31, zmm9
    vpternlogq zmm11, zmm9, zmm2, 0xd2
    vpternlogq zmm9, zmm2, zmm20, 0xd2
    vpternlogq zmm2, zmm20, zmm18, 0xd2
    vpternlogq zmm20, zmm18, zmm30, 0xd2
    vpternlogq zmm18, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm8
    vmovdqa64 zmm31, zmm1
    vpternlogq zmm8, zmm1, zmm24, 0xd2
    vpternlogq zmm1, zmm24, zmm17, 0xd2
    vpternlogq zmm24, zmm17, zmm10, 0xd2
    vpternlogq zmm17, zmm10, zmm30, 0xd2
    vpternlogq zmm10, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 72]{{1to8}}
    vpxorq zmm25, zmm0, zmm22
    vpxorq zmm26, zmm23, zmm15
    vpxorq zmm27, zmm16, zmm13
    vpxorq zmm28, zmm14, zmm6
    vpxorq zmm29, zmm7, zmm4
    vpternlogq zmm25, zmm19, zmm11, 0x96
    vpternlogq zmm26, zmm12, zmm9, 0x96
    vpternlogq zmm27, zmm5, zmm2, 0x96
    vpternlogq zmm28, zmm3, zmm20, 0x96
    vpternlogq zmm29, zmm21, zmm18, 0x96
    vpxorq zmm25, zmm25, zmm8
    vpxorq zmm26, zmm26, zmm1
    vpxorq zmm27, zmm27, zmm24
    vpxorq zmm28, zmm28, zmm17
    vpxorq zmm29, zmm29, zmm10
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm22, zmm29, zmm30, 0x96
    vprolq zmm22, zmm22, 36
    vpternlogq zmm19, zmm29, zmm30, 0x96
    vprolq zmm19, zmm19, 3
    vpternlogq zmm11, zmm29, zmm30, 0x96
    vprolq zmm11, zmm11, 41
    vpternlogq zmm8, zmm29, zmm30, 0x96
    vprolq zmm8, zmm8, 18
    vprolq zmm30, zmm27, 1
    vpternlogq zmm23, zmm25, zmm30, 0x96
    vprolq zmm23, zmm23, 1
    vpternlogq zmm15, zmm25, zmm30, 0x96
    vprolq zmm15, zmm15, 44
    vpternlogq zmm12, zmm25, zmm30, 0x96
    vprolq zmm12, zmm12, 10
    vpternlogq zmm9, zmm25, zmm30, 0x96
    vprolq zmm9, zmm9, 45
    vpternlogq zmm1, zmm25, zmm30, 0x96
    vprolq zmm1, zmm1, 2
    vprolq zmm30, zmm28, 1
    vpternlogq zmm16, zmm26, zmm30, 0x96
    vprolq zmm16, zmm16, 62
    vpternlogq zmm13, zmm26, zmm30, 0x96
    vprolq zmm13, zmm13, 6
    vpternlogq zmm5, zmm26, zmm30, 0x96
    vprolq zmm5, zmm5, 43
    vpternlogq zmm2, zmm26, zmm30, 0x96
    vprolq zmm2, zmm2, 15
    vpternlogq zmm24, zmm26, zmm30, 0x96
    vprolq zmm24, zmm24, 61
    vprolq zmm30, zmm29, 1
    vpternlogq zmm14, zmm27, zmm30, 0x96
    vprolq zmm14, zmm14, 28
    vpternlogq zmm6, zmm27, zmm30, 0x96
    vprolq zmm6, zmm6, 55
    vpternlogq zmm3, zmm27, zmm30, 0x96
    vprolq zmm3, zmm3, 25
    vpternlogq zmm20, zmm27, zmm30, 0x96
    vprolq zmm20, zmm20, 21
    vpternlogq zmm17, zmm27, zmm30, 0x96
    vprolq zmm17, zmm17, 56
    vprolq zmm30, zmm25, 1
    vpternlogq zmm7, zmm28, zmm30, 0x96
    vprolq zmm7, zmm7, 27
    vpternlogq zmm4, zmm28, zmm30, 0x96
    vprolq zmm4, zmm4, 20
    vpternlogq zmm21, zmm28, zmm30, 0x96
    vprolq zmm21, zmm21, 39
    vpternlogq zmm18, zmm28, zmm30, 0x96
    vprolq zmm18, zmm18, 8
    vpternlogq zmm10, zmm28, zmm30, 0x96
    vprolq zmm10, zmm10, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm15
    vpternlogq zmm0, zmm15, zmm5, 0xd2
    vpternlogq zmm15, zmm5, zmm20, 0xd2
    vpternlogq zmm5, zmm20, zmm10, 0xd2
    vpternlogq zmm20, zmm10, zmm30, 0xd2
    vpternlogq zmm10, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm14
    vmovdqa64 zmm31, zmm4
    vpternlogq zmm14, zmm4, zmm19, 0xd2
    vpternlogq zmm4, zmm19, zmm9, 0xd2
    vpternlogq zmm19, zmm9, zmm24, 0xd2
    vpternlogq zmm9, zmm24, zmm30, 0xd2
    vpternlogq zmm24, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm23
    vmovdqa64 zmm31, zmm13
    vpternlogq zmm23, zmm13, zmm3, 0xd2
    vpternlogq zmm13, zmm3, zmm18, 0xd2
    vpternlogq zmm3, zmm18, zmm8, 0xd2
    vpternlogq zmm18, zmm8, zmm30, 0xd2
    vpternlogq zmm8, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm7
    vmovdqa64 zmm31, zmm22
    vpternlogq zmm7, zmm22, zmm12, 0xd2
    vpternlogq zmm22, zmm12, zmm2, 0xd2
    vpternlogq zmm12, zmm2, zmm17, 0xd2
    vpternlogq zmm2, zmm17, zmm30, 0xd2
    vpternlogq zmm17, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm16
    vmovdqa64 zmm31, zmm6
    vpternlogq zmm16, zmm6, zmm21, 0xd2
    vpternlogq zmm6, zmm21, zmm11, 0xd2
    vpternlogq zmm21, zmm11, zmm1, 0xd2
    vpternlogq zmm11, zmm1, zmm30, 0xd2
    vpternlogq zmm1, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 80]{{1to8}}
    vpxorq zmm25, zmm0, zmm14
    vpxorq zmm26, zmm15, zmm4
    vpxorq zmm27, zmm5, zmm19
    vpxorq zmm28, zmm20, zmm9
    vpxorq zmm29, zmm10, zmm24
    vpternlogq zmm25, zmm23, zmm7, 0x96
    vpternlogq zmm26, zmm13, zmm22, 0x96
    vpternlogq zmm27, zmm3, zmm12, 0x96
    vpternlogq zmm28, zmm18, zmm2, 0x96
    vpternlogq zmm29, zmm8, zmm17, 0x96
    vpxorq zmm25, zmm25, zmm16
    vpxorq zmm26, zmm26, zmm6
    vpxorq zmm27, zmm27, zmm21
    vpxorq zmm28, zmm28, zmm11
    vpxorq zmm29, zmm29, zmm1
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm14, zmm29, zmm30, 0x96
    vprolq zmm14, zmm14, 36
    vpternlogq zmm23, zmm29, zmm30, 0x96
    vprolq zmm23, zmm23, 3
    vpternlogq zmm7, zmm29, zmm30, 0x96
    vprolq zmm7, zmm7, 41
    vpternlogq zmm16, zmm29, zmm30, 0x96
    vprolq zmm16, zmm16, 18
    vprolq zmm30, zmm27, 1
    vpternlogq zmm15, zmm25, zmm30, 0x96
    vprolq zmm15, zmm15, 1
    vpternlogq zmm4, zmm25, zmm30, 0x96
    vprolq zmm4, zmm4, 44
    vpternlogq zmm13, zmm25, zmm30, 0x96
    vprolq zmm13, zmm13, 10
    vpternlogq zmm22, zmm25, zmm30, 0x96
    vprolq zmm22, zmm22, 45
    vpternlogq zmm6, zmm25, zmm30, 0x96
    vprolq zmm6, zmm6, 2
    vprolq zmm30, zmm28, 1
    vpternlogq zmm5, zmm26, zmm30, 0x96
    vprolq zmm5, zmm5, 62
    vpternlogq zmm19, zmm26, zmm30, 0x96
    vprolq zmm19, zmm19, 6
    vpternlogq zmm3, zmm26, zmm30, 0x96
    vprolq zmm3, zmm3, 43
    vpternlogq zmm12, zmm26, zmm30, 0x96
    vprolq zmm12, zmm12, 15
    vpternlogq zmm21, zmm26, zmm30, 0x96
    vprolq zmm21, zmm21, 61
    vprolq zmm30, zmm29, 1
    vpternlogq zmm20, zmm27, zmm30, 0x96
    vprolq zmm20, zmm20, 28
    vpternlogq zmm9, zmm27, zmm30, 0x96
    vprolq zmm9, zmm9, 55
    vpternlogq zmm18, zmm27, zmm30, 0x96
    vprolq zmm18, zmm18, 25
    vpternlogq zmm2, zmm27, zmm30, 0x96
    vprolq zmm2, zmm2, 21
    vpternlogq zmm11, zmm27, zmm30, 0x96
    vprolq zmm11, zmm11, 56
    vprolq zmm30, zmm25, 1
    vpternlogq zmm10, zmm28, zmm30, 0x96
    vprolq zmm10, zmm10, 27
    vpternlogq zmm24, zmm28, zmm30, 0x96
    vprolq zmm24, zmm24, 20
    vpternlogq zmm8, zmm28, zmm30, 0x96
    vprolq zmm8, zmm8, 39
    vpternlogq zmm17, zmm28, zmm30, 0x96
    vprolq zmm17, zmm17, 8
    vpternlogq zmm1, zmm28, zmm30, 0x96
    vprolq zmm1, zmm1, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm4
    vpternlogq zmm0, zmm4, zmm3, 0xd2
    vpternlogq zmm4, zmm3, zmm2, 0xd2
    vpternlogq zmm3, zmm2, zmm1, 0xd2
    vpternlogq zmm2, zmm1, zmm30, 0xd2
    vpternlogq zmm1, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm20
    vmovdqa64 zmm31, zmm24
    vpternlogq zmm20, zmm24, zmm23, 0xd2
    vpternlogq zmm24, zmm23, zmm22, 0xd2
    vpternlogq zmm23, zmm22, zmm21, 0xd2
    vpternlogq zmm22, zmm21, zmm30, 0xd2
    vpternlogq zmm21, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm15
    vmovdqa64 zmm31, zmm19
    vpternlogq zmm15, zmm19, zmm18, 0xd2
    vpternlogq zmm19, zmm18, zmm17, 0xd2
    vpternlogq zmm18, zmm17, zmm16, 0xd2
    vpternlogq zmm17, zmm16, zmm30, 0xd2
    vpternlogq zmm16, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm10
    vmovdqa64 zmm31, zmm14
    vpternlogq zmm10, zmm14, zmm13, 0xd2
    vpternlogq zmm14, zmm13, zmm12, 0xd2
    vpternlogq zmm13, zmm12, zmm11, 0xd2
    vpternlogq zmm12, zmm11, zmm30, 0xd2
    vpternlogq zmm11, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm5
    vmovdqa64 zmm31, zmm9
    vpternlogq zmm5, zmm9, zmm8, 0xd2
    vpternlogq zmm9, zmm8, zmm7, 0xd2
    vpternlogq zmm8, zmm7, zmm6, 0xd2
    vpternlogq zmm7, zmm6, zmm30, 0xd2
    vpternlogq zmm6, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 88]{{1to8}}
    vpxorq zmm25, zmm0, zmm20
    vpxorq zmm26, zmm4, zmm24
    vpxorq zmm27, zmm3, zmm23
    vpxorq zmm28, zmm2, zmm22
    vpxorq zmm29, zmm1, zmm21
    vpternlogq zmm25, zmm15, zmm10, 0x96
    vpternlogq zmm26, zmm19, zmm14, 0x96
    vpternlogq zmm27, zmm18, zmm13, 0x96
    vpternlogq zmm28, zmm17, zmm12, 0x96
    vpternlogq zmm29, zmm16, zmm11, 0x96
    vpxorq zmm25, zmm25, zmm5
    vpxorq zmm26, zmm26, zmm9
    vpxorq zmm27, zmm27, zmm8
    vpxorq zmm28, zmm28, zmm7
    vpxorq zmm29, zmm29, zmm6
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm20, zmm29, zmm30, 0x96
    vprolq zmm20, zmm20, 36
    vpternlogq zmm15, zmm29, zmm30, 0x96
    vprolq zmm15, zmm15, 3
    vpternlogq zmm10, zmm29, zmm30, 0x96
    vprolq zmm10, zmm10, 41
    vpternlogq zmm5, zmm29, zmm30, 0x96
    vprolq zmm5, zmm5, 18
    vprolq zmm30, zmm27, 1
    vpternlogq zmm4, zmm25, zmm30, 0x96
    vprolq zmm4, zmm4, 1
    vpternlogq zmm24, zmm25, zmm30, 0x96
    vprolq zmm24, zmm24, 44
    vpternlogq zmm19, zmm25, zmm30, 0x96
    vprolq zmm19, zmm19, 10
    vpternlogq zmm14, zmm25, zmm30, 0x96
    vprolq zmm14, zmm14, 45
    vpternlogq zmm9, zmm25, zmm30, 0x96
    vprolq zmm9, zmm9, 2
    vprolq zmm30, zmm28, 1
    vpternlogq zmm3, zmm26, zmm30, 0x96
    vprolq zmm3, zmm3, 62
    vpternlogq zmm23, zmm26, zmm30, 0x96
    vprolq zmm23, zmm23, 6
    vpternlogq zmm18, zmm26, zmm30, 0x96
    vprolq zmm18, zmm18, 43
    vpternlogq zmm13, zmm26, zmm30, 0x96
    vprolq zmm13, zmm13, 15
    vpternlogq zmm8, zmm26, zmm30, 0x96
    vprolq zmm8, zmm8, 61
    vprolq zmm30, zmm29, 1
    vpternlogq zmm2, zmm27, zmm30, 0x96
    vprolq zmm2, zmm2, 28
    vpternlogq zmm22, zmm27, zmm30, 0x96
    vprolq zmm22, zmm22, 55
    vpternlogq zmm17, zmm27, zmm30, 0x96
    vprolq zmm17, zmm17, 25
    vpternlogq zmm12, zmm27, zmm30, 0x96
    vprolq zmm12, zmm12, 21
    vpternlogq zmm7, zmm27, zmm30, 0x96
    vprolq zmm7, zmm7, 56
    vprolq zmm30, zmm25, 1
    vpternlogq zmm1, zmm28, zmm30, 0x96
    vprolq zmm1, zmm1, 27
    vpternlogq zmm21, zmm28, zmm30, 0x96
    vprolq zmm21, zmm21, 20
    vpternlogq zmm16, zmm28, zmm30, 0x96
    vprolq zmm16, zmm16, 39
    vpternlogq zmm11, zmm28, zmm30, 0x96
    vprolq zmm11, zmm11, 8
    vpternlogq zmm6, zmm28, zmm30, 0x96
    vprolq zmm6, zmm6, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm24
    vpternlogq zmm0, zmm24, zmm18, 0xd2
    vpternlogq zmm24, zmm18, zmm12, 0xd2
    vpternlogq zmm18, zmm12, zmm6, 0xd2
    vpternlogq zmm12, zmm6, zmm30, 0xd2
    vpternlogq zmm6, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm2
    vmovdqa64 zmm31, zmm21
    vpternlogq zmm2, zmm21, zmm15, 0xd2
    vpternlogq zmm21, zmm15, zmm14, 0xd2
    vpternlogq zmm15, zmm14, zmm8, 0xd2
    vpternlogq zmm14, zmm8, zmm30, 0xd2
    vpternlogq zmm8, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm4
    vmovdqa64 zmm31, zmm23
    vpternlogq zmm4, zmm23, zmm17, 0xd2
    vpternlogq zmm23, zmm17, zmm11, 0xd2
    vpternlogq zmm17, zmm11, zmm5, 0xd2
    vpternlogq zmm11, zmm5, zmm30, 0xd2
    vpternlogq zmm5, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm1
    vmovdqa64 zmm31, zmm20
    vpternlogq zmm1, zmm20, zmm19, 0xd2
    vpternlogq zmm20, zmm19, zmm13, 0xd2
    vpternlogq zmm19, zmm13, zmm7, 0xd2
    vpternlogq zmm13, zmm7, zmm30, 0xd2
    vpternlogq zmm7, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm3
    vmovdqa64 zmm31, zmm22
    vpternlogq zmm3, zmm22, zmm16, 0xd2
    vpternlogq zmm22, zmm16, zmm10, 0xd2
    vpternlogq zmm16, zmm10, zmm9, 0xd2
    vpternlogq zmm10, zmm9, zmm30, 0xd2
    vpternlogq zmm9, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 96]{{1to8}}
    vpxorq zmm25, zmm0, zmm2
    vpxorq zmm26, zmm24, zmm21
    vpxorq zmm27, zmm18, zmm15
    vpxorq zmm28, zmm12, zmm14
    vpxorq zmm29, zmm6, zmm8
    vpternlogq zmm25, zmm4, zmm1, 0x96
    vpternlogq zmm26, zmm23, zmm20, 0x96
    vpternlogq zmm27, zmm17, zmm19, 0x96
    vpternlogq zmm28, zmm11, zmm13, 0x96
    vpternlogq zmm29, zmm5, zmm7, 0x96
    vpxorq zmm25, zmm25, zmm3
    vpxorq zmm26, zmm26, zmm22
    vpxorq zmm27, zmm27, zmm16
    vpxorq zmm28, zmm28, zmm10
    vpxorq zmm29, zmm29, zmm9
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm2, zmm29, zmm30, 0x96
    vprolq zmm2, zmm2, 36
    vpternlogq zmm4, zmm29, zmm30, 0x96
    vprolq zmm4, zmm4, 3
    vpternlogq zmm1, zmm29, zmm30, 0x96
    vprolq zmm1, zmm1, 41
    vpternlogq zmm3, zmm29, zmm30, 0x96
    vprolq zmm3, zmm3, 18
    vprolq zmm30, zmm27, 1
    vpternlogq zmm24, zmm25, zmm30, 0x96
    vprolq zmm24, zmm24, 1
    vpternlogq zmm21, zmm25, zmm30, 0x96
    vprolq zmm21, zmm21, 44
    vpternlogq zmm23, zmm25, zmm30, 0x96
    vprolq zmm23, zmm23, 10
    vpternlogq zmm20, zmm25, zmm30, 0x96
    vprolq zmm20, zmm20, 45
    vpternlogq zmm22, zmm25, zmm30, 0x96
    vprolq zmm22, zmm22, 2
    vprolq zmm30, zmm28, 1
    vpternlogq zmm18, zmm26, zmm30, 0x96
    vprolq zmm18, zmm18, 62
    vpternlogq zmm15, zmm26, zmm30, 0x96
    vprolq zmm15, zmm15, 6
    vpternlogq zmm17, zmm26, zmm30, 0x96
    vprolq zmm17, zmm17, 43
    vpternlogq zmm19, zmm26, zmm30, 0x96
    vprolq zmm19, zmm19, 15
    vpternlogq zmm16, zmm26, zmm30, 0x96
    vprolq zmm16, zmm16, 61
    vprolq zmm30, zmm29, 1
    vpternlogq zmm12, zmm27, zmm30, 0x96
    vprolq zmm12, zmm12, 28
    vpternlogq zmm14, zmm27, zmm30, 0x96
    vprolq zmm14, zmm14, 55
    vpternlogq zmm11, zmm27, zmm30, 0x96
    vprolq zmm11, zmm11, 25
    vpternlogq zmm13, zmm27, zmm30, 0x96
    vprolq zmm13, zmm13, 21
    vpternlogq zmm10, zmm27, zmm30, 0x96
    vprolq zmm10, zmm10, 56
    vprolq zmm30, zmm25, 1
    vpternlogq zmm6, zmm28, zmm30, 0x96
    vprolq zmm6, zmm6, 27
    vpternlogq zmm8, zmm28, zmm30, 0x96
    vprolq zmm8, zmm8, 20
    vpternlogq zmm5, zmm28, zmm30, 0x96
    vprolq zmm5, zmm5, 39
    vpternlogq zmm7, zmm28, zmm30, 0x96
    vprolq zmm7, zmm7, 8
    vpternlogq zmm9, zmm28, zmm30, 0x96
    vprolq zmm9, zmm9, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm21
    vpternlogq zmm0, zmm21, zmm17, 0xd2
    vpternlogq zmm21, zmm17, zmm13, 0xd2
    vpternlogq zmm17, zmm13, zmm9, 0xd2
    vpternlogq zmm13, zmm9, zmm30, 0xd2
    vpternlogq zmm9, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm12
    vmovdqa64 zmm31, zmm8
    vpternlogq zmm12, zmm8, zmm4, 0xd2
    vpternlogq zmm8, zmm4, zmm20, 0xd2
    vpternlogq zmm4, zmm20, zmm16, 0xd2
    vpternlogq zmm20, zmm16, zmm30, 0xd2
    vpternlogq zmm16, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm24
    vmovdqa64 zmm31, zmm15
    vpternlogq zmm24, zmm15, zmm11, 0xd2
    vpternlogq zmm15, zmm11, zmm7, 0xd2
    vpternlogq zmm11, zmm7, zmm3, 0xd2
    vpternlogq zmm7, zmm3, zmm30, 0xd2
    vpternlogq zmm3, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm6
    vmovdqa64 zmm31, zmm2
    vpternlogq zmm6, zmm2, zmm23, 0xd2
    vpternlogq zmm2, zmm23, zmm19, 0xd2
    vpternlogq zmm23, zmm19, zmm10, 0xd2
    vpternlogq zmm19, zmm10, zmm30, 0xd2
    vpternlogq zmm10, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm18
    vmovdqa64 zmm31, zmm14
    vpternlogq zmm18, zmm14, zmm5, 0xd2
    vpternlogq zmm14, zmm5, zmm1, 0xd2
    vpternlogq zmm5, zmm1, zmm22, 0xd2
    vpternlogq zmm1, zmm22, zmm30, 0xd2
    vpternlogq zmm22, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 104]{{1to8}}
    vpxorq zmm25, zmm0, zmm12
    vpxorq zmm26, zmm21, zmm8
    vpxorq zmm27, zmm17, zmm4
    vpxorq zmm28, zmm13, zmm20
    vpxorq zmm29, zmm9, zmm16
    vpternlogq zmm25, zmm24, zmm6, 0x96
    vpternlogq zmm26, zmm15, zmm2, 0x96
    vpternlogq zmm27, zmm11, zmm23, 0x96
    vpternlogq zmm28, zmm7, zmm19, 0x96
    vpternlogq zmm29, zmm3, zmm10, 0x96
    vpxorq zmm25, zmm25, zmm18
    vpxorq zmm26, zmm26, zmm14
    vpxorq zmm27, zmm27, zmm5
    vpxorq zmm28, zmm28, zmm1
    vpxorq zmm29, zmm29, zmm22
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm12, zmm29, zmm30, 0x96
    vprolq zmm12, zmm12, 36
    vpternlogq zmm24, zmm29, zmm30, 0x96
    vprolq zmm24, zmm24, 3
    vpternlogq zmm6, zmm29, zmm30, 0x96
    vprolq zmm6, zmm6, 41
    vpternlogq zmm18, zmm29, zmm30, 0x96
    vprolq zmm18, zmm18, 18
    vprolq zmm30, zmm27, 1
    vpternlogq zmm21, zmm25, zmm30, 0x96
    vprolq zmm21, zmm21, 1
    vpternlogq zmm8, zmm25, zmm30, 0x96
    vprolq zmm8, zmm8, 44
    vpternlogq zmm15, zmm25, zmm30, 0x96
    vprolq zmm15, zmm15, 10
    vpternlogq zmm2, zmm25, zmm30, 0x96
    vprolq zmm2, zmm2, 45
    vpternlogq zmm14, zmm25, zmm30, 0x96
    vprolq zmm14, zmm14, 2
    vprolq zmm30, zmm28, 1
    vpternlogq zmm17, zmm26, zmm30, 0x96
    vprolq zmm17, zmm17, 62
    vpternlogq zmm4, zmm26, zmm30, 0x96
    vprolq zmm4, zmm4, 6
    vpternlogq zmm11, zmm26, zmm30, 0x96
    vprolq zmm11, zmm11, 43
    vpternlogq zmm23, zmm26, zmm30, 0x96
    vprolq zmm23, zmm23, 15
    vpternlogq zmm5, zmm26, zmm30, 0x96
    vprolq zmm5, zmm5, 61
    vprolq zmm30, zmm29, 1
    vpternlogq zmm13, zmm27, zmm30, 0x96
    vprolq zmm13, zmm13, 28
    vpternlogq zmm20, zmm27, zmm30, 0x96
    vprolq zmm20, zmm20, 55
    vpternlogq zmm7, zmm27, zmm30, 0x96
    vprolq zmm7, zmm7, 25
    vpternlogq zmm19, zmm27, zmm30, 0x96
    vprolq zmm19, zmm19, 21
    vpternlogq zmm1, zmm27, zmm30, 0x96
    vprolq zmm1, zmm1, 56
    vprolq zmm30, zmm25, 1
    vpternlogq zmm9, zmm28, zmm30, 0x96
    vprolq zmm9, zmm9, 27
    vpternlogq zmm16, zmm28, zmm30, 0x96
    vprolq zmm16, zmm16, 20
    vpternlogq zmm3, zmm28, zmm30, 0x96
    vprolq zmm3, zmm3, 39
    vpternlogq zmm10, zmm28, zmm30, 0x96
    vprolq zmm10, zmm10, 8
    vpternlogq zmm22, zmm28, zmm30, 0x96
    vprolq zmm22, zmm22, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm8
    vpternlogq zmm0, zmm8, zmm11, 0xd2
    vpternlogq zmm8, zmm11, zmm19, 0xd2
    vpternlogq zmm11, zmm19, zmm22, 0xd2
    vpternlogq zmm19, zmm22, zmm30, 0xd2
    vpternlogq zmm22, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm13
    vmovdqa64 zmm31, zmm16
    vpternlogq zmm13, zmm16, zmm24, 0xd2
    vpternlogq zmm16, zmm24, zmm2, 0xd2
    vpternlogq zmm24, zmm2, zmm5, 0xd2
    vpternlogq zmm2, zmm5, zmm30, 0xd2
    vpternlogq zmm5, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm21
    vmovdqa64 zmm31, zmm4
    vpternlogq zmm21, zmm4, zmm7, 0xd2
    vpternlogq zmm4, zmm7, zmm10, 0xd2
    vpternlogq zmm7, zmm10, zmm18, 0xd2
    vpternlogq zmm10, zmm18, zmm30, 0xd2
    vpternlogq zmm18, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm9
    vmovdqa64 zmm31, zmm12
    vpternlogq zmm9, zmm12, zmm15, 0xd2
    vpternlogq zmm12, zmm15, zmm23, 0xd2
    vpternlogq zmm15, zmm23, zmm1, 0xd2
    vpternlogq zmm23, zmm1, zmm30, 0xd2
    vpternlogq zmm1, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm17
    vmovdqa64 zmm31, zmm20
    vpternlogq zmm17, zmm20, zmm3, 0xd2
    vpternlogq zmm20, zmm3, zmm6, 0xd2
    vpternlogq zmm3, zmm6, zmm14, 0xd2
    vpternlogq zmm6, zmm14, zmm30, 0xd2
    vpternlogq zmm14, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 112]{{1to8}}
    vpxorq zmm25, zmm0, zmm13
    vpxorq zmm26, zmm8, zmm16
    vpxorq zmm27, zmm11, zmm24
    vpxorq zmm28, zmm19, zmm2
    vpxorq zmm29, zmm22, zmm5
    vpternlogq zmm25, zmm21, zmm9, 0x96
    vpternlogq zmm26, zmm4, zmm12, 0x96
    vpternlogq zmm27, zmm7, zmm15, 0x96
    vpternlogq zmm28, zmm10, zmm23, 0x96
    vpternlogq zmm29, zmm18, zmm1, 0x96
    vpxorq zmm25, zmm25, zmm17
    vpxorq zmm26, zmm26, zmm20
    vpxorq zmm27, zmm27, zmm3
    vpxorq zmm28, zmm28, zmm6
    vpxorq zmm29, zmm29, zmm14
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm13, zmm29, zmm30, 0x96
    vprolq zmm13, zmm13, 36
    vpternlogq zmm21, zmm29, zmm30, 0x96
    vprolq zmm21, zmm21, 3
    vpternlogq zmm9, zmm29, zmm30, 0x96
    vprolq zmm9, zmm9, 41
    vpternlogq zmm17, zmm29, zmm30, 0x96
    vprolq zmm17, zmm17, 18
    vprolq zmm30, zmm27, 1
    vpternlogq zmm8, zmm25, zmm30, 0x96
    vprolq zmm8, zmm8, 1
    vpternlogq zmm16, zmm25, zmm30, 0x96
    vprolq zmm16, zmm16, 44
    vpternlogq zmm4, zmm25, zmm30, 0x96
    vprolq zmm4, zmm4, 10
    vpternlogq zmm12, zmm25, zmm30, 0x96
    vprolq zmm12, zmm12, 45
    vpternlogq zmm20, zmm25, zmm30, 0x96
    vprolq zmm20, zmm20, 2
    vprolq zmm30, zmm28, 1
    vpternlogq zmm11, zmm26, zmm30, 0x96
    vprolq zmm11, zmm11, 62
    vpternlogq zmm24, zmm26, zmm30, 0x96
    vprolq zmm24, zmm24, 6
    vpternlogq zmm7, zmm26, zmm30, 0x96
    vprolq zmm7, zmm7, 43
    vpternlogq zmm15, zmm26, zmm30, 0x96
    vprolq zmm15, zmm15, 15
    vpternlogq zmm3, zmm26, zmm30, 0x96
    vprolq zmm3, zmm3, 61
    vprolq zmm30, zmm29, 1
    vpternlogq zmm19, zmm27, zmm30, 0x96
    vprolq zmm19, zmm19, 28
    vpternlogq zmm2, zmm27, zmm30, 0x96
    vprolq zmm2, zmm2, 55
    vpternlogq zmm10, zmm27, zmm30, 0x96
    vprolq zmm10, zmm10, 25
    vpternlogq zmm23, zmm27, zmm30, 0x96
    vprolq zmm23, zmm23, 21
    vpternlogq zmm6, zmm27, zmm30, 0x96
    vprolq zmm6, zmm6, 56
    vprolq zmm30, zmm25, 1
    vpternlogq zmm22, zmm28, zmm30, 0x96
    vprolq zmm22, zmm22, 27
    vpternlogq zmm5, zmm28, zmm30, 0x96
    vprolq zmm5, zmm5, 20
    vpternlogq zmm18, zmm28, zmm30, 0x96
    vprolq zmm18, zmm18, 39
    vpternlogq zmm1, zmm28, zmm30, 0x96
    vprolq zmm1, zmm1, 8
    vpternlogq zmm14, zmm28, zmm30, 0x96
    vprolq zmm14, zmm14, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm16
    vpternlogq zmm0, zmm16, zmm7, 0xd2
    vpternlogq zmm16, zmm7, zmm23, 0xd2
    vpternlogq zmm7, zmm23, zmm14, 0xd2
    vpternlogq zmm23, zmm14, zmm30, 0xd2
    vpternlogq zmm14, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm19
    vmovdqa64 zmm31, zmm5
    vpternlogq zmm19, zmm5, zmm21, 0xd2
    vpternlogq zmm5, zmm21, zmm12, 0xd2
    vpternlogq zmm21, zmm12, zmm3, 0xd2
    vpternlogq zmm12, zmm3, zmm30, 0xd2
    vpternlogq zmm3, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm8
    vmovdqa64 zmm31, zmm24
    vpternlogq zmm8, zmm24, zmm10, 0xd2
    vpternlogq zmm24, zmm10, zmm1, 0xd2
    vpternlogq zmm10, zmm1, zmm17, 0xd2
    vpternlogq zmm1, zmm17, zmm30, 0xd2
    vpternlogq zmm17, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm22
    vmovdqa64 zmm31, zmm13
    vpternlogq zmm22, zmm13, zmm4, 0xd2
    vpternlogq zmm13, zmm4, zmm15, 0xd2
    vpternlogq zmm4, zmm15, zmm6, 0xd2
    vpternlogq zmm15, zmm6, zmm30, 0xd2
    vpternlogq zmm6, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm11
    vmovdqa64 zmm31, zmm2
    vpternlogq zmm11, zmm2, zmm18, 0xd2
    vpternlogq zmm2, zmm18, zmm9, 0xd2
    vpternlogq zmm18, zmm9, zmm20, 0xd2
    vpternlogq zmm9, zmm20, zmm30, 0xd2
    vpternlogq zmm20, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 120]{{1to8}}
    vpxorq zmm25, zmm0, zmm19
    vpxorq zmm26, zmm16, zmm5
    vpxorq zmm27, zmm7, zmm21
    vpxorq zmm28, zmm23, zmm12
    vpxorq zmm29, zmm14, zmm3
    vpternlogq zmm25, zmm8, zmm22, 0x96
    vpternlogq zmm26, zmm24, zmm13, 0x96
    vpternlogq zmm27, zmm10, zmm4, 0x96
    vpternlogq zmm28, zmm1, zmm15, 0x96
    vpternlogq zmm29, zmm17, zmm6, 0x96
    vpxorq zmm25, zmm25, zmm11
    vpxorq zmm26, zmm26, zmm2
    vpxorq zmm27, zmm27, zmm18
    vpxorq zmm28, zmm28, zmm9
    vpxorq zmm29, zmm29, zmm20
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm19, zmm29, zmm30, 0x96
    vprolq zmm19, zmm19, 36
    vpternlogq zmm8, zmm29, zmm30, 0x96
    vprolq zmm8, zmm8, 3
    vpternlogq zmm22, zmm29, zmm30, 0x96
    vprolq zmm22, zmm22, 41
    vpternlogq zmm11, zmm29, zmm30, 0x96
    vprolq zmm11, zmm11, 18
    vprolq zmm30, zmm27, 1
    vpternlogq zmm16, zmm25, zmm30, 0x96
    vprolq zmm16, zmm16, 1
    vpternlogq zmm5, zmm25, zmm30, 0x96
    vprolq zmm5, zmm5, 44
    vpternlogq zmm24, zmm25, zmm30, 0x96
    vprolq zmm24, zmm24, 10
    vpternlogq zmm13, zmm25, zmm30, 0x96
    vprolq zmm13, zmm13, 45
    vpternlogq zmm2, zmm25, zmm30, 0x96
    vprolq zmm2, zmm2, 2
    vprolq zmm30, zmm28, 1
    vpternlogq zmm7, zmm26, zmm30, 0x96
    vprolq zmm7, zmm7, 62
    vpternlogq zmm21, zmm26, zmm30, 0x96
    vprolq zmm21, zmm21, 6
    vpternlogq zmm10, zmm26, zmm30, 0x96
    vprolq zmm10, zmm10, 43
    vpternlogq zmm4, zmm26, zmm30, 0x96
    vprolq zmm4, zmm4, 15
    vpternlogq zmm18, zmm26, zmm30, 0x96
    vprolq zmm18, zmm18, 61
    vprolq zmm30, zmm29, 1
    vpternlogq zmm23, zmm27, zmm30, 0x96
    vprolq zmm23, zmm23, 28
    vpternlogq zmm12, zmm27, zmm30, 0x96
    vprolq zmm12, zmm12, 55
    vpternlogq zmm1, zmm27, zmm30, 0x96
    vprolq zmm1, zmm1, 25
    vpternlogq zmm15, zmm27, zmm30, 0x96
    vprolq zmm15, zmm15, 21
    vpternlogq zmm9, zmm27, zmm30, 0x96
    vprolq zmm9, zmm9, 56
    vprolq zmm30, zmm25, 1
    vpternlogq zmm14, zmm28, zmm30, 0x96
    vprolq zmm14, zmm14, 27
    vpternlogq zmm3, zmm28, zmm30, 0x96
    vprolq zmm3, zmm3, 20
    vpternlogq zmm17, zmm28, zmm30, 0x96
    vprolq zmm17, zmm17, 39
    vpternlogq zmm6, zmm28, zmm30, 0x96
    vprolq zmm6, zmm6, 8
    vpternlogq zmm20, zmm28, zmm30, 0x96
    vprolq zmm20, zmm20, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm5
    vpternlogq zmm0, zmm5, zmm10, 0xd2
    vpternlogq zmm5, zmm10, zmm15, 0xd2
    vpternlogq zmm10, zmm15, zmm20, 0xd2
    vpternlogq zmm15, zmm20, zmm30, 0xd2
    vpternlogq zmm20, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm23
    vmovdqa64 zmm31, zmm3
    vpternlogq zmm23, zmm3, zmm8, 0xd2
    vpternlogq zmm3, zmm8, zmm13, 0xd2
    vpternlogq zmm8, zmm13, zmm18, 0xd2
    vpternlogq zmm13, zmm18, zmm30, 0xd2
    vpternlogq zmm18, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm16
    vmovdqa64 zmm31, zmm21
    vpternlogq zmm16, zmm21, zmm1, 0xd2
    vpternlogq zmm21, zmm1, zmm6, 0xd2
    vpternlogq zmm1, zmm6, zmm11, 0xd2
    vpternlogq zmm6, zmm11, zmm30, 0xd2
    vpternlogq zmm11, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm14
    vmovdqa64 zmm31, zmm19
    vpternlogq zmm14, zmm19, zmm24, 0xd2
    vpternlogq zmm19, zmm24, zmm4, 0xd2
    vpternlogq zmm24, zmm4, zmm9, 0xd2
    vpternlogq zmm4, zmm9, zmm30, 0xd2
    vpternlogq zmm9, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm7
    vmovdqa64 zmm31, zmm12
    vpternlogq zmm7, zmm12, zmm17, 0xd2
    vpternlogq zmm12, zmm17, zmm22, 0xd2
    vpternlogq zmm17, zmm22, zmm2, 0xd2
    vpternlogq zmm22, zmm2, zmm30, 0xd2
    vpternlogq zmm2, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 128]{{1to8}}
    vpxorq zmm25, zmm0, zmm23
    vpxorq zmm26, zmm5, zmm3
    vpxorq zmm27, zmm10, zmm8
    vpxorq zmm28, zmm15, zmm13
    vpxorq zmm29, zmm20, zmm18
    vpternlogq zmm25, zmm16, zmm14, 0x96
    vpternlogq zmm26, zmm21, zmm19, 0x96
    vpternlogq zmm27, zmm1, zmm24, 0x96
    vpternlogq zmm28, zmm6, zmm4, 0x96
    vpternlogq zmm29, zmm11, zmm9, 0x96
    vpxorq zmm25, zmm25, zmm7
    vpxorq zmm26, zmm26, zmm12
    vpxorq zmm27, zmm27, zmm17
    vpxorq zmm28, zmm28, zmm22
    vpxorq zmm29, zmm29, zmm2
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm23, zmm29, zmm30, 0x96
    vprolq zmm23, zmm23, 36
    vpternlogq zmm16, zmm29, zmm30, 0x96
    vprolq zmm16, zmm16, 3
    vpternlogq zmm14, zmm29, zmm30, 0x96
    vprolq zmm14, zmm14, 41
    vpternlogq zmm7, zmm29, zmm30, 0x96
    vprolq zmm7, zmm7, 18
    vprolq zmm30, zmm27, 1
    vpternlogq zmm5, zmm25, zmm30, 0x96
    vprolq zmm5, zmm5, 1
    vpternlogq zmm3, zmm25, zmm30, 0x96
    vprolq zmm3, zmm3, 44
    vpternlogq zmm21, zmm25, zmm30, 0x96
    vprolq zmm21, zmm21, 10
    vpternlogq zmm19, zmm25, zmm30, 0x96
    vprolq zmm19, zmm19, 45
    vpternlogq zmm12, zmm25, zmm30, 0x96
    vprolq zmm12, zmm12, 2
    vprolq zmm30, zmm28, 1
    vpternlogq zmm10, zmm26, zmm30, 0x96
    vprolq zmm10, zmm10, 62
    vpternlogq zmm8, zmm26, zmm30, 0x96
    vprolq zmm8, zmm8, 6
    vpternlogq zmm1, zmm26, zmm30, 0x96
    vprolq zmm1, zmm1, 43
    vpternlogq zmm24, zmm26, zmm30, 0x96
    vprolq zmm24, zmm24, 15
    vpternlogq zmm17, zmm26, zmm30, 0x96
    vprolq zmm17, zmm17, 61
    vprolq zmm30, zmm29, 1
    vpternlogq zmm15, zmm27, zmm30, 0x96
    vprolq zmm15, zmm15, 28
    vpternlogq zmm13, zmm27, zmm30, 0x96
    vprolq zmm13, zmm13, 55
    vpternlogq zmm6, zmm27, zmm30, 0x96
    vprolq zmm6, zmm6, 25
    vpternlogq zmm4, zmm27, zmm30, 0x96
    vprolq zmm4, zmm4, 21
    vpternlogq zmm22, zmm27, zmm30, 0x96
    vprolq zmm22, zmm22, 56
    vprolq zmm30, zmm25, 1
    vpternlogq zmm20, zmm28, zmm30, 0x96
    vprolq zmm20, zmm20, 27
    vpternlogq zmm18, zmm28, zmm30, 0x96
    vprolq zmm18, zmm18, 20
    vpternlogq zmm11, zmm28, zmm30, 0x96
    vprolq zmm11, zmm11, 39
    vpternlogq zmm9, zmm28, zmm30, 0x96
    vprolq zmm9, zmm9, 8
    vpternlogq zmm2, zmm28, zmm30, 0x96
    vprolq zmm2, zmm2, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm3
    vpternlogq zmm0, zmm3, zmm1, 0xd2
    vpternlogq zmm3, zmm1, zmm4, 0xd2
    vpternlogq zmm1, zmm4, zmm2, 0xd2
    vpternlogq zmm4, zmm2, zmm30, 0xd2
    vpternlogq zmm2, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm15
    vmovdqa64 zmm31, zmm18
    vpternlogq zmm15, zmm18, zmm16, 0xd2
    vpternlogq zmm18, zmm16, zmm19, 0xd2
    vpternlogq zmm16, zmm19, zmm17, 0xd2
    vpternlogq zmm19, zmm17, zmm30, 0xd2
    vpternlogq zmm17, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm5
    vmovdqa64 zmm31, zmm8
    vpternlogq zmm5, zmm8, zmm6, 0xd2
    vpternlogq zmm8, zmm6, zmm9, 0xd2
    vpternlogq zmm6, zmm9, zmm7, 0xd2
    vpternlogq zmm9, zmm7, zmm30, 0xd2
    vpternlogq zmm7, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm20
    vmovdqa64 zmm31, zmm23
    vpternlogq zmm20, zmm23, zmm21, 0xd2
    vpternlogq zmm23, zmm21, zmm24, 0xd2
    vpternlogq zmm21, zmm24, zmm22, 0xd2
    vpternlogq zmm24, zmm22, zmm30, 0xd2
    vpternlogq zmm22, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm10
    vmovdqa64 zmm31, zmm13
    vpternlogq zmm10, zmm13, zmm11, 0xd2
    vpternlogq zmm13, zmm11, zmm14, 0xd2
    vpternlogq zmm11, zmm14, zmm12, 0xd2
    vpternlogq zmm14, zmm12, zmm30, 0xd2
    vpternlogq zmm12, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 136]{{1to8}}
    vpxorq zmm25, zmm0, zmm15
    vpxorq zmm26, zmm3, zmm18
    vpxorq zmm27, zmm1, zmm16
    vpxorq zmm28, zmm4, zmm19
    vpxorq zmm29, zmm2, zmm17
    vpternlogq zmm25, zmm5, zmm20, 0x96
    vpternlogq zmm26, zmm8, zmm23, 0x96
    vpternlogq zmm27, zmm6, zmm21, 0x96
    vpternlogq zmm28, zmm9, zmm24, 0x96
    vpternlogq zmm29, zmm7, zmm22, 0x96
    vpxorq zmm25, zmm25, zmm10
    vpxorq zmm26, zmm26, zmm13
    vpxorq zmm27, zmm27, zmm11
    vpxorq zmm28, zmm28, zmm14
    vpxorq zmm29, zmm29, zmm12
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm15, zmm29, zmm30, 0x96
    vprolq zmm15, zmm15, 36
    vpternlogq zmm5, zmm29, zmm30, 0x96
    vprolq zmm5, zmm5, 3
    vpternlogq zmm20, zmm29, zmm30, 0x96
    vprolq zmm20, zmm20, 41
    vpternlogq zmm10, zmm29, zmm30, 0x96
    vprolq zmm10, zmm10, 18
    vprolq zmm30, zmm27, 1
    vpternlogq zmm3, zmm25, zmm30, 0x96
    vprolq zmm3, zmm3, 1
    vpternlogq zmm18, zmm25, zmm30, 0x96
    vprolq zmm18, zmm18, 44
    vpternlogq zmm8, zmm25, zmm30, 0x96
    vprolq zmm8, zmm8, 10
    vpternlogq zmm23, zmm25, zmm30, 0x96
    vprolq zmm23, zmm23, 45
    vpternlogq zmm13, zmm25, zmm30, 0x96
    vprolq zmm13, zmm13, 2
    vprolq zmm30, zmm28, 1
    vpternlogq zmm1, zmm26, zmm30, 0x96
    vprolq zmm1, zmm1, 62
    vpternlogq zmm16, zmm26, zmm30, 0x96
    vprolq zmm16, zmm16, 6
    vpternlogq zmm6, zmm26, zmm30, 0x96
    vprolq zmm6, zmm6, 43
    vpternlogq zmm21, zmm26, zmm30, 0x96
    vprolq zmm21, zmm21, 15
    vpternlogq zmm11, zmm26, zmm30, 0x96
    vprolq zmm11, zmm11, 61
    vprolq zmm30, zmm29, 1
    vpternlogq zmm4, zmm27, zmm30, 0x96
    vprolq zmm4, zmm4, 28
    vpternlogq zmm19, zmm27, zmm30, 0x96
    vprolq zmm19, zmm19, 55
    vpternlogq zmm9, zmm27, zmm30, 0x96
    vprolq zmm9, zmm9, 25
    vpternlogq zmm24, zmm27, zmm30, 0x96
    vprolq zmm24, zmm24, 21
    vpternlogq zmm14, zmm27, zmm30, 0x96
    vprolq zmm14, zmm14, 56
    vprolq zmm30, zmm25, 1
    vpternlogq zmm2, zmm28, zmm30, 0x96
    vprolq zmm2, zmm2, 27
    vpternlogq zmm17, zmm28, zmm30, 0x96
    vprolq zmm17, zmm17, 20
    vpternlogq zmm7, zmm28, zmm30, 0x96
    vprolq zmm7, zmm7, 39
    vpternlogq zmm22, zmm28, zmm30, 0x96
    vprolq zmm22, zmm22, 8
    vpternlogq zmm12, zmm28, zmm30, 0x96
    vprolq zmm12, zmm12, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm18
    vpternlogq zmm0, zmm18, zmm6, 0xd2
    vpternlogq zmm18, zmm6, zmm24, 0xd2
    vpternlogq zmm6, zmm24, zmm12, 0xd2
    vpternlogq zmm24, zmm12, zmm30, 0xd2
    vpternlogq zmm12, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm4
    vmovdqa64 zmm31, zmm17
    vpternlogq zmm4, zmm17, zmm5, 0xd2
    vpternlogq zmm17, zmm5, zmm23, 0xd2
    vpternlogq zmm5, zmm23, zmm11, 0xd2
    vpternlogq zmm23, zmm11, zmm30, 0xd2
    vpternlogq zmm11, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm3
    vmovdqa64 zmm31, zmm16
    vpternlogq zmm3, zmm16, zmm9, 0xd2
    vpternlogq zmm16, zmm9, zmm22, 0xd2
    vpternlogq zmm9, zmm22, zmm10, 0xd2
    vpternlogq zmm22, zmm10, zmm30, 0xd2
    vpternlogq zmm10, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm2
    vmovdqa64 zmm31, zmm15
    vpternlogq zmm2, zmm15, zmm8, 0xd2
    vpternlogq zmm15, zmm8, zmm21, 0xd2
    vpternlogq zmm8, zmm21, zmm14, 0xd2
    vpternlogq zmm21, zmm14, zmm30, 0xd2
    vpternlogq zmm14, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm1
    vmovdqa64 zmm31, zmm19
    vpternlogq zmm1, zmm19, zmm7, 0xd2
    vpternlogq zmm19, zmm7, zmm20, 0xd2
    vpternlogq zmm7, zmm20, zmm13, 0xd2
    vpternlogq zmm20, zmm13, zmm30, 0xd2
    vpternlogq zmm13, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 144]{{1to8}}
    vpxorq zmm25, zmm0, zmm4
    vpxorq zmm26, zmm18, zmm17
    vpxorq zmm27, zmm6, zmm5
    vpxorq zmm28, zmm24, zmm23
    vpxorq zmm29, zmm12, zmm11
    vpternlogq zmm25, zmm3, zmm2, 0x96
    vpternlogq zmm26, zmm16, zmm15, 0x96
    vpternlogq zmm27, zmm9, zmm8, 0x96
    vpternlogq zmm28, zmm22, zmm21, 0x96
    vpternlogq zmm29, zmm10, zmm14, 0x96
    vpxorq zmm25, zmm25, zmm1
    vpxorq zmm26, zmm26, zmm19
    vpxorq zmm27, zmm27, zmm7
    vpxorq zmm28, zmm28, zmm20
    vpxorq zmm29, zmm29, zmm13
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm4, zmm29, zmm30, 0x96
    vprolq zmm4, zmm4, 36
    vpternlogq zmm3, zmm29, zmm30, 0x96
    vprolq zmm3, zmm3, 3
    vpternlogq zmm2, zmm29, zmm30, 0x96
    vprolq zmm2, zmm2, 41
    vpternlogq zmm1, zmm29, zmm30, 0x96
    vprolq zmm1, zmm1, 18
    vprolq zmm30, zmm27, 1
    vpternlogq zmm18, zmm25, zmm30, 0x96
    vprolq zmm18, zmm18, 1
    vpternlogq zmm17, zmm25, zmm30, 0x96
    vprolq zmm17, zmm17, 44
    vpternlogq zmm16, zmm25, zmm30, 0x96
    vprolq zmm16, zmm16, 10
    vpternlogq zmm15, zmm25, zmm30, 0x96
    vprolq zmm15, zmm15, 45
    vpternlogq zmm19, zmm25, zmm30, 0x96
    vprolq zmm19, zmm19, 2
    vprolq zmm30, zmm28, 1
    vpternlogq zmm6, zmm26, zmm30, 0x96
    vprolq zmm6, zmm6, 62
    vpternlogq zmm5, zmm26, zmm30, 0x96
    vprolq zmm5, zmm5, 6
    vpternlogq zmm9, zmm26, zmm30, 0x96
    vprolq zmm9, zmm9, 43
    vpternlogq zmm8, zmm26, zmm30, 0x96
    vprolq zmm8, zmm8, 15
    vpternlogq zmm7, zmm26, zmm30, 0x96
    vprolq zmm7, zmm7, 61
    vprolq zmm30, zmm29, 1
    vpternlogq zmm24, zmm27, zmm30, 0x96
    vprolq zmm24, zmm24, 28
    vpternlogq zmm23, zmm27, zmm30, 0x96
    vprolq zmm23, zmm23, 55
    vpternlogq zmm22, zmm27, zmm30, 0x96
    vprolq zmm22, zmm22, 25
    vpternlogq zmm21, zmm27, zmm30, 0x96
    vprolq zmm21, zmm21, 21
    vpternlogq zmm20, zmm27, zmm30, 0x96
    vprolq zmm20, zmm20, 56
    vprolq zmm30, zmm25, 1
    vpternlogq zmm12, zmm28, zmm30, 0x96
    vprolq zmm12, zmm12, 27
    vpternlogq zmm11, zmm28, zmm30, 0x96
    vprolq zmm11, zmm11, 20
    vpternlogq zmm10, zmm28, zmm30, 0x96
    vprolq zmm10, zmm10, 39
    vpternlogq zmm14, zmm28, zmm30, 0x96
    vprolq zmm14, zmm14, 8
    vpternlogq zmm13, zmm28, zmm30, 0x96
    vprolq zmm13, zmm13, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm17
    vpternlogq zmm0, zmm17, zmm9, 0xd2
    vpternlogq zmm17, zmm9, zmm21, 0xd2
    vpternlogq zmm9, zmm21, zmm13, 0xd2
    vpternlogq zmm21, zmm13, zmm30, 0xd2
    vpternlogq zmm13, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm24
    vmovdqa64 zmm31, zmm11
    vpternlogq zmm24, zmm11, zmm3, 0xd2
    vpternlogq zmm11, zmm3, zmm15, 0xd2
    vpternlogq zmm3, zmm15, zmm7, 0xd2
    vpternlogq zmm15, zmm7, zmm30, 0xd2
    vpternlogq zmm7, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm18
    vmovdqa64 zmm31, zmm5
    vpternlogq zmm18, zmm5, zmm22, 0xd2
    vpternlogq zmm5, zmm22, zmm14, 0xd2
    vpternlogq zmm22, zmm14, zmm1, 0xd2
    vpternlogq zmm14, zmm1, zmm30, 0xd2
    vpternlogq zmm1, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm12
    vmovdqa64 zmm31, zmm4
    vpternlogq zmm12, zmm4, zmm16, 0xd2
    vpternlogq zmm4, zmm16, zmm8, 0xd2
    vpternlogq zmm16, zmm8, zmm20, 0xd2
    vpternlogq zmm8, zmm20, zmm30, 0xd2
    vpternlogq zmm20, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm6
    vmovdqa64 zmm31, zmm23
    vpternlogq zmm6, zmm23, zmm10, 0xd2
    vpternlogq zmm23, zmm10, zmm2, 0xd2
    vpternlogq zmm10, zmm2, zmm19, 0xd2
    vpternlogq zmm2, zmm19, zmm30, 0xd2
    vpternlogq zmm19, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 152]{{1to8}}
    vpxorq zmm25, zmm0, zmm24
    vpxorq zmm26, zmm17, zmm11
    vpxorq zmm27, zmm9, zmm3
    vpxorq zmm28, zmm21, zmm15
    vpxorq zmm29, zmm13, zmm7
    vpternlogq zmm25, zmm18, zmm12, 0x96
    vpternlogq zmm26, zmm5, zmm4, 0x96
    vpternlogq zmm27, zmm22, zmm16, 0x96
    vpternlogq zmm28, zmm14, zmm8, 0x96
    vpternlogq zmm29, zmm1, zmm20, 0x96
    vpxorq zmm25, zmm25, zmm6
    vpxorq zmm26, zmm26, zmm23
    vpxorq zmm27, zmm27, zmm10
    vpxorq zmm28, zmm28, zmm2
    vpxorq zmm29, zmm29, zmm19
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm24, zmm29, zmm30, 0x96
    vprolq zmm24, zmm24, 36
    vpternlogq zmm18, zmm29, zmm30, 0x96
    vprolq zmm18, zmm18, 3
    vpternlogq zmm12, zmm29, zmm30, 0x96
    vprolq zmm12, zmm12, 41
    vpternlogq zmm6, zmm29, zmm30, 0x96
    vprolq zmm6, zmm6, 18
    vprolq zmm30, zmm27, 1
    vpternlogq zmm17, zmm25, zmm30, 0x96
    vprolq zmm17, zmm17, 1
    vpternlogq zmm11, zmm25, zmm30, 0x96
    vprolq zmm11, zmm11, 44
    vpternlogq zmm5, zmm25, zmm30, 0x96
    vprolq zmm5, zmm5, 10
    vpternlogq zmm4, zmm25, zmm30, 0x96
    vprolq zmm4, zmm4, 45
    vpternlogq zmm23, zmm25, zmm30, 0x96
    vprolq zmm23, zmm23, 2
    vprolq zmm30, zmm28, 1
    vpternlogq zmm9, zmm26, zmm30, 0x96
    vprolq zmm9, zmm9, 62
    vpternlogq zmm3, zmm26, zmm30, 0x96
    vprolq zmm3, zmm3, 6
    vpternlogq zmm22, zmm26, zmm30, 0x96
    vprolq zmm22, zmm22, 43
    vpternlogq zmm16, zmm26, zmm30, 0x96
    vprolq zmm16, zmm16, 15
    vpternlogq zmm10, zmm26, zmm30, 0x96
    vprolq zmm10, zmm10, 61
    vprolq zmm30, zmm29, 1
    vpternlogq zmm21, zmm27, zmm30, 0x96
    vprolq zmm21, zmm21, 28
    vpternlogq zmm15, zmm27, zmm30, 0x96
    vprolq zmm15, zmm15, 55
    vpternlogq zmm14, zmm27, zmm30, 0x96
    vprolq zmm14, zmm14, 25
    vpternlogq zmm8, zmm27, zmm30, 0x96
    vprolq zmm8, zmm8, 21
    vpternlogq zmm2, zmm27, zmm30, 0x96
    vprolq zmm2, zmm2, 56
    vprolq zmm30, zmm25, 1
    vpternlogq zmm13, zmm28, zmm30, 0x96
    vprolq zmm13, zmm13, 27
    vpternlogq zmm7, zmm28, zmm30, 0x96
    vprolq zmm7, zmm7, 20
    vpternlogq zmm1, zmm28, zmm30, 0x96
    vprolq zmm1, zmm1, 39
    vpternlogq zmm20, zmm28, zmm30, 0x96
    vprolq zmm20, zmm20, 8
    vpternlogq zmm19, zmm28, zmm30, 0x96
    vprolq zmm19, zmm19, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm11
    vpternlogq zmm0, zmm11, zmm22, 0xd2
    vpternlogq zmm11, zmm22, zmm8, 0xd2
    vpternlogq zmm22, zmm8, zmm19, 0xd2
    vpternlogq zmm8, zmm19, zmm30, 0xd2
    vpternlogq zmm19, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm21
    vmovdqa64 zmm31, zmm7
    vpternlogq zmm21, zmm7, zmm18, 0xd2
    vpternlogq zmm7, zmm18, zmm4, 0xd2
    vpternlogq zmm18, zmm4, zmm10, 0xd2
    vpternlogq zmm4, zmm10, zmm30, 0xd2
    vpternlogq zmm10, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm17
    vmovdqa64 zmm31, zmm3
    vpternlogq zmm17, zmm3, zmm14, 0xd2
    vpternlogq zmm3, zmm14, zmm20, 0xd2
    vpternlogq zmm14, zmm20, zmm6, 0xd2
    vpternlogq zmm20, zmm6, zmm30, 0xd2
    vpternlogq zmm6, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm13
    vmovdqa64 zmm31, zmm24
    vpternlogq zmm13, zmm24, zmm5, 0xd2
    vpternlogq zmm24, zmm5, zmm16, 0xd2
    vpternlogq zmm5, zmm16, zmm2, 0xd2
    vpternlogq zmm16, zmm2, zmm30, 0xd2
    vpternlogq zmm2, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm9
    vmovdqa64 zmm31, zmm15
    vpternlogq zmm9, zmm15, zmm1, 0xd2
    vpternlogq zmm15, zmm1, zmm12, 0xd2
    vpternlogq zmm1, zmm12, zmm23, 0xd2
    vpternlogq zmm12, zmm23, zmm30, 0xd2
    vpternlogq zmm23, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 160]{{1to8}}
    vpxorq zmm25, zmm0, zmm21
    vpxorq zmm26, zmm11, zmm7
    vpxorq zmm27, zmm22, zmm18
    vpxorq zmm28, zmm8, zmm4
    vpxorq zmm29, zmm19, zmm10
    vpternlogq zmm25, zmm17, zmm13, 0x96
    vpternlogq zmm26, zmm3, zmm24, 0x96
    vpternlogq zmm27, zmm14, zmm5, 0x96
    vpternlogq zmm28, zmm20, zmm16, 0x96
    vpternlogq zmm29, zmm6, zmm2, 0x96
    vpxorq zmm25, zmm25, zmm9
    vpxorq zmm26, zmm26, zmm15
    vpxorq zmm27, zmm27, zmm1
    vpxorq zmm28, zmm28, zmm12
    vpxorq zmm29, zmm29, zmm23
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm21, zmm29, zmm30, 0x96
    vprolq zmm21, zmm21, 36
    vpternlogq zmm17, zmm29, zmm30, 0x96
    vprolq zmm17, zmm17, 3
    vpternlogq zmm13, zmm29, zmm30, 0x96
    vprolq zmm13, zmm13, 41
    vpternlogq zmm9, zmm29, zmm30, 0x96
    vprolq zmm9, zmm9, 18
    vprolq zmm30, zmm27, 1
    vpternlogq zmm11, zmm25, zmm30, 0x96
    vprolq zmm11, zmm11, 1
    vpternlogq zmm7, zmm25, zmm30, 0x96
    vprolq zmm7, zmm7, 44
    vpternlogq zmm3, zmm25, zmm30, 0x96
    vprolq zmm3, zmm3, 10
    vpternlogq zmm24, zmm25, zmm30, 0x96
    vprolq zmm24, zmm24, 45
    vpternlogq zmm15, zmm25, zmm30, 0x96
    vprolq zmm15, zmm15, 2
    vprolq zmm30, zmm28, 1
    vpternlogq zmm22, zmm26, zmm30, 0x96
    vprolq zmm22, zmm22, 62
    vpternlogq zmm18, zmm26, zmm30, 0x96
    vprolq zmm18, zmm18, 6
    vpternlogq zmm14, zmm26, zmm30, 0x96
    vprolq zmm14, zmm14, 43
    vpternlogq zmm5, zmm26, zmm30, 0x96
    vprolq zmm5, zmm5, 15
    vpternlogq zmm1, zmm26, zmm30, 0x96
    vprolq zmm1, zmm1, 61
    vprolq zmm30, zmm29, 1
    vpternlogq zmm8, zmm27, zmm30, 0x96
    vprolq zmm8, zmm8, 28
    vpternlogq zmm4, zmm27, zmm30, 0x96
    vprolq zmm4, zmm4, 55
    vpternlogq zmm20, zmm27, zmm30, 0x96
    vprolq zmm20, zmm20, 25
    vpternlogq zmm16, zmm27, zmm30, 0x96
    vprolq zmm16, zmm16, 21
    vpternlogq zmm12, zmm27, zmm30, 0x96
    vprolq zmm12, zmm12, 56
    vprolq zmm30, zmm25, 1
    vpternlogq zmm19, zmm28, zmm30, 0x96
    vprolq zmm19, zmm19, 27
    vpternlogq zmm10, zmm28, zmm30, 0x96
    vprolq zmm10, zmm10, 20
    vpternlogq zmm6, zmm28, zmm30, 0x96
    vprolq zmm6, zmm6, 39
    vpternlogq zmm2, zmm28, zmm30, 0x96
    vprolq zmm2, zmm2, 8
    vpternlogq zmm23, zmm28, zmm30, 0x96
    vprolq zmm23, zmm23, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm7
    vpternlogq zmm0, zmm7, zmm14, 0xd2
    vpternlogq zmm7, zmm14, zmm16, 0xd2
    vpternlogq zmm14, zmm16, zmm23, 0xd2
    vpternlogq zmm16, zmm23, zmm30, 0xd2
    vpternlogq zmm23, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm8
    vmovdqa64 zmm31, zmm10
    vpternlogq zmm8, zmm10, zmm17, 0xd2
    vpternlogq zmm10, zmm17, zmm24, 0xd2
    vpternlogq zmm17, zmm24, zmm1, 0xd2
    vpternlogq zmm24, zmm1, zmm30, 0xd2
    vpternlogq zmm1, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm11
    vmovdqa64 zmm31, zmm18
    vpternlogq zmm11, zmm18, zmm20, 0xd2
    vpternlogq zmm18, zmm20, zmm2, 0xd2
    vpternlogq zmm20, zmm2, zmm9, 0xd2
    vpternlogq zmm2, zmm9, zmm30, 0xd2
    vpternlogq zmm9, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm19
    vmovdqa64 zmm31, zmm21
    vpternlogq zmm19, zmm21, zmm3, 0xd2
    vpternlogq zmm21, zmm3, zmm5, 0xd2
    vpternlogq zmm3, zmm5, zmm12, 0xd2
    vpternlogq zmm5, zmm12, zmm30, 0xd2
    vpternlogq zmm12, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm22
    vmovdqa64 zmm31, zmm4
    vpternlogq zmm22, zmm4, zmm6, 0xd2
    vpternlogq zmm4, zmm6, zmm13, 0xd2
    vpternlogq zmm6, zmm13, zmm15, 0xd2
    vpternlogq zmm13, zmm15, zmm30, 0xd2
    vpternlogq zmm15, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 168]{{1to8}}
    vpxorq zmm25, zmm0, zmm8
    vpxorq zmm26, zmm7, zmm10
    vpxorq zmm27, zmm14, zmm17
    vpxorq zmm28, zmm16, zmm24
    vpxorq zmm29, zmm23, zmm1
    vpternlogq zmm25, zmm11, zmm19, 0x96
    vpternlogq zmm26, zmm18, zmm21, 0x96
    vpternlogq zmm27, zmm20, zmm3, 0x96
    vpternlogq zmm28, zmm2, zmm5, 0x96
    vpternlogq zmm29, zmm9, zmm12, 0x96
    vpxorq zmm25, zmm25, zmm22
    vpxorq zmm26, zmm26, zmm4
    vpxorq zmm27, zmm27, zmm6
    vpxorq zmm28, zmm28, zmm13
    vpxorq zmm29, zmm29, zmm15
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm8, zmm29, zmm30, 0x96
    vprolq zmm8, zmm8, 36
    vpternlogq zmm11, zmm29, zmm30, 0x96
    vprolq zmm11, zmm11, 3
    vpternlogq zmm19, zmm29, zmm30, 0x96
    vprolq zmm19, zmm19, 41
    vpternlogq zmm22, zmm29, zmm30, 0x96
    vprolq zmm22, zmm22, 18
    vprolq zmm30, zmm27, 1
    vpternlogq zmm7, zmm25, zmm30, 0x96
    vprolq zmm7, zmm7, 1
    vpternlogq zmm10, zmm25, zmm30, 0x96
    vprolq zmm10, zmm10, 44
    vpternlogq zmm18, zmm25, zmm30, 0x96
    vprolq zmm18, zmm18, 10
    vpternlogq zmm21, zmm25, zmm30, 0x96
    vprolq zmm21, zmm21, 45
    vpternlogq zmm4, zmm25, zmm30, 0x96
    vprolq zmm4, zmm4, 2
    vprolq zmm30, zmm28, 1
    vpternlogq zmm14, zmm26, zmm30, 0x96
    vprolq zmm14, zmm14, 62
    vpternlogq zmm17, zmm26, zmm30, 0x96
    vprolq zmm17, zmm17, 6
    vpternlogq zmm20, zmm26, zmm30, 0x96
    vprolq zmm20, zmm20, 43
    vpternlogq zmm3, zmm26, zmm30, 0x96
    vprolq zmm3, zmm3, 15
    vpternlogq zmm6, zmm26, zmm30, 0x96
    vprolq zmm6, zmm6, 61
    vprolq zmm30, zmm29, 1
    vpternlogq zmm16, zmm27, zmm30, 0x96
    vprolq zmm16, zmm16, 28
    vpternlogq zmm24, zmm27, zmm30, 0x96
    vprolq zmm24, zmm24, 55
    vpternlogq zmm2, zmm27, zmm30, 0x96
    vprolq zmm2, zmm2, 25
    vpternlogq zmm5, zmm27, zmm30, 0x96
    vprolq zmm5, zmm5, 21
    vpternlogq zmm13, zmm27, zmm30, 0x96
    vprolq zmm13, zmm13, 56
    vprolq zmm30, zmm25, 1
    vpternlogq zmm23, zmm28, zmm30, 0x96
    vprolq zmm23, zmm23, 27
    vpternlogq zmm1, zmm28, zmm30, 0x96
    vprolq zmm1, zmm1, 20
    vpternlogq zmm9, zmm28, zmm30, 0x96
    vprolq zmm9, zmm9, 39
    vpternlogq zmm12, zmm28, zmm30, 0x96
    vprolq zmm12, zmm12, 8
    vpternlogq zmm15, zmm28, zmm30, 0x96
    vprolq zmm15, zmm15, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm10
    vpternlogq zmm0, zmm10, zmm20, 0xd2
    vpternlogq zmm10, zmm20, zmm5, 0xd2
    vpternlogq zmm20, zmm5, zmm15, 0xd2
    vpternlogq zmm5, zmm15, zmm30, 0xd2
    vpternlogq zmm15, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm16
    vmovdqa64 zmm31, zmm1
    vpternlogq zmm16, zmm1, zmm11, 0xd2
    vpternlogq zmm1, zmm11, zmm21, 0xd2
    vpternlogq zmm11, zmm21, zmm6, 0xd2
    vpternlogq zmm21, zmm6, zmm30, 0xd2
    vpternlogq zmm6, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm7
    vmovdqa64 zmm31, zmm17
    vpternlogq zmm7, zmm17, zmm2, 0xd2
    vpternlogq zmm17, zmm2, zmm12, 0xd2
    vpternlogq zmm2, zmm12, zmm22, 0xd2
    vpternlogq zmm12, zmm22, zmm30, 0xd2
    vpternlogq zmm22, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm23
    vmovdqa64 zmm31, zmm8
    vpternlogq zmm23, zmm8, zmm18, 0xd2
    vpternlogq zmm8, zmm18, zmm3, 0xd2
    vpternlogq zmm18, zmm3, zmm13, 0xd2
    vpternlogq zmm3, zmm13, zmm30, 0xd2
    vpternlogq zmm13, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm14
    vmovdqa64 zmm31, zmm24
    vpternlogq zmm14, zmm24, zmm9, 0xd2
    vpternlogq zmm24, zmm9, zmm19, 0xd2
    vpternlogq zmm9, zmm19, zmm4, 0xd2
    vpternlogq zmm19, zmm4, zmm30, 0xd2
    vpternlogq zmm4, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 176]{{1to8}}
    vpxorq zmm25, zmm0, zmm16
    vpxorq zmm26, zmm10, zmm1
    vpxorq zmm27, zmm20, zmm11
    vpxorq zmm28, zmm5, zmm21
    vpxorq zmm29, zmm15, zmm6
    vpternlogq zmm25, zmm7, zmm23, 0x96
    vpternlogq zmm26, zmm17, zmm8, 0x96
    vpternlogq zmm27, zmm2, zmm18, 0x96
    vpternlogq zmm28, zmm12, zmm3, 0x96
    vpternlogq zmm29, zmm22, zmm13, 0x96
    vpxorq zmm25, zmm25, zmm14
    vpxorq zmm26, zmm26, zmm24
    vpxorq zmm27, zmm27, zmm9
    vpxorq zmm28, zmm28, zmm19
    vpxorq zmm29, zmm29, zmm4
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm16, zmm29, zmm30, 0x96
    vprolq zmm16, zmm16, 36
    vpternlogq zmm7, zmm29, zmm30, 0x96
    vprolq zmm7, zmm7, 3
    vpternlogq zmm23, zmm29, zmm30, 0x96
    vprolq zmm23, zmm23, 41
    vpternlogq zmm14, zmm29, zmm30, 0x96
    vprolq zmm14, zmm14, 18
    vprolq zmm30, zmm27, 1
    vpternlogq zmm10, zmm25, zmm30, 0x96
    vprolq zmm10, zmm10, 1
    vpternlogq zmm1, zmm25, zmm30, 0x96
    vprolq zmm1, zmm1, 44
    vpternlogq zmm17, zmm25, zmm30, 0x96
    vprolq zmm17, zmm17, 10
    vpternlogq zmm8, zmm25, zmm30, 0x96
    vprolq zmm8, zmm8, 45
    vpternlogq zmm24, zmm25, zmm30, 0x96
    vprolq zmm24, zmm24, 2
    vprolq zmm30, zmm28, 1
    vpternlogq zmm20, zmm26, zmm30, 0x96
    vprolq zmm20, zmm20, 62
    vpternlogq zmm11, zmm26, zmm30, 0x96
    vprolq zmm11, zmm11, 6
    vpternlogq zmm2, zmm26, zmm30, 0x96
    vprolq zmm2, zmm2, 43
    vpternlogq zmm18, zmm26, zmm30, 0x96
    vprolq zmm18, zmm18, 15
    vpternlogq zmm9, zmm26, zmm30, 0x96
    vprolq zmm9, zmm9, 61
    vprolq zmm30, zmm29, 1
    vpternlogq zmm5, zmm27, zmm30, 0x96
    vprolq zmm5, zmm5, 28
    vpternlogq zmm21, zmm27, zmm30, 0x96
    vprolq zmm21, zmm21, 55
    vpternlogq zmm12, zmm27, zmm30, 0x96
    vprolq zmm12, zmm12, 25
    vpternlogq zmm3, zmm27, zmm30, 0x96
    vprolq zmm3, zmm3, 21
    vpternlogq zmm19, zmm27, zmm30, 0x96
    vprolq zmm19, zmm19, 56
    vprolq zmm30, zmm25, 1
    vpternlogq zmm15, zmm28, zmm30, 0x96
    vprolq zmm15, zmm15, 27
    vpternlogq zmm6, zmm28, zmm30, 0x96
    vprolq zmm6, zmm6, 20
    vpternlogq zmm22, zmm28, zmm30, 0x96
    vprolq zmm22, zmm22, 39
    vpternlogq zmm13, zmm28, zmm30, 0x96
    vprolq zmm13, zmm13, 8
    vpternlogq zmm4, zmm28, zmm30, 0x96
    vprolq zmm4, zmm4, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm1
    vpternlogq zmm0, zmm1, zmm2, 0xd2
    vpternlogq zmm1, zmm2, zmm3, 0xd2
    vpternlogq zmm2, zmm3, zmm4, 0xd2
    vpternlogq zmm3, zmm4, zmm30, 0xd2
    vpternlogq zmm4, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm5
    vmovdqa64 zmm31, zmm6
    vpternlogq zmm5, zmm6, zmm7, 0xd2
    vpternlogq zmm6, zmm7, zmm8, 0xd2
    vpternlogq zmm7, zmm8, zmm9, 0xd2
    vpternlogq zmm8, zmm9, zmm30, 0xd2
    vpternlogq zmm9, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm10
    vmovdqa64 zmm31, zmm11
    vpternlogq zmm10, zmm11, zmm12, 0xd2
    vpternlogq zmm11, zmm12, zmm13, 0xd2
    vpternlogq zmm12, zmm13, zmm14, 0xd2
    vpternlogq zmm13, zmm14, zmm30, 0xd2
    vpternlogq zmm14, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm15
    vmovdqa64 zmm31, zmm16
    vpternlogq zmm15, zmm16, zmm17, 0xd2
    vpternlogq zmm16, zmm17, zmm18, 0xd2
    vpternlogq zmm17, zmm18, zmm19, 0xd2
    vpternlogq zmm18, zmm19, zmm30, 0xd2
    vpternlogq zmm19, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm20
    vmovdqa64 zmm31, zmm21
    vpternlogq zmm20, zmm21, zmm22, 0xd2
    vpternlogq zmm21, zmm22, zmm23, 0xd2
    vpternlogq zmm22, zmm23, zmm24, 0xd2
    vpternlogq zmm23, zmm24, zmm30, 0xd2
    vpternlogq zmm24, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 184]{{1to8}}
    vmovdqu64 [rdi + 0], zmm0
    vmovdqu64 [rdi + 64], zmm1
    vmovdqu64 [rdi + 128], zmm2
    vmovdqu64 [rdi + 192], zmm3
    vmovdqu64 [rdi + 256], zmm4
    vmovdqu64 [rdi + 320], zmm5
    vmovdqu64 [rdi + 384], zmm6
    vmovdqu64 [rdi + 448], zmm7
    vmovdqu64 [rdi + 512], zmm8
    vmovdqu64 [rdi + 576], zmm9
    vmovdqu64 [rdi + 640], zmm10
    vmovdqu64 [rdi + 704], zmm11
    vmovdqu64 [rdi + 768], zmm12
    vmovdqu64 [rdi + 832], zmm13
    vmovdqu64 [rdi + 896], zmm14
    vmovdqu64 [rdi + 960], zmm15
    vmovdqu64 [rdi + 1024], zmm16
    vmovdqu64 [rdi + 1088], zmm17
    vmovdqu64 [rdi + 1152], zmm18
    vmovdqu64 [rdi + 1216], zmm19
    vmovdqu64 [rdi + 1280], zmm20
    vmovdqu64 [rdi + 1344], zmm21
    vmovdqu64 [rdi + 1408], zmm22
    vmovdqu64 [rdi + 1472], zmm23
    vmovdqu64 [rdi + 1536], zmm24
    vzeroupper
    ret

.globl keccak_f1600_avx512_lanes_zen4
.p2align 5
keccak_f1600_avx512_lanes_zen4:
    vmovdqu64 zmm0, [rdi + 0]
    vmovdqu64 zmm1, [rdi + 64]
    vmovdqu64 zmm2, [rdi + 128]
    vmovdqu64 zmm3, [rdi + 192]
    vmovdqu64 zmm4, [rdi + 256]
    vmovdqu64 zmm5, [rdi + 320]
    vmovdqu64 zmm6, [rdi + 384]
    vmovdqu64 zmm7, [rdi + 448]
    vmovdqu64 zmm8, [rdi + 512]
    vmovdqu64 zmm9, [rdi + 576]
    vmovdqu64 zmm10, [rdi + 640]
    vmovdqu64 zmm11, [rdi + 704]
    vmovdqu64 zmm12, [rdi + 768]
    vmovdqu64 zmm13, [rdi + 832]
    vmovdqu64 zmm14, [rdi + 896]
    vmovdqu64 zmm15, [rdi + 960]
    vmovdqu64 zmm16, [rdi + 1024]
    vmovdqu64 zmm17, [rdi + 1088]
    vmovdqu64 zmm18, [rdi + 1152]
    vmovdqu64 zmm19, [rdi + 1216]
    vmovdqu64 zmm20, [rdi + 1280]
    vmovdqu64 zmm21, [rdi + 1344]
    vmovdqu64 zmm22, [rdi + 1408]
    vmovdqu64 zmm23, [rdi + 1472]
    vmovdqu64 zmm24, [rdi + 1536]
    vpxorq zmm25, zmm0, zmm5
    vpxorq zmm26, zmm1, zmm6
    vpxorq zmm27, zmm2, zmm7
    vpxorq zmm28, zmm3, zmm8
    vpxorq zmm29, zmm4, zmm9
    vpternlogq zmm25, zmm10, zmm15, 0x96
    vpternlogq zmm26, zmm11, zmm16, 0x96
    vpternlogq zmm27, zmm12, zmm17, 0x96
    vpternlogq zmm28, zmm13, zmm18, 0x96
    vpternlogq zmm29, zmm14, zmm19, 0x96
    vpxorq zmm25, zmm25, zmm20
    vpxorq zmm26, zmm26, zmm21
    vpxorq zmm27, zmm27, zmm22
    vpxorq zmm28, zmm28, zmm23
    vpxorq zmm29, zmm29, zmm24
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm5, zmm29, zmm30, 0x96
    vpternlogq zmm10, zmm29, zmm30, 0x96
    vpternlogq zmm15, zmm29, zmm30, 0x96
    vpternlogq zmm20, zmm29, zmm30, 0x96
    vprolq zmm30, zmm27, 1
    vpternlogq zmm1, zmm25, zmm30, 0x96
    vpternlogq zmm6, zmm25, zmm30, 0x96
    vpternlogq zmm11, zmm25, zmm30, 0x96
    vpternlogq zmm16, zmm25, zmm30, 0x96
    vpternlogq zmm21, zmm25, zmm30, 0x96
    vprolq zmm30, zmm28, 1
    vpternlogq zmm2, zmm26, zmm30, 0x96
    vpternlogq zmm7, zmm26, zmm30, 0x96
    vpternlogq zmm12, zmm26, zmm30, 0x96
    vpternlogq zmm17, zmm26, zmm30, 0x96
    vpternlogq zmm22, zmm26, zmm30, 0x96
    vprolq zmm30, zmm29, 1
    vpternlogq zmm3, zmm27, zmm30, 0x96
    vpternlogq zmm8, zmm27, zmm30, 0x96
    vpternlogq zmm13, zmm27, zmm30, 0x96
    vpternlogq zmm18, zmm27, zmm30, 0x96
    vpternlogq zmm23, zmm27, zmm30, 0x96
    vprolq zmm30, zmm25, 1
    vpternlogq zmm4, zmm28, zmm30, 0x96
    vpternlogq zmm9, zmm28, zmm30, 0x96
    vpternlogq zmm14, zmm28, zmm30, 0x96
    vpternlogq zmm19, zmm28, zmm30, 0x96
    vpternlogq zmm24, zmm28, zmm30, 0x96
    vprolq zmm1, zmm1, 1
    vprolq zmm2, zmm2, 62
    vprolq zmm3, zmm3, 28
    vprolq zmm4, zmm4, 27
    vprolq zmm5, zmm5, 36
    vprolq zmm6, zmm6, 44
    vprolq zmm7, zmm7, 6
    vprolq zmm8, zmm8, 55
    vprolq zmm9, zmm9, 20
    vprolq zmm10, zmm10, 3
    vprolq zmm11, zmm11, 10
    vprolq zmm12, zmm12, 43
    vprolq zmm13, zmm13, 25
    vprolq zmm14, zmm14, 39
    vprolq zmm15, zmm15, 41
    vprolq zmm16, zmm16, 45
    vprolq zmm17, zmm17, 15
    vprolq zmm18, zmm18, 21
    vprolq zmm19, zmm19, 8
    vprolq zmm20, zmm20, 18
    vprolq zmm21, zmm21, 2
    vprolq zmm22, zmm22, 61
    vprolq zmm23, zmm23, 56
    vprolq zmm24, zmm24, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm6
    vpternlogq zmm0, zmm6, zmm12, 0xd2
    vpternlogq zmm6, zmm12, zmm18, 0xd2
    vpternlogq zmm12, zmm18, zmm24, 0xd2
    vpternlogq zmm18, zmm24, zmm30, 0xd2
    vpternlogq zmm24, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm3
    vmovdqa64 zmm31, zmm9
    vpternlogq zmm3, zmm9, zmm10, 0xd2
    vpternlogq zmm9, zmm10, zmm16, 0xd2
    vpternlogq zmm10, zmm16, zmm22, 0xd2
    vpternlogq zmm16, zmm22, zmm30, 0xd2
    vpternlogq zmm22, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm1
    vmovdqa64 zmm31, zmm7
    vpternlogq zmm1, zmm7, zmm13, 0xd2
    vpternlogq zmm7, zmm13, zmm19, 0xd2
    vpternlogq zmm13, zmm19, zmm20, 0xd2
    vpternlogq zmm19, zmm20, zmm30, 0xd2
    vpternlogq zmm20, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm4
    vmovdqa64 zmm31, zmm5
    vpternlogq zmm4, zmm5, zmm11, 0xd2
    vpternlogq zmm5, zmm11, zmm17, 0xd2
    vpternlogq zmm11, zmm17, zmm23, 0xd2
    vpternlogq zmm17, zmm23, zmm30, 0xd2
    vpternlogq zmm23, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm2
    vmovdqa64 zmm31, zmm8
    vpternlogq zmm2, zmm8, zmm14, 0xd2
    vpternlogq zmm8, zmm14, zmm15, 0xd2
    vpternlogq zmm14, zmm15, zmm21, 0xd2
    vpternlogq zmm15, zmm21, zmm30, 0xd2
    vpternlogq zmm21, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 0]{{1to8}}
    vpxorq zmm25, zmm0, zmm3
    vpxorq zmm26, zmm6, zmm9
    vpxorq zmm27, zmm12, zmm10
    vpxorq zmm28, zmm18, zmm16
    vpxorq zmm29, zmm24, zmm22
    vpternlogq zmm25, zmm1, zmm4, 0x96
    vpternlogq zmm26, zmm7, zmm5, 0x96
    vpternlogq zmm27, zmm13, zmm11, 0x96
    vpternlogq zmm28, zmm19, zmm17, 0x96
    vpternlogq zmm29, zmm20, zmm23, 0x96
    vpxorq zmm25, zmm25, zmm2
    vpxorq zmm26, zmm26, zmm8
    vpxorq zmm27, zmm27, zmm14
    vpxorq zmm28, zmm28, zmm15
    vpxorq zmm29, zmm29, zmm21
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm3, zmm29, zmm30, 0x96
    vpternlogq zmm1, zmm29, zmm30, 0x96
    vpternlogq zmm4, zmm29, zmm30, 0x96
    vpternlogq zmm2, zmm29, zmm30, 0x96
    vprolq zmm30, zmm27, 1
    vpternlogq zmm6, zmm25, zmm30, 0x96
    vpternlogq zmm9, zmm25, zmm30, 0x96
    vpternlogq zmm7, zmm25, zmm30, 0x96
    vpternlogq zmm5, zmm25, zmm30, 0x96
    vpternlogq zmm8, zmm25, zmm30, 0x96
    vprolq zmm30, zmm28, 1
    vpternlogq zmm12, zmm26, zmm30, 0x96
    vpternlogq zmm10, zmm26, zmm30, 0x96
    vpternlogq zmm13, zmm26, zmm30, 0x96
    vpternlogq zmm11, zmm26, zmm30, 0x96
    vpternlogq zmm14, zmm26, zmm30, 0x96
    vprolq zmm30, zmm29, 1
    vpternlogq zmm18, zmm27, zmm30, 0x96
    vpternlogq zmm16, zmm27, zmm30, 0x96
    vpternlogq zmm19, zmm27, zmm30, 0x96
    vpternlogq zmm17, zmm27, zmm30, 0x96
    vpternlogq zmm15, zmm27, zmm30, 0x96
    vprolq zmm30, zmm25, 1
    vpternlogq zmm24, zmm28, zmm30, 0x96
    vpternlogq zmm22, zmm28, zmm30, 0x96
    vpternlogq zmm20, zmm28, zmm30, 0x96
    vpternlogq zmm23, zmm28, zmm30, 0x96
    vpternlogq zmm21, zmm28, zmm30, 0x96
    vprolq zmm6, zmm6, 1
    vprolq zmm12, zmm12, 62
    vprolq zmm18, zmm18, 28
    vprolq zmm24, zmm24, 27
    vprolq zmm3, zmm3, 36
    vprolq zmm9, zmm9, 44
    vprolq zmm10, zmm10, 6
    vprolq zmm16, zmm16, 55
    vprolq zmm22, zmm22, 20
    vprolq zmm1, zmm1, 3
    vprolq zmm7, zmm7, 10
    vprolq zmm13, zmm13, 43
    vprolq zmm19, zmm19, 25
    vprolq zmm20, zmm20, 39
    vprolq zmm4, zmm4, 41
    vprolq zmm5, zmm5, 45
    vprolq zmm11, zmm11, 15
    vprolq zmm17, zmm17, 21
    vprolq zmm23, zmm23, 8
    vprolq zmm2, zmm2, 18
    vprolq zmm8, zmm8, 2
    vprolq zmm14, zmm14, 61
    vprolq zmm15, zmm15, 56
    vprolq zmm21, zmm21, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm9
    vpternlogq zmm0, zmm9, zmm13, 0xd2
    vpternlogq zmm9, zmm13, zmm17, 0xd2
    vpternlogq zmm13, zmm17, zmm21, 0xd2
    vpternlogq zmm17, zmm21, zmm30, 0xd2
    vpternlogq zmm21, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm18
    vmovdqa64 zmm31, zmm22
    vpternlogq zmm18, zmm22, zmm1, 0xd2
    vpternlogq zmm22, zmm1, zmm5, 0xd2
    vpternlogq zmm1, zmm5, zmm14, 0xd2
    vpternlogq zmm5, zmm14, zmm30, 0xd2
    vpternlogq zmm14, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm6
    vmovdqa64 zmm31, zmm10
    vpternlogq zmm6, zmm10, zmm19, 0xd2
    vpternlogq zmm10, zmm19, zmm23, 0xd2
    vpternlogq zmm19, zmm23, zmm2, 0xd2
    vpternlogq zmm23, zmm2, zmm30, 0xd2
    vpternlogq zmm2, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm24
    vmovdqa64 zmm31, zmm3
    vpternlogq zmm24, zmm3, zmm7, 0xd2
    vpternlogq zmm3, zmm7, zmm11, 0xd2
    vpternlogq zmm7, zmm11, zmm15, 0xd2
    vpternlogq zmm11, zmm15, zmm30, 0xd2
    vpternlogq zmm15, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm12
    vmovdqa64 zmm31, zmm16
    vpternlogq zmm12, zmm16, zmm20, 0xd2
    vpternlogq zmm16, zmm20, zmm4, 0xd2
    vpternlogq zmm20, zmm4, zmm8, 0xd2
    vpternlogq zmm4, zmm8, zmm30, 0xd2
    vpternlogq zmm8, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 8]{{1to8}}
    vpxorq zmm25, zmm0, zmm18
    vpxorq zmm26, zmm9, zmm22
    vpxorq zmm27, zmm13, zmm1
    vpxorq zmm28, zmm17, zmm5
    vpxorq zmm29, zmm21, zmm14
    vpternlogq zmm25, zmm6, zmm24, 0x96
    vpternlogq zmm26, zmm10, zmm3, 0x96
    vpternlogq zmm27, zmm19, zmm7, 0x96
    vpternlogq zmm28, zmm23, zmm11, 0x96
    vpternlogq zmm29, zmm2, zmm15, 0x96
    vpxorq zmm25, zmm25, zmm12
    vpxorq zmm26, zmm26, zmm16
    vpxorq zmm27, zmm27, zmm20
    vpxorq zmm28, zmm28, zmm4
    vpxorq zmm29, zmm29, zmm8
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm18, zmm29, zmm30, 0x96
    vpternlogq zmm6, zmm29, zmm30, 0x96
    vpternlogq zmm24, zmm29, zmm30, 0x96
    vpternlogq zmm12, zmm29, zmm30, 0x96
    vprolq zmm30, zmm27, 1
    vpternlogq zmm9, zmm25, zmm30, 0x96
    vpternlogq zmm22, zmm25, zmm30, 0x96
    vpternlogq zmm10, zmm25, zmm30, 0x96
    vpternlogq zmm3, zmm25, zmm30, 0x96
    vpternlogq zmm16, zmm25, zmm30, 0x96
    vprolq zmm30, zmm28, 1
    vpternlogq zmm13, zmm26, zmm30, 0x96
    vpternlogq zmm1, zmm26, zmm30, 0x96
    vpternlogq zmm19, zmm26, zmm30, 0x96
    vpternlogq zmm7, zmm26, zmm30, 0x96
    vpternlogq zmm20, zmm26, zmm30, 0x96
    vprolq zmm30, zmm29, 1
    vpternlogq zmm17, zmm27, zmm30, 0x96
    vpternlogq zmm5, zmm27, zmm30, 0x96
    vpternlogq zmm23, zmm27, zmm30, 0x96
    vpternlogq zmm11, zmm27, zmm30, 0x96
    vpternlogq zmm4, zmm27, zmm30, 0x96
    vprolq zmm30, zmm25, 1
    vpternlogq zmm21, zmm28, zmm30, 0x96
    vpternlogq zmm14, zmm28, zmm30, 0x96
    vpternlogq zmm2, zmm28, zmm30, 0x96
    vpternlogq zmm15, zmm28, zmm30, 0x96
    vpternlogq zmm8, zmm28, zmm30, 0x96
    vprolq zmm9, zmm9, 1
    vprolq zmm13, zmm13, 62
    vprolq zmm17, zmm17, 28
    vprolq zmm21, zmm21, 27
    vprolq zmm18, zmm18, 36
    vprolq zmm22, zmm22, 44
    vprolq zmm1, zmm1, 6
    vprolq zmm5, zmm5, 55
    vprolq zmm14, zmm14, 20
    vprolq zmm6, zmm6, 3
    vprolq zmm10, zmm10, 10
    vprolq zmm19, zmm19, 43
    vprolq zmm23, zmm23, 25
    vprolq zmm2, zmm2, 39
    vprolq zmm24, zmm24, 41
    vprolq zmm3, zmm3, 45
    vprolq zmm7, zmm7, 15
    vprolq zmm11, zmm11, 21
    vprolq zmm15, zmm15, 8
    vprolq zmm12, zmm12, 18
    vprolq zmm16, zmm16, 2
    vprolq zmm20, zmm20, 61
    vprolq zmm4, zmm4, 56
    vprolq zmm8, zmm8, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm22
    vpternlogq zmm0, zmm22, zmm19, 0xd2
    vpternlogq zmm22, zmm19, zmm11, 0xd2
    vpternlogq zmm19, zmm11, zmm8, 0xd2
    vpternlogq zmm11, zmm8, zmm30, 0xd2
    vpternlogq zmm8, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm17
    vmovdqa64 zmm31, zmm14
    vpternlogq zmm17, zmm14, zmm6, 0xd2
    vpternlogq zmm14, zmm6, zmm3, 0xd2
    vpternlogq zmm6, zmm3, zmm20, 0xd2
    vpternlogq zmm3, zmm20, zmm30, 0xd2
    vpternlogq zmm20, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm9
    vmovdqa64 zmm31, zmm1
    vpternlogq zmm9, zmm1, zmm23, 0xd2
    vpternlogq zmm1, zmm23, zmm15, 0xd2
    vpternlogq zmm23, zmm15, zmm12, 0xd2
    vpternlogq zmm15, zmm12, zmm30, 0xd2
    vpternlogq zmm12, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm21
    vmovdqa64 zmm31, zmm18
    vpternlogq zmm21, zmm18, zmm10, 0xd2
    vpternlogq zmm18, zmm10, zmm7, 0xd2
    vpternlogq zmm10, zmm7, zmm4, 0xd2
    vpternlogq zmm7, zmm4, zmm30, 0xd2
    vpternlogq zmm4, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm13
    vmovdqa64 zmm31, zmm5
    vpternlogq zmm13, zmm5, zmm2, 0xd2
    vpternlogq zmm5, zmm2, zmm24, 0xd2
    vpternlogq zmm2, zmm24, zmm16, 0xd2
    vpternlogq zmm24, zmm16, zmm30, 0xd2
    vpternlogq zmm16, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 16]{{1to8}}
    vpxorq zmm25, zmm0, zmm17
    vpxorq zmm26, zmm22, zmm14
    vpxorq zmm27, zmm19, zmm6
    vpxorq zmm28, zmm11, zmm3
    vpxorq zmm29, zmm8, zmm20
    vpternlogq zmm25, zmm9, zmm21, 0x96
    vpternlogq zmm26, zmm1, zmm18, 0x96
    vpternlogq zmm27, zmm23, zmm10, 0x96
    vpternlogq zmm28, zmm15, zmm7, 0x96
    vpternlogq zmm29, zmm12, zmm4, 0x96
    vpxorq zmm25, zmm25, zmm13
    vpxorq zmm26, zmm26, zmm5
    vpxorq zmm27, zmm27, zmm2
    vpxorq zmm28, zmm28, zmm24
    vpxorq zmm29, zmm29, zmm16
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm17, zmm29, zmm30, 0x96
    vpternlogq zmm9, zmm29, zmm30, 0x96
    vpternlogq zmm21, zmm29, zmm30, 0x96
    vpternlogq zmm13, zmm29, zmm30, 0x96
    vprolq zmm30, zmm27, 1
    vpternlogq zmm22, zmm25, zmm30, 0x96
    vpternlogq zmm14, zmm25, zmm30, 0x96
    vpternlogq zmm1, zmm25, zmm30, 0x96
    vpternlogq zmm18, zmm25, zmm30, 0x96
    vpternlogq zmm5, zmm25, zmm30, 0x96
    vprolq zmm30, zmm28, 1
    vpternlogq zmm19, zmm26, zmm30, 0x96
    vpternlogq zmm6, zmm26, zmm30, 0x96
    vpternlogq zmm23, zmm26, zmm30, 0x96
    vpternlogq zmm10, zmm26, zmm30, 0x96
    vpternlogq zmm2, zmm26, zmm30, 0x96
    vprolq zmm30, zmm29, 1
    vpternlogq zmm11, zmm27, zmm30, 0x96
    vpternlogq zmm3, zmm27, zmm30, 0x96
    vpternlogq zmm15, zmm27, zmm30, 0x96
    vpternlogq zmm7, zmm27, zmm30, 0x96
    vpternlogq zmm24, zmm27, zmm30, 0x96
    vprolq zmm30, zmm25, 1
    vpternlogq zmm8, zmm28, zmm30, 0x96
    vpternlogq zmm20, zmm28, zmm30, 0x96
    vpternlogq zmm12, zmm28, zmm30, 0x96
    vpternlogq zmm4, zmm28, zmm30, 0x96
    vpternlogq zmm16, zmm28, zmm30, 0x96
    vprolq zmm22, zmm22, 1
    vprolq zmm19, zmm19, 62
    vprolq zmm11, zmm11, 28
    vprolq zmm8, zmm8, 27
    vprolq zmm17, zmm17, 36
    vprolq zmm14, zmm14, 44
    vprolq zmm6, zmm6, 6
    vprolq zmm3, zmm3, 55
    vprolq zmm20, zmm20, 20
    vprolq zmm9, zmm9, 3
    vprolq zmm1, zmm1, 10
    vprolq zmm23, zmm23, 43
    vprolq zmm15, zmm15, 25
    vprolq zmm12, zmm12, 39
    vprolq zmm21, zmm21, 41
    vprolq zmm18, zmm18, 45
    vprolq zmm10, zmm10, 15
    vprolq zmm7, zmm7, 21
    vprolq zmm4, zmm4, 8
    vprolq zmm13, zmm13, 18
    vprolq zmm5, zmm5, 2
    vprolq zmm2, zmm2, 61
    vprolq zmm24, zmm24, 56
    vprolq zmm16, zmm16, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm14
    vpternlogq zmm0, zmm14, zmm23, 0xd2
    vpternlogq zmm14, zmm23, zmm7, 0xd2
    vpternlogq zmm23, zmm7, zmm16, 0xd2
    vpternlogq zmm7, zmm16, zmm30, 0xd2
    vpternlogq zmm16, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm11
    vmovdqa64 zmm31, zmm20
    vpternlogq zmm11, zmm20, zmm9, 0xd2
    vpternlogq zmm20, zmm9, zmm18, 0xd2
    vpternlogq zmm9, zmm18, zmm2, 0xd2
    vpternlogq zmm18, zmm2, zmm30, 0xd2
    vpternlogq zmm2, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm22
    vmovdqa64 zmm31, zmm6
    vpternlogq zmm22, zmm6, zmm15, 0xd2
    vpternlogq zmm6, zmm15, zmm4, 0xd2
    vpternlogq zmm15, zmm4, zmm13, 0xd2
    vpternlogq zmm4, zmm13, zmm30, 0xd2
    vpternlogq zmm13, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm8
    vmovdqa64 zmm31, zmm17
    vpternlogq zmm8, zmm17, zmm1, 0xd2
    vpternlogq zmm17, zmm1, zmm10, 0xd2
    vpternlogq zmm1, zmm10, zmm24, 0xd2
    vpternlogq zmm10, zmm24, zmm30, 0xd2
    vpternlogq zmm24, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm19
    vmovdqa64 zmm31, zmm3
    vpternlogq zmm19, zmm3, zmm12, 0xd2
    vpternlogq zmm3, zmm12, zmm21, 0xd2
    vpternlogq zmm12, zmm21, zmm5, 0xd2
    vpternlogq zmm21, zmm5, zmm30, 0xd2
    vpternlogq zmm5, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 24]{{1to8}}
    vpxorq zmm25, zmm0, zmm11
    vpxorq zmm26, zmm14, zmm20
    vpxorq zmm27, zmm23, zmm9
    vpxorq zmm28, zmm7, zmm18
    vpxorq zmm29, zmm16, zmm2
    vpternlogq zmm25, zmm22, zmm8, 0x96
    vpternlogq zmm26, zmm6, zmm17, 0x96
    vpternlogq zmm27, zmm15, zmm1, 0x96
    vpternlogq zmm28, zmm4, zmm10, 0x96
    vpternlogq zmm29, zmm13, zmm24, 0x96
    vpxorq zmm25, zmm25, zmm19
    vpxorq zmm26, zmm26, zmm3
    vpxorq zmm27, zmm27, zmm12
    vpxorq zmm28, zmm28, zmm21
    vpxorq zmm29, zmm29, zmm5
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm11, zmm29, zmm30, 0x96
    vpternlogq zmm22, zmm29, zmm30, 0x96
    vpternlogq zmm8, zmm29, zmm30, 0x96
    vpternlogq zmm19, zmm29, zmm30, 0x96
    vprolq zmm30, zmm27, 1
    vpternlogq zmm14, zmm25, zmm30, 0x96
    vpternlogq zmm20, zmm25, zmm30, 0x96
    vpternlogq zmm6, zmm25, zmm30, 0x96
    vpternlogq zmm17, zmm25, zmm30, 0x96
    vpternlogq zmm3, zmm25, zmm30, 0x96
    vprolq zmm30, zmm28, 1
    vpternlogq zmm23, zmm26, zmm30, 0x96
    vpternlogq zmm9, zmm26, zmm30, 0x96
    vpternlogq zmm15, zmm26, zmm30, 0x96
    vpternlogq zmm1, zmm26, zmm30, 0x96
    vpternlogq zmm12, zmm26, zmm30, 0x96
    vprolq zmm30, zmm29, 1
    vpternlogq zmm7, zmm27, zmm30, 0x96
    vpternlogq zmm18, zmm27, zmm30, 0x96
    vpternlogq zmm4, zmm27, zmm30, 0x96
    vpternlogq zmm10, zmm27, zmm30, 0x96
    vpternlogq zmm21, zmm27, zmm30, 0x96
    vprolq zmm30, zmm25, 1
    vpternlogq zmm16, zmm28, zmm30, 0x96
    vpternlogq zmm2, zmm28, zmm30, 0x96
    vpternlogq zmm13, zmm28, zmm30, 0x96
    vpternlogq zmm24, zmm28, zmm30, 0x96
    vpternlogq zmm5, zmm28, zmm30, 0x96
    vprolq zmm14, zmm14, 1
    vprolq zmm23, zmm23, 62
    vprolq zmm7, zmm7, 28
    vprolq zmm16, zmm16, 27
    vprolq zmm11, zmm11, 36
    vprolq zmm20, zmm20, 44
    vprolq zmm9, zmm9, 6
    vprolq zmm18, zmm18, 55
    vprolq zmm2, zmm2, 20
    vprolq zmm22, zmm22, 3
    vprolq zmm6, zmm6, 10
    vprolq zmm15, zmm15, 43
    vprolq zmm4, zmm4, 25
    vprolq zmm13, zmm13, 39
    vprolq zmm8, zmm8, 41
    vprolq zmm17, zmm17, 45
    vprolq zmm1, zmm1, 15
    vprolq zmm10, zmm10, 21
    vprolq zmm24, zmm24, 8
    vprolq zmm19, zmm19, 18
    vprolq zmm3, zmm3, 2
    vprolq zmm12, zmm12, 61
    vprolq zmm21, zmm21, 56
    vprolq zmm5, zmm5, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm20
    vpternlogq zmm0, zmm20, zmm15, 0xd2
    vpternlogq zmm20, zmm15, zmm10, 0xd2
    vpternlogq zmm15, zmm10, zmm5, 0xd2
    vpternlogq zmm10, zmm5, zmm30, 0xd2
    vpternlogq zmm5, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm7
    vmovdqa64 zmm31, zmm2
    vpternlogq zmm7, zmm2, zmm22, 0xd2
    vpternlogq zmm2, zmm22, zmm17, 0xd2
    vpternlogq zmm22, zmm17, zmm12, 0xd2
    vpternlogq zmm17, zmm12, zmm30, 0xd2
    vpternlogq zmm12, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm14
    vmovdqa64 zmm31, zmm9
    vpternlogq zmm14, zmm9, zmm4, 0xd2
    vpternlogq zmm9, zmm4, zmm24, 0xd2
    vpternlogq zmm4, zmm24, zmm19, 0xd2
    vpternlogq zmm24, zmm19, zmm30, 0xd2
    vpternlogq zmm19, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm16
    vmovdqa64 zmm31, zmm11
    vpternlogq zmm16, zmm11, zmm6, 0xd2
    vpternlogq zmm11, zmm6, zmm1, 0xd2
    vpternlogq zmm6, zmm1, zmm21, 0xd2
    vpternlogq zmm1, zmm21, zmm30, 0xd2
    vpternlogq zmm21, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm23
    vmovdqa64 zmm31, zmm18
    vpternlogq zmm23, zmm18, zmm13, 0xd2
    vpternlogq zmm18, zmm13, zmm8, 0xd2
    vpternlogq zmm13, zmm8, zmm3, 0xd2
    vpternlogq zmm8, zmm3, zmm30, 0xd2
    vpternlogq zmm3, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 32]{{1to8}}
    vpxorq zmm25, zmm0, zmm7
    vpxorq zmm26, zmm20, zmm2
    vpxorq zmm27, zmm15, zmm22
    vpxorq zmm28, zmm10, zmm17
    vpxorq zmm29, zmm5, zmm12
    vpternlogq zmm25, zmm14, zmm16, 0x96
    vpternlogq zmm26, zmm9, zmm11, 0x96
    vpternlogq zmm27, zmm4, zmm6, 0x96
    vpternlogq zmm28, zmm24, zmm1, 0x96
    vpternlogq zmm29, zmm19, zmm21, 0x96
    vpxorq zmm25, zmm25, zmm23
    vpxorq zmm26, zmm26, zmm18
    vpxorq zmm27, zmm27, zmm13
    vpxorq zmm28, zmm28, zmm8
    vpxorq zmm29, zmm29, zmm3
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm7, zmm29, zmm30, 0x96
    vpternlogq zmm14, zmm29, zmm30, 0x96
    vpternlogq zmm16, zmm29, zmm30, 0x96
    vpternlogq zmm23, zmm29, zmm30, 0x96
    vprolq zmm30, zmm27, 1
    vpternlogq zmm20, zmm25, zmm30, 0x96
    vpternlogq zmm2, zmm25, zmm30, 0x96
    vpternlogq zmm9, zmm25, zmm30, 0x96
    vpternlogq zmm11, zmm25, zmm30, 0x96
    vpternlogq zmm18, zmm25, zmm30, 0x96
    vprolq zmm30, zmm28, 1
    vpternlogq zmm15, zmm26, zmm30, 0x96
    vpternlogq zmm22, zmm26, zmm30, 0x96
    vpternlogq zmm4, zmm26, zmm30, 0x96
    vpternlogq zmm6, zmm26, zmm30, 0x96
    vpternlogq zmm13, zmm26, zmm30, 0x96
    vprolq zmm30, zmm29, 1
    vpternlogq zmm10, zmm27, zmm30, 0x96
    vpternlogq zmm17, zmm27, zmm30, 0x96
    vpternlogq zmm24, zmm27, zmm30, 0x96
    vpternlogq zmm1, zmm27, zmm30, 0x96
    vpternlogq zmm8, zmm27, zmm30, 0x96
    vprolq zmm30, zmm25, 1
    vpternlogq zmm5, zmm28, zmm30, 0x96
    vpternlogq zmm12, zmm28, zmm30, 0x96
    vpternlogq zmm19, zmm28, zmm30, 0x96
    vpternlogq zmm21, zmm28, zmm30, 0x96
    vpternlogq zmm3, zmm28, zmm30, 0x96
    vprolq zmm20, zmm20, 1
    vprolq zmm15, zmm15, 62
    vprolq zmm10, zmm10, 28
    vprolq zmm5, zmm5, 27
    vprolq zmm7, zmm7, 36
    vprolq zmm2, zmm2, 44
    vprolq zmm22, zmm22, 6
    vprolq zmm17, zmm17, 55
    vprolq zmm12, zmm12, 20
    vprolq zmm14, zmm14, 3
    vprolq zmm9, zmm9, 10
    vprolq zmm4, zmm4, 43
    vprolq zmm24, zmm24, 25
    vprolq zmm19, zmm19, 39
    vprolq zmm16, zmm16, 41
    vprolq zmm11, zmm11, 45
    vprolq zmm6, zmm6, 15
    vprolq zmm1, zmm1, 21
    vprolq zmm21, zmm21, 8
    vprolq zmm23, zmm23, 18
    vprolq zmm18, zmm18, 2
    vprolq zmm13, zmm13, 61
    vprolq zmm8, zmm8, 56
    vprolq zmm3, zmm3, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm2
    vpternlogq zmm0, zmm2, zmm4, 0xd2
    vpternlogq zmm2, zmm4, zmm1, 0xd2
    vpternlogq zmm4, zmm1, zmm3, 0xd2
    vpternlogq zmm1, zmm3, zmm30, 0xd2
    vpternlogq zmm3, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm10
    vmovdqa64 zmm31, zmm12
    vpternlogq zmm10, zmm12, zmm14, 0xd2
    vpternlogq zmm12, zmm14, zmm11, 0xd2
    vpternlogq zmm14, zmm11, zmm13, 0xd2
    vpternlogq zmm11, zmm13, zmm30, 0xd2
    vpternlogq zmm13, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm20
    vmovdqa64 zmm31, zmm22
    vpternlogq zmm20, zmm22, zmm24, 0xd2
    vpternlogq zmm22, zmm24, zmm21, 0xd2
    vpternlogq zmm24, zmm21, zmm23, 0xd2
    vpternlogq zmm21, zmm23, zmm30, 0xd2
    vpternlogq zmm23, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm5
    vmovdqa64 zmm31, zmm7
    vpternlogq zmm5, zmm7, zmm9, 0xd2
    vpternlogq zmm7, zmm9, zmm6, 0xd2
    vpternlogq zmm9, zmm6, zmm8, 0xd2
    vpternlogq zmm6, zmm8, zmm30, 0xd2
    vpternlogq zmm8, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm15
    vmovdqa64 zmm31, zmm17
    vpternlogq zmm15, zmm17, zmm19, 0xd2
    vpternlogq zmm17, zmm19, zmm16, 0xd2
    vpternlogq zmm19, zmm16, zmm18, 0xd2
    vpternlogq zmm16, zmm18, zmm30, 0xd2
    vpternlogq zmm18, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 40]{{1to8}}
    vpxorq zmm25, zmm0, zmm10
    vpxorq zmm26, zmm2, zmm12
    vpxorq zmm27, zmm4, zmm14
    vpxorq zmm28, zmm1, zmm11
    vpxorq zmm29, zmm3, zmm13
    vpternlogq zmm25, zmm20, zmm5, 0x96
    vpternlogq zmm26, zmm22, zmm7, 0x96
    vpternlogq zmm27, zmm24, zmm9, 0x96
    vpternlogq zmm28, zmm21, zmm6, 0x96
    vpternlogq zmm29, zmm23, zmm8, 0x96
    vpxorq zmm25, zmm25, zmm15
    vpxorq zmm26, zmm26, zmm17
    vpxorq zmm27, zmm27, zmm19
    vpxorq zmm28, zmm28, zmm16
    vpxorq zmm29, zmm29, zmm18
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm10, zmm29, zmm30, 0x96
    vpternlogq zmm20, zmm29, zmm30, 0x96
    vpternlogq zmm5, zmm29, zmm30, 0x96
    vpternlogq zmm15, zmm29, zmm30, 0x96
    vprolq zmm30, zmm27, 1
    vpternlogq zmm2, zmm25, zmm30, 0x96
    vpternlogq zmm12, zmm25, zmm30, 0x96
    vpternlogq zmm22, zmm25, zmm30, 0x96
    vpternlogq zmm7, zmm25, zmm30, 0x96
    vpternlogq zmm17, zmm25, zmm30, 0x96
    vprolq zmm30, zmm28, 1
    vpternlogq zmm4, zmm26, zmm30, 0x96
    vpternlogq zmm14, zmm26, zmm30, 0x96
    vpternlogq zmm24, zmm26, zmm30, 0x96
    vpternlogq zmm9, zmm26, zmm30, 0x96
    vpternlogq zmm19, zmm26, zmm30, 0x96
    vprolq zmm30, zmm29, 1
    vpternlogq zmm1, zmm27, zmm30, 0x96
    vpternlogq zmm11, zmm27, zmm30, 0x96
    vpternlogq zmm21, zmm27, zmm30, 0x96
    vpternlogq zmm6, zmm27, zmm30, 0x96
    vpternlogq zmm16, zmm27, zmm30, 0x96
    vprolq zmm30, zmm25, 1
    vpternlogq zmm3, zmm28, zmm30, 0x96
    vpternlogq zmm13, zmm28, zmm30, 0x96
    vpternlogq zmm23, zmm28, zmm30, 0x96
    vpternlogq zmm8, zmm28, zmm30, 0x96
    vpternlogq zmm18, zmm28, zmm30, 0x96
    vprolq zmm2, zmm2, 1
    vprolq zmm4, zmm4, 62
    vprolq zmm1, zmm1, 28
    vprolq zmm3, zmm3, 27
    vprolq zmm10, zmm10, 36
    vprolq zmm12, zmm12, 44
    vprolq zmm14, zmm14, 6
    vprolq zmm11, zmm11, 55
    vprolq zmm13, zmm13, 20
    vprolq zmm20, zmm20, 3
    vprolq zmm22, zmm22, 10
    vprolq zmm24, zmm24, 43
    vprolq zmm21, zmm21, 25
    vprolq zmm23, zmm23, 39
    vprolq zmm5, zmm5, 41
    vprolq zmm7, zmm7, 45
    vprolq zmm9, zmm9, 15
    vprolq zmm6, zmm6, 21
    vprolq zmm8, zmm8, 8
    vprolq zmm15, zmm15, 18
    vprolq zmm17, zmm17, 2
    vprolq zmm19, zmm19, 61
    vprolq zmm16, zmm16, 56
    vprolq zmm18, zmm18, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm12
    vpternlogq zmm0, zmm12, zmm24, 0xd2
    vpternlogq zmm12, zmm24, zmm6, 0xd2
    vpternlogq zmm24, zmm6, zmm18, 0xd2
    vpternlogq zmm6, zmm18, zmm30, 0xd2
    vpternlogq zmm18, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm1
    vmovdqa64 zmm31, zmm13
    vpternlogq zmm1, zmm13, zmm20, 0xd2
    vpternlogq zmm13, zmm20, zmm7, 0xd2
    vpternlogq zmm20, zmm7, zmm19, 0xd2
    vpternlogq zmm7, zmm19, zmm30, 0xd2
    vpternlogq zmm19, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm2
    vmovdqa64 zmm31, zmm14
    vpternlogq zmm2, zmm14, zmm21, 0xd2
    vpternlogq zmm14, zmm21, zmm8, 0xd2
    vpternlogq zmm21, zmm8, zmm15, 0xd2
    vpternlogq zmm8, zmm15, zmm30, 0xd2
    vpternlogq zmm15, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm3
    vmovdqa64 zmm31, zmm10
    vpternlogq zmm3, zmm10, zmm22, 0xd2
    vpternlogq zmm10, zmm22, zmm9, 0xd2
    vpternlogq zmm22, zmm9, zmm16, 0xd2
    vpternlogq zmm9, zmm16, zmm30, 0xd2
    vpternlogq zmm16, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm4
    vmovdqa64 zmm31, zmm11
    vpternlogq zmm4, zmm11, zmm23, 0xd2
    vpternlogq zmm11, zmm23, zmm5, 0xd2
    vpternlogq zmm23, zmm5, zmm17, 0xd2
    vpternlogq zmm5, zmm17, zmm30, 0xd2
    vpternlogq zmm17, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 48]{{1to8}}
    vpxorq zmm25, zmm0, zmm1
    vpxorq zmm26, zmm12, zmm13
    vpxorq zmm27, zmm24, zmm20
    vpxorq zmm28, zmm6, zmm7
    vpxorq zmm29, zmm18, zmm19
    vpternlogq zmm25, zmm2, zmm3, 0x96
    vpternlogq zmm26, zmm14, zmm10, 0x96
    vpternlogq zmm27, zmm21, zmm22, 0x96
    vpternlogq zmm28, zmm8, zmm9, 0x96
    vpternlogq zmm29, zmm15, zmm16, 0x96
    vpxorq zmm25, zmm25, zmm4
    vpxorq zmm26, zmm26, zmm11
    vpxorq zmm27, zmm27, zmm23
    vpxorq zmm28, zmm28, zmm5
    vpxorq zmm29, zmm29, zmm17
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm1, zmm29, zmm30, 0x96
    vpternlogq zmm2, zmm29, zmm30, 0x96
    vpternlogq zmm3, zmm29, zmm30, 0x96
    vpternlogq zmm4, zmm29, zmm30, 0x96
    vprolq zmm30, zmm27, 1
    vpternlogq zmm12, zmm25, zmm30, 0x96
    vpternlogq zmm13, zmm25, zmm30, 0x96
    vpternlogq zmm14, zmm25, zmm30, 0x96
    vpternlogq zmm10, zmm25, zmm30, 0x96
    vpternlogq zmm11, zmm25, zmm30, 0x96
    vprolq zmm30, zmm28, 1
    vpternlogq zmm24, zmm26, zmm30, 0x96
    vpternlogq zmm20, zmm26, zmm30, 0x96
    vpternlogq zmm21, zmm26, zmm30, 0x96
    vpternlogq zmm22, zmm26, zmm30, 0x96
    vpternlogq zmm23, zmm26, zmm30, 0x96
    vprolq zmm30, zmm29, 1
    vpternlogq zmm6, zmm27, zmm30, 0x96
    vpternlogq zmm7, zmm27, zmm30, 0x96
    vpternlogq zmm8, zmm27, zmm30, 0x96
    vpternlogq zmm9, zmm27, zmm30, 0x96
    vpternlogq zmm5, zmm27, zmm30, 0x96
    vprolq zmm30, zmm25, 1
    vpternlogq zmm18, zmm28, zmm30, 0x96
    vpternlogq zmm19, zmm28, zmm30, 0x96
    vpternlogq zmm15, zmm28, zmm30, 0x96
    vpternlogq zmm16, zmm28, zmm30, 0x96
    vpternlogq zmm17, zmm28, zmm30, 0x96
    vprolq zmm12, zmm12, 1
    vprolq zmm24, zmm24, 62
    vprolq zmm6, zmm6, 28
    vprolq zmm18, zmm18, 27
    vprolq zmm1, zmm1, 36
    vprolq zmm13, zmm13, 44
    vprolq zmm20, zmm20, 6
    vprolq zmm7, zmm7, 55
    vprolq zmm19, zmm19, 20
    vprolq zmm2, zmm2, 3
    vprolq zmm14, zmm14, 10
    vprolq zmm21, zmm21, 43
    vprolq zmm8, zmm8, 25
    vprolq zmm15, zmm15, 39
    vprolq zmm3, zmm3, 41
    vprolq zmm10, zmm10, 45
    vprolq zmm22, zmm22, 15
    vprolq zmm9, zmm9, 21
    vprolq zmm16, zmm16, 8
    vprolq zmm4, zmm4, 18
    vprolq zmm11, zmm11, 2
    vprolq zmm23, zmm23, 61
    vprolq zmm5, zmm5, 56
    vprolq zmm17, zmm17, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm13
    vpternlogq zmm0, zmm13, zmm21, 0xd2
    vpternlogq zmm13, zmm21, zmm9, 0xd2
    vpternlogq zmm21, zmm9, zmm17, 0xd2
    vpternlogq zmm9, zmm17, zmm30, 0xd2
    vpternlogq zmm17, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm6
    vmovdqa64 zmm31, zmm19
    vpternlogq zmm6, zmm19, zmm2, 0xd2
    vpternlogq zmm19, zmm2, zmm10, 0xd2
    vpternlogq zmm2, zmm10, zmm23, 0xd2
    vpternlogq zmm10, zmm23, zmm30, 0xd2
    vpternlogq zmm23, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm12
    vmovdqa64 zmm31, zmm20
    vpternlogq zmm12, zmm20, zmm8, 0xd2
    vpternlogq zmm20, zmm8, zmm16, 0xd2
    vpternlogq zmm8, zmm16, zmm4, 0xd2
    vpternlogq zmm16, zmm4, zmm30, 0xd2
    vpternlogq zmm4, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm18
    vmovdqa64 zmm31, zmm1
    vpternlogq zmm18, zmm1, zmm14, 0xd2
    vpternlogq zmm1, zmm14, zmm22, 0xd2
    vpternlogq zmm14, zmm22, zmm5, 0xd2
    vpternlogq zmm22, zmm5, zmm30, 0xd2
    vpternlogq zmm5, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm24
    vmovdqa64 zmm31, zmm7
    vpternlogq zmm24, zmm7, zmm15, 0xd2
    vpternlogq zmm7, zmm15, zmm3, 0xd2
    vpternlogq zmm15, zmm3, zmm11, 0xd2
    vpternlogq zmm3, zmm11, zmm30, 0xd2
    vpternlogq zmm11, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 56]{{1to8}}
    vpxorq zmm25, zmm0, zmm6
    vpxorq zmm26, zmm13, zmm19
    vpxorq zmm27, zmm21, zmm2
    vpxorq zmm28, zmm9, zmm10
    vpxorq zmm29, zmm17, zmm23
    vpternlogq zmm25, zmm12, zmm18, 0x96
    vpternlogq zmm26, zmm20, zmm1, 0x96
    vpternlogq zmm27, zmm8, zmm14, 0x96
    vpternlogq zmm28, zmm16, zmm22, 0x96
    vpternlogq zmm29, zmm4, zmm5, 0x96
    vpxorq zmm25, zmm25, zmm24
    vpxorq zmm26, zmm26, zmm7
    vpxorq zmm27, zmm27, zmm15
    vpxorq zmm28, zmm28, zmm3
    vpxorq zmm29, zmm29, zmm11
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm6, zmm29, zmm30, 0x96
    vpternlogq zmm12, zmm29, zmm30, 0x96
    vpternlogq zmm18, zmm29, zmm30, 0x96
    vpternlogq zmm24, zmm29, zmm30, 0x96
    vprolq zmm30, zmm27, 1
    vpternlogq zmm13, zmm25, zmm30, 0x96
    vpternlogq zmm19, zmm25, zmm30, 0x96
    vpternlogq zmm20, zmm25, zmm30, 0x96
    vpternlogq zmm1, zmm25, zmm30, 0x96
    vpternlogq zmm7, zmm25, zmm30, 0x96
    vprolq zmm30, zmm28, 1
    vpternlogq zmm21, zmm26, zmm30, 0x96
    vpternlogq zmm2, zmm26, zmm30, 0x96
    vpternlogq zmm8, zmm26, zmm30, 0x96
    vpternlogq zmm14, zmm26, zmm30, 0x96
    vpternlogq zmm15, zmm26, zmm30, 0x96
    vprolq zmm30, zmm29, 1
    vpternlogq zmm9, zmm27, zmm30, 0x96
    vpternlogq zmm10, zmm27, zmm30, 0x96
    vpternlogq zmm16, zmm27, zmm30, 0x96
    vpternlogq zmm22, zmm27, zmm30, 0x96
    vpternlogq zmm3, zmm27, zmm30, 0x96
    vprolq zmm30, zmm25, 1
    vpternlogq zmm17, zmm28, zmm30, 0x96
    vpternlogq zmm23, zmm28, zmm30, 0x96
    vpternlogq zmm4, zmm28, zmm30, 0x96
    vpternlogq zmm5, zmm28, zmm30, 0x96
    vpternlogq zmm11, zmm28, zmm30, 0x96
    vprolq zmm13, zmm13, 1
    vprolq zmm21, zmm21, 62
    vprolq zmm9, zmm9, 28
    vprolq zmm17, zmm17, 27
    vprolq zmm6, zmm6, 36
    vprolq zmm19, zmm19, 44
    vprolq zmm2, zmm2, 6
    vprolq zmm10, zmm10, 55
    vprolq zmm23, zmm23, 20
    vprolq zmm12, zmm12, 3
    vprolq zmm20, zmm20, 10
    vprolq zmm8, zmm8, 43
    vprolq zmm16, zmm16, 25
    vprolq zmm4, zmm4, 39
    vprolq zmm18, zmm18, 41
    vprolq zmm1, zmm1, 45
    vprolq zmm14, zmm14, 15
    vprolq zmm22, zmm22, 21
    vprolq zmm5, zmm5, 8
    vprolq zmm24, zmm24, 18
    vprolq zmm7, zmm7, 2
    vprolq zmm15, zmm15, 61
    vprolq zmm3, zmm3, 56
    vprolq zmm11, zmm11, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm19
    vpternlogq zmm0, zmm19, zmm8, 0xd2
    vpternlogq zmm19, zmm8, zmm22, 0xd2
    vpternlogq zmm8, zmm22, zmm11, 0xd2
    vpternlogq zmm22, zmm11, zmm30, 0xd2
    vpternlogq zmm11, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm9
    vmovdqa64 zmm31, zmm23
    vpternlogq zmm9, zmm23, zmm12, 0xd2
    vpternlogq zmm23, zmm12, zmm1, 0xd2
    vpternlogq zmm12, zmm1, zmm15, 0xd2
    vpternlogq zmm1, zmm15, zmm30, 0xd2
    vpternlogq zmm15, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm13
    vmovdqa64 zmm31, zmm2
    vpternlogq zmm13, zmm2, zmm16, 0xd2
    vpternlogq zmm2, zmm16, zmm5, 0xd2
    vpternlogq zmm16, zmm5, zmm24, 0xd2
    vpternlogq zmm5, zmm24, zmm30, 0xd2
    vpternlogq zmm24, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm17
    vmovdqa64 zmm31, zmm6
    vpternlogq zmm17, zmm6, zmm20, 0xd2
    vpternlogq zmm6, zmm20, zmm14, 0xd2
    vpternlogq zmm20, zmm14, zmm3, 0xd2
    vpternlogq zmm14, zmm3, zmm30, 0xd2
    vpternlogq zmm3, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm21
    vmovdqa64 zmm31, zmm10
    vpternlogq zmm21, zmm10, zmm4, 0xd2
    vpternlogq zmm10, zmm4, zmm18, 0xd2
    vpternlogq zmm4, zmm18, zmm7, 0xd2
    vpternlogq zmm18, zmm7, zmm30, 0xd2
    vpternlogq zmm7, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 64]{{1to8}}
    vpxorq zmm25, zmm0, zmm9
    vpxorq zmm26, zmm19, zmm23
    vpxorq zmm27, zmm8, zmm12
    vpxorq zmm28, zmm22, zmm1
    vpxorq zmm29, zmm11, zmm15
    vpternlogq zmm25, zmm13, zmm17, 0x96
    vpternlogq zmm26, zmm2, zmm6, 0x96
    vpternlogq zmm27, zmm16, zmm20, 0x96
    vpternlogq zmm28, zmm5, zmm14, 0x96
    vpternlogq zmm29, zmm24, zmm3, 0x96
    vpxorq zmm25, zmm25, zmm21
    vpxorq zmm26, zmm26, zmm10
    vpxorq zmm27, zmm27, zmm4
    vpxorq zmm28, zmm28, zmm18
    vpxorq zmm29, zmm29, zmm7
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm9, zmm29, zmm30, 0x96
    vpternlogq zmm13, zmm29, zmm30, 0x96
    vpternlogq zmm17, zmm29, zmm30, 0x96
    vpternlogq zmm21, zmm29, zmm30, 0x96
    vprolq zmm30, zmm27, 1
    vpternlogq zmm19, zmm25, zmm30, 0x96
    vpternlogq zmm23, zmm25, zmm30, 0x96
    vpternlogq zmm2, zmm25, zmm30, 0x96
    vpternlogq zmm6, zmm25, zmm30, 0x96
    vpternlogq zmm10, zmm25, zmm30, 0x96
    vprolq zmm30, zmm28, 1
    vpternlogq zmm8, zmm26, zmm30, 0x96
    vpternlogq zmm12, zmm26, zmm30, 0x96
    vpternlogq zmm16, zmm26, zmm30, 0x96
    vpternlogq zmm20, zmm26, zmm30, 0x96
    vpternlogq zmm4, zmm26, zmm30, 0x96
    vprolq zmm30, zmm29, 1
    vpternlogq zmm22, zmm27, zmm30, 0x96
    vpternlogq zmm1, zmm27, zmm30, 0x96
    vpternlogq zmm5, zmm27, zmm30, 0x96
    vpternlogq zmm14, zmm27, zmm30, 0x96
    vpternlogq zmm18, zmm27, zmm30, 0x96
    vprolq zmm30, zmm25, 1
    vpternlogq zmm11, zmm28, zmm30, 0x96
    vpternlogq zmm15, zmm28, zmm30, 0x96
    vpternlogq zmm24, zmm28, zmm30, 0x96
    vpternlogq zmm3, zmm28, zmm30, 0x96
    vpternlogq zmm7, zmm28, zmm30, 0x96
    vprolq zmm19, zmm19, 1
    vprolq zmm8, zmm8, 62
    vprolq zmm22, zmm22, 28
    vprolq zmm11, zmm11, 27
    vprolq zmm9, zmm9, 36
    vprolq zmm23, zmm23, 44
    vprolq zmm12, zmm12, 6
    vprolq zmm1, zmm1, 55
    vprolq zmm15, zmm15, 20
    vprolq zmm13, zmm13, 3
    vprolq zmm2, zmm2, 10
    vprolq zmm16, zmm16, 43
    vprolq zmm5, zmm5, 25
    vprolq zmm24, zmm24, 39
    vprolq zmm17, zmm17, 41
    vprolq zmm6, zmm6, 45
    vprolq zmm20, zmm20, 15
    vprolq zmm14, zmm14, 21
    vprolq zmm3, zmm3, 8
    vprolq zmm21, zmm21, 18
    vprolq zmm10, zmm10, 2
    vprolq zmm4, zmm4, 61
    vprolq zmm18, zmm18, 56
    vprolq zmm7, zmm7, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm23
    vpternlogq zmm0, zmm23, zmm16, 0xd2
    vpternlogq zmm23, zmm16, zmm14, 0xd2
    vpternlogq zmm16, zmm14, zmm7, 0xd2
    vpternlogq zmm14, zmm7, zmm30, 0xd2
    vpternlogq zmm7, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm22
    vmovdqa64 zmm31, zmm15
    vpternlogq zmm22, zmm15, zmm13, 0xd2
    vpternlogq zmm15, zmm13, zmm6, 0xd2
    vpternlogq zmm13, zmm6, zmm4, 0xd2
    vpternlogq zmm6, zmm4, zmm30, 0xd2
    vpternlogq zmm4, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm19
    vmovdqa64 zmm31, zmm12
    vpternlogq zmm19, zmm12, zmm5, 0xd2
    vpternlogq zmm12, zmm5, zmm3, 0xd2
    vpternlogq zmm5, zmm3, zmm21, 0xd2
    vpternlogq zmm3, zmm21, zmm30, 0xd2
    vpternlogq zmm21, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm11
    vmovdqa64 zmm31, zmm9
    vpternlogq zmm11, zmm9, zmm2, 0xd2
    vpternlogq zmm9, zmm2, zmm20, 0xd2
    vpternlogq zmm2, zmm20, zmm18, 0xd2
    vpternlogq zmm20, zmm18, zmm30, 0xd2
    vpternlogq zmm18, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm8
    vmovdqa64 zmm31, zmm1
    vpternlogq zmm8, zmm1, zmm24, 0xd2
    vpternlogq zmm1, zmm24, zmm17, 0xd2
    vpternlogq zmm24, zmm17, zmm10, 0xd2
    vpternlogq zmm17, zmm10, zmm30, 0xd2
    vpternlogq zmm10, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 72]{{1to8}}
    vpxorq zmm25, zmm0, zmm22
    vpxorq zmm26, zmm23, zmm15
    vpxorq zmm27, zmm16, zmm13
    vpxorq zmm28, zmm14, zmm6
    vpxorq zmm29, zmm7, zmm4
    vpternlogq zmm25, zmm19, zmm11, 0x96
    vpternlogq zmm26, zmm12, zmm9, 0x96
    vpternlogq zmm27, zmm5, zmm2, 0x96
    vpternlogq zmm28, zmm3, zmm20, 0x96
    vpternlogq zmm29, zmm21, zmm18, 0x96
    vpxorq zmm25, zmm25, zmm8
    vpxorq zmm26, zmm26, zmm1
    vpxorq zmm27, zmm27, zmm24
    vpxorq zmm28, zmm28, zmm17
    vpxorq zmm29, zmm29, zmm10
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm22, zmm29, zmm30, 0x96
    vpternlogq zmm19, zmm29, zmm30, 0x96
    vpternlogq zmm11, zmm29, zmm30, 0x96
    vpternlogq zmm8, zmm29, zmm30, 0x96
    vprolq zmm30, zmm27, 1
    vpternlogq zmm23, zmm25, zmm30, 0x96
    vpternlogq zmm15, zmm25, zmm30, 0x96
    vpternlogq zmm12, zmm25, zmm30, 0x96
    vpternlogq zmm9, zmm25, zmm30, 0x96
    vpternlogq zmm1, zmm25, zmm30, 0x96
    vprolq zmm30, zmm28, 1
    vpternlogq zmm16, zmm26, zmm30, 0x96
    vpternlogq zmm13, zmm26, zmm30, 0x96
    vpternlogq zmm5, zmm26, zmm30, 0x96
    vpternlogq zmm2, zmm26, zmm30, 0x96
    vpternlogq zmm24, zmm26, zmm30, 0x96
    vprolq zmm30, zmm29, 1
    vpternlogq zmm14, zmm27, zmm30, 0x96
    vpternlogq zmm6, zmm27, zmm30, 0x96
    vpternlogq zmm3, zmm27, zmm30, 0x96
    vpternlogq zmm20, zmm27, zmm30, 0x96
    vpternlogq zmm17, zmm27, zmm30, 0x96
    vprolq zmm30, zmm25, 1
    vpternlogq zmm7, zmm28, zmm30, 0x96
    vpternlogq zmm4, zmm28, zmm30, 0x96
    vpternlogq zmm21, zmm28, zmm30, 0x96
    vpternlogq zmm18, zmm28, zmm30, 0x96
    vpternlogq zmm10, zmm28, zmm30, 0x96
    vprolq zmm23, zmm23, 1
    vprolq zmm16, zmm16, 62
    vprolq zmm14, zmm14, 28
    vprolq zmm7, zmm7, 27
    vprolq zmm22, zmm22, 36
    vprolq zmm15, zmm15, 44
    vprolq zmm13, zmm13, 6
    vprolq zmm6, zmm6, 55
    vprolq zmm4, zmm4, 20
    vprolq zmm19, zmm19, 3
    vprolq zmm12, zmm12, 10
    vprolq zmm5, zmm5, 43
    vprolq zmm3, zmm3, 25
    vprolq zmm21, zmm21, 39
    vprolq zmm11, zmm11, 41
    vprolq zmm9, zmm9, 45
    vprolq zmm2, zmm2, 15
    vprolq zmm20, zmm20, 21
    vprolq zmm18, zmm18, 8
    vprolq zmm8, zmm8, 18
    vprolq zmm1, zmm1, 2
    vprolq zmm24, zmm24, 61
    vprolq zmm17, zmm17, 56
    vprolq zmm10, zmm10, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm15
    vpternlogq zmm0, zmm15, zmm5, 0xd2
    vpternlogq zmm15, zmm5, zmm20, 0xd2
    vpternlogq zmm5, zmm20, zmm10, 0xd2
    vpternlogq zmm20, zmm10, zmm30, 0xd2
    vpternlogq zmm10, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm14
    vmovdqa64 zmm31, zmm4
    vpternlogq zmm14, zmm4, zmm19, 0xd2
    vpternlogq zmm4, zmm19, zmm9, 0xd2
    vpternlogq zmm19, zmm9, zmm24, 0xd2
    vpternlogq zmm9, zmm24, zmm30, 0xd2
    vpternlogq zmm24, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm23
    vmovdqa64 zmm31, zmm13
    vpternlogq zmm23, zmm13, zmm3, 0xd2
    vpternlogq zmm13, zmm3, zmm18, 0xd2
    vpternlogq zmm3, zmm18, zmm8, 0xd2
    vpternlogq zmm18, zmm8, zmm30, 0xd2
    vpternlogq zmm8, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm7
    vmovdqa64 zmm31, zmm22
    vpternlogq zmm7, zmm22, zmm12, 0xd2
    vpternlogq zmm22, zmm12, zmm2, 0xd2
    vpternlogq zmm12, zmm2, zmm17, 0xd2
    vpternlogq zmm2, zmm17, zmm30, 0xd2
    vpternlogq zmm17, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm16
    vmovdqa64 zmm31, zmm6
    vpternlogq zmm16, zmm6, zmm21, 0xd2
    vpternlogq zmm6, zmm21, zmm11, 0xd2
    vpternlogq zmm21, zmm11, zmm1, 0xd2
    vpternlogq zmm11, zmm1, zmm30, 0xd2
    vpternlogq zmm1, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 80]{{1to8}}
    vpxorq zmm25, zmm0, zmm14
    vpxorq zmm26, zmm15, zmm4
    vpxorq zmm27, zmm5, zmm19
    vpxorq zmm28, zmm20, zmm9
    vpxorq zmm29, zmm10, zmm24
    vpternlogq zmm25, zmm23, zmm7, 0x96
    vpternlogq zmm26, zmm13, zmm22, 0x96
    vpternlogq zmm27, zmm3, zmm12, 0x96
    vpternlogq zmm28, zmm18, zmm2, 0x96
    vpternlogq zmm29, zmm8, zmm17, 0x96
    vpxorq zmm25, zmm25, zmm16
    vpxorq zmm26, zmm26, zmm6
    vpxorq zmm27, zmm27, zmm21
    vpxorq zmm28, zmm28, zmm11
    vpxorq zmm29, zmm29, zmm1
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm14, zmm29, zmm30, 0x96
    vpternlogq zmm23, zmm29, zmm30, 0x96
    vpternlogq zmm7, zmm29, zmm30, 0x96
    vpternlogq zmm16, zmm29, zmm30, 0x96
    vprolq zmm30, zmm27, 1
    vpternlogq zmm15, zmm25, zmm30, 0x96
    vpternlogq zmm4, zmm25, zmm30, 0x96
    vpternlogq zmm13, zmm25, zmm30, 0x96
    vpternlogq zmm22, zmm25, zmm30, 0x96
    vpternlogq zmm6, zmm25, zmm30, 0x96
    vprolq zmm30, zmm28, 1
    vpternlogq zmm5, zmm26, zmm30, 0x96
    vpternlogq zmm19, zmm26, zmm30, 0x96
    vpternlogq zmm3, zmm26, zmm30, 0x96
    vpternlogq zmm12, zmm26, zmm30, 0x96
    vpternlogq zmm21, zmm26, zmm30, 0x96
    vprolq zmm30, zmm29, 1
    vpternlogq zmm20, zmm27, zmm30, 0x96
    vpternlogq zmm9, zmm27, zmm30, 0x96
    vpternlogq zmm18, zmm27, zmm30, 0x96
    vpternlogq zmm2, zmm27, zmm30, 0x96
    vpternlogq zmm11, zmm27, zmm30, 0x96
    vprolq zmm30, zmm25, 1
    vpternlogq zmm10, zmm28, zmm30, 0x96
    vpternlogq zmm24, zmm28, zmm30, 0x96
    vpternlogq zmm8, zmm28, zmm30, 0x96
    vpternlogq zmm17, zmm28, zmm30, 0x96
    vpternlogq zmm1, zmm28, zmm30, 0x96
    vprolq zmm15, zmm15, 1
    vprolq zmm5, zmm5, 62
    vprolq zmm20, zmm20, 28
    vprolq zmm10, zmm10, 27
    vprolq zmm14, zmm14, 36
    vprolq zmm4, zmm4, 44
    vprolq zmm19, zmm19, 6
    vprolq zmm9, zmm9, 55
    vprolq zmm24, zmm24, 20
    vprolq zmm23, zmm23, 3
    vprolq zmm13, zmm13, 10
    vprolq zmm3, zmm3, 43
    vprolq zmm18, zmm18, 25
    vprolq zmm8, zmm8, 39
    vprolq zmm7, zmm7, 41
    vprolq zmm22, zmm22, 45
    vprolq zmm12, zmm12, 15
    vprolq zmm2, zmm2, 21
    vprolq zmm17, zmm17, 8
    vprolq zmm16, zmm16, 18
    vprolq zmm6, zmm6, 2
    vprolq zmm21, zmm21, 61
    vprolq zmm11, zmm11, 56
    vprolq zmm1, zmm1, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm4
    vpternlogq zmm0, zmm4, zmm3, 0xd2
    vpternlogq zmm4, zmm3, zmm2, 0xd2
    vpternlogq zmm3, zmm2, zmm1, 0xd2
    vpternlogq zmm2, zmm1, zmm30, 0xd2
    vpternlogq zmm1, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm20
    vmovdqa64 zmm31, zmm24
    vpternlogq zmm20, zmm24, zmm23, 0xd2
    vpternlogq zmm24, zmm23, zmm22, 0xd2
    vpternlogq zmm23, zmm22, zmm21, 0xd2
    vpternlogq zmm22, zmm21, zmm30, 0xd2
    vpternlogq zmm21, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm15
    vmovdqa64 zmm31, zmm19
    vpternlogq zmm15, zmm19, zmm18, 0xd2
    vpternlogq zmm19, zmm18, zmm17, 0xd2
    vpternlogq zmm18, zmm17, zmm16, 0xd2
    vpternlogq zmm17, zmm16, zmm30, 0xd2
    vpternlogq zmm16, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm10
    vmovdqa64 zmm31, zmm14
    vpternlogq zmm10, zmm14, zmm13, 0xd2
    vpternlogq zmm14, zmm13, zmm12, 0xd2
    vpternlogq zmm13, zmm12, zmm11, 0xd2
    vpternlogq zmm12, zmm11, zmm30, 0xd2
    vpternlogq zmm11, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm5
    vmovdqa64 zmm31, zmm9
    vpternlogq zmm5, zmm9, zmm8, 0xd2
    vpternlogq zmm9, zmm8, zmm7, 0xd2
    vpternlogq zmm8, zmm7, zmm6, 0xd2
    vpternlogq zmm7, zmm6, zmm30, 0xd2
    vpternlogq zmm6, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 88]{{1to8}}
    vpxorq zmm25, zmm0, zmm20
    vpxorq zmm26, zmm4, zmm24
    vpxorq zmm27, zmm3, zmm23
    vpxorq zmm28, zmm2, zmm22
    vpxorq zmm29, zmm1, zmm21
    vpternlogq zmm25, zmm15, zmm10, 0x96
    vpternlogq zmm26, zmm19, zmm14, 0x96
    vpternlogq zmm27, zmm18, zmm13, 0x96
    vpternlogq zmm28, zmm17, zmm12, 0x96
    vpternlogq zmm29, zmm16, zmm11, 0x96
    vpxorq zmm25, zmm25, zmm5
    vpxorq zmm26, zmm26, zmm9
    vpxorq zmm27, zmm27, zmm8
    vpxorq zmm28, zmm28, zmm7
    vpxorq zmm29, zmm29, zmm6
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm20, zmm29, zmm30, 0x96
    vpternlogq zmm15, zmm29, zmm30, 0x96
    vpternlogq zmm10, zmm29, zmm30, 0x96
    vpternlogq zmm5, zmm29, zmm30, 0x96
    vprolq zmm30, zmm27, 1
    vpternlogq zmm4, zmm25, zmm30, 0x96
    vpternlogq zmm24, zmm25, zmm30, 0x96
    vpternlogq zmm19, zmm25, zmm30, 0x96
    vpternlogq zmm14, zmm25, zmm30, 0x96
    vpternlogq zmm9, zmm25, zmm30, 0x96
    vprolq zmm30, zmm28, 1
    vpternlogq zmm3, zmm26, zmm30, 0x96
    vpternlogq zmm23, zmm26, zmm30, 0x96
    vpternlogq zmm18, zmm26, zmm30, 0x96
    vpternlogq zmm13, zmm26, zmm30, 0x96
    vpternlogq zmm8, zmm26, zmm30, 0x96
    vprolq zmm30, zmm29, 1
    vpternlogq zmm2, zmm27, zmm30, 0x96
    vpternlogq zmm22, zmm27, zmm30, 0x96
    vpternlogq zmm17, zmm27, zmm30, 0x96
    vpternlogq zmm12, zmm27, zmm30, 0x96
    vpternlogq zmm7, zmm27, zmm30, 0x96
    vprolq zmm30, zmm25, 1
    vpternlogq zmm1, zmm28, zmm30, 0x96
    vpternlogq zmm21, zmm28, zmm30, 0x96
    vpternlogq zmm16, zmm28, zmm30, 0x96
    vpternlogq zmm11, zmm28, zmm30, 0x96
    vpternlogq zmm6, zmm28, zmm30, 0x96
    vprolq zmm4, zmm4, 1
    vprolq zmm3, zmm3, 62
    vprolq zmm2, zmm2, 28
    vprolq zmm1, zmm1, 27
    vprolq zmm20, zmm20, 36
    vprolq zmm24, zmm24, 44
    vprolq zmm23, zmm23, 6
    vprolq zmm22, zmm22, 55
    vprolq zmm21, zmm21, 20
    vprolq zmm15, zmm15, 3
    vprolq zmm19, zmm19, 10
    vprolq zmm18, zmm18, 43
    vprolq zmm17, zmm17, 25
    vprolq zmm16, zmm16, 39
    vprolq zmm10, zmm10, 41
    vprolq zmm14, zmm14, 45
    vprolq zmm13, zmm13, 15
    vprolq zmm12, zmm12, 21
    vprolq zmm11, zmm11, 8
    vprolq zmm5, zmm5, 18
    vprolq zmm9, zmm9, 2
    vprolq zmm8, zmm8, 61
    vprolq zmm7, zmm7, 56
    vprolq zmm6, zmm6, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm24
    vpternlogq zmm0, zmm24, zmm18, 0xd2
    vpternlogq zmm24, zmm18, zmm12, 0xd2
    vpternlogq zmm18, zmm12, zmm6, 0xd2
    vpternlogq zmm12, zmm6, zmm30, 0xd2
    vpternlogq zmm6, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm2
    vmovdqa64 zmm31, zmm21
    vpternlogq zmm2, zmm21, zmm15, 0xd2
    vpternlogq zmm21, zmm15, zmm14, 0xd2
    vpternlogq zmm15, zmm14, zmm8, 0xd2
    vpternlogq zmm14, zmm8, zmm30, 0xd2
    vpternlogq zmm8, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm4
    vmovdqa64 zmm31, zmm23
    vpternlogq zmm4, zmm23, zmm17, 0xd2
    vpternlogq zmm23, zmm17, zmm11, 0xd2
    vpternlogq zmm17, zmm11, zmm5, 0xd2
    vpternlogq zmm11, zmm5, zmm30, 0xd2
    vpternlogq zmm5, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm1
    vmovdqa64 zmm31, zmm20
    vpternlogq zmm1, zmm20, zmm19, 0xd2
    vpternlogq zmm20, zmm19, zmm13, 0xd2
    vpternlogq zmm19, zmm13, zmm7, 0xd2
    vpternlogq zmm13, zmm7, zmm30, 0xd2
    vpternlogq zmm7, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm3
    vmovdqa64 zmm31, zmm22
    vpternlogq zmm3, zmm22, zmm16, 0xd2
    vpternlogq zmm22, zmm16, zmm10, 0xd2
    vpternlogq zmm16, zmm10, zmm9, 0xd2
    vpternlogq zmm10, zmm9, zmm30, 0xd2
    vpternlogq zmm9, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 96]{{1to8}}
    vpxorq zmm25, zmm0, zmm2
    vpxorq zmm26, zmm24, zmm21
    vpxorq zmm27, zmm18, zmm15
    vpxorq zmm28, zmm12, zmm14
    vpxorq zmm29, zmm6, zmm8
    vpternlogq zmm25, zmm4, zmm1, 0x96
    vpternlogq zmm26, zmm23, zmm20, 0x96
    vpternlogq zmm27, zmm17, zmm19, 0x96
    vpternlogq zmm28, zmm11, zmm13, 0x96
    vpternlogq zmm29, zmm5, zmm7, 0x96
    vpxorq zmm25, zmm25, zmm3
    vpxorq zmm26, zmm26, zmm22
    vpxorq zmm27, zmm27, zmm16
    vpxorq zmm28, zmm28, zmm10
    vpxorq zmm29, zmm29, zmm9
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm2, zmm29, zmm30, 0x96
    vpternlogq zmm4, zmm29, zmm30, 0x96
    vpternlogq zmm1, zmm29, zmm30, 0x96
    vpternlogq zmm3, zmm29, zmm30, 0x96
    vprolq zmm30, zmm27, 1
    vpternlogq zmm24, zmm25, zmm30, 0x96
    vpternlogq zmm21, zmm25, zmm30, 0x96
    vpternlogq zmm23, zmm25, zmm30, 0x96
    vpternlogq zmm20, zmm25, zmm30, 0x96
    vpternlogq zmm22, zmm25, zmm30, 0x96
    vprolq zmm30, zmm28, 1
    vpternlogq zmm18, zmm26, zmm30, 0x96
    vpternlogq zmm15, zmm26, zmm30, 0x96
    vpternlogq zmm17, zmm26, zmm30, 0x96
    vpternlogq zmm19, zmm26, zmm30, 0x96
    vpternlogq zmm16, zmm26, zmm30, 0x96
    vprolq zmm30, zmm29, 1
    vpternlogq zmm12, zmm27, zmm30, 0x96
    vpternlogq zmm14, zmm27, zmm30, 0x96
    vpternlogq zmm11, zmm27, zmm30, 0x96
    vpternlogq zmm13, zmm27, zmm30, 0x96
    vpternlogq zmm10, zmm27, zmm30, 0x96
    vprolq zmm30, zmm25, 1
    vpternlogq zmm6, zmm28, zmm30, 0x96
    vpternlogq zmm8, zmm28, zmm30, 0x96
    vpternlogq zmm5, zmm28, zmm30, 0x96
    vpternlogq zmm7, zmm28, zmm30, 0x96
    vpternlogq zmm9, zmm28, zmm30, 0x96
    vprolq zmm24, zmm24, 1
    vprolq zmm18, zmm18, 62
    vprolq zmm12, zmm12, 28
    vprolq zmm6, zmm6, 27
    vprolq zmm2, zmm2, 36
    vprolq zmm21, zmm21, 44
    vprolq zmm15, zmm15, 6
    vprolq zmm14, zmm14, 55
    vprolq zmm8, zmm8, 20
    vprolq zmm4, zmm4, 3
    vprolq zmm23, zmm23, 10
    vprolq zmm17, zmm17, 43
    vprolq zmm11, zmm11, 25
    vprolq zmm5, zmm5, 39
    vprolq zmm1, zmm1, 41
    vprolq zmm20, zmm20, 45
    vprolq zmm19, zmm19, 15
    vprolq zmm13, zmm13, 21
    vprolq zmm7, zmm7, 8
    vprolq zmm3, zmm3, 18
    vprolq zmm22, zmm22, 2
    vprolq zmm16, zmm16, 61
    vprolq zmm10, zmm10, 56
    vprolq zmm9, zmm9, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm21
    vpternlogq zmm0, zmm21, zmm17, 0xd2
    vpternlogq zmm21, zmm17, zmm13, 0xd2
    vpternlogq zmm17, zmm13, zmm9, 0xd2
    vpternlogq zmm13, zmm9, zmm30, 0xd2
    vpternlogq zmm9, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm12
    vmovdqa64 zmm31, zmm8
    vpternlogq zmm12, zmm8, zmm4, 0xd2
    vpternlogq zmm8, zmm4, zmm20, 0xd2
    vpternlogq zmm4, zmm20, zmm16, 0xd2
    vpternlogq zmm20, zmm16, zmm30, 0xd2
    vpternlogq zmm16, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm24
    vmovdqa64 zmm31, zmm15
    vpternlogq zmm24, zmm15, zmm11, 0xd2
    vpternlogq zmm15, zmm11, zmm7, 0xd2
    vpternlogq zmm11, zmm7, zmm3, 0xd2
    vpternlogq zmm7, zmm3, zmm30, 0xd2
    vpternlogq zmm3, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm6
    vmovdqa64 zmm31, zmm2
    vpternlogq zmm6, zmm2, zmm23, 0xd2
    vpternlogq zmm2, zmm23, zmm19, 0xd2
    vpternlogq zmm23, zmm19, zmm10, 0xd2
    vpternlogq zmm19, zmm10, zmm30, 0xd2
    vpternlogq zmm10, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm18
    vmovdqa64 zmm31, zmm14
    vpternlogq zmm18, zmm14, zmm5, 0xd2
    vpternlogq zmm14, zmm5, zmm1, 0xd2
    vpternlogq zmm5, zmm1, zmm22, 0xd2
    vpternlogq zmm1, zmm22, zmm30, 0xd2
    vpternlogq zmm22, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 104]{{1to8}}
    vpxorq zmm25, zmm0, zmm12
    vpxorq zmm26, zmm21, zmm8
    vpxorq zmm27, zmm17, zmm4
    vpxorq zmm28, zmm13, zmm20
    vpxorq zmm29, zmm9, zmm16
    vpternlogq zmm25, zmm24, zmm6, 0x96
    vpternlogq zmm26, zmm15, zmm2, 0x96
    vpternlogq zmm27, zmm11, zmm23, 0x96
    vpternlogq zmm28, zmm7, zmm19, 0x96
    vpternlogq zmm29, zmm3, zmm10, 0x96
    vpxorq zmm25, zmm25, zmm18
    vpxorq zmm26, zmm26, zmm14
    vpxorq zmm27, zmm27, zmm5
    vpxorq zmm28, zmm28, zmm1
    vpxorq zmm29, zmm29, zmm22
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm12, zmm29, zmm30, 0x96
    vpternlogq zmm24, zmm29, zmm30, 0x96
    vpternlogq zmm6, zmm29, zmm30, 0x96
    vpternlogq zmm18, zmm29, zmm30, 0x96
    vprolq zmm30, zmm27, 1
    vpternlogq zmm21, zmm25, zmm30, 0x96
    vpternlogq zmm8, zmm25, zmm30, 0x96
    vpternlogq zmm15, zmm25, zmm30, 0x96
    vpternlogq zmm2, zmm25, zmm30, 0x96
    vpternlogq zmm14, zmm25, zmm30, 0x96
    vprolq zmm30, zmm28, 1
    vpternlogq zmm17, zmm26, zmm30, 0x96
    vpternlogq zmm4, zmm26, zmm30, 0x96
    vpternlogq zmm11, zmm26, zmm30, 0x96
    vpternlogq zmm23, zmm26, zmm30, 0x96
    vpternlogq zmm5, zmm26, zmm30, 0x96
    vprolq zmm30, zmm29, 1
    vpternlogq zmm13, zmm27, zmm30, 0x96
    vpternlogq zmm20, zmm27, zmm30, 0x96
    vpternlogq zmm7, zmm27, zmm30, 0x96
    vpternlogq zmm19, zmm27, zmm30, 0x96
    vpternlogq zmm1, zmm27, zmm30, 0x96
    vprolq zmm30, zmm25, 1
    vpternlogq zmm9, zmm28, zmm30, 0x96
    vpternlogq zmm16, zmm28, zmm30, 0x96
    vpternlogq zmm3, zmm28, zmm30, 0x96
    vpternlogq zmm10, zmm28, zmm30, 0x96
    vpternlogq zmm22, zmm28, zmm30, 0x96
    vprolq zmm21, zmm21, 1
    vprolq zmm17, zmm17, 62
    vprolq zmm13, zmm13, 28
    vprolq zmm9, zmm9, 27
    vprolq zmm12, zmm12, 36
    vprolq zmm8, zmm8, 44
    vprolq zmm4, zmm4, 6
    vprolq zmm20, zmm20, 55
    vprolq zmm16, zmm16, 20
    vprolq zmm24, zmm24, 3
    vprolq zmm15, zmm15, 10
    vprolq zmm11, zmm11, 43
    vprolq zmm7, zmm7, 25
    vprolq zmm3, zmm3, 39
    vprolq zmm6, zmm6, 41
    vprolq zmm2, zmm2, 45
    vprolq zmm23, zmm23, 15
    vprolq zmm19, zmm19, 21
    vprolq zmm10, zmm10, 8
    vprolq zmm18, zmm18, 18
    vprolq zmm14, zmm14, 2
    vprolq zmm5, zmm5, 61
    vprolq zmm1, zmm1, 56
    vprolq zmm22, zmm22, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm8
    vpternlogq zmm0, zmm8, zmm11, 0xd2
    vpternlogq zmm8, zmm11, zmm19, 0xd2
    vpternlogq zmm11, zmm19, zmm22, 0xd2
    vpternlogq zmm19, zmm22, zmm30, 0xd2
    vpternlogq zmm22, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm13
    vmovdqa64 zmm31, zmm16
    vpternlogq zmm13, zmm16, zmm24, 0xd2
    vpternlogq zmm16, zmm24, zmm2, 0xd2
    vpternlogq zmm24, zmm2, zmm5, 0xd2
    vpternlogq zmm2, zmm5, zmm30, 0xd2
    vpternlogq zmm5, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm21
    vmovdqa64 zmm31, zmm4
    vpternlogq zmm21, zmm4, zmm7, 0xd2
    vpternlogq zmm4, zmm7, zmm10, 0xd2
    vpternlogq zmm7, zmm10, zmm18, 0xd2
    vpternlogq zmm10, zmm18, zmm30, 0xd2
    vpternlogq zmm18, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm9
    vmovdqa64 zmm31, zmm12
    vpternlogq zmm9, zmm12, zmm15, 0xd2
    vpternlogq zmm12, zmm15, zmm23, 0xd2
    vpternlogq zmm15, zmm23, zmm1, 0xd2
    vpternlogq zmm23, zmm1, zmm30, 0xd2
    vpternlogq zmm1, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm17
    vmovdqa64 zmm31, zmm20
    vpternlogq zmm17, zmm20, zmm3, 0xd2
    vpternlogq zmm20, zmm3, zmm6, 0xd2
    vpternlogq zmm3, zmm6, zmm14, 0xd2
    vpternlogq zmm6, zmm14, zmm30, 0xd2
    vpternlogq zmm14, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 112]{{1to8}}
    vpxorq zmm25, zmm0, zmm13
    vpxorq zmm26, zmm8, zmm16
    vpxorq zmm27, zmm11, zmm24
    vpxorq zmm28, zmm19, zmm2
    vpxorq zmm29, zmm22, zmm5
    vpternlogq zmm25, zmm21, zmm9, 0x96
    vpternlogq zmm26, zmm4, zmm12, 0x96
    vpternlogq zmm27, zmm7, zmm15, 0x96
    vpternlogq zmm28, zmm10, zmm23, 0x96
    vpternlogq zmm29, zmm18, zmm1, 0x96
    vpxorq zmm25, zmm25, zmm17
    vpxorq zmm26, zmm26, zmm20
    vpxorq zmm27, zmm27, zmm3
    vpxorq zmm28, zmm28, zmm6
    vpxorq zmm29, zmm29, zmm14
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm13, zmm29, zmm30, 0x96
    vpternlogq zmm21, zmm29, zmm30, 0x96
    vpternlogq zmm9, zmm29, zmm30, 0x96
    vpternlogq zmm17, zmm29, zmm30, 0x96
    vprolq zmm30, zmm27, 1
    vpternlogq zmm8, zmm25, zmm30, 0x96
    vpternlogq zmm16, zmm25, zmm30, 0x96
    vpternlogq zmm4, zmm25, zmm30, 0x96
    vpternlogq zmm12, zmm25, zmm30, 0x96
    vpternlogq zmm20, zmm25, zmm30, 0x96
    vprolq zmm30, zmm28, 1
    vpternlogq zmm11, zmm26, zmm30, 0x96
    vpternlogq zmm24, zmm26, zmm30, 0x96
    vpternlogq zmm7, zmm26, zmm30, 0x96
    vpternlogq zmm15, zmm26, zmm30, 0x96
    vpternlogq zmm3, zmm26, zmm30, 0x96
    vprolq zmm30, zmm29, 1
    vpternlogq zmm19, zmm27, zmm30, 0x96
    vpternlogq zmm2, zmm27, zmm30, 0x96
    vpternlogq zmm10, zmm27, zmm30, 0x96
    vpternlogq zmm23, zmm27, zmm30, 0x96
    vpternlogq zmm6, zmm27, zmm30, 0x96
    vprolq zmm30, zmm25, 1
    vpternlogq zmm22, zmm28, zmm30, 0x96
    vpternlogq zmm5, zmm28, zmm30, 0x96
    vpternlogq zmm18, zmm28, zmm30, 0x96
    vpternlogq zmm1, zmm28, zmm30, 0x96
    vpternlogq zmm14, zmm28, zmm30, 0x96
    vprolq zmm8, zmm8, 1
    vprolq zmm11, zmm11, 62
    vprolq zmm19, zmm19, 28
    vprolq zmm22, zmm22, 27
    vprolq zmm13, zmm13, 36
    vprolq zmm16, zmm16, 44
    vprolq zmm24, zmm24, 6
    vprolq zmm2, zmm2, 55
    vprolq zmm5, zmm5, 20
    vprolq zmm21, zmm21, 3
    vprolq zmm4, zmm4, 10
    vprolq zmm7, zmm7, 43
    vprolq zmm10, zmm10, 25
    vprolq zmm18, zmm18, 39
    vprolq zmm9, zmm9, 41
    vprolq zmm12, zmm12, 45
    vprolq zmm15, zmm15, 15
    vprolq zmm23, zmm23, 21
    vprolq zmm1, zmm1, 8
    vprolq zmm17, zmm17, 18
    vprolq zmm20, zmm20, 2
    vprolq zmm3, zmm3, 61
    vprolq zmm6, zmm6, 56
    vprolq zmm14, zmm14, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm16
    vpternlogq zmm0, zmm16, zmm7, 0xd2
    vpternlogq zmm16, zmm7, zmm23, 0xd2
    vpternlogq zmm7, zmm23, zmm14, 0xd2
    vpternlogq zmm23, zmm14, zmm30, 0xd2
    vpternlogq zmm14, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm19
    vmovdqa64 zmm31, zmm5
    vpternlogq zmm19, zmm5, zmm21, 0xd2
    vpternlogq zmm5, zmm21, zmm12, 0xd2
    vpternlogq zmm21, zmm12, zmm3, 0xd2
    vpternlogq zmm12, zmm3, zmm30, 0xd2
    vpternlogq zmm3, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm8
    vmovdqa64 zmm31, zmm24
    vpternlogq zmm8, zmm24, zmm10, 0xd2
    vpternlogq zmm24, zmm10, zmm1, 0xd2
    vpternlogq zmm10, zmm1, zmm17, 0xd2
    vpternlogq zmm1, zmm17, zmm30, 0xd2
    vpternlogq zmm17, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm22
    vmovdqa64 zmm31, zmm13
    vpternlogq zmm22, zmm13, zmm4, 0xd2
    vpternlogq zmm13, zmm4, zmm15, 0xd2
    vpternlogq zmm4, zmm15, zmm6, 0xd2
    vpternlogq zmm15, zmm6, zmm30, 0xd2
    vpternlogq zmm6, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm11
    vmovdqa64 zmm31, zmm2
    vpternlogq zmm11, zmm2, zmm18, 0xd2
    vpternlogq zmm2, zmm18, zmm9, 0xd2
    vpternlogq zmm18, zmm9, zmm20, 0xd2
    vpternlogq zmm9, zmm20, zmm30, 0xd2
    vpternlogq zmm20, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 120]{{1to8}}
    vpxorq zmm25, zmm0, zmm19
    vpxorq zmm26, zmm16, zmm5
    vpxorq zmm27, zmm7, zmm21
    vpxorq zmm28, zmm23, zmm12
    vpxorq zmm29, zmm14, zmm3
    vpternlogq zmm25, zmm8, zmm22, 0x96
    vpternlogq zmm26, zmm24, zmm13, 0x96
    vpternlogq zmm27, zmm10, zmm4, 0x96
    vpternlogq zmm28, zmm1, zmm15, 0x96
    vpternlogq zmm29, zmm17, zmm6, 0x96
    vpxorq zmm25, zmm25, zmm11
    vpxorq zmm26, zmm26, zmm2
    vpxorq zmm27, zmm27, zmm18
    vpxorq zmm28, zmm28, zmm9
    vpxorq zmm29, zmm29, zmm20
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm19, zmm29, zmm30, 0x96
    vpternlogq zmm8, zmm29, zmm30, 0x96
    vpternlogq zmm22, zmm29, zmm30, 0x96
    vpternlogq zmm11, zmm29, zmm30, 0x96
    vprolq zmm30, zmm27, 1
    vpternlogq zmm16, zmm25, zmm30, 0x96
    vpternlogq zmm5, zmm25, zmm30, 0x96
    vpternlogq zmm24, zmm25, zmm30, 0x96
    vpternlogq zmm13, zmm25, zmm30, 0x96
    vpternlogq zmm2, zmm25, zmm30, 0x96
    vprolq zmm30, zmm28, 1
    vpternlogq zmm7, zmm26, zmm30, 0x96
    vpternlogq zmm21, zmm26, zmm30, 0x96
    vpternlogq zmm10, zmm26, zmm30, 0x96
    vpternlogq zmm4, zmm26, zmm30, 0x96
    vpternlogq zmm18, zmm26, zmm30, 0x96
    vprolq zmm30, zmm29, 1
    vpternlogq zmm23, zmm27, zmm30, 0x96
    vpternlogq zmm12, zmm27, zmm30, 0x96
    vpternlogq zmm1, zmm27, zmm30, 0x96
    vpternlogq zmm15, zmm27, zmm30, 0x96
    vpternlogq zmm9, zmm27, zmm30, 0x96
    vprolq zmm30, zmm25, 1
    vpternlogq zmm14, zmm28, zmm30, 0x96
    vpternlogq zmm3, zmm28, zmm30, 0x96
    vpternlogq zmm17, zmm28, zmm30, 0x96
    vpternlogq zmm6, zmm28, zmm30, 0x96
    vpternlogq zmm20, zmm28, zmm30, 0x96
    vprolq zmm16, zmm16, 1
    vprolq zmm7, zmm7, 62
    vprolq zmm23, zmm23, 28
    vprolq zmm14, zmm14, 27
    vprolq zmm19, zmm19, 36
    vprolq zmm5, zmm5, 44
    vprolq zmm21, zmm21, 6
    vprolq zmm12, zmm12, 55
    vprolq zmm3, zmm3, 20
    vprolq zmm8, zmm8, 3
    vprolq zmm24, zmm24, 10
    vprolq zmm10, zmm10, 43
    vprolq zmm1, zmm1, 25
    vprolq zmm17, zmm17, 39
    vprolq zmm22, zmm22, 41
    vprolq zmm13, zmm13, 45
    vprolq zmm4, zmm4, 15
    vprolq zmm15, zmm15, 21
    vprolq zmm6, zmm6, 8
    vprolq zmm11, zmm11, 18
    vprolq zmm2, zmm2, 2
    vprolq zmm18, zmm18, 61
    vprolq zmm9, zmm9, 56
    vprolq zmm20, zmm20, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm5
    vpternlogq zmm0, zmm5, zmm10, 0xd2
    vpternlogq zmm5, zmm10, zmm15, 0xd2
    vpternlogq zmm10, zmm15, zmm20, 0xd2
    vpternlogq zmm15, zmm20, zmm30, 0xd2
    vpternlogq zmm20, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm23
    vmovdqa64 zmm31, zmm3
    vpternlogq zmm23, zmm3, zmm8, 0xd2
    vpternlogq zmm3, zmm8, zmm13, 0xd2
    vpternlogq zmm8, zmm13, zmm18, 0xd2
    vpternlogq zmm13, zmm18, zmm30, 0xd2
    vpternlogq zmm18, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm16
    vmovdqa64 zmm31, zmm21
    vpternlogq zmm16, zmm21, zmm1, 0xd2
    vpternlogq zmm21, zmm1, zmm6, 0xd2
    vpternlogq zmm1, zmm6, zmm11, 0xd2
    vpternlogq zmm6, zmm11, zmm30, 0xd2
    vpternlogq zmm11, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm14
    vmovdqa64 zmm31, zmm19
    vpternlogq zmm14, zmm19, zmm24, 0xd2
    vpternlogq zmm19, zmm24, zmm4, 0xd2
    vpternlogq zmm24, zmm4, zmm9, 0xd2
    vpternlogq zmm4, zmm9, zmm30, 0xd2
    vpternlogq zmm9, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm7
    vmovdqa64 zmm31, zmm12
    vpternlogq zmm7, zmm12, zmm17, 0xd2
    vpternlogq zmm12, zmm17, zmm22, 0xd2
    vpternlogq zmm17, zmm22, zmm2, 0xd2
    vpternlogq zmm22, zmm2, zmm30, 0xd2
    vpternlogq zmm2, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 128]{{1to8}}
    vpxorq zmm25, zmm0, zmm23
    vpxorq zmm26, zmm5, zmm3
    vpxorq zmm27, zmm10, zmm8
    vpxorq zmm28, zmm15, zmm13
    vpxorq zmm29, zmm20, zmm18
    vpternlogq zmm25, zmm16, zmm14, 0x96
    vpternlogq zmm26, zmm21, zmm19, 0x96
    vpternlogq zmm27, zmm1, zmm24, 0x96
    vpternlogq zmm28, zmm6, zmm4, 0x96
    vpternlogq zmm29, zmm11, zmm9, 0x96
    vpxorq zmm25, zmm25, zmm7
    vpxorq zmm26, zmm26, zmm12
    vpxorq zmm27, zmm27, zmm17
    vpxorq zmm28, zmm28, zmm22
    vpxorq zmm29, zmm29, zmm2
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm23, zmm29, zmm30, 0x96
    vpternlogq zmm16, zmm29, zmm30, 0x96
    vpternlogq zmm14, zmm29, zmm30, 0x96
    vpternlogq zmm7, zmm29, zmm30, 0x96
    vprolq zmm30, zmm27, 1
    vpternlogq zmm5, zmm25, zmm30, 0x96
    vpternlogq zmm3, zmm25, zmm30, 0x96
    vpternlogq zmm21, zmm25, zmm30, 0x96
    vpternlogq zmm19, zmm25, zmm30, 0x96
    vpternlogq zmm12, zmm25, zmm30, 0x96
    vprolq zmm30, zmm28, 1
    vpternlogq zmm10, zmm26, zmm30, 0x96
    vpternlogq zmm8, zmm26, zmm30, 0x96
    vpternlogq zmm1, zmm26, zmm30, 0x96
    vpternlogq zmm24, zmm26, zmm30, 0x96
    vpternlogq zmm17, zmm26, zmm30, 0x96
    vprolq zmm30, zmm29, 1
    vpternlogq zmm15, zmm27, zmm30, 0x96
    vpternlogq zmm13, zmm27, zmm30, 0x96
    vpternlogq zmm6, zmm27, zmm30, 0x96
    vpternlogq zmm4, zmm27, zmm30, 0x96
    vpternlogq zmm22, zmm27, zmm30, 0x96
    vprolq zmm30, zmm25, 1
    vpternlogq zmm20, zmm28, zmm30, 0x96
    vpternlogq zmm18, zmm28, zmm30, 0x96
    vpternlogq zmm11, zmm28, zmm30, 0x96
    vpternlogq zmm9, zmm28, zmm30, 0x96
    vpternlogq zmm2, zmm28, zmm30, 0x96
    vprolq zmm5, zmm5, 1
    vprolq zmm10, zmm10, 62
    vprolq zmm15, zmm15, 28
    vprolq zmm20, zmm20, 27
    vprolq zmm23, zmm23, 36
    vprolq zmm3, zmm3, 44
    vprolq zmm8, zmm8, 6
    vprolq zmm13, zmm13, 55
    vprolq zmm18, zmm18, 20
    vprolq zmm16, zmm16, 3
    vprolq zmm21, zmm21, 10
    vprolq zmm1, zmm1, 43
    vprolq zmm6, zmm6, 25
    vprolq zmm11, zmm11, 39
    vprolq zmm14, zmm14, 41
    vprolq zmm19, zmm19, 45
    vprolq zmm24, zmm24, 15
    vprolq zmm4, zmm4, 21
    vprolq zmm9, zmm9, 8
    vprolq zmm7, zmm7, 18
    vprolq zmm12, zmm12, 2
    vprolq zmm17, zmm17, 61
    vprolq zmm22, zmm22, 56
    vprolq zmm2, zmm2, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm3
    vpternlogq zmm0, zmm3, zmm1, 0xd2
    vpternlogq zmm3, zmm1, zmm4, 0xd2
    vpternlogq zmm1, zmm4, zmm2, 0xd2
    vpternlogq zmm4, zmm2, zmm30, 0xd2
    vpternlogq zmm2, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm15
    vmovdqa64 zmm31, zmm18
    vpternlogq zmm15, zmm18, zmm16, 0xd2
    vpternlogq zmm18, zmm16, zmm19, 0xd2
    vpternlogq zmm16, zmm19, zmm17, 0xd2
    vpternlogq zmm19, zmm17, zmm30, 0xd2
    vpternlogq zmm17, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm5
    vmovdqa64 zmm31, zmm8
    vpternlogq zmm5, zmm8, zmm6, 0xd2
    vpternlogq zmm8, zmm6, zmm9, 0xd2
    vpternlogq zmm6, zmm9, zmm7, 0xd2
    vpternlogq zmm9, zmm7, zmm30, 0xd2
    vpternlogq zmm7, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm20
    vmovdqa64 zmm31, zmm23
    vpternlogq zmm20, zmm23, zmm21, 0xd2
    vpternlogq zmm23, zmm21, zmm24, 0xd2
    vpternlogq zmm21, zmm24, zmm22, 0xd2
    vpternlogq zmm24, zmm22, zmm30, 0xd2
    vpternlogq zmm22, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm10
    vmovdqa64 zmm31, zmm13
    vpternlogq zmm10, zmm13, zmm11, 0xd2
    vpternlogq zmm13, zmm11, zmm14, 0xd2
    vpternlogq zmm11, zmm14, zmm12, 0xd2
    vpternlogq zmm14, zmm12, zmm30, 0xd2
    vpternlogq zmm12, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 136]{{1to8}}
    vpxorq zmm25, zmm0, zmm15
    vpxorq zmm26, zmm3, zmm18
    vpxorq zmm27, zmm1, zmm16
    vpxorq zmm28, zmm4, zmm19
    vpxorq zmm29, zmm2, zmm17
    vpternlogq zmm25, zmm5, zmm20, 0x96
    vpternlogq zmm26, zmm8, zmm23, 0x96
    vpternlogq zmm27, zmm6, zmm21, 0x96
    vpternlogq zmm28, zmm9, zmm24, 0x96
    vpternlogq zmm29, zmm7, zmm22, 0x96
    vpxorq zmm25, zmm25, zmm10
    vpxorq zmm26, zmm26, zmm13
    vpxorq zmm27, zmm27, zmm11
    vpxorq zmm28, zmm28, zmm14
    vpxorq zmm29, zmm29, zmm12
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm15, zmm29, zmm30, 0x96
    vpternlogq zmm5, zmm29, zmm30, 0x96
    vpternlogq zmm20, zmm29, zmm30, 0x96
    vpternlogq zmm10, zmm29, zmm30, 0x96
    vprolq zmm30, zmm27, 1
    vpternlogq zmm3, zmm25, zmm30, 0x96
    vpternlogq zmm18, zmm25, zmm30, 0x96
    vpternlogq zmm8, zmm25, zmm30, 0x96
    vpternlogq zmm23, zmm25, zmm30, 0x96
    vpternlogq zmm13, zmm25, zmm30, 0x96
    vprolq zmm30, zmm28, 1
    vpternlogq zmm1, zmm26, zmm30, 0x96
    vpternlogq zmm16, zmm26, zmm30, 0x96
    vpternlogq zmm6, zmm26, zmm30, 0x96
    vpternlogq zmm21, zmm26, zmm30, 0x96
    vpternlogq zmm11, zmm26, zmm30, 0x96
    vprolq zmm30, zmm29, 1
    vpternlogq zmm4, zmm27, zmm30, 0x96
    vpternlogq zmm19, zmm27, zmm30, 0x96
    vpternlogq zmm9, zmm27, zmm30, 0x96
    vpternlogq zmm24, zmm27, zmm30, 0x96
    vpternlogq zmm14, zmm27, zmm30, 0x96
    vprolq zmm30, zmm25, 1
    vpternlogq zmm2, zmm28, zmm30, 0x96
    vpternlogq zmm17, zmm28, zmm30, 0x96
    vpternlogq zmm7, zmm28, zmm30, 0x96
    vpternlogq zmm22, zmm28, zmm30, 0x96
    vpternlogq zmm12, zmm28, zmm30, 0x96
    vprolq zmm3, zmm3, 1
    vprolq zmm1, zmm1, 62
    vprolq zmm4, zmm4, 28
    vprolq zmm2, zmm2, 27
    vprolq zmm15, zmm15, 36
    vprolq zmm18, zmm18, 44
    vprolq zmm16, zmm16, 6
    vprolq zmm19, zmm19, 55
    vprolq zmm17, zmm17, 20
    vprolq zmm5, zmm5, 3
    vprolq zmm8, zmm8, 10
    vprolq zmm6, zmm6, 43
    vprolq zmm9, zmm9, 25
    vprolq zmm7, zmm7, 39
    vprolq zmm20, zmm20, 41
    vprolq zmm23, zmm23, 45
    vprolq zmm21, zmm21, 15
    vprolq zmm24, zmm24, 21
    vprolq zmm22, zmm22, 8
    vprolq zmm10, zmm10, 18
    vprolq zmm13, zmm13, 2
    vprolq zmm11, zmm11, 61
    vprolq zmm14, zmm14, 56
    vprolq zmm12, zmm12, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm18
    vpternlogq zmm0, zmm18, zmm6, 0xd2
    vpternlogq zmm18, zmm6, zmm24, 0xd2
    vpternlogq zmm6, zmm24, zmm12, 0xd2
    vpternlogq zmm24, zmm12, zmm30, 0xd2
    vpternlogq zmm12, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm4
    vmovdqa64 zmm31, zmm17
    vpternlogq zmm4, zmm17, zmm5, 0xd2
    vpternlogq zmm17, zmm5, zmm23, 0xd2
    vpternlogq zmm5, zmm23, zmm11, 0xd2
    vpternlogq zmm23, zmm11, zmm30, 0xd2
    vpternlogq zmm11, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm3
    vmovdqa64 zmm31, zmm16
    vpternlogq zmm3, zmm16, zmm9, 0xd2
    vpternlogq zmm16, zmm9, zmm22, 0xd2
    vpternlogq zmm9, zmm22, zmm10, 0xd2
    vpternlogq zmm22, zmm10, zmm30, 0xd2
    vpternlogq zmm10, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm2
    vmovdqa64 zmm31, zmm15
    vpternlogq zmm2, zmm15, zmm8, 0xd2
    vpternlogq zmm15, zmm8, zmm21, 0xd2
    vpternlogq zmm8, zmm21, zmm14, 0xd2
    vpternlogq zmm21, zmm14, zmm30, 0xd2
    vpternlogq zmm14, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm1
    vmovdqa64 zmm31, zmm19
    vpternlogq zmm1, zmm19, zmm7, 0xd2
    vpternlogq zmm19, zmm7, zmm20, 0xd2
    vpternlogq zmm7, zmm20, zmm13, 0xd2
    vpternlogq zmm20, zmm13, zmm30, 0xd2
    vpternlogq zmm13, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 144]{{1to8}}
    vpxorq zmm25, zmm0, zmm4
    vpxorq zmm26, zmm18, zmm17
    vpxorq zmm27, zmm6, zmm5
    vpxorq zmm28, zmm24, zmm23
    vpxorq zmm29, zmm12, zmm11
    vpternlogq zmm25, zmm3, zmm2, 0x96
    vpternlogq zmm26, zmm16, zmm15, 0x96
    vpternlogq zmm27, zmm9, zmm8, 0x96
    vpternlogq zmm28, zmm22, zmm21, 0x96
    vpternlogq zmm29, zmm10, zmm14, 0x96
    vpxorq zmm25, zmm25, zmm1
    vpxorq zmm26, zmm26, zmm19
    vpxorq zmm27, zmm27, zmm7
    vpxorq zmm28, zmm28, zmm20
    vpxorq zmm29, zmm29, zmm13
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm4, zmm29, zmm30, 0x96
    vpternlogq zmm3, zmm29, zmm30, 0x96
    vpternlogq zmm2, zmm29, zmm30, 0x96
    vpternlogq zmm1, zmm29, zmm30, 0x96
    vprolq zmm30, zmm27, 1
    vpternlogq zmm18, zmm25, zmm30, 0x96
    vpternlogq zmm17, zmm25, zmm30, 0x96
    vpternlogq zmm16, zmm25, zmm30, 0x96
    vpternlogq zmm15, zmm25, zmm30, 0x96
    vpternlogq zmm19, zmm25, zmm30, 0x96
    vprolq zmm30, zmm28, 1
    vpternlogq zmm6, zmm26, zmm30, 0x96
    vpternlogq zmm5, zmm26, zmm30, 0x96
    vpternlogq zmm9, zmm26, zmm30, 0x96
    vpternlogq zmm8, zmm26, zmm30, 0x96
    vpternlogq zmm7, zmm26, zmm30, 0x96
    vprolq zmm30, zmm29, 1
    vpternlogq zmm24, zmm27, zmm30, 0x96
    vpternlogq zmm23, zmm27, zmm30, 0x96
    vpternlogq zmm22, zmm27, zmm30, 0x96
    vpternlogq zmm21, zmm27, zmm30, 0x96
    vpternlogq zmm20, zmm27, zmm30, 0x96
    vprolq zmm30, zmm25, 1
    vpternlogq zmm12, zmm28, zmm30, 0x96
    vpternlogq zmm11, zmm28, zmm30, 0x96
    vpternlogq zmm10, zmm28, zmm30, 0x96
    vpternlogq zmm14, zmm28, zmm30, 0x96
    vpternlogq zmm13, zmm28, zmm30, 0x96
    vprolq zmm18, zmm18, 1
    vprolq zmm6, zmm6, 62
    vprolq zmm24, zmm24, 28
    vprolq zmm12, zmm12, 27
    vprolq zmm4, zmm4, 36
    vprolq zmm17, zmm17, 44
    vprolq zmm5, zmm5, 6
    vprolq zmm23, zmm23, 55
    vprolq zmm11, zmm11, 20
    vprolq zmm3, zmm3, 3
    vprolq zmm16, zmm16, 10
    vprolq zmm9, zmm9, 43
    vprolq zmm22, zmm22, 25
    vprolq zmm10, zmm10, 39
    vprolq zmm2, zmm2, 41
    vprolq zmm15, zmm15, 45
    vprolq zmm8, zmm8, 15
    vprolq zmm21, zmm21, 21
    vprolq zmm14, zmm14, 8
    vprolq zmm1, zmm1, 18
    vprolq zmm19, zmm19, 2
    vprolq zmm7, zmm7, 61
    vprolq zmm20, zmm20, 56
    vprolq zmm13, zmm13, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm17
    vpternlogq zmm0, zmm17, zmm9, 0xd2
    vpternlogq zmm17, zmm9, zmm21, 0xd2
    vpternlogq zmm9, zmm21, zmm13, 0xd2
    vpternlogq zmm21, zmm13, zmm30, 0xd2
    vpternlogq zmm13, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm24
    vmovdqa64 zmm31, zmm11
    vpternlogq zmm24, zmm11, zmm3, 0xd2
    vpternlogq zmm11, zmm3, zmm15, 0xd2
    vpternlogq zmm3, zmm15, zmm7, 0xd2
    vpternlogq zmm15, zmm7, zmm30, 0xd2
    vpternlogq zmm7, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm18
    vmovdqa64 zmm31, zmm5
    vpternlogq zmm18, zmm5, zmm22, 0xd2
    vpternlogq zmm5, zmm22, zmm14, 0xd2
    vpternlogq zmm22, zmm14, zmm1, 0xd2
    vpternlogq zmm14, zmm1, zmm30, 0xd2
    vpternlogq zmm1, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm12
    vmovdqa64 zmm31, zmm4
    vpternlogq zmm12, zmm4, zmm16, 0xd2
    vpternlogq zmm4, zmm16, zmm8, 0xd2
    vpternlogq zmm16, zmm8, zmm20, 0xd2
    vpternlogq zmm8, zmm20, zmm30, 0xd2
    vpternlogq zmm20, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm6
    vmovdqa64 zmm31, zmm23
    vpternlogq zmm6, zmm23, zmm10, 0xd2
    vpternlogq zmm23, zmm10, zmm2, 0xd2
    vpternlogq zmm10, zmm2, zmm19, 0xd2
    vpternlogq zmm2, zmm19, zmm30, 0xd2
    vpternlogq zmm19, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 152]{{1to8}}
    vpxorq zmm25, zmm0, zmm24
    vpxorq zmm26, zmm17, zmm11
    vpxorq zmm27, zmm9, zmm3
    vpxorq zmm28, zmm21, zmm15
    vpxorq zmm29, zmm13, zmm7
    vpternlogq zmm25, zmm18, zmm12, 0x96
    vpternlogq zmm26, zmm5, zmm4, 0x96
    vpternlogq zmm27, zmm22, zmm16, 0x96
    vpternlogq zmm28, zmm14, zmm8, 0x96
    vpternlogq zmm29, zmm1, zmm20, 0x96
    vpxorq zmm25, zmm25, zmm6
    vpxorq zmm26, zmm26, zmm23
    vpxorq zmm27, zmm27, zmm10
    vpxorq zmm28, zmm28, zmm2
    vpxorq zmm29, zmm29, zmm19
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm24, zmm29, zmm30, 0x96
    vpternlogq zmm18, zmm29, zmm30, 0x96
    vpternlogq zmm12, zmm29, zmm30, 0x96
    vpternlogq zmm6, zmm29, zmm30, 0x96
    vprolq zmm30, zmm27, 1
    vpternlogq zmm17, zmm25, zmm30, 0x96
    vpternlogq zmm11, zmm25, zmm30, 0x96
    vpternlogq zmm5, zmm25, zmm30, 0x96
    vpternlogq zmm4, zmm25, zmm30, 0x96
    vpternlogq zmm23, zmm25, zmm30, 0x96
    vprolq zmm30, zmm28, 1
    vpternlogq zmm9, zmm26, zmm30, 0x96
    vpternlogq zmm3, zmm26, zmm30, 0x96
    vpternlogq zmm22, zmm26, zmm30, 0x96
    vpternlogq zmm16, zmm26, zmm30, 0x96
    vpternlogq zmm10, zmm26, zmm30, 0x96
    vprolq zmm30, zmm29, 1
    vpternlogq zmm21, zmm27, zmm30, 0x96
    vpternlogq zmm15, zmm27, zmm30, 0x96
    vpternlogq zmm14, zmm27, zmm30, 0x96
    vpternlogq zmm8, zmm27, zmm30, 0x96
    vpternlogq zmm2, zmm27, zmm30, 0x96
    vprolq zmm30, zmm25, 1
    vpternlogq zmm13, zmm28, zmm30, 0x96
    vpternlogq zmm7, zmm28, zmm30, 0x96
    vpternlogq zmm1, zmm28, zmm30, 0x96
    vpternlogq zmm20, zmm28, zmm30, 0x96
    vpternlogq zmm19, zmm28, zmm30, 0x96
    vprolq zmm17, zmm17, 1
    vprolq zmm9, zmm9, 62
    vprolq zmm21, zmm21, 28
    vprolq zmm13, zmm13, 27
    vprolq zmm24, zmm24, 36
    vprolq zmm11, zmm11, 44
    vprolq zmm3, zmm3, 6
    vprolq zmm15, zmm15, 55
    vprolq zmm7, zmm7, 20
    vprolq zmm18, zmm18, 3
    vprolq zmm5, zmm5, 10
    vprolq zmm22, zmm22, 43
    vprolq zmm14, zmm14, 25
    vprolq zmm1, zmm1, 39
    vprolq zmm12, zmm12, 41
    vprolq zmm4, zmm4, 45
    vprolq zmm16, zmm16, 15
    vprolq zmm8, zmm8, 21
    vprolq zmm20, zmm20, 8
    vprolq zmm6, zmm6, 18
    vprolq zmm23, zmm23, 2
    vprolq zmm10, zmm10, 61
    vprolq zmm2, zmm2, 56
    vprolq zmm19, zmm19, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm11
    vpternlogq zmm0, zmm11, zmm22, 0xd2
    vpternlogq zmm11, zmm22, zmm8, 0xd2
    vpternlogq zmm22, zmm8, zmm19, 0xd2
    vpternlogq zmm8, zmm19, zmm30, 0xd2
    vpternlogq zmm19, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm21
    vmovdqa64 zmm31, zmm7
    vpternlogq zmm21, zmm7, zmm18, 0xd2
    vpternlogq zmm7, zmm18, zmm4, 0xd2
    vpternlogq zmm18, zmm4, zmm10, 0xd2
    vpternlogq zmm4, zmm10, zmm30, 0xd2
    vpternlogq zmm10, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm17
    vmovdqa64 zmm31, zmm3
    vpternlogq zmm17, zmm3, zmm14, 0xd2
    vpternlogq zmm3, zmm14, zmm20, 0xd2
    vpternlogq zmm14, zmm20, zmm6, 0xd2
    vpternlogq zmm20, zmm6, zmm30, 0xd2
    vpternlogq zmm6, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm13
    vmovdqa64 zmm31, zmm24
    vpternlogq zmm13, zmm24, zmm5, 0xd2
    vpternlogq zmm24, zmm5, zmm16, 0xd2
    vpternlogq zmm5, zmm16, zmm2, 0xd2
    vpternlogq zmm16, zmm2, zmm30, 0xd2
    vpternlogq zmm2, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm9
    vmovdqa64 zmm31, zmm15
    vpternlogq zmm9, zmm15, zmm1, 0xd2
    vpternlogq zmm15, zmm1, zmm12, 0xd2
    vpternlogq zmm1, zmm12, zmm23, 0xd2
    vpternlogq zmm12, zmm23, zmm30, 0xd2
    vpternlogq zmm23, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 160]{{1to8}}
    vpxorq zmm25, zmm0, zmm21
    vpxorq zmm26, zmm11, zmm7
    vpxorq zmm27, zmm22, zmm18
    vpxorq zmm28, zmm8, zmm4
    vpxorq zmm29, zmm19, zmm10
    vpternlogq zmm25, zmm17, zmm13, 0x96
    vpternlogq zmm26, zmm3, zmm24, 0x96
    vpternlogq zmm27, zmm14, zmm5, 0x96
    vpternlogq zmm28, zmm20, zmm16, 0x96
    vpternlogq zmm29, zmm6, zmm2, 0x96
    vpxorq zmm25, zmm25, zmm9
    vpxorq zmm26, zmm26, zmm15
    vpxorq zmm27, zmm27, zmm1
    vpxorq zmm28, zmm28, zmm12
    vpxorq zmm29, zmm29, zmm23
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm21, zmm29, zmm30, 0x96
    vpternlogq zmm17, zmm29, zmm30, 0x96
    vpternlogq zmm13, zmm29, zmm30, 0x96
    vpternlogq zmm9, zmm29, zmm30, 0x96
    vprolq zmm30, zmm27, 1
    vpternlogq zmm11, zmm25, zmm30, 0x96
    vpternlogq zmm7, zmm25, zmm30, 0x96
    vpternlogq zmm3, zmm25, zmm30, 0x96
    vpternlogq zmm24, zmm25, zmm30, 0x96
    vpternlogq zmm15, zmm25, zmm30, 0x96
    vprolq zmm30, zmm28, 1
    vpternlogq zmm22, zmm26, zmm30, 0x96
    vpternlogq zmm18, zmm26, zmm30, 0x96
    vpternlogq zmm14, zmm26, zmm30, 0x96
    vpternlogq zmm5, zmm26, zmm30, 0x96
    vpternlogq zmm1, zmm26, zmm30, 0x96
    vprolq zmm30, zmm29, 1
    vpternlogq zmm8, zmm27, zmm30, 0x96
    vpternlogq zmm4, zmm27, zmm30, 0x96
    vpternlogq zmm20, zmm27, zmm30, 0x96
    vpternlogq zmm16, zmm27, zmm30, 0x96
    vpternlogq zmm12, zmm27, zmm30, 0x96
    vprolq zmm30, zmm25, 1
    vpternlogq zmm19, zmm28, zmm30, 0x96
    vpternlogq zmm10, zmm28, zmm30, 0x96
    vpternlogq zmm6, zmm28, zmm30, 0x96
    vpternlogq zmm2, zmm28, zmm30, 0x96
    vpternlogq zmm23, zmm28, zmm30, 0x96
    vprolq zmm11, zmm11, 1
    vprolq zmm22, zmm22, 62
    vprolq zmm8, zmm8, 28
    vprolq zmm19, zmm19, 27
    vprolq zmm21, zmm21, 36
    vprolq zmm7, zmm7, 44
    vprolq zmm18, zmm18, 6
    vprolq zmm4, zmm4, 55
    vprolq zmm10, zmm10, 20
    vprolq zmm17, zmm17, 3
    vprolq zmm3, zmm3, 10
    vprolq zmm14, zmm14, 43
    vprolq zmm20, zmm20, 25
    vprolq zmm6, zmm6, 39
    vprolq zmm13, zmm13, 41
    vprolq zmm24, zmm24, 45
    vprolq zmm5, zmm5, 15
    vprolq zmm16, zmm16, 21
    vprolq zmm2, zmm2, 8
    vprolq zmm9, zmm9, 18
    vprolq zmm15, zmm15, 2
    vprolq zmm1, zmm1, 61
    vprolq zmm12, zmm12, 56
    vprolq zmm23, zmm23, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm7
    vpternlogq zmm0, zmm7, zmm14, 0xd2
    vpternlogq zmm7, zmm14, zmm16, 0xd2
    vpternlogq zmm14, zmm16, zmm23, 0xd2
    vpternlogq zmm16, zmm23, zmm30, 0xd2
    vpternlogq zmm23, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm8
    vmovdqa64 zmm31, zmm10
    vpternlogq zmm8, zmm10, zmm17, 0xd2
    vpternlogq zmm10, zmm17, zmm24, 0xd2
    vpternlogq zmm17, zmm24, zmm1, 0xd2
    vpternlogq zmm24, zmm1, zmm30, 0xd2
    vpternlogq zmm1, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm11
    vmovdqa64 zmm31, zmm18
    vpternlogq zmm11, zmm18, zmm20, 0xd2
    vpternlogq zmm18, zmm20, zmm2, 0xd2
    vpternlogq zmm20, zmm2, zmm9, 0xd2
    vpternlogq zmm2, zmm9, zmm30, 0xd2
    vpternlogq zmm9, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm19
    vmovdqa64 zmm31, zmm21
    vpternlogq zmm19, zmm21, zmm3, 0xd2
    vpternlogq zmm21, zmm3, zmm5, 0xd2
    vpternlogq zmm3, zmm5, zmm12, 0xd2
    vpternlogq zmm5, zmm12, zmm30, 0xd2
    vpternlogq zmm12, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm22
    vmovdqa64 zmm31, zmm4
    vpternlogq zmm22, zmm4, zmm6, 0xd2
    vpternlogq zmm4, zmm6, zmm13, 0xd2
    vpternlogq zmm6, zmm13, zmm15, 0xd2
    vpternlogq zmm13, zmm15, zmm30, 0xd2
    vpternlogq zmm15, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 168]{{1to8}}
    vpxorq zmm25, zmm0, zmm8
    vpxorq zmm26, zmm7, zmm10
    vpxorq zmm27, zmm14, zmm17
    vpxorq zmm28, zmm16, zmm24
    vpxorq zmm29, zmm23, zmm1
    vpternlogq zmm25, zmm11, zmm19, 0x96
    vpternlogq zmm26, zmm18, zmm21, 0x96
    vpternlogq zmm27, zmm20, zmm3, 0x96
    vpternlogq zmm28, zmm2, zmm5, 0x96
    vpternlogq zmm29, zmm9, zmm12, 0x96
    vpxorq zmm25, zmm25, zmm22
    vpxorq zmm26, zmm26, zmm4
    vpxorq zmm27, zmm27, zmm6
    vpxorq zmm28, zmm28, zmm13
    vpxorq zmm29, zmm29, zmm15
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm8, zmm29, zmm30, 0x96
    vpternlogq zmm11, zmm29, zmm30, 0x96
    vpternlogq zmm19, zmm29, zmm30, 0x96
    vpternlogq zmm22, zmm29, zmm30, 0x96
    vprolq zmm30, zmm27, 1
    vpternlogq zmm7, zmm25, zmm30, 0x96
    vpternlogq zmm10, zmm25, zmm30, 0x96
    vpternlogq zmm18, zmm25, zmm30, 0x96
    vpternlogq zmm21, zmm25, zmm30, 0x96
    vpternlogq zmm4, zmm25, zmm30, 0x96
    vprolq zmm30, zmm28, 1
    vpternlogq zmm14, zmm26, zmm30, 0x96
    vpternlogq zmm17, zmm26, zmm30, 0x96
    vpternlogq zmm20, zmm26, zmm30, 0x96
    vpternlogq zmm3, zmm26, zmm30, 0x96
    vpternlogq zmm6, zmm26, zmm30, 0x96
    vprolq zmm30, zmm29, 1
    vpternlogq zmm16, zmm27, zmm30, 0x96
    vpternlogq zmm24, zmm27, zmm30, 0x96
    vpternlogq zmm2, zmm27, zmm30, 0x96
    vpternlogq zmm5, zmm27, zmm30, 0x96
    vpternlogq zmm13, zmm27, zmm30, 0x96
    vprolq zmm30, zmm25, 1
    vpternlogq zmm23, zmm28, zmm30, 0x96
    vpternlogq zmm1, zmm28, zmm30, 0x96
    vpternlogq zmm9, zmm28, zmm30, 0x96
    vpternlogq zmm12, zmm28, zmm30, 0x96
    vpternlogq zmm15, zmm28, zmm30, 0x96
    vprolq zmm7, zmm7, 1
    vprolq zmm14, zmm14, 62
    vprolq zmm16, zmm16, 28
    vprolq zmm23, zmm23, 27
    vprolq zmm8, zmm8, 36
    vprolq zmm10, zmm10, 44
    vprolq zmm17, zmm17, 6
    vprolq zmm24, zmm24, 55
    vprolq zmm1, zmm1, 20
    vprolq zmm11, zmm11, 3
    vprolq zmm18, zmm18, 10
    vprolq zmm20, zmm20, 43
    vprolq zmm2, zmm2, 25
    vprolq zmm9, zmm9, 39
    vprolq zmm19, zmm19, 41
    vprolq zmm21, zmm21, 45
    vprolq zmm3, zmm3, 15
    vprolq zmm5, zmm5, 21
    vprolq zmm12, zmm12, 8
    vprolq zmm22, zmm22, 18
    vprolq zmm4, zmm4, 2
    vprolq zmm6, zmm6, 61
    vprolq zmm13, zmm13, 56
    vprolq zmm15, zmm15, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm10
    vpternlogq zmm0, zmm10, zmm20, 0xd2
    vpternlogq zmm10, zmm20, zmm5, 0xd2
    vpternlogq zmm20, zmm5, zmm15, 0xd2
    vpternlogq zmm5, zmm15, zmm30, 0xd2
    vpternlogq zmm15, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm16
    vmovdqa64 zmm31, zmm1
    vpternlogq zmm16, zmm1, zmm11, 0xd2
    vpternlogq zmm1, zmm11, zmm21, 0xd2
    vpternlogq zmm11, zmm21, zmm6, 0xd2
    vpternlogq zmm21, zmm6, zmm30, 0xd2
    vpternlogq zmm6, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm7
    vmovdqa64 zmm31, zmm17
    vpternlogq zmm7, zmm17, zmm2, 0xd2
    vpternlogq zmm17, zmm2, zmm12, 0xd2
    vpternlogq zmm2, zmm12, zmm22, 0xd2
    vpternlogq zmm12, zmm22, zmm30, 0xd2
    vpternlogq zmm22, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm23
    vmovdqa64 zmm31, zmm8
    vpternlogq zmm23, zmm8, zmm18, 0xd2
    vpternlogq zmm8, zmm18, zmm3, 0xd2
    vpternlogq zmm18, zmm3, zmm13, 0xd2
    vpternlogq zmm3, zmm13, zmm30, 0xd2
    vpternlogq zmm13, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm14
    vmovdqa64 zmm31, zmm24
    vpternlogq zmm14, zmm24, zmm9, 0xd2
    vpternlogq zmm24, zmm9, zmm19, 0xd2
    vpternlogq zmm9, zmm19, zmm4, 0xd2
    vpternlogq zmm19, zmm4, zmm30, 0xd2
    vpternlogq zmm4, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 176]{{1to8}}
    vpxorq zmm25, zmm0, zmm16
    vpxorq zmm26, zmm10, zmm1
    vpxorq zmm27, zmm20, zmm11
    vpxorq zmm28, zmm5, zmm21
    vpxorq zmm29, zmm15, zmm6
    vpternlogq zmm25, zmm7, zmm23, 0x96
    vpternlogq zmm26, zmm17, zmm8, 0x96
    vpternlogq zmm27, zmm2, zmm18, 0x96
    vpternlogq zmm28, zmm12, zmm3, 0x96
    vpternlogq zmm29, zmm22, zmm13, 0x96
    vpxorq zmm25, zmm25, zmm14
    vpxorq zmm26, zmm26, zmm24
    vpxorq zmm27, zmm27, zmm9
    vpxorq zmm28, zmm28, zmm19
    vpxorq zmm29, zmm29, zmm4
    vprolq zmm30, zmm26, 1
    vpternlogq zmm0, zmm29, zmm30, 0x96
    vpternlogq zmm16, zmm29, zmm30, 0x96
    vpternlogq zmm7, zmm29, zmm30, 0x96
    vpternlogq zmm23, zmm29, zmm30, 0x96
    vpternlogq zmm14, zmm29, zmm30, 0x96
    vprolq zmm30, zmm27, 1
    vpternlogq zmm10, zmm25, zmm30, 0x96
    vpternlogq zmm1, zmm25, zmm30, 0x96
    vpternlogq zmm17, zmm25, zmm30, 0x96
    vpternlogq zmm8, zmm25, zmm30, 0x96
    vpternlogq zmm24, zmm25, zmm30, 0x96
    vprolq zmm30, zmm28, 1
    vpternlogq zmm20, zmm26, zmm30, 0x96
    vpternlogq zmm11, zmm26, zmm30, 0x96
    vpternlogq zmm2, zmm26, zmm30, 0x96
    vpternlogq zmm18, zmm26, zmm30, 0x96
    vpternlogq zmm9, zmm26, zmm30, 0x96
    vprolq zmm30, zmm29, 1
    vpternlogq zmm5, zmm27, zmm30, 0x96
    vpternlogq zmm21, zmm27, zmm30, 0x96
    vpternlogq zmm12, zmm27, zmm30, 0x96
    vpternlogq zmm3, zmm27, zmm30, 0x96
    vpternlogq zmm19, zmm27, zmm30, 0x96
    vprolq zmm30, zmm25, 1
    vpternlogq zmm15, zmm28, zmm30, 0x96
    vpternlogq zmm6, zmm28, zmm30, 0x96
    vpternlogq zmm22, zmm28, zmm30, 0x96
    vpternlogq zmm13, zmm28, zmm30, 0x96
    vpternlogq zmm4, zmm28, zmm30, 0x96
    vprolq zmm10, zmm10, 1
    vprolq zmm20, zmm20, 62
    vprolq zmm5, zmm5, 28
    vprolq zmm15, zmm15, 27
    vprolq zmm16, zmm16, 36
    vprolq zmm1, zmm1, 44
    vprolq zmm11, zmm11, 6
    vprolq zmm21, zmm21, 55
    vprolq zmm6, zmm6, 20
    vprolq zmm7, zmm7, 3
    vprolq zmm17, zmm17, 10
    vprolq zmm2, zmm2, 43
    vprolq zmm12, zmm12, 25
    vprolq zmm22, zmm22, 39
    vprolq zmm23, zmm23, 41
    vprolq zmm8, zmm8, 45
    vprolq zmm18, zmm18, 15
    vprolq zmm3, zmm3, 21
    vprolq zmm13, zmm13, 8
    vprolq zmm14, zmm14, 18
    vprolq zmm24, zmm24, 2
    vprolq zmm9, zmm9, 61
    vprolq zmm19, zmm19, 56
    vprolq zmm4, zmm4, 14
    vmovdqa64 zmm30, zmm0
    vmovdqa64 zmm31, zmm1
    vpternlogq zmm0, zmm1, zmm2, 0xd2
    vpternlogq zmm1, zmm2, zmm3, 0xd2
    vpternlogq zmm2, zmm3, zmm4, 0xd2
    vpternlogq zmm3, zmm4, zmm30, 0xd2
    vpternlogq zmm4, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm5
    vmovdqa64 zmm31, zmm6
    vpternlogq zmm5, zmm6, zmm7, 0xd2
    vpternlogq zmm6, zmm7, zmm8, 0xd2
    vpternlogq zmm7, zmm8, zmm9, 0xd2
    vpternlogq zmm8, zmm9, zmm30, 0xd2
    vpternlogq zmm9, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm10
    vmovdqa64 zmm31, zmm11
    vpternlogq zmm10, zmm11, zmm12, 0xd2
    vpternlogq zmm11, zmm12, zmm13, 0xd2
    vpternlogq zmm12, zmm13, zmm14, 0xd2
    vpternlogq zmm13, zmm14, zmm30, 0xd2
    vpternlogq zmm14, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm15
    vmovdqa64 zmm31, zmm16
    vpternlogq zmm15, zmm16, zmm17, 0xd2
    vpternlogq zmm16, zmm17, zmm18, 0xd2
    vpternlogq zmm17, zmm18, zmm19, 0xd2
    vpternlogq zmm18, zmm19, zmm30, 0xd2
    vpternlogq zmm19, zmm30, zmm31, 0xd2
    vmovdqa64 zmm30, zmm20
    vmovdqa64 zmm31, zmm21
    vpternlogq zmm20, zmm21, zmm22, 0xd2
    vpternlogq zmm21, zmm22, zmm23, 0xd2
    vpternlogq zmm22, zmm23, zmm24, 0xd2
    vpternlogq zmm23, zmm24, zmm30, 0xd2
    vpternlogq zmm24, zmm30, zmm31, 0xd2
    vpxorq zmm0, zmm0, qword ptr [rsi + 184]{{1to8}}
    vmovdqu64 [rdi + 0], zmm0
    vmovdqu64 [rdi + 64], zmm1
    vmovdqu64 [rdi + 128], zmm2
    vmovdqu64 [rdi + 192], zmm3
    vmovdqu64 [rdi + 256], zmm4
    vmovdqu64 [rdi + 320], zmm5
    vmovdqu64 [rdi + 384], zmm6
    vmovdqu64 [rdi + 448], zmm7
    vmovdqu64 [rdi + 512], zmm8
    vmovdqu64 [rdi + 576], zmm9
    vmovdqu64 [rdi + 640], zmm10
    vmovdqu64 [rdi + 704], zmm11
    vmovdqu64 [rdi + 768], zmm12
    vmovdqu64 [rdi + 832], zmm13
    vmovdqu64 [rdi + 896], zmm14
    vmovdqu64 [rdi + 960], zmm15
    vmovdqu64 [rdi + 1024], zmm16
    vmovdqu64 [rdi + 1088], zmm17
    vmovdqu64 [rdi + 1152], zmm18
    vmovdqu64 [rdi + 1216], zmm19
    vmovdqu64 [rdi + 1280], zmm20
    vmovdqu64 [rdi + 1344], zmm21
    vmovdqu64 [rdi + 1408], zmm22
    vmovdqu64 [rdi + 1472], zmm23
    vmovdqu64 [rdi + 1536], zmm24
    vzeroupper
    ret
    "#
);

unsafe extern "C" {
    fn keccak_f1600_avx512_lanes_intel(s: *mut [[u64; 8]; PLEN], rc: *const u64);
    fn keccak_f1600_avx512_lanes_zen4(s: *mut [[u64; 8]; PLEN], rc: *const u64);
}

/// Run Keccak-f1600 (24 rounds) on 8 lane-sliced states using the vendor-scheduled AVX-512 kernel.
///
/// # Safety
/// The CPU must support AVX-512F.
#[inline]
pub(super) unsafe fn f1600_avx512_lanes_asm(s: &mut [[u64; 8]; PLEN]) {
    if detect_vendor() == VENDOR_AMD {
        // SAFETY: caller guarantees AVX-512F; pointers are valid for 25*8 and 24 u64s.
        unsafe { keccak_f1600_avx512_lanes_zen4(s, RC.as_ptr()) };
    } else {
        // SAFETY: caller guarantees AVX-512F; pointers are valid for 25*8 and 24 u64s.
        unsafe { keccak_f1600_avx512_lanes_intel(s, RC.as_ptr()) };
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::backends::soft::keccak_p_inline;
    use crate::consts::F1600_ROUNDS;

    extern crate std;

    #[test]
    fn asm_kernels_match_portable_f1600() {
        if !std::is_x86_feature_detected!("avx512f") {
            return;
        }
        let mut states = [[0u64; PLEN]; 8];
        for (k, st) in states.iter_mut().enumerate() {
            for (i, w) in st.iter_mut().enumerate() {
                *w = ((k as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15))
                    ^ ((i as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9))
                    ^ 0x1234_5678_9abc_def0;
            }
        }
        let mut expected = states;
        for st in &mut expected {
            keccak_p_inline::<u64, F1600_ROUNDS>(st);
        }

        let mut lanes_intel = [[0u64; 8]; PLEN];
        let mut lanes_zen4 = [[0u64; 8]; PLEN];
        for i in 0..PLEN {
            for k in 0..8 {
                lanes_intel[i][k] = states[k][i];
                lanes_zen4[i][k] = states[k][i];
            }
        }
        // SAFETY: AVX-512F was checked above; buffers are valid for 25*8 u64s and 24 round constants.
        unsafe {
            keccak_f1600_avx512_lanes_intel(&raw mut lanes_intel, RC.as_ptr());
            keccak_f1600_avx512_lanes_zen4(&raw mut lanes_zen4, RC.as_ptr());
        }
        for i in 0..PLEN {
            for k in 0..8 {
                assert_eq!(lanes_intel[i][k], expected[k][i], "intel mismatch lane {i} state {k}");
                assert_eq!(lanes_zen4[i][k], expected[k][i], "zen4 mismatch lane {i} state {k}");
            }
        }
    }
}