#![no_std]
#![allow(dead_code, unused_imports)]

// Use only CRRL's own field backend, without the crate's RNG dependency.
macro_rules! static_assert {
    ($condition:expr) => {
        const { assert!($condition); }
    }
}

mod w64;
use w64::GF25519;

#[no_mangle]
pub extern "C" fn crrl_inverse(out: &mut [u8; 32], input: &[u64; 4]) {
    let x = GF25519::w64le(input[0], input[1], input[2], input[3]);
    *out = (GF25519::ONE / x).encode();
}
