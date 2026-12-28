#![no_std]
#![allow(dead_code)]

// The portable arithmetic uses only other.rs and the machine slot width.
// The marker types occur only in its unused assembly dispatch stub.
mod machine {
    pub const SLOT: usize = 10;
    pub enum Memory {}
}
mod field {
    pub enum Kind {}
}
#[path = "other.rs"]
mod arch;
mod modulus;

use modulus::Words;

#[no_mangle]
pub extern "C" fn fastp_rust_inverse(out: &mut Words, x: &Words, m: &[u64; 40], bits: u32) {
    *out = match bits {
        384 => modulus::inverse(x, m, 7, 15, false),
        _ => modulus::inverse(x, m, 9, 20, false),
    };
}
