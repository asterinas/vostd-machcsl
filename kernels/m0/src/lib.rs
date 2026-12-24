#![no_std]
#![deny(unsafe_code)]

#[ostd::main]
fn kernel_main() {
    loop {
        core::hint::spin_loop();
    }
}
