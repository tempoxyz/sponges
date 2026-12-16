use std::io::Read;

fn main() {
    let mut input = [0u8; 200];
    let _ = std::io::stdin().read(&mut input);
    let mut state = [0u64; 25];
    for (i, chunk) in input.chunks_exact(8).enumerate() {
        state[i] = u64::from_le_bytes(chunk.try_into().unwrap());
    }
    keccak::Keccak::new().with_f1600(|f| f(&mut state));
    for lane in state {
        for b in lane.to_le_bytes() {
            print!("{b:02x}");
        }
    }
    println!();
}
