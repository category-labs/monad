#[path = "../canopy_tuned/mod.rs"]
mod prototype;
fn main() {
    if let Err(error) = prototype::main() {
        eprintln!("canopy_tuned: {error}");
        std::process::exit(1);
    }
}
