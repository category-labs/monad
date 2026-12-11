//! Standalone hiding cap PCS experiment; does not modify the wrapper profile.
#[path = "../canopy_prototype/mod.rs"]
mod prototype;

fn main() {
    if let Err(error) = prototype::main() {
        eprintln!("canopy: {error}");
        std::process::exit(1);
    }
}
