# Names and settings shared by the other scripts.
decisions=(ProofBind ProofOrdinary ProofQuick ProofHeavy Proof189 Proof226 ProofRemove ProofExtract ProofCount
  ProofPay0 ProofPay1 ProofPay2 ProofPay3 ProofPay4 ProofPay5
  ProofSharp0 ProofSharp1 ProofSharp2 ProofSharp3 ProofSharp4 ProofSharp5)
checks=(ParallelMasks ParallelVisit MaskFilter Frontier Nested ReplayCPU JobPlan EraseCPU KeySearch
  AnchorCPU PriceCPU CountCPU SharpCPU)
# Each module comes after the modules it imports.
proofs=(FrontSound NestedSound Ranges BatchDeletion Supplement SupplementPoint SupplementRay Fan
  Endpoints Actual Closure Attach Seed SupplementCuts Mixed Joined PricesLink CompleteNine
  CountFromCover CountSound CountCover CompleteCount SharpLink SharpBridge CompleteSharp)
verify() { if command -v sha256sum > /dev/null; then sha256sum -c "$1"; else shasum -a 256 -c "$1"; fi; }
if [[ $(uname) == Darwin ]]; then ulimit -s 65520; else ulimit -s 65536; fi
unset LEAN_PATH
built=$PWD/.lake/build/lib/lean
linked=$PWD/.lake/build/proofs
# The library comes first, so that NineSites.* is read from there and not from the copies compiled for
# the decisions.
set_path() {
  local library
  library=$(cd ../nine-sites && lake env printenv LEAN_PATH)
  export LEAN_PATH="$library:$built:$linked"
}
