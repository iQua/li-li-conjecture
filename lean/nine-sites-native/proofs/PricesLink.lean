import Joined
import AnchorCPU

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 32768
namespace NineSites.Replay
open Topo Checker Supplement Batches
theorem bind_eq (d : Data) (b : ByteArray) :
    Anchor.bind d b = bindInput d (price b) := by rfl

/-- Each block uses the same price function. -/
theorem six_paid {b : ByteArray}
    {o0 : ByteArray} {g0 s0 : String}
    {o1 : ByteArray} {g1 s1 : String}
    {o2 : ByteArray} {g2 s2 : String}
    {o3 : ByteArray} {g3 s3 : String}
    {o4 : ByteArray} {g4 s4 : String}
    {o5 : ByteArray} {g5 s5 : String}
    (h0 : Pay.region b 0 1250000 o0 g0 s0 = true)
    (h1 : Pay.region b 1250000 2500000 o1 g1 s1 = true)
    (h2 : Pay.region b 2500000 3750000 o2 g2 s2 = true)
    (h3 : Pay.region b 3750000 5000000 o3 g3 s3 = true)
    (h4 : Pay.region b 5000000 6250000 o4 g4 s4 = true)
    (h5 : Pay.region b 6250000 7254923 o5 g5 s5 = true) :
    ∀ i < 7254923, price b i ∈ Certified := by
  intro i hi
  by_cases e0 : i < 1250000
  · exact region_paid h0 i (by omega) e0
  by_cases e1 : i < 2500000
  · exact region_paid h1 i (by omega) e1
  by_cases e2 : i < 3750000
  · exact region_paid h2 i (by omega) e2
  by_cases e3 : i < 5000000
  · exact region_paid h3 i (by omega) e3
  by_cases e4 : i < 6250000
  · exact region_paid h4 i (by omega) e4
  exact region_paid h5 i (by omega) hi

#print axioms bind_eq
#print axioms six_paid
end NineSites.Replay
