import SharpCPU
import PricesLink
import NineSites.Loss.Strong
import NineSites.Region

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

/-!
Use exactly the same prices for the extraction and charge tests. The
two appended tables have short signed certificates with explicit flows.
The kernel can check both, including the charge test for all restrictions.
-/

namespace NineSites.Replay.Sharp
open Topo Checker Supplement Batches

theorem pay_valid (D : Table) (p : Option Pay.Offer) (h : valid D p = true) :
    D ∈ Charged := by
  cases p with
  | none => contradiction
  | some p =>
    cases p with
    | inl c => exact Or.inl ⟨findFlow, c, h⟩
    | inr c => exact Or.inr ⟨c, h⟩

theorem region_paid {b : ByteArray} {lo hi : Nat} {raw : ByteArray} {g s : String}
    (h : region b lo hi raw g s = true) (i : Nat) (hl : lo ≤ i) (hh : i < hi) :
    price b i ∈ Charged := by
  simp only [region, allPar_eq, List.all_eq_true] at h
  let j := (i-lo)/1700
  let r : Block := (lo+j*1700,min hi (lo+(j+1)*1700))
  have hr : r ∈ sections lo hi 1700 :=
    List.mem_map.mpr ⟨j, List.mem_range.mpr (by dsimp [j]; omega), rfl⟩
  exact pay_valid _ _ (Batches.inBlock_spec (h r hr)
    (show r.1 ≤ i by dsimp [r,j]; omega) (show i < r.2 by dsimp [r,j]; omega))

/-- Each block uses the same price function. -/
theorem six_paid {b : ByteArray}
    {o0 : ByteArray} {g0 s0 : String}
    {o1 : ByteArray} {g1 s1 : String}
    {o2 : ByteArray} {g2 s2 : String}
    {o3 : ByteArray} {g3 s3 : String}
    {o4 : ByteArray} {g4 s4 : String}
    {o5 : ByteArray} {g5 s5 : String}
    (h0 : region b 0 1250000 o0 g0 s0 = true)
    (h1 : region b 1250000 2500000 o1 g1 s1 = true)
    (h2 : region b 2500000 3750000 o2 g2 s2 = true)
    (h3 : region b 3750000 5000000 o3 g3 s3 = true)
    (h4 : region b 5000000 6250000 o4 g4 s4 = true)
    (h5 : region b 6250000 7254923 o5 g5 s5 = true) :
    ∀ i < 7254923, price b i ∈ Charged := by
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

theorem extra0 : d0 ∈ Charged :=
  Or.inl ⟨f0, c0, by decide +kernel⟩

theorem extra1 : d1 ∈ Charged :=
  Or.inl ⟨f1, c1, by decide +kernel⟩

theorem all_charged {b : ByteArray} {d : Data}
    (hb : Anchor.bind d b = true)
    (h : ∀ i < 7254923, price b i ∈ Charged) :
    ∀ i < 7254925, price b i ∈ Charged := by
  rw [bind_eq] at hb
  simp only [bindInput, Bool.and_eq_true, beq_iff_eq] at hb
  intro i hi
  rcases lt_or_ge i 7254923 with hs | hs
  · exact h _ hs
  rcases (show i = 7254923 ∨ i = 7254924 by omega) with rfl | rfl
  · rw [hb.1.2]
    exact extra0
  · rw [hb.2]
    exact extra1

#print axioms six_paid
#print axioms all_charged
end NineSites.Replay.Sharp
