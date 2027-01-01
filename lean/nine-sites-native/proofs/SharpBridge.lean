import SharpLink

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

/-!
# Completeness with charge bounds

The mixed visitor supplies the two facts about the cone needed for
extraction. The search checks every point including the appended one.
This proof needs neither the census nor the decisions on the certificates.
-/

namespace NineSites.Replay.Sharp
open Topo Checker Supplement Batches

theorem complete_from_charges {d : Data} {b : ByteArray} {t : Nat → String}
    (hb : Anchor.bind d b = true)
    (hr : regular d balancedBlocks skipRows = true)
    (hq : special d standard false = true)
    (hh : special d slow true = true)
    (ha : special d [189] true = true)
    (hc : special d [226] true = true)
    (hd : Erase.test d (Erase.pieces d t) Erase.steps = true)
    (hp : checkPoints d b = true)
    (ht : ∀ i < 7254923, price b i ∈ Charged) :
    Completeness Charged := by
  have hprice := all_charged hb ht
  rw [bind_eq] at hb
  simp only [bindInput, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨hs,hl⟩,hf⟩,h0⟩,h1⟩ := hb
  have h : Combined d (price b) := by
    refine ⟨hs,hl,hf,h0,h1,deletion_ok hd,?_,?_,fun i hi => Charged.certified (ht i hi)⟩
    · intro i hi hne
      exact all_visits hr hq hh ha hc i (lt_trans hi (by decide : addedPoint < 1056368)) hne
    · intro i hi
      exact phase hp i (lt_trans hi (by decide : addedPoint < 1056368))
  apply Topo.extract_mem (data := d) (n := 7254925) (tab := price b)
    h.rays.1 h.rays.2 _ hprice
  intro i hi
  exact phase hp i (by rw [hs] at hi; exact hi)

theorem toCertified (h : Completeness Charged) : Completeness Certified := by
  intro D he hpos
  obtain ⟨T, ht, hs⟩ := h D he hpos
  exact ⟨T, Charged.certified ht, hs⟩

#print axioms complete_from_charges
#print axioms toCertified
end NineSites.Replay.Sharp
