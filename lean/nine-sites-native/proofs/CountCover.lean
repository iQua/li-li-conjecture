import CountFromCover
import Joined
import PricesLink

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 32768

/-!
# Coverage for the census

Use the verified iterative and recursive visitors on every point outside
the nine removed orbits. The distinctness check separates point 4 from
all nine. The census needs neither the extraction nor the certificates.
-/

namespace NineSites.Replay.Count
open Topo Cone Met Mom Finset Supplement Batches

theorem first {d : Data} {b : ByteArray} (h : Anchor.bind d b = true) :
    d.getD 0 #[] = Array.replicate 37 1 := by
  rw [bind_eq] at h
  simp only [bindInput, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_,_⟩,hf⟩,_⟩,_⟩ := h
  rw [(hf 0 (by decide)).2]
  decide +kernel

theorem cover {d : Data} {t : Nat → String}
    (hfirst : d.getD 0 #[] = Array.replicate 37 1)
    (hr : regular d balancedBlocks skipRows = true)
    (hq : special d standard false = true)
    (hh : special d slow true = true)
    (ha : special d [189] true = true)
    (hc : special d [226] true = true)
    (hd : Erase.test d (Erase.pieces d t) Erase.steps = true)
    (c : Census d) : RayCover d := by
  obtain ⟨_, hrm⟩ := deletion_ok hd
  obtain ⟨_, hconn, hrem⟩ := hrm.sound hfirst Met.conn_cuts
  have h37 : Cone.dim (En 9) univ ≤ 37 := dim_nine.le
  let H : Set Nat := {i | i ∈ [191,190,11,10,9,2,3,1,0]}
  have hlt : ∀ i ∈ H, i < d.size := by
    intro i hi
    rw [c.size]
    simp only [H, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hi
    omega
  have visits : ∀ i < d.size, i ∉ H → HasVisit d i := by
    rw [c.size]
    exact all_visits hr hq hh ha hc
  have hclosed := closed_of_mixed (data := d) (H := H) h37 hrem visits
  have rays : ∀ i < d.size, Cone.Ray (En 9) univ (vecOf 9 (d.getD i #[])) := by
    intro i hi
    by_cases h : i ∈ H
    · exact hrem i h
    · obtain ⟨cfg, f, l, g, ⟨m, a⟩, hs⟩ := visits i hi h
      exact (mixed_sound hs h37).1
  have h4 : 4 < d.size := by rw [c.size]; decide
  have hn : 4 ∉ H := by simp [H]
  have seed : ∃ k, Cone.Ray (En 9) univ k ∧
      zset univ k ∈ Orbits d {i | i < d.size ∧ i ∉ H} ∧ zset univ k ∉ Orbits d H := by
    refine ⟨_, rays 4 h4, ⟨4, ⟨h4, hn⟩, self_orbit _⟩, ?_⟩
    rintro ⟨j, hj, hz⟩
    have eq := orbits_disjoint rays c.distinct h4 (hlt j hj)
      (mem_orbitF.mpr (self_orbit _)) (mem_orbitF.mpr hz)
    exact hn (eq.symm ▸ hj)
  refine ⟨rays, fun v hv => ?_⟩
  rcases hconn _ hclosed seed v hv with ⟨i, hi, hz⟩ | ⟨i, hi, hz⟩
  · exact ⟨i, hi.1, hz⟩
  · exact ⟨i, hlt i hi, hz⟩

#print axioms first
#print axioms cover
end NineSites.Replay.Count
