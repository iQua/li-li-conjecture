import Actual

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

/-!
# Exact neighborhood of the supplementary point

The supplementary point is the last point of the list. Its neighbors are
determined here by hand, so it is not visited.

We count neighbors by the sets of constraints tight at their rays. The
orientation and scaling of any one vector play no part in the count.
-/

namespace NineSites.Supplement.Fan
open Finset NineSites.Topo NineSites.Cone NineSites.Met

noncomputable def End.zeroes (e : End) := zset univ e.slacks
noncomputable def neighbors : Finset (Finset J) := (endpoints.map End.zeroes).toFinset

theorem listed (e : End) (he : e ∈ endpoints) :
    e.num ∈ numbers ∧ e.zeroes ∈ Orbit (representative e.num) := by
  have h := List.all_eq_true.mp allValid e he
  simp only [End.valid, Bool.and_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨hnum, hs⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  refine ⟨hnum, e.s.sgn, e.s.map hs, Signed.bij hs, ?_⟩
  rw [End.zeroes, End.slacks, End.value, pulled_vec _ hs]

/-- Each candidate releases exactly its indicated one or two active rows. -/
theorem released (e : End) (he : e ∈ endpoints) :
    zset univ X \ e.zeroes = ({e.pair.1, e.pair.2} : Finset J) := by
  obtain ⟨_, _, hs, h1, h2⟩ := actual e he
  have hp : e.pair ∈ edges := by rw [matching]; exact List.mem_map.mpr ⟨e, he, rfl⟩
  obtain ⟨h3, h4⟩ := starts _ hp
  ext q
  rw [mem_sdiff, mem_insert, mem_singleton]
  simp only [End.zeroes, mem_zset, mem_univ, true_and]
  constructor
  · rintro ⟨hq, hne⟩
    by_contra! hx
    have hmem : q ∈ zset univ X := mem_zset.mpr ⟨mem_univ _, hq⟩
    rw [faceLabels, List.mem_toFinset] at hmem
    exact hne (hs q hmem hx.1 hx.2)
  · rintro (rfl | rfl)
    · exact ⟨h3, h1.ne'⟩
    · exact ⟨h4, h2.ne'⟩

theorem distinct : (endpoints.map End.zeroes).Nodup := by
  have hd : (edges.map fun p => ({p.1, p.2} : Finset J)).Nodup := by decide +kernel
  apply List.Nodup.of_map (fun z => zset univ X \ z)
  rw [matching, List.map_map] at hd
  rw [List.map_map]
  exact (List.map_congr_left (l := endpoints) (f := (fun z => zset univ X \ z) ∘ End.zeroes)
    (g := (fun p : J × J => ({p.1, p.2} : Finset J)) ∘ End.pair)
    (fun e he => released e he)).symm ▸ hd

theorem degree : neighbors.card = 42 := by
  rw [neighbors, List.toFinset_card_of_nodup distinct, List.length_map]
  decide +kernel

/-- The common zero rows of adjacent rays cut out a plane. The candidate
on this plane is a ray different from the given point, so it must be the
other ray of the plane. -/
theorem exhaust {y : J → ℝ} (hy : Cone.Ray (En 9) univ y)
    (hn : Nbr (En 9) univ X y) : ∃ e ∈ endpoints, zset univ y = e.zeroes := by
  obtain ⟨p, hp, hpos⟩ := findEdge hy hn
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp (matching ▸ hp : p ∈ endpoints.map End.pair)
  obtain ⟨hR, hN, hs, _⟩ := actual e he
  refine ⟨e, he, (hn.third extreme hy hR ?_ hN.1).symm⟩
  intro j hj
  obtain ⟨h1, h2⟩ := mem_inter.mp hj
  rw [faceLabels, List.mem_toFinset] at h1
  have hzero := (mem_zset.mp h2).2
  apply mem_zset.mpr
  refine ⟨mem_univ _, hs j h1 ?_ ?_⟩
  · intro h
    rw [h] at hzero
    exact hpos.1.ne' hzero
  · intro h
    rw [h] at hzero
    exact hpos.2.ne' hzero

theorem neighborhood (Z : Finset J) :
    Z ∈ neighbors ↔ ∃ y, Cone.Ray (En 9) univ y ∧ Nbr (En 9) univ X y ∧ zset univ y = Z := by
  rw [neighbors, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨_, (actual e he).1, (actual e he).2.1, rfl⟩
  · rintro ⟨y, hy, hn, rfl⟩
    obtain ⟨e, he, eq⟩ := exhaust hy hn
    exact ⟨e, he, eq.symm⟩

theorem closure {y : J → ℝ} (hy : Cone.Ray (En 9) univ y) (hn : Nbr (En 9) univ X y) :
    ∃ i ∈ numbers, zset univ y ∈ Orbit (representative i) := by
  obtain ⟨e, he, eq⟩ := exhaust hy hn
  rw [eq]
  exact ⟨_, listed e he⟩

#print axioms degree
#print axioms neighborhood
#print axioms closure
end NineSites.Supplement.Fan
