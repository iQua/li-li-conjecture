import NestedSound
import BatchDeletion
import Closure
import Attach
import Seed
import SupplementCuts
import NineSites.Complete

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 32768

/-!
# Completeness from any mixture of the three visitors

A point may be visited with the iterative search of the library, with the
parallel search or with its recursive form. The closure argument is that of
NineSites/Orbit.lean. At the last point of the list the neighbors are known
explicitly, so no visit is needed there. The successes of the checks are
explicit hypotheses.
-/

namespace NineSites.Topo
open Finset Module NineSites.Cone

inductive Selection where
  | original
  | front (p : Front.Params)
  | nested (p : Front.Params)

def visitEither (cfg : Selection) :=
  match cfg with
  | .original => visit
  | .front p => Front.visitBatch p
  | .nested p => Inner.visitNested p

open NineSites.Met NineSites.Mom

theorem mixed_sound {cfg : Selection} {data : Array (Array Int)} {find : Array Int → Option (ℕ × Signed)}
    {x : Array Int} {lim n : ℕ} {auts l : List Signed}
    (h : visitEither cfg data find x lim auts = some (n, l)) (h37 : dim (En 9) univ ≤ 37) :
    Cone.Ray (En 9) univ (vecOf 9 x) ∧ (zset univ (vecOf 9 x)).card ≤ 192 ∧
      ∀ T : Set (Finset (RowT 9)),
        (∀ j s, Hit data l j s → Cone.Ray (En 9) univ (vecOf 9 (pulled (data.getD j #[]) s)) ∧
          zset univ (vecOf 9 (pulled (data.getD j #[]) s)) ∈ T) →
        (∀ s ∈ auts, ∀ hs : s.ok = true, ∀ t r, Mat t r → Cone.Ray (En 9) univ (slack t r) →
          zset univ (slack t r) ∈ T → zset univ (slack t (pull s.sgn (s.map hs) r)) ∈ T) →
        ∀ v, Cone.Ray (En 9) univ v → Nbr (En 9) univ (vecOf 9 x) v → zset univ v ∈ T := by
  cases cfg with
  | original => exact visit_sound h h37
  | front p => exact Front.visitBatch_sound p h h37
  | nested p => exact Inner.visitNested_sound p h h37

theorem closed_of_mixed {data : Array (Array Int)} {H : Set ℕ} (h37 : dim (En 9) univ ≤ 37)
    (hray : ∀ j ∈ H, Cone.Ray (En 9) univ (vecOf 9 (data.getD j #[])))
    (hvisit : ∀ i < data.size, i ∉ H → ∃ cfg find lim auts r,
      visitEither cfg data find (data.getD i #[]) lim auts = some r) :
    Closed (En 9) univ (Orbits data H) (Orbits data {i | i < data.size ∧ i ∉ H}) := by
  set K := Orbits data {i | i < data.size ∧ i ∉ H} with hK
  have hrays : ∀ i < data.size, Cone.Ray (En 9) univ (vecOf 9 (data.getD i #[])) := by
    intro i hi
    by_cases h : i ∈ H
    · exact hray i h
    · obtain ⟨cfg, find, lim, auts, ⟨n, l⟩, h⟩ := hvisit i hi h
      exact (mixed_sound h h37).1
  have hinv : Stable (K ∪ Orbits data H) := by
    rintro σ π hπ t r hr (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    · exact Or.inl ⟨i, hi, orbit_inv _ σ π hπ t r hr h⟩
    · exact Or.inr ⟨i, hi, orbit_inv _ σ π hπ t r hr h⟩
  rintro v w hv hw ⟨i, ⟨hi, hiH⟩, σ, π, hπ, e⟩ hn
  obtain ⟨cfg, find, lim, auts, ⟨n, l⟩, h⟩ := hvisit i hi hiH
  obtain ⟨-, -, hall⟩ := mixed_sound h h37
  obtain ⟨γ, hγ, hrel⟩ := relabel σ hπ
  rw [← hrel _ _ (matOf_mat 9 _)] at e
  have h1 := (hn.congr e rfl).tw (Pres.inv hγ)
  rw [inv_tw] at h1
  have h2 := hall (K ∪ Orbits data H) (fun j s hs => ?_) (fun s _ hs t r hr _ h =>
    hinv _ _ (Signed.bij hs) t r hr h) _ (hw.tw_univ (Pres.inv hγ)) h1
  · obtain ⟨t, r, hr, e'⟩ := mem_En.1 (hw.tw_univ (Pres.inv hγ)).mem
    rw [← e'] at h2
    have h3 := hinv σ π hπ t r hr h2
    rw [← hrel t r hr, e', tw_inv] at h3
    exact h3
  · have hm : zset univ (vecOf 9 (pulled (data.getD j #[]) s)) ∈ Orbit (data.getD j #[]) :=
      ⟨_, _, Signed.bij hs.ok, by rw [pulled_vec _ hs.ok]⟩
    refine ⟨?_, ?_⟩
    · rw [pulled_vec _ hs.ok]
      exact ray_pull (matOf_mat 9 _) (hrays j hs.lt) _ (Signed.bij hs.ok)
    · by_cases hj : j ∈ H
      · exact Or.inr ⟨j, hj, hm⟩
      · exact Or.inl ⟨j, ⟨hs.lt, hj⟩, hm⟩

end NineSites.Topo

namespace NineSites.Supplement
open Finset NineSites.Topo NineSites.Cone NineSites.Met NineSites.Mom
open Checker

/-- Index of the last point of the list. -/
def addedPoint : Nat := 1056367
/-- Index of the first of the last two tables. -/
def addedPrice : Nat := 7254923

/-- What the checks supply. The visitor may be different at every point. -/
structure Combined (data : Array (Array Int)) (s : Nat → Table) : Prop where
  size : data.size = addedPoint + 1
  finalPoint : data.getD addedPoint #[] = point
  anchors : ∀ j ∈ Fan.numbers, j < data.size ∧ data.getD j #[] = Fan.representative j
  finalPrice0 : s addedPrice = d0
  finalPrice1 : s (addedPrice + 1) = d1
  removed : ∃ Ls, Removed data [191, 190, 11, 10, 9, 2, 3, 1, 0] Ls
  visits : ∀ i < addedPoint, i ∉ [191, 190, 11, 10, 9, 2, 3, 1, 0] → ∃ cfg find lim auts r,
    visitEither cfg data find (data.getD i #[]) lim auts = some r
  points : ∀ i < addedPoint, ∃ find, pointOk s (addedPrice + 2) find (data.getD i #[]) = true
  tables : ∀ i < addedPrice, s i ∈ Certified

variable {data : Array (Array Int)} {s : Nat → Table}

theorem Combined.lastStep (h : Combined data s)
    {v w : RowT 9 → ℝ} (hw : Cone.Ray (En 9) univ w)
    (hv : zset univ v ∈ Orbit point) (hn : Nbr (En 9) univ v w) :
    zset univ w ∈ Orbits data {i | i < data.size} := by
  obtain ⟨σ, π, hπ, e⟩ := hv
  obtain ⟨γ, hγ, hrel⟩ := relabel σ hπ
  rw [← hrel _ _ (matOf_mat 9 _)] at e
  have h1 := (hn.congr e rfl).tw (Pres.inv hγ)
  rw [inv_tw] at h1
  have hy := hw.tw_univ (Pres.inv hγ)
  obtain ⟨j, hj, hj'⟩ := Fan.closure hy h1
  obtain ⟨hj1, hj2⟩ := h.anchors j hj
  refine ⟨j, hj1, ?_⟩
  rw [hj2]
  obtain ⟨t, r, hr, eq⟩ := mem_En.mp hy.mem
  rw [← eq] at hj'
  have h2 := orbit_inv _ σ π hπ t r hr hj'
  rw [← hrel t r hr, eq, tw_inv] at h2
  exact h2

/-- Use the visits off the last orbit, and the explicit
six-relation argument on the last orbit. -/
theorem Combined.rays (h : Combined data s) :
    (∀ i < data.size, Cone.Ray (En 9) univ (vecOf 9 (data.getD i #[]))) ∧
    ∀ v, Cone.Ray (En 9) univ v → zset univ v ∈ Orbits data {i | i < data.size} := by
  have hfirst : data.getD 0 #[] = Array.replicate 37 1 := by
    rw [(h.anchors 0 (by decide)).2]
    decide +kernel
  have hsize : 191 < data.size := by rw [h.size]; decide
  obtain ⟨Ls, hr⟩ := h.removed
  obtain ⟨_, hconn, hrays⟩ := hr.sound hfirst Met.conn_cuts
  have h37 : dim (En 9) univ ≤ 37 := dim_nine.le
  let H : Set Nat := {i | i ∈ [191, 190, 11, 10, 9, 2, 3, 1, 0]}
  let H' : Set Nat := insert addedPoint H
  have hlt : ∀ i ∈ H, i < data.size := by
    intro i hi
    simp only [H, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hi
    omega
  have ls := h.size
  have hlt' : ∀ i ∈ H', i < data.size := by
    intro i hi
    rcases Set.mem_insert_iff.mp hi with rfl | hi
    · omega
    · exact hlt _ hi
  have base : ∀ i ∈ H', Cone.Ray (En 9) univ (vecOf 9 (data.getD i #[])) := by
    intro i hi
    rcases Set.mem_insert_iff.mp hi with rfl | hi
    · rw [h.finalPoint]
      exact extreme
    · exact hrays i hi
  have visits : ∀ i < data.size, i ∉ H' → ∃ cfg f l g y,
      visitEither cfg data f (data.getD i #[]) l g = some y := by
    intro i hi hm
    have ne : i ≠ addedPoint := fun e => hm (Set.mem_insert_iff.mpr (.inl e))
    exact h.visits i (by omega) fun h0 => hm (Set.mem_insert_iff.mpr (.inr h0))
  have outside := closed_of_mixed (data := data) (H := H') h37 base visits
  have rays : ∀ i < data.size, Cone.Ray (En 9) univ (vecOf 9 (data.getD i #[])) := by
    intro i hi
    by_cases hi' : i ∈ H'
    · exact base i hi'
    obtain ⟨cfg, f, l, g, ⟨n, ss⟩, hv⟩ := visits i hi hi'
    exact (mixed_sound hv h37).1
  let K := Orbits data {i | i < data.size ∧ i ∉ H}
  have closed : Closed (En 9) univ (Orbits data H) K := by
    rintro v w hv hw ⟨i, ⟨hi, hiH⟩, hiO⟩ hn
    have hwO : zset univ w ∈ Orbits data {j | j < data.size} := by
      by_cases he : i = addedPoint
      · rw [he, h.finalPoint] at hiO
        exact h.lastStep hw hiO hn
      have ne : i ∉ H' := fun he' => (Set.mem_insert_iff.mp he').elim he hiH
      rcases outside v w hv hw ⟨i, ⟨hi, ne⟩, hiO⟩ hn with ⟨j, hj, hh⟩ | ⟨j, hj, hh⟩
      · exact ⟨j, hj.1, hh⟩
      · exact ⟨j, hlt' j hj, hh⟩
    obtain ⟨j, hj, hjO⟩ := hwO
    by_cases hi' : j ∈ H
    · exact .inr ⟨j, hi', hjO⟩
    · exact .inl ⟨j, ⟨hj, hi'⟩, hjO⟩
  have seed : ∃ z, Cone.Ray (En 9) univ z ∧ zset univ z ∈ K ∧ zset univ z ∉ Orbits data H := by
    have hx : ∀ x ∈ Seed.examples, ∃ i < data.size, data.getD i #[] = x := by
      intro x he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨addedPoint, by omega, h.finalPoint⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
      exact ⟨j, h.anchors j hj⟩
    let A := removedIds.toFinset
    have hh (i : ℕ) : i ∈ A ↔ i ∈ H := List.mem_toFinset
    obtain ⟨k, hk, hkH, outside'⟩ := Seed.escape A (by decide)
      (fun i hi => hlt i ((hh i).mp hi)) hx rays
    refine ⟨_, rays k hk, ⟨k, ⟨hk, mt (hh k).mpr hkH⟩, self_orbit _⟩, ?_⟩
    rintro ⟨j, hj, hZ⟩
    exact outside' ⟨j, (hh j).mpr hj, hZ⟩
  refine ⟨rays, fun v hv => ?_⟩
  rcases hconn K closed seed v hv with ⟨i, hi, hz⟩ | ⟨i, hi, hz⟩
  · exact ⟨i, hi.1, hz⟩
  · exact ⟨i, hlt i hi, hz⟩

theorem Combined.completeWith (h : Combined data s)
    (hpoint : pointOk tab 2 matchCopy point = true) : Completeness Certified := by
  have hh := h.rays
  apply extract (data := data) (n := addedPrice + 2) (tab := s) hh.1 hh.2
  · intro i hi
    by_cases he : i < addedPoint
    · exact h.points i he
    rw [show i = addedPoint by have := h.size; omega, h.finalPoint]
    exact reindex hpoint (fun j => addedPrice + j) (extension h.finalPrice0 h.finalPrice1)
  · intro k hk
    by_cases he : k < addedPrice
    · exact h.tables k he
    rcases (show k = addedPrice ∨ k = addedPrice + 1 by omega) with h' | h'
    · rw [h', h.finalPrice0]
      exact table0
    · rw [h', h.finalPrice1]
      exact table1

#print axioms Combined.completeWith
end NineSites.Supplement

namespace NineSites.Batches
open Topo Checker NineSites.Supplement

/-- Comparison of the list and of the tables with the explicit rows of this proof. -/
def bindInput (d : Data) (s : ℕ → Table) : Bool :=
  d.size == 1056368 && d.getD 1056367 #[] == point &&
  (Fan.numbers.all fun j => decide (j < d.size) && d.getD j #[] == Fan.representative j) &&
  s 7254923 == d0 && s 7254924 == d1

end NineSites.Batches
