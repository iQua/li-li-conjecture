import NineSites.ExtractSound
import NineSites.OrbitStep
import NineSites.Start
import NineSites.Link

set_option autoImplicit false

/-!
# Completeness of the list

`Runs` collects the results of the native programs. `Runs.complete` derives that every positive
extreme semimetric on nine sites is a copy of a certified table.
-/
namespace NineSites.Topo
open Finset Module NineSites.Cone NineSites.Met NineSites.Mom

/-- The orbits of the points `is` have been removed one after another, the last one first in the
list. The first one is the orbit of the cuts. -/
inductive Removed (data : Array (Array Int)) : List ℕ → List (Array (Array Int)) → Prop
  | cuts {L : Array (Array Int)} (h : isOrbit (data.getD 0 #[]) L = true) : Removed data [0] [L]
  | step {is : List ℕ} {Ls : List (Array (Array Int))} (h : Removed data is Ls) {u : ℕ}
      {L : Array (Array Int)} {F : Array Mask} {wit : Mask → Array Int}
      (orbit : isOrbit (data.getD u #[]) L = true)
      (facets : stepOk (data.getD u #[]) Ls L F wit = true)
      (parts : ∀ i < F.size, partOk (data.getD u #[]) F i = true) : Removed data (u :: is) (L :: Ls)

/-- Cuts are extreme rays. -/
theorem one_ray : Cone.Ray (En 9) univ (slack 1 oneM) := by
  refine (ray_iff (by norm_num) oneM_mat).2 ⟨one_pos, fun i j k a b c => ?_, fun h s hs hd hz => ⟨s, fun i j => ?_⟩⟩
  · cases a <;> cases b <;> cases c <;> norm_num [rho, oneM, Mom.sg]
  · have h1 := hz i i j false false true (by norm_num [rho, oneM, Mom.sg])
    have h2 := hd i
    simp only [rho, Mom.sg] at h1
    norm_num at h1
    unfold oneM
    linarith

/-- The number of rows that vanish at a point. -/
theorem card_zset (x : Array Int) : (zset univ (vecOf 9 x)).card = (tightRows x).length := by
  classical
  have h1 : (zset univ (vecOf 9 x)).image codeOf = (codes.filter fun q => ev x q.row == 0).toFinset := by
    ext c
    rw [mem_image, List.mem_toFinset, List.mem_filter, beq_iff_eq]
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨codeOf_mem q, ?_⟩
      have := mem_zero.1 hq
      rw [← ev_enc, ← codeOf_row] at this
      exact_mod_cast this
    · rintro ⟨hc, h0⟩
      obtain ⟨q, rfl⟩ := exists_code hc
      refine ⟨q, mem_zero.2 ?_, rfl⟩
      rw [← ev_enc, ← codeOf_row, h0]; simp
  rw [← card_image_of_injOn (f := codeOf) fun a _ b _ h => codeOf_inj h, h1,
    List.toFinset_card_of_nodup (codes_nodup.filter _)]
  simp [tightRows]

theorem card_orbit {z : Array Int} {Z : Finset (RowT 9)} (h : Z ∈ Orbit z) :
    Z.card = (tightRows z).length := by
  obtain ⟨σ, π, hπ, rfl⟩ := h
  obtain ⟨γ, -, hγ⟩ := relabel σ hπ
  rw [← hγ _ _ (matOf_mat 9 z), zset_univ_tw, img, card_map]
  exact card_zset z

theorem ones_vec : vecOf 9 (Array.replicate 37 1) = slack 1 oneM := by
  unfold vecOf
  rw [ones_mat]; simp

theorem cuts_orbit : Orbit (Array.replicate 37 1) = Cuts 9 := by
  have key : ∀ (σ : Fin 9 → Bool) (π : Fin 9 → Fin 9), pull σ π oneM = cutM σ := fun σ π => by
    funext i j; simp [pull, oneM, cutM]
  have h1 : (((Array.replicate 37 (1 : ℤ)).getD 0 0 : ℤ) : ℝ) = 1 := by simp
  ext Z
  constructor
  · rintro ⟨σ, π, -, e⟩
    exact ⟨σ, by rw [e, ones_mat, key, h1]⟩
  · rintro ⟨σ, e⟩
    exact ⟨σ, id, Function.bijective_id, by rw [e, ones_mat, key, h1]⟩

theorem orbits_cons (data : Array (Array Int)) (u : ℕ) (is : List ℕ) :
    Orbits data {i | i ∈ u :: is} = Orbits data {i | i ∈ is} ∪ Orbit (data.getD u #[]) := by
  ext Z
  simp only [Orbits, Set.mem_setOf_eq, List.mem_cons, Set.mem_union, exists_eq_or_imp]
  exact or_comm

theorem Removed.sound {data : Array (Array Int)} (h0 : data.getD 0 #[] = Array.replicate 37 1)
    (hcut : Conn (En 9) univ (Cuts 9)) {is : List ℕ}
    {Ls : List (Array (Array Int))} (h : Removed data is Ls) :
    Listed (Orbits data {i | i ∈ is}) Ls ∧ Conn (En 9) univ (Orbits data {i | i ∈ is}) ∧
      ∀ i ∈ is, Cone.Ray (En 9) univ (vecOf 9 (data.getD i #[])) := by
  induction h with
  | cuts h =>
    have hr : Cone.Ray (En 9) univ (vecOf 9 (data.getD 0 #[])) := by rw [h0, ones_vec]; exact one_ray
    have e : Orbits data {i | i ∈ [0]} = ∅ ∪ Orbit (data.getD 0 #[]) := by
      rw [orbits_cons]; congr 1; ext Z; simp [Orbits]
    rw [e]
    refine ⟨listed_nil.cons h hr, ?_, fun i hi => ?_⟩
    · rw [Set.empty_union, h0, cuts_orbit]; exact hcut
    · rw [List.mem_singleton.1 hi]; exact hr
  | step _ orbit facets parts ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [orbits_cons]
    obtain ⟨h4, h5⟩ := remove_orbit facets parts orbit h1 h2
    refine ⟨h4, h5, fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · unfold stepOk at facets
      dsimp only at facets
      simp only [Bool.and_eq_true, decide_eq_true_iff] at facets
      obtain ⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, -⟩, -⟩, -⟩ := facets
      obtain ⟨-, -, -, hr⟩ := ray_of_rank g1 g2 g3
      exact hr
    · exact h3 i hi

/-- The results of the native programs. `data` is the list of points and `tab` the list of tables. -/
structure Runs (data : Array (Array Int)) (n : ℕ) (tab : ℕ → Checker.Table) : Prop where
  /-- `ninestart`: the first point is a cut, and some point is outside the removed orbits. -/
  start : ∃ i, startOk data i = true
  /-- `nineremove`: nine orbits are removed. -/
  removed : ∃ Ls, Removed data [191, 190, 11, 10, 9, 2, 3, 1, 0] Ls
  /-- `ninevisit` and `ninequick`: the neighbors of all other points are in the list. -/
  visits : ∀ i < data.size, i ∉ [191, 190, 11, 10, 9, 2, 3, 1, 0] → Visited data (data.getD i #[])
  /-- `nineextract`: the semimetrics at all points are copies of the tables. -/
  points : ∀ i < data.size, ∃ find, pointOk tab n find (data.getD i #[]) = true
  /-- `ninecheck` and `ninegeneral`: the tables have certificates. -/
  tables : ∀ k < n, tab k ∈ Certified

theorem startOk_spec {data : Array (Array Int)} {i : ℕ} (h : startOk data i = true) :
    data.getD 0 #[] = Array.replicate 37 1 ∧ 191 < data.size ∧ i < data.size ∧
      i ∉ [191, 190, 11, 10, 9, 2, 3, 1, 0] ∧ ∀ j ∈ [191, 190, 11, 10, 9, 2, 3, 1, 0],
        (tightRows (data.getD i #[])).length ≠ (tightRows (data.getD j #[])).length := by
  simp only [startOk, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨eq_of_beq h1, Nat.blt_eq.mp h2, Nat.blt_eq.mp h3, ?_, fun j hj => ?_⟩
  · intro hi
    have : removedIds.contains i = true := List.contains_iff_mem.2 hi
    rw [this] at h4
    exact absurd h4 (by decide)
  · have := h5 j hj
    simpa using this

/-- **The list is complete.** -/
theorem Runs.rays {data : Array (Array Int)} {n : ℕ} {tab : ℕ → Checker.Table} (h : Runs data n tab)
    (hcut : Conn (En 9) univ (Cuts 9)) :
    (∀ i < data.size, Cone.Ray (En 9) univ (vecOf 9 (data.getD i #[]))) ∧
      ∀ v, Cone.Ray (En 9) univ v → zset univ v ∈ Orbits data {i | i < data.size} := by
  obtain ⟨k, hk'⟩ := h.start
  obtain ⟨hfirst, hsize, hk, hkH, hne⟩ := startOk_spec hk'
  obtain ⟨Ls, hr⟩ := h.removed
  obtain ⟨hL, hconn, hrays⟩ := hr.sound hfirst hcut
  have h37 : Cone.dim (En 9) univ ≤ 37 := dim_nine.le
  set H : Set ℕ := {i | i ∈ [191, 190, 11, 10, 9, 2, 3, 1, 0]} with hH
  have hclosed := closed_of_visits (data := data) (H := H) h37 hrays h.visits
  have hrays' : ∀ i < data.size, Cone.Ray (En 9) univ (vecOf 9 (data.getD i #[])) := by
    intro i hi
    by_cases h1 : i ∈ [191, 190, 11, 10, 9, 2, 3, 1, 0]
    · exact hrays i h1
    · obtain ⟨_, _, h2, _⟩ := visited_sound (h.visits i hi h1) h37
      exact h2
  refine ⟨hrays', fun v hv => ?_⟩
  have hlt : ∀ i ∈ H, i < data.size := by
    intro i hi
    have := hsize
    simp only [hH, Set.mem_setOf_eq, List.mem_cons, List.not_mem_nil, or_false] at hi
    omega
  -- some listed point is outside the removed orbits
  have hex : ∃ k, Cone.Ray (En 9) univ k ∧
      zset univ k ∈ Orbits data {i | i < data.size ∧ i ∉ H} ∧ zset univ k ∉ Orbits data H := by
    refine ⟨_, hrays' k hk, ⟨k, ⟨hk, hkH⟩, self_orbit _⟩, ?_⟩
    rintro ⟨j, hj, hZ⟩
    exact hne j hj ((card_zset _).symm.trans (card_orbit hZ))
  rcases hconn _ hclosed hex v hv with ⟨i, hi, hZ⟩ | ⟨i, hi, hZ⟩
  · exact ⟨i, hi.1, hZ⟩
  · exact ⟨i, hlt i hi, hZ⟩

/-- Every positive extreme semimetric on nine sites is a copy of a certified table. -/
theorem Runs.complete {data : Array (Array Int)} {n : ℕ} {tab : ℕ → Checker.Table}
    (h : Runs data n tab) (hcut : Conn (En 9) univ (Cuts 9)) : Completeness Certified :=
  extract (h.rays hcut).1 (h.rays hcut).2 h.points h.tables

end NineSites.Topo
