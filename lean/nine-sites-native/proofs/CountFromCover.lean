import NineSites.Skeleton

set_option autoImplicit false

/-!
# The metric polytope and the metric cone on nine sites

`Census` says that the points of the list lie in different orbits and gives the sums over the list.
Together with the completeness of the list (`RayCover`), it gives the number of orbits of vertices, the
number of all vertices and the number of extreme rays of the metric cone. The statements and proofs are
those of NineSites/Count9.lean, with `RayCover` in place of `Runs`.
-/
namespace NineSites.Topo
open Finset Module NineSites.Cone NineSites.Met NineSites.Mom

/-- The results of the census of the list. -/
structure Census (data : Array (Array Int)) : Prop where
  /-- The number of points. -/
  size : data.size = 1056368
  /-- The points have different invariants. -/
  distinct : distinct data = true
  /-- The sums over all blocks, see `part_of_blocks`. -/
  counts : part data 0 data.size = some (91726276684800, 2550642533560)

/-! ### Sums over the list -/

theorem part_succ {data : Array (Array Int)} {a n u v : ℕ} (h : part data a (n + 1) = some (u, v)) :
    ∃ u1 v1 u2 v2, part data a n = some (u1, v1) ∧ row (data.getD (a + n) #[]) = some (u2, v2) ∧
      u = u1 + u2 ∧ v = v1 + v2 := by
  rw [part] at h
  split at h
  · rename_i u1 v1 u2 v2 h1 h2
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Option.some.inj h)
    exact ⟨u1, v1, u2, v2, h1, h2, rfl, rfl⟩
  · exact absurd h (by simp)

theorem part_add {data : Array (Array Int)} {a m u v : ℕ} (h : part data a m = some (u, v)) :
    ∀ {n u' v' : ℕ}, part data (a + m) n = some (u', v') → part data a (m + n) = some (u + u', v + v')
  | 0, u', v', h' => by
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Option.some.inj h')
    exact h
  | n + 1, u', v', h' => by
    obtain ⟨u1, v1, u2, v2, h1, h2, rfl, rfl⟩ := part_succ h'
    have h3 := part_add h h1
    rw [← add_assoc, part, h3, ← add_assoc, h2]
    simp only [add_assoc]

theorem part_shift {data block : Array (Array Int)} {a b : ℕ} : ∀ n : ℕ,
    (∀ i < n, block.getD (b + i) #[] = data.getD (a + i) #[]) → part block b n = part data a n
  | 0, _ => rfl
  | n + 1, h => by
    rw [part, part, part_shift n fun i hi => h i (by omega), h n (by omega)]

/-- The list is treated block by block. The sum over the blocks is the value for the whole list. -/
theorem part_of_blocks {data : Array (Array Int)} {s m : ℕ} {u v : ℕ → ℕ}
    (h : ∀ k < m, part (data.extract (s * k) (s * k + s)) 0 (data.extract (s * k) (s * k + s)).size =
      some (u k, v k)) (hs : data.size ≤ s * m) :
    part data 0 data.size = some (∑ k ∈ range m, u k, ∑ k ∈ range m, v k) := by
  have key : ∀ k ≤ m, part data 0 (min data.size (s * k)) =
      some (∑ k ∈ range k, u k, ∑ k ∈ range k, v k) := by
    intro k
    induction k with
    | zero => intro _; simp [part]
    | succ k ih =>
      intro hk
      have h1 := h k (by omega)
      have h2 : (data.extract (s * k) (s * k + s)).size = min (s * k + s) data.size - s * k := by simp
      have h3 := ih (by omega)
      have e : s * (k + 1) = s * k + s := by ring
      rw [sum_range_succ, sum_range_succ, e]
      by_cases hlt : s * k < data.size
      · rw [min_eq_right hlt.le] at h3
        rw [part_shift (data := data) (a := s * k) _ fun i hi => ?_] at h1
        · have h4 := part_add h3 (by rw [zero_add]; exact h1)
          rw [h2] at h4
          rw [← h4]; congr 1; omega
        · rw [h2] at hi
          rw [getD_lt _ _ (by rw [h2]; omega), getD_lt _ _ (by omega)]
          simp
      · have h5 : (data.extract (s * k) (s * k + s)).size = 0 := by rw [h2]; omega
        rw [h5] at h1
        obtain ⟨h6, h7⟩ := Prod.ext_iff.1 (Option.some.inj h1)
        simp only at h6 h7
        rw [← h6, ← h7, add_zero, add_zero, ← h3]; congr 1; omega
  have := key m le_rfl
  rwa [min_eq_left hs] at this

open Classical in
theorem part_spec {data : Array (Array Int)}
    (hr : ∀ i < data.size, Cone.Ray (En 9) univ (vecOf 9 (data.getD i #[]))) : ∀ {n u v : ℕ},
    n ≤ data.size → part data 0 n = some (u, v) →
      ∑ i ∈ range n, #(orbitF (data.getD i #[])) = u ∧
        ∑ i ∈ range n, #{Z ∈ orbitF (data.getD i #[]) | Joined Z} = v
  | 0, u, v, _, h => by
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Option.some.inj h)
    exact ⟨rfl, rfl⟩
  | n + 1, u, v, hn, h => by
    obtain ⟨u1, v1, u2, v2, h1, h2, rfl, rfl⟩ := part_succ h
    rw [zero_add] at h2
    obtain ⟨h3, h4⟩ := part_spec hr (by omega) h1
    obtain ⟨h5, h6⟩ := row_spec (hr n (by omega)) h2
    rw [sum_range_succ, sum_range_succ, h3, h4, h5, h6]
    exact ⟨rfl, rfl⟩

/-! ### The list of all zero sets -/

section
def RayCover (data : Array (Array Int)) : Prop :=
  (∀ i < data.size, Cone.Ray (En 9) univ (vecOf 9 (data.getD i #[]))) ∧
  ∀ v, Cone.Ray (En 9) univ v → zset univ v ∈ Orbits data {i | i < data.size}

variable {data : Array (Array Int)}

/-- Different points lie in different orbits. -/
theorem orbits_disjoint (hr : ∀ i < data.size, Cone.Ray (En 9) univ (vecOf 9 (data.getD i #[])))
    (hd : distinct data = true) {i j : ℕ} (hi : i < data.size) (hj : j < data.size)
    {Z : Finset (RowT 9)} (h1 : Z ∈ orbitF (data.getD i #[])) (h2 : Z ∈ orbitF (data.getD j #[])) :
    i = j := by
  obtain ⟨hp, hk⟩ := keys_nodup hd
  exact hk i hi j hj (key_of_orbit (hr i hi) (hr j hj) (hp i hi) (hp j hj) h1 h2)

open Classical in
/-- All zero sets, from the list. -/
noncomputable def allZ (data : Array (Array Int)) : Finset (Finset (RowT 9)) :=
  (range data.size).biUnion fun i => orbitF (data.getD i #[])

theorem zeros_eq (h : RayCover data) : Zeros = (allZ data : Set (Finset (RowT 9))) := by
  classical
  obtain ⟨hr, hall⟩ := show _ ∧ _ from h
  ext Z
  rw [mem_coe, allZ, mem_biUnion]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨i, hi, hZ⟩ := hall v hv
    exact ⟨i, mem_range.2 hi, mem_orbitF.2 hZ⟩
  · rintro ⟨i, hi, hZ⟩
    exact orbit_ray (hr i (mem_range.1 hi)) (mem_orbitF.1 hZ)

/-- **The number of vertices.** The metric polytope on nine sites has exactly
91,726,276,684,800 vertices. -/
theorem vertices_nine (h : RayCover data) (c : Census data) :
    ((metricPolytope 9).extremePoints ℝ).ncard = 91726276684800 := by
  classical
  have hr := h.1
  rw [← vertices_bij.injOn.ncard_image, vertices_bij.image_eq, zeros_eq h, Set.ncard_coe_finset, allZ,
    card_biUnion fun i hi j hj hne => disjoint_left.2 fun Z h1 h2 =>
      hne (orbits_disjoint hr c.distinct (mem_range.1 hi) (mem_range.1 hj) h1 h2)]
  exact (part_spec hr le_rfl c.counts).1

/-- **The number of extreme rays.** The cone of semimetrics on nine sites has exactly
2,550,642,533,560 extreme rays. -/
theorem extreme_rays_nine (h : RayCover data) (c : Census data) :
    (extremeRays (metricCone 9)).ncard = 2550642533560 := by
  classical
  have hr := h.1
  have e : {Z | Z ∈ Zeros ∧ Joined Z} = ((allZ data).filter Joined : Set (Finset (RowT 9))) := by
    ext Z
    rw [Set.mem_setOf_eq, zeros_eq h, mem_coe, mem_coe, mem_filter]
  rw [rays_card, e, Set.ncard_coe_finset, allZ, filter_biUnion,
    card_biUnion fun i hi j hj hne => disjoint_left.2 fun Z h1 h2 =>
      hne (orbits_disjoint hr c.distinct (mem_range.1 hi) (mem_range.1 hj) (mem_filter.1 h1).1
        (mem_filter.1 h2).1)]
  exact (part_spec hr le_rfl c.counts).2

/-! ### The orbits of the vertices -/

/-- The semimetric at a point of the list. -/
noncomputable def vertexOf (x : Array Int) : Fin 9 → Fin 9 → ℝ :=
  fun i j => (1 - matOf 9 x i j / (x.getD 0 0 : ℝ)) / 2

theorem centered_move (σ : Fin 9 → Bool) (π : Equiv.Perm (Fin 9)) (d : Fin 9 → Fin 9 → ℝ) :
    centered (move σ π d) = pull σ π (centered d) := by
  funext i j
  simp only [centered, move, pull]
  cases σ i <;> cases σ j <;> simp [Mom.sg] <;> ring

theorem move_comb (g h : Grp) (d : Fin 9 → Fin 9 → ℝ) :
    move g.1 g.2 (move h.1 h.2 d) = move (comb g h).1 (comb g h).2 d :=
  centered_inj (by rw [centered_move, centered_move, centered_move, pull_comb])

theorem move_id (d : Fin 9 → Fin 9 → ℝ) : move (fun _ => false) (Equiv.refl _) d = d := by
  funext i j; simp [move]

theorem move_inv (g : Grp) (d : Fin 9 → Fin 9 → ℝ) : ∃ h : Grp, move h.1 h.2 (move g.1 g.2 d) = d := by
  refine ⟨(fun i => g.1 (g.2.symm i), g.2.symm), ?_⟩
  rw [move_comb]
  have e : comb (fun i => g.1 (g.2.symm i), g.2.symm) g = (fun _ => false, Equiv.refl _) := by
    refine Prod.ext (funext fun i => ?_) (Equiv.ext fun i => ?_) <;> simp [comb]
  rw [e]; exact move_id d

theorem slack_move {x : Array Int} (h : 0 < (x.getD 0 0 : ℝ)) (g : Grp) :
    slack 1 (centered (move g.1 g.2 (vertexOf x))) =
      fun q => (x.getD 0 0 : ℝ)⁻¹ * slack (x.getD 0 0 : ℝ) (pull g.1 g.2 (matOf 9 x)) q := by
  rw [centered_move, ← slack_smul, inv_mul_cancel₀ h.ne']
  congr 1
  funext i j
  simp only [pull, centered, vertexOf]
  field_simp
  ring

theorem vertex_of_ray {x : Array Int} (hx : Cone.Ray (En 9) univ (vecOf 9 x)) (g : Grp) :
    move g.1 g.2 (vertexOf x) ∈ (metricPolytope 9).extremePoints ℝ ∧
      zset univ (slack 1 (centered (move g.1 g.2 (vertexOf x)))) = act x g := by
  have ht := ((ray_iff (by norm_num) (matOf_mat 9 x)).1 hx).1
  have h1 := slack_move ht g
  refine ⟨vertex_iff.2 ⟨?_, ?_⟩, ?_⟩
  · rw [centered_move]
    refine Mat.pull ⟨fun i j => ?_, fun i => ?_⟩ _ _
    · simp only [centered, vertexOf, (matOf_mat 9 x).symm i j]
    · simp only [centered, vertexOf, (matOf_mat 9 x).diag i]
      field_simp; ring
  · rw [h1]; exact Ray.scale (act_ray hx g) (inv_pos.2 ht)
  · rw [h1, act]
    ext q
    rw [mem_zero, mem_zero]
    exact ⟨fun h => (mul_eq_zero.1 h).resolve_left (inv_ne_zero ht.ne'), fun h => by rw [h, mul_zero]⟩

/-- **The orbits.** The list has 1,056,368 points. All of them are vertices of the metric polytope,
and every vertex arises from exactly one of them by a permutation and a switching. -/
theorem list_nine (h : RayCover data) (c : Census data) : data.size = 1056368 ∧
    (∀ i < data.size, vertexOf (data.getD i #[]) ∈ (metricPolytope 9).extremePoints ℝ) ∧
    ∀ d ∈ (metricPolytope 9).extremePoints ℝ,
      ∃! i, i < data.size ∧ ∃ σ π, d = move σ π (vertexOf (data.getD i #[])) := by
  have hr := h.1
  have hin : ∀ i < data.size, ∀ d, (∃ σ π, d = move σ π (vertexOf (data.getD i #[]))) →
      zset univ (slack 1 (centered d)) ∈ orbitF (data.getD i #[]) := by
    rintro i hi _ ⟨σ, π, rfl⟩
    rw [(vertex_of_ray (hr i hi) (σ, π)).2]
    exact mem_orbitF.2 ⟨σ, π, π.bijective, rfl⟩
  refine ⟨c.size, fun i hi => ?_, fun d hd => ?_⟩
  · have := (vertex_of_ray (hr i hi) (fun _ => false, Equiv.refl _)).1
    rwa [move_id] at this
  · have h1 : zset univ (slack 1 (centered d)) ∈ (allZ data : Set (Finset (RowT 9))) :=
      zeros_eq h ▸ vertices_bij.mapsTo hd
    classical
    rw [mem_coe, allZ, mem_biUnion] at h1
    obtain ⟨i, hi, h2⟩ := h1
    have hi := mem_range.1 hi
    obtain ⟨g, -, h3⟩ := mem_image.1 h2
    obtain ⟨h4, h5⟩ := vertex_of_ray (hr i hi) g
    have h6 : d = move g.1 g.2 (vertexOf (data.getD i #[])) :=
      vertices_bij.injOn hd h4 (h3.symm.trans h5.symm)
    exact ⟨i, ⟨hi, g.1, g.2, h6⟩, fun j hj =>
      orbits_disjoint hr c.distinct hj.1 hi (hin j hj.1 d hj.2) h2⟩

/-- **The number of orbits.** Under permutations and switchings the vertices of the metric polytope
on nine sites form exactly 1,056,368 orbits. -/
theorem orbits_nine (h : RayCover data) (c : Census data) :
    {O | ∃ d ∈ (metricPolytope 9).extremePoints ℝ, O = {e | ∃ σ π, e = move σ π d}}.ncard = 1056368 := by
  obtain ⟨hs, hv, hu⟩ := list_nine h c
  let O : ℕ → Set (Fin 9 → Fin 9 → ℝ) := fun i => {e | ∃ σ π, e = move σ π (vertexOf (data.getD i #[]))}
  have hself : ∀ i, vertexOf (data.getD i #[]) ∈ O i := fun i => ⟨_, _, (move_id _).symm⟩
  have e : {O | ∃ d ∈ (metricPolytope 9).extremePoints ℝ, O = {e | ∃ σ π, e = move σ π d}} =
      O '' (range data.size : Set ℕ) := by
    ext S
    constructor
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨i, ⟨hi, σ, π, rfl⟩, -⟩ := hu d hd
      refine ⟨i, mem_coe.2 (mem_range.2 hi), Set.ext fun e => ⟨?_, ?_⟩⟩
      · rintro ⟨τ, ρ, rfl⟩
        obtain ⟨g, hg⟩ := move_inv (σ, π) (vertexOf (data.getD i #[]))
        refine ⟨(comb (τ, ρ) g).1, (comb (τ, ρ) g).2, ?_⟩
        rw [← move_comb, hg]
      · rintro ⟨τ, ρ, rfl⟩
        exact ⟨_, _, move_comb (τ, ρ) (σ, π) _⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, hv i (mem_range.1 (mem_coe.1 hi)), rfl⟩
  rw [e, Set.InjOn.ncard_image, Set.ncard_coe_finset, card_range, hs]
  intro i hi j hj hij
  have hi := mem_range.1 (mem_coe.1 hi)
  have hj := mem_range.1 (mem_coe.1 hj)
  exact (hu _ (hv i hi)).unique ⟨hi, hself i⟩ ⟨hj, (hij ▸ hself i : _ ∈ O j)⟩

end

end NineSites.Topo
