import NineSites.FiveCheck
import NineSites.CoordSound
import NineSites.Farkas

set_option autoImplicit false

/-! # The rays of the cone of five sites -/
namespace NineSites.Met
open Finset Module NineSites.Mom NineSites.Topo

variable {n : ℕ}

/-- Coordinates: the diagonal value and one value for every ordered pair `i < j`. -/
def matP (x : Option {p : Fin n × Fin n // p.1 < p.2} → ℝ) (i j : Fin n) : ℝ :=
  if h : i < j then x (some ⟨(i, j), h⟩) else if h : j < i then x (some ⟨(j, i), h⟩) else x none

theorem dim_En_le (n : ℕ) :
    Cone.dim (En n) univ ≤ Fintype.card {p : Fin n × Fin n // p.1 < p.2} + 1 := by
  let L : (Option {p : Fin n × Fin n // p.1 < p.2} → ℝ) →ₗ[ℝ] (RowT n → ℝ) :=
    { toFun := fun x => slack (x none) (matP x)
      map_add' := fun x y => by
        funext ⟨⟨i, j, k, b, c⟩, h1, h2⟩
        have h3 : i < k := lt_trans h1 h2
        simp only at h1 h2
        simp only [slack, rho, matP, h1, h2, h3, dite_true, Pi.add_apply]; ring
      map_smul' := fun c x => by
        funext ⟨⟨i, j, k, b, d⟩, h1, h2⟩
        have h3 : i < k := lt_trans h1 h2
        simp only at h1 h2
        simp only [slack, rho, matP, h1, h2, h3, dite_true, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]; ring }
  have hle : En n ≤ LinearMap.range L := by
    intro y hy
    obtain ⟨t, r, hm, rfl⟩ := mem_En.1 hy
    refine ⟨fun o => match o with | none => t | some p => r p.1.1 p.1.2, ?_⟩
    funext ⟨⟨i, j, k, b, d⟩, h1, h2⟩
    have h3 : i < k := lt_trans h1 h2
    simp only at h1 h2
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, slack, rho, matP, h1, h2, h3, dite_true]
  have h1 : Cone.dim (En n) univ ≤ finrank ℝ (En n) := Submodule.finrank_map_le _ _
  have h2 := Submodule.finrank_mono hle
  have h3 := LinearMap.finrank_range_le L
  rw [finrank_fintype_fun_eq_card, Fintype.card_option] at h3
  omega

/-- The rows of five sites in the order of the program. -/
def ws5 (p : ℕ) : RowT 5 := (front5 ++ rest5).getD p ⟨(0, 1, 2, false, false), by decide⟩

theorem mem_rows5 : ∀ q : RowT 5, ∃ p < 40, ws5 p = q := by decide +kernel

theorem firstRows5 : firstRows ws5 40 = univ := by
  ext q
  obtain ⟨p, hp, rfl⟩ := mem_rows5 q
  exact ⟨fun _ => mem_univ _, fun _ => mem_firstRows hp⟩

theorem lists_enc {n : ℕ} {ws : ℕ → RowT n} {l : List (RowT n)}
    (h : ∀ p q, l[p]? = some q → ws p = q) : Lists (vecOf n) ws (l.map enc) 0 := by
  intro p q hq x
  rw [List.getElem?_map, Option.map_eq_some_iff] at hq
  obtain ⟨q', h1, rfl⟩ := hq
  rw [zero_add, h p q' h1]
  exact ev_enc x q'

theorem ws5_get (p : ℕ) (q : RowT 5) (h : (front5 ++ rest5)[p]? = some q) : ws5 p = q := by
  unfold ws5
  rw [List.getD_eq_getElem?_getD, h]; rfl

theorem beq_mask {m m' : Mask} (h : (m == m') = true) : m = m' := by
  by_contra hne
  have : (m == m') = false → False := fun h' => by rw [h] at h'; exact absurd h' (by decide)
  cases m; cases m'
  simp only [Mask.mk.injEq] at hne
  have h2 : ((_ == _) && ((_ == _) && (_ == _))) = true := h
  simp only [Bool.and_eq_true, beq_iff_eq] at h2
  exact hne ⟨h2.1, h2.2.1, h2.2.2⟩

/-- Every ray of the cone of five sites has the zero set of a listed vector. -/
theorem five_known {y : RowT 5 → ℝ} (hy : Cone.Ray (En 5) univ y) : ∃ s < 16,
    Cone.zset univ y = Cone.zset univ (vecOf 5 (cut5 s)) ∨
    Cone.zset univ y = Cone.zset univ (vecOf 5 (third5 s)) := by
  have hc := check5_true
  unfold check5 at hc
  cases hl : rays (front5.map enc) (rest5.map enc) duals5 with
  | none => rw [hl] at hc; exact absurd hc (by decide)
  | some l =>
  rw [hl] at hc
  have hlen : (front5.map enc).length + (rest5.map enc).length = 40 := by decide
  have hws : Lists (vecOf 5) ws5 (front5.map enc ++ rest5.map enc) 0 := by
    rw [← List.map_append]; exact lists_enc ws5_get
  have hd : Cone.dim (En 5) (firstRows ws5 40) ≤ (front5.map enc).length := by
    rw [firstRows5]
    refine (dim_En_le 5).trans ?_
    decide
  have h := (rays_sound (vecOf_mem 5) hl hws (by rw [hlen]; exact hd)).2 y (by
    rw [hlen, firstRows5]; exact hy)
  rw [hlen] at h
  obtain ⟨v, hv, hz⟩ := h
  have h1 := List.all_eq_true.1 hc v hv
  obtain ⟨m, hm, h2⟩ := List.any_eq_true.1 h1
  have h3 := beq_mask h2
  -- the zero set of a listed vector
  have hlist : ∀ x : Array Int, v.z = zeros x rows5 0 ⟨0, 0, 0⟩ →
      Cone.zset univ y = Cone.zset univ (vecOf 5 x) := by
    intro x hx
    ext q
    obtain ⟨p, hp, rfl⟩ := mem_rows5 q
    have h4 := has_zeros (val := vecOf 5) (ws := ws5) x rows5 0 ⟨0, 0, 0⟩ (by
      unfold rows5; exact lists_enc ws5_get) (by decide) p (by omega)
    rw [← hx, hz p (by omega), has_empty] at h4
    have h5 : rows5.length = 40 := by decide
    rw [h5] at h4
    rw [Cone.mem_zset, Cone.mem_zset]
    simp only [mem_univ, true_and]
    constructor
    · intro h0
      rcases h4.1 ⟨hp, h0⟩ with h | ⟨_, _, h⟩
      · exact absurd h (by decide)
      · exact h
    · exact fun h0 => (h4.2 (Or.inr ⟨Nat.zero_le _, by omega, h0⟩)).2
  unfold known5 at hm
  rw [List.mem_append, List.mem_map, List.mem_map] at hm
  rcases hm with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
  · exact ⟨s, List.mem_range.1 hs, Or.inl (hlist _ h3)⟩
  · exact ⟨s, List.mem_range.1 hs, Or.inr (hlist _ h3)⟩

/-- The constant vector `2/3` in centered coordinates. -/
def third {V : Type} [DecidableEq V] (i j : V) : ℝ := if i = j then 3 else -1

theorem table5 : ∀ s < 16, (cut5 s).getD 0 0 = 1 ∧ (third5 s).getD 0 0 = 3 ∧
    ∀ i j : Fin 5, i < j →
      (cut5 s).getD (entry i j) 0 = (if s.testBit i == s.testBit j then 1 else -1) ∧
      (third5 s).getD (entry i j) 0 = (if s.testBit i == s.testBit j then -1 else 1) := by
  decide +kernel

theorem cast_sg (a b : Bool) :
    (((if a == b then 1 else -1 : ℤ)) : ℝ) = sg a * sg b := by
  cases a <;> cases b <;> norm_num [sg]

theorem cast_sg' (a b : Bool) :
    (((if a == b then -1 else 1 : ℤ)) : ℝ) = sg a * sg b * -1 := by
  cases a <;> cases b <;> norm_num [sg]

theorem five {y : RowT 5 → ℝ} (hy : Cone.Ray (En 5) univ y) : ∃ x : Fin 5 → Bool,
    Cone.zset univ y = Cone.zset univ (slack 1 (cutM x)) ∨
    Cone.zset univ y = Cone.zset univ (slack 3 (pull x id third)) := by
  obtain ⟨s, hs, h⟩ := five_known hy
  obtain ⟨h1, h2, h3⟩ := table5 s hs
  refine ⟨fun i => s.testBit i, h.imp (fun h => h.trans ?_) fun h => h.trans ?_⟩
  · congr 1
    unfold vecOf
    rw [h1]
    norm_num only [Int.cast_one]
    congr 1
    funext i j
    unfold matOf cutM
    rcases lt_trichotomy i j with h' | rfl | h'
    · rw [ite_eq_right h'.ne, ite_eq_left h', (h3 i j h').1]
      exact cast_sg _ _
    · rw [ite_eq_left rfl, h1, sg_mul_self]; norm_num
    · rw [ite_eq_right h'.ne', ite_eq_right (not_lt.2 h'.le), (h3 j i h').1]
      exact (cast_sg _ _).trans (mul_comm _ _)
  · congr 1
    unfold vecOf
    rw [h2]
    have e : ((3 : ℤ) : ℝ) = 3 := by norm_num
    rw [e]
    congr 1
    funext i j
    unfold matOf pull third
    rcases lt_trichotomy i j with h' | rfl | h'
    · rw [ite_eq_right h'.ne, ite_eq_left h', (h3 i j h').2]
      simp only [id, h'.ne, if_false]
      exact cast_sg' _ _
    · rw [ite_eq_left rfl, h2, sg_mul_self]; norm_num
    · rw [ite_eq_right h'.ne', ite_eq_right (not_lt.2 h'.le), (h3 j i h').2]
      simp only [id, h'.ne', if_false]
      exact (cast_sg' _ _).trans (by ring)

end NineSites.Met
