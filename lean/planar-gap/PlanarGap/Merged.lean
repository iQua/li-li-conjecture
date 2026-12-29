import PlanarGap.Capacity
import PlanarGap.Planar

/-!
# The version with 27 vertices

Identify the vertex `R` of fan 1 with `L` of fan 2, and `R` of fan 2 with `L` of fan 3, and add the
capacities of parallel edges. The code, the routings and the bounds carry over.
-/

open Finset

namespace PlanarGap

/-- The image of a code if vertices are identified and parallel edges are merged. -/
def Code.image {V E V' E' J : Type} {N : Net V E} {N' : Net V' E'} {S : Sess V J} {A : Type}
    {v : J → ℕ} (P : Code N S A v) (f : V → V') (g : E → E')
    (h : ∀ e, N'.Joins (g e) (f (N.ends e).1) (f (N.ends e).2)) :
    Code N' ⟨fun j => f (S.src j), fun j => f (S.dst j)⟩ A v where
  ι := P.ι
  fin := P.fin
  edge := fun i => g (P.edge i)
  tx := fun i => f (P.tx i)
  rx := fun i => f (P.rx i)
  joins := by
    intro i
    have h1 := h (P.edge i)
    rcases P.joins i with h2 | h2 <;> rw [h2] at h1
    · exact h1
    · exact h1.symm
  time := P.time
  val := P.val
  causal := fun i x y hx hk => P.causal i x y (fun m hm => hx m (congrArg f hm))
    (fun k hk1 hk2 => hk k (congrArg f hk1) hk2)
  decode := fun m x y hx hk => P.decode m x y (fun m' hm => hx m' (congrArg f hm))
    (fun k hk1 => hk k (congrArg f hk1))

theorem Code.count_image {V E V' E' J : Type} [Fintype E] [DecidableEq E] [DecidableEq E']
    {N : Net V E} {N' : Net V' E'} {S : Sess V J} {A : Type} {v : J → ℕ} (P : Code N S A v)
    (f : V → V') (g : E → E') (h : ∀ e, N'.Joins (g e) (f (N.ends e).1) (f (N.ends e).2))
    (e' : E') : (P.image f g h).count e' = ∑ e with g e = e', P.count e := by
  unfold Code.count
  show (univ.filter fun i => g (P.edge i) = e').card = _
  rw [Finset.card_eq_sum_card_fiberwise (f := P.edge) (t := univ.filter fun e => g e = e')
    (by intro i hi; simpa using hi)]
  refine Finset.sum_congr rfl fun e he => ?_
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and] at he ⊢
  exact ⟨fun h => h.2, fun h => ⟨h ▸ he, h⟩⟩

/-- The network with 27 vertices. -/
def net27 : Net (Fin 27) (Fin 50) where
  ends e := pick 27 Data.endsM e

/-- Its capacities. -/
def cap27 (e : Fin 50) : ℕ := Data.capM.getD e 0

/-- The image of a vertex. -/
def mv (v : Fin 29) : Fin 27 := Fin.ofNat 27 (Data.mergeV.getD v 0)

/-- The image of an edge. -/
def me (e : Fin 52) : Fin 50 := Fin.ofNat 50 (Data.mergeE.getD e 0)

/-- Its sessions. -/
def sess27 : Sess (Fin 27) (Fin 60) := ⟨fun j => mv (sess.src j), fun j => mv (sess.dst j)⟩

/-- The edge `OZ`. -/
def oz27 : Fin 50 := 49

/-- The graph is simple, two pairs of vertices are identified, edge capacities are added, and the
sessions join distinct ordered pairs of distinct vertices. -/
theorem net27_basic :
    (∀ e, (net27.ends e).1 ≠ (net27.ends e).2) ∧
    (∀ e f, e ≠ f → net27.ends e ≠ net27.ends f ∧ net27.ends e ≠ (net27.ends f).swap) ∧
    (∀ u v, mv u = mv v ↔ u = v ∨ (u = 10 ∧ v = 18) ∨ (u = 18 ∧ v = 10) ∨
      (u = 19 ∧ v = 27) ∨ (u = 27 ∧ v = 19)) ∧
    (∀ e, net27.Joins (me e) (mv (net.ends e).1) (mv (net.ends e).2)) ∧
    (∀ e, cap27 e = ∑ f with me f = e, cap f) ∧ net27.ends oz27 = (0, 1) ∧
    (∀ j, sess27.src j ≠ sess27.dst j) ∧
    Function.Injective fun j => (sess27.src j, sess27.dst j) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  have : ∀ i j, (sess27.src i, sess27.dst i) = (sess27.src j, sess27.dst j) → i = j := by
    decide +kernel
  exact this

/-- It is planar. -/
theorem planar27 : ∃ pos : Fin 27 → ℝ × ℝ, net27.IsPlaneDrawing pos :=
  ⟨_, drawing_of_test (N := net27) (fun v : Fin 27 => Data.posM.getD v (0, 0)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)⟩

/-- Over every field, a linear code delivers `n` symbols per session in `n + 3` rounds. -/
theorem linear_code27 (F : Type) [Field F] (n : ℕ) :
    ∃ P : Code net27 sess27 F (fun _ => n), P.IsLinear ∧ P.InRounds cap27 (n + 3) := by
  have hj := net27_basic.2.2.2.1
  have h : ∃ P : Code net27 sess27 F (fun _ => 1 * n), P.IsLinear ∧ P.InRounds cap27 (n + 3) := by
    refine ⟨((scheme.code F).image mv me hj).pipeline n, ?_,
      ((scheme.code F).image mv me hj).pipeline_inRounds n (s := 4) scheme_stage (fun e => ?_)⟩
    · rintro ⟨i, b⟩
      exact scheme.pipeline_linear F n ⟨i, b⟩
    · rw [Code.count_image, net27_basic.2.2.2.2.1]
      exact Finset.sum_le_sum fun f _ => le_of_eq (scheme_count f)
  have e : (fun _ : Fin 60 => 1 * n) = fun _ => n := funext fun _ => Nat.one_mul n
  rwa [e] at h

/-- Distances between all vertices. -/
def distN27 (a b : Fin 27) : ℕ := (Data.distM.getD a []).getD b 0

theorem distN27_step : ∀ a e, distN27 a (net27.ends e).1 ≤ distN27 a (net27.ends e).2 + 1 ∧
    distN27 a (net27.ends e).2 ≤ distN27 a (net27.ends e).1 + 1 := by decide +kernel

theorem distN27_self : ∀ a, distN27 a a = 0 := by decide +kernel

theorem distN27_le {a b : Fin 27} {p : List (Fin 50 × Fin 27)} (h : net27.IsPath a p b) :
    (distN27 a b : ℝ) ≤ len (fun _ => 1) p := by
  have := potential_le (l := fun _ : Fin 50 => (1 : ℝ)) (fun v => (distN27 a v : ℝ)) (by
    intro e
    have h1 : (distN27 a (net27.ends e).1 : ℝ) ≤ distN27 a (net27.ends e).2 + 1 := by
      exact_mod_cast (distN27_step a e).1
    have h2 : (distN27 a (net27.ends e).2 : ℝ) ≤ distN27 a (net27.ends e).1 + 1 := by
      exact_mod_cast (distN27_step a e).2
    rw [abs_le]; constructor <;> linarith) p a b h.1
  simpa [distN27_self a] using this

/-- `Z` and all vertices of type `A, B, L, R`. -/
def bigSide27 (v : Fin 27) : Prop := ∃ u, bigSide u ∧ mv u = v

instance : DecidablePred bigSide27 := fun v => by unfold bigSide27; infer_instance

/-- Read a routing table and identify vertices and edges. -/
def merge (l : Table (Fin 29) (Fin 52) (Fin 60)) : Table (Fin 27) (Fin 50) (Fin 60) :=
  l.map fun y => (y.1, y.2.1.map fun s => (me s.1, mv s.2), y.2.2)

/-- The facts that determine the rates. -/
theorem curve27 : Curve net27 sess27 cap27 oz27 where
  big := by
    intro c r h
    have := h.cut bigSide27
    rw [sum_withCap _ _ _ (by decide +kernel)] at this
    have e1 : (∑ j with ¬ (bigSide27 (sess27.src j) ↔ bigSide27 (sess27.dst j)),
        (1 : Fin 60 → ℝ) j) = 60 := by
      have : (univ.filter fun j => ¬ (bigSide27 (sess27.src j) ↔ bigSide27 (sess27.dst j))).card =
          60 := by decide +kernel
      simp [this]
    have e2 : (∑ e with net27.Crosses bigSide27 e ∧ e ≠ oz27, cap27 e) = 24 := by decide +kernel
    rw [e1, e2] at this
    rw [le_div_iff₀ (by norm_num)]
    push_cast at this
    linarith
  one := by
    intro c r h
    have := h.cut (fun v => v = 7)
    have e1 : (∑ j with ¬ (sess27.src j = 7 ↔ sess27.dst j = 7), (1 : Fin 60 → ℝ) j) = 8 := by
      have : (univ.filter fun j => ¬ (sess27.src j = 7 ↔ sess27.dst j = 7)).card = 8 := by
        decide +kernel
      simp [this]
    have e2 : (∑ e with net27.Crosses (fun v => v = 7) e, withCap cap27 oz27 c e) = 8 := by
      have h1 : ∑ e with net27.Crosses (fun v => v = 7) e, cap27 e = 8 := by decide +kernel
      have h2 : ∀ e, net27.Crosses (fun v => v = 7) e → e ≠ oz27 := by decide +kernel
      have : ((∑ e with net27.Crosses (fun v => v = 7) e, cap27 e : ℕ) : ℝ) = 8 := by
        rw [h1]; norm_num
      rw [← this]
      push_cast
      refine Finset.sum_congr rfl fun e he => ?_
      simp [withCap, h2 e (by simpa using he)]
    rw [e1, e2] at this
    linarith
  dist := by
    intro c r h
    have := Routable.weighted h (l := fun _ => 1) (fun _ => zero_le_one)
      (d := fun j => (distN27 (sess27.src j) (sess27.dst j) : ℝ)) (fun _ => Nat.cast_nonneg _)
      (fun j p hp => distN27_le hp)
    have e1 : ∑ j, (distN27 (sess27.src j) (sess27.dst j) : ℝ) * (r * (1 : Fin 60 → ℝ) j) =
        228 * r := by
      have h0 : ∑ j, distN27 (sess27.src j) (sess27.dst j) = 228 := by decide +kernel
      have h1 : ((∑ j, distN27 (sess27.src j) (sess27.dst j) : ℕ) : ℝ) = 228 := by
        rw [h0]; norm_num
      rw [← h1]; push_cast
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by simp
    have e2 : ∑ e, (1 : ℝ) * withCap cap27 oz27 c e = 189 + c := by
      have := sum_withCap cap27 oz27 (fun _ => True) trivial c
      have h2 : (∑ e with True ∧ e ≠ oz27, cap27 e) = 189 := by decide +kernel
      rw [h2] at this
      simpa using this
    rw [e1, e2] at this
    rw [le_div_iff₀ (by norm_num)]
    linarith
  zero := by
    have := (route_of_table (N := net27) (S := sess27) (cap := cap27) (o := oz27) (D := 5) (a := 0)
      (b := 1) (p := 2) (q := 5) (by norm_num) (by norm_num) (by norm_num)
      (merge (readTable ses60 Data.routeZero)) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)).routable
    show Routable net27 sess27 (withCap cap27 oz27 0) fun j => 2 / 5 * (1 : Fin 60 → ℝ) j
    simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, zero_div] using this
  low := by
    have := (route_of_table (N := net27) (S := sess27) (cap := cap27) (o := oz27) (D := 112)
      (a := 489) (b := 14) (p := 55) (q := 56) (by norm_num) (by norm_num) (by norm_num)
      (merge lowTable) (by decide +kernel) (by decide +kernel) (by decide +kernel)).routable
    show Routable net27 sess27 (withCap cap27 oz27 (489 / 14)) fun j => 55 / 56 * (1 : Fin 60 → ℝ) j
    simpa only [Nat.cast_ofNat] using this
  top := by
    have := (route_of_table (N := net27) (S := sess27) (cap := cap27) (o := oz27) (D := 176)
      (a := 39) (b := 1) (p := 1) (q := 1) (by norm_num) (by norm_num) (by norm_num)
      (merge topTable) (by decide +kernel) (by decide +kernel) (by decide +kernel)).routable
    show Routable net27 sess27 (withCap cap27 oz27 39) fun j => 1 * (1 : Fin 60 → ℝ) j
    simpa only [Nat.cast_ofNat, Nat.cast_one, div_one] using this
  code := by
    obtain ⟨P, hP⟩ := scheme_ach
    refine ⟨P.image mv me net27_basic.2.2.2.1, fun e => ?_⟩
    refine (Code.count_image P mv me net27_basic.2.2.2.1 e).trans ?_
    rw [net27_basic.2.2.2.2.1]
    exact Finset.sum_congr rfl fun f _ => hP f
  cap38 := by decide +kernel

end PlanarGap
