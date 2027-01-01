import NineSites.GeneralSound
import NineSites.Loss.Reduce

set_option autoImplicit false

/-! # The certificate checkers for protocols with losses

An accepted certificate proves the price inequality with an error `K * loss`, where `K` depends only
on the certificate. -/
namespace NineSites
open Finset
namespace Checker

/-- **Signed certificates.** -/
theorem check_loss {flow : Flow} {D : Table} {c : Cert} (h : checkWith flow D c = true) :
    ∃ K, PriceLoss (dist D) K := by
  unfold checkWith at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, all9_iff, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hmet, hscale⟩, hcov⟩, hpay⟩ := h
  obtain ⟨hd, hpos⟩ := isMetric_sound hmet
  refine ⟨_, priceLoss_of_signed hd hpos (cutSet c.cuts) (cutWt c.cuts) c.scale
    (by exact_mod_cast hscale) ?_ ?_⟩
  · intro s t hst
    have h1 := (hcov s t).resolve_left (by simp [isMax_of hst])
    have h2 : ((c.scale * D.at s t : ℕ) : ℝ) ≤ ((cover c.cuts s t : Int) : ℝ) := by
      exact_mod_cast h1
    rw [cover_cast, ← sum_fin_get c.cuts (fun c => if sep (toSet c.1) s t then ((c.2 : Int) : ℝ) else 0)] at h2
    push_cast at h2
    exact h2
  · have key : ∀ x y : Fin 9, x < y → Primitive (dist D) x y →
        Pays (Maximal' (dist D)) (cutSet c.cuts) (cutWt c.cuts) (c.scale * dist D x y) x y := by
      intro x y hlt hp
      have h1 : payOne flow (fun x => (#[nbr D 0, nbr D 1, nbr D 2, nbr D 3, nbr D 4, nbr D 5, nbr D 6,
          nbr D 7, nbr D 8] : Array Nat).getD x.val 0) c.cuts (c.scale * D.at x y) x y = true := by
        rcases hpay x y with (h | h) | h
        · simp [isPrim_of hp] at h
        · simp at h; exact absurd hlt (not_lt.2 h)
        · exact h
      have h2 := payOne_sound (Dm := Maximal' (dist D)) (fun v i hvi => by
        have := mem_nbr (isMax_of hvi)
        fin_cases v <;> simpa using this) h1
      simpa [dist] using h2
    intro x y hp
    rcases lt_trichotomy x y with h1 | h1 | h1
    · exact key x y h1 hp
    · exact absurd h1 hp.1
    · have := (key y x h1 (primitive_symm hd hp)).swap (fun a b => maximal_symm hd)
      rwa [hd.symm x y]

namespace Lossy

section Values
variable {I τ : Type} [Fintype I] [Fintype τ] [LinearOrder τ]

theorem rel_on (F T : Nat) : rel (F &&& sq T) = Noisy.on (rel F) (toSet T) := Checker.rel_on F T

/-- The value of a coordinate on a protocol. -/
noncomputable def keyVal (P : Noisy (Fin 9) I τ) : Key → ℝ
  | .pay x y => P.C x y + P.C y x
  | .rate x y => P.R x y
  | .q x y W U => P.Q x y (toSet W) (rel U)
  | .g F U => P.G (rel F) (rel U)

theorem keyVal_nonneg (P : Noisy (Fin 9) I τ) (k : Key) : 0 ≤ keyVal P k := by
  cases k
  · exact add_nonneg (P.C_nonneg _ _) (P.C_nonneg _ _)
  · exact sum_nonneg fun i _ => by split_ifs; exacts [P.rate_nonneg i, le_rfl]
  · exact P.Q_nonneg _ _ _ _
  · exact P.G_nonneg _ _

theorem grid_msgs (P : Noisy (Fin 9) I τ) (f : Fin 9 → Fin 9 → ℝ) :
    ∑ x, ∑ y, f x y * P.R x y = ∑ i, f (P.src i) (P.dst i) * P.rate i := by
  simp only [Noisy.R, mul_sum]
  rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [ite_and, mul_ite, mul_zero]
  simp [Finset.sum_ite_eq]

theorem grid_links (P : Noisy (Fin 9) I τ) (f : Fin 9 → Fin 9 → ℝ) :
    ∑ x, ∑ y, f x y * P.C x y = ∑ t, f (P.tail t) (P.head t) * P.cost t := by
  simp only [Noisy.C, mul_sum]
  rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [ite_and, mul_ite, mul_zero]
  simp [Finset.sum_ite_eq]

theorem rateTerms_val (P : Noisy (Fin 9) I τ) (a : Int) (U : Nat) :
    tsum (keyVal P) (rateTerms a U) = (a : ℝ) * P.hidden (rel U) := by
  classical
  unfold rateTerms
  rw [tsum_grid (keyVal P) (pm U) (fun x y => .rate x y) (fun _ _ => a)]
  have := grid_msgs P (fun x y => if pm U x y = true then (a : ℝ) else 0)
  simp only [ite_mul, zero_mul] at this
  simp only [keyVal]
  rw [this, Noisy.hidden, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : pm U (P.src i) (P.dst i) = true
  · rw [if_pos h, if_pos (show rel U _ _ from h)]
  · rw [if_neg h, if_neg (show ¬ rel U _ _ from h), mul_zero]

theorem splitTerms_val (P : Noisy (Fin 9) I τ) (a : Int) :
    ∀ (cs : List Nat) (F U : Nat) (ts : List Term), splitTerms a cs F U = some ts →
      |tsum (keyVal P) ts - (a : ℝ) * P.G (rel F) (rel U)| ≤ cs.length * |(a : ℝ)| * P.loss
  | [], F, U, ts, h => by
    simp only [splitTerms] at h
    split_ifs at h with hU
    simp only [Option.some.injEq] at h
    subst h
    simp only [all9_iff, Bool.not_eq_true'] at hU
    rw [P.G_eq_zero (fun x y h => by unfold rel at h; rw [hU x y] at h; exact absurd h (by simp))]
    simp
  | T :: cs, F, U, ts, h => by
    simp only [splitTerms] at h
    by_cases hF : (F == (F &&& sq T) ||| (F &&& sq (511 ^^^ T))) = true
    swap
    · rw [ite_eq_right hF] at h; exact absurd h (by simp)
    rw [ite_eq_left hF] at h
    have hcross : ∀ x y, rel F x y → (x ∈ toSet T ↔ y ∈ toSet T) := by
      intro x y hxy
      rw [beq_iff_eq.1 hF, rel_or] at hxy
      rcases hxy with h | h
      · rw [rel_on] at h; exact iff_of_true h.2.1 h.2.2
      · rw [rel_on, toSet_compl] at h
        exact iff_of_false (by simpa using h.2.1) (by simpa using h.2.2)
    have hs := P.G_split (U := rel U) (toSet T) hcross
    have hs' : |(a : ℝ) * (P.G (rel (F &&& sq T)) (rel (U &&& sq T)) +
        P.G (rel (F &&& sq (511 ^^^ T))) (rel (U &&& sq (511 ^^^ T)))) - a * P.G (rel F) (rel U)| ≤
        |(a : ℝ)| * P.loss := by
      rw [← mul_sub, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [rel_on, rel_on, rel_on, rel_on, toSet_compl, abs_le]
      constructor <;> linarith [P.loss_nonneg, hs.1, hs.2]
    have e : ((T :: cs).length : ℝ) * |(a : ℝ)| * P.loss =
        cs.length * |(a : ℝ)| * P.loss + |(a : ℝ)| * P.loss := by
      push_cast [List.length_cons]; ring
    rw [e]
    split_ifs at h with hU0
    · have ih := splitTerms_val P a cs _ _ ts h
      have h0 : P.G (rel (F &&& sq T)) (rel (U &&& sq T)) = 0 := by
        rw [beq_iff_eq.1 hU0]
        exact P.G_eq_zero fun x y h => by simp [rel, pm] at h
      rw [h0, zero_add] at hs'
      exact (abs_sub_le _ _ _).trans (add_le_add ih hs')
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
      have ih := splitTerms_val P a cs _ _ r hr
      refine (abs_sub_le _ _ _).trans (add_le_add (le_of_eq_of_le ?_ ih) hs')
      rw [tsum_cons]
      simp only [keyVal]
      congr 1
      ring

variable {L : Nat}

theorem residualTerms_val (P : Noisy (Fin 9) I τ) (hL : ∀ t, rel L (P.tail t) (P.head t))
    {a : Int} {F U : Nat} {cs : List Nat} {ts : List Term}
    (h : residualTerms L a F U cs = some ts) :
    |tsum (keyVal P) ts - (a : ℝ) * P.G (rel F) (rel U)| ≤ (cs.length + 1) * |(a : ℝ)| * P.loss := by
  have h0 := P.loss_nonneg
  unfold residualTerms at h
  split_ifs at h with hF
  · simp only [Option.some.injEq] at h
    subst h
    have := P.G_all (U := rel U) hL
    rw [beq_iff_eq.1 hF, rateTerms_val, ← mul_sub, abs_mul]
    have h1 : |P.hidden (rel U) - P.G (rel L) (rel U)| ≤ P.loss := by
      rw [abs_le]; constructor <;> linarith [this.1, this.2]
    have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (a : ℝ))
    have h3 : 0 ≤ (cs.length : ℝ) * |(a : ℝ)| * P.loss := by positivity
    linarith
  · have := splitTerms_val P a cs F U ts h
    have h3 : 0 ≤ |(a : ℝ)| * P.loss := by positivity
    linarith

/-- Every accepted row is a valid inequality, up to an error. -/
theorem rowTerms_ge {r : Row} {ts : List Term} (h : rowTerms L r = some ts) :
    ∃ K : ℝ, ∀ {I τ : Type} [Fintype I] [Fintype τ] [LinearOrder τ] (P : Noisy (Fin 9) I τ),
      (∀ t, rel L (P.tail t) (P.head t)) → -(K * P.loss) ≤ tsum (keyVal P) ts := by
  cases r with
  | qord k x y W U W' U' =>
    simp only [rowTerms] at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true] at hc
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨0, fun P hL => ?_⟩
    have h1 := P.Q_mono x y (W := toSet W) (W' := toSet W') (U := rel U) (U' := rel U')
      (fun i hi => by rw [mem_toSet] at hi ⊢; exact mem_of_and hc.1.1 hi)
      (fun a b hab => by rw [mem_toSet]; exact (pm_rows W a b).1 (rel_sub hc.2 hab))
      (fun a b hab => rel_sub hc.1.2 hab)
    have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) k)
    simp only [tsum_cons, tsum_nil, keyVal]
    push_cast
    linarith
  | qsum a W U cs =>
    simp only [rowTerms] at h
    split_ifs at h with hc
    obtain ⟨x, y, hx, hy, rfl⟩ := app3_some h
    simp only [Option.some.injEq] at hx
    subst hx
    have hsrc : ∀ x y, rel U x y → x ∈ toSet W := fun a b hab => by
      rw [mem_toSet]; exact (pm_rows W a b).1 (rel_sub hc hab)
    refine ⟨(cs.length + 1) * |(a : ℝ)| + |(a : ℝ)|, fun P hL => ?_⟩
    have e1 := P.prefix_identity (L := rel L) (U := rel U) hL (toSet W) hsrc
    rw [P.sum_out] at e1
    have e3 := residualTerms_val P hL hy
    rw [rel_on] at e3
    rw [tsum_append, tsum_append, rateTerms_val,
      tsum_grid (keyVal P) (fun x y => mem W x && !mem W y && pm L x y) (fun x y => .q x y W U)
        (fun _ _ => a)]
    have e2 : ∑ x, ∑ y, (if (mem W x && !mem W y && pm L x y) = true then
        (a : ℝ) * keyVal P (.q x y W U) else 0) =
        (a : ℝ) * ∑ x, ∑ y, if x ∈ toSet W ∧ y ∉ toSet W then P.Q x y (toSet W) (rel U) else 0 := by
      simp only [mul_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      simp only [Bool.and_eq_true, Bool.not_eq_true', mem_toSet, Bool.not_eq_true, keyVal]
      by_cases h1 : mem W x = true ∧ mem W y = false
      · by_cases h2 : pm L x y = true
        · simp [h1, h2]
        · have hz : P.Q x y (toSet W) (rel U) = 0 := by
            refine sum_eq_zero fun t _ => ?_
            rw [if_neg]
            rintro ⟨rfl, rfl⟩
            exact h2 (hL t)
          simp [h1, h2, hz]
      · rw [if_neg (fun h => h1 h.1), if_neg h1, mul_zero]
    rw [e2]
    set X := ∑ x, ∑ y, if x ∈ toSet W ∧ y ∉ toSet W then P.Q x y (toSet W) (rel U) else 0
    have e4 : |X - (P.hidden (rel U) - P.G (Noisy.on (rel L) (toSet W)) (rel U))| ≤ P.loss := by
      rw [abs_le]; constructor <;> linarith [e1.1, e1.2, P.loss_nonneg]
    have e5 := mul_le_mul_of_nonneg_left e4 (abs_nonneg (a : ℝ))
    rw [← abs_mul, mul_sub, mul_sub] at e5
    have e6 := (abs_le.1 e5).1
    have e7 := (abs_le.1 e3).1
    push_cast at e7 ⊢
    linarith
  | budget k x y W U W' U' =>
    simp only [rowTerms, Option.some.injEq] at h
    subst h
    refine ⟨0, fun P hL => ?_⟩
    have h1 := P.Q_le_C x y (toSet W) (rel U)
    have h2 := P.Q_le_C y x (toSet W') (rel U')
    have := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (Nat.cast_nonneg (α := ℝ) k)
    simp only [tsum_cons, tsum_nil, keyVal]
    push_cast
    linarith
  | sub k F U F' U' c1 c2 c3 c4 =>
    simp only [rowTerms] at h
    obtain ⟨x, y, hx, hy, rfl⟩ := app3_some h
    obtain ⟨x1, x2, h1, h2, rfl⟩ := app3_some hx
    obtain ⟨x3, x4, h3, h4, rfl⟩ := app3_some hy
    refine ⟨(c1.length + 1) * |((k : Int) : ℝ)| + (c2.length + 1) * |((k : Int) : ℝ)| +
      (c3.length + 1) * |((k : Int) : ℝ)| + (c4.length + 1) * |((k : Int) : ℝ)|, fun P hL => ?_⟩
    simp only [tsum_append]
    have e1 := (abs_le.1 (residualTerms_val P hL h1)).1
    have e2 := (abs_le.1 (residualTerms_val P hL h2)).1
    have e3 := (abs_le.1 (residualTerms_val P hL h3)).1
    have e4 := (abs_le.1 (residualTerms_val P hL h4)).1
    rw [rel_or, rel_or] at e1
    rw [rel_and, rel_and] at e2
    have := mul_le_mul_of_nonneg_left (P.G_super (rel F) (rel F') (rel U) (rel U'))
      (Nat.cast_nonneg (α := ℝ) k)
    push_cast [abs_neg] at e1 e2 e3 e4 ⊢
    linarith
  | mon k F U F' U' c1 c2 =>
    simp only [rowTerms] at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨x, y, hx, hy, rfl⟩ := app3_some h
    refine ⟨(c1.length + 1) * |((k : Int) : ℝ)| + (c2.length + 1) * |((k : Int) : ℝ)|,
      fun P hL => ?_⟩
    rw [tsum_append]
    have e1 := (abs_le.1 (residualTerms_val P hL hx)).1
    have e2 := (abs_le.1 (residualTerms_val P hL hy)).1
    have := mul_le_mul_of_nonneg_left (P.G_mono (F := rel F) (F' := rel F') (U := rel U) (U' := rel U')
      (fun _ _ h => rel_sub hc.1 h) (fun _ _ h => rel_sub hc.2 h)) (Nat.cast_nonneg (α := ℝ) k)
    push_cast [abs_neg] at e1 e2 ⊢
    linarith

theorem allTerms_ge : ∀ (rs : List Row) (ts : List Term), allTerms L rs = some ts →
    ∃ K : ℝ, ∀ {I τ : Type} [Fintype I] [Fintype τ] [LinearOrder τ] (P : Noisy (Fin 9) I τ),
      (∀ t, rel L (P.tail t) (P.head t)) → -(K * P.loss) ≤ tsum (keyVal P) ts
  | [], ts, h => by
    simp only [allTerms, Option.some.injEq] at h
    subst h
    exact ⟨0, fun P _ => by simp⟩
  | r :: rs, ts, h => by
    simp only [allTerms] at h
    obtain ⟨x, y, hx, hy, rfl⟩ := app3_some h
    obtain ⟨K1, h1⟩ := rowTerms_ge hx
    obtain ⟨K2, h2⟩ := allTerms_ge rs y hy
    refine ⟨K1 + K2, fun P hL => ?_⟩
    rw [tsum_append]
    linarith [h1 P hL, h2 P hL]

theorem slackTerms_val {D : Table} (hd : Semimetric (dist D)) (P : Noisy (Fin 9) I τ)
    (hL : ∀ t, Primitive (dist D) (P.tail t) (P.head t))
    (hM : ∀ i, P.src i = P.dst i ∨ Maximal' (dist D) (P.src i) (P.dst i)) (scale : Nat) :
    tsum (keyVal P) (slackTerms D (pairMask (isPrim D)) (pairMask (isMax D)) scale) =
      scale * (∑ i, dist D (P.src i) (P.dst i) * P.rate i -
        ∑ t, dist D (P.tail t) (P.head t) * P.cost t) := by
  unfold slackTerms
  rw [tsum_append,
    tsum_grid (keyVal P) (fun x y => decide (x.val < y.val) && pm (pairMask (isPrim D)) x y)
      (fun x y => .pay x y) (fun x y => -((scale * D.at x y : Nat) : Int)),
    tsum_grid (keyVal P) (pm (pairMask (isMax D))) (fun x y => .rate x y)
      (fun x y => ((scale * D.at x y : Nat) : Int))]
  -- requests
  have e1 : ∑ x, ∑ y, (if pm (pairMask (isMax D)) x y = true then
      ((((scale * D.at x y : Nat) : Int)) : ℝ) * keyVal P (.rate x y) else 0) =
      scale * ∑ i, dist D (P.src i) (P.dst i) * P.rate i := by
    rw [← grid_msgs P (dist D), mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [keyVal, dist]
    split_ifs with h
    · push_cast; ring
    · have hz : dist D x y * P.R x y = 0 := by
        by_cases hxy : x = y
        · subst hxy; rw [hd.self, zero_mul]
        · have : P.R x y = 0 := by
            refine sum_eq_zero fun i _ => ?_
            rw [if_neg]
            rintro ⟨rfl, rfl⟩
            rcases hM i with h' | h'
            · exact hxy h'
            · exact h ((pm_pairMask _ _ _).2 (isMax_of h'))
          rw [this, mul_zero]
      unfold dist at hz
      rw [hz, mul_zero]
  -- links
  have hC : ∀ x y, ¬ pm (pairMask (isPrim D)) x y = true → P.C x y = 0 ∧ P.C y x = 0 := by
    intro x y h
    constructor <;> refine sum_eq_zero fun t _ => ?_ <;> rw [if_neg]
    · rintro ⟨rfl, rfl⟩
      exact h ((pm_pairMask _ _ _).2 (isPrim_of (hL t)))
    · rintro ⟨rfl, rfl⟩
      exact h ((pm_pairMask _ _ _).2 (isPrim_of (primitive_symm hd (hL t))))
  have e2 : ∑ x, ∑ y, (if (decide (x.val < y.val) && pm (pairMask (isPrim D)) x y) = true then
      ((-((scale * D.at x y : Nat) : Int) : Int) : ℝ) * keyVal P (.pay x y) else 0) =
      -(scale * ∑ t, dist D (P.tail t) (P.head t) * P.cost t) := by
    rw [← grid_links P (dist D)]
    have h1 : ∀ x y : Fin 9, (if (decide (x.val < y.val) && pm (pairMask (isPrim D)) x y) = true then
        ((-((scale * D.at x y : Nat) : Int) : Int) : ℝ) * keyVal P (.pay x y) else 0) =
        -(scale * ((if x < y then dist D x y * P.C x y else 0) +
          (if x < y then dist D y x * P.C y x else 0))) := by
      intro x y
      by_cases hlt : x < y
      · by_cases hp : pm (pairMask (isPrim D)) x y = true
        · rw [if_pos (by simp [hp]; exact hlt), if_pos hlt, if_pos hlt, hd.symm y x]
          simp only [keyVal, dist]
          push_cast
          ring
        · rw [if_neg (by simp [hp]), if_pos hlt, if_pos hlt, (hC x y hp).1, (hC x y hp).2]
          simp
      · rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact fun h => hlt h.1),
          if_neg hlt, if_neg hlt]
        simp
    have h2 : ∀ x y : Fin 9, dist D x y * P.C x y =
        (if x < y then dist D x y * P.C x y else 0) + (if y < x then dist D x y * P.C x y else 0) := by
      intro x y
      rcases lt_trichotomy x y with h | h | h
      · rw [if_pos h, if_neg h.not_gt, add_zero]
      · subst h; rw [hd.self]; simp
      · rw [if_neg h.not_gt, if_pos h, zero_add]
    simp only [h1, sum_neg_distrib, ← mul_sum]
    congr 2
    rw [sum_congr rfl fun x _ => sum_congr rfl fun y _ => h2 x y]
    simp only [sum_add_distrib]
    congr 1
    exact sum_comm
  rw [e1, e2]
  ring

/-! ### Isometries -/

theorem keyVal_relabel (P : Noisy (Fin 9) I τ) (σ : Equiv.Perm (Fin 9)) (k : Key) :
    keyVal P (relabel σ k) = keyVal (P.map σ.symm) k := by
  have hC : ∀ x y, (P.map σ.symm).C x y = P.C (σ x) (σ y) := fun x y => by
    refine sum_congr rfl fun t _ => ?_
    simp only [Noisy.map, Equiv.symm_apply_eq]
    rfl
  have hset : ∀ (W : Nat) (a : Fin 9), σ.symm a ∈ toSet W ↔ a ∈ toSet (mapSet σ W) := fun W a => by
    have := mem_mapSet σ σ.injective W (σ.symm a)
    rw [Equiv.apply_symm_apply] at this
    rw [mem_toSet, mem_toSet, this]
  have hrel : ∀ (U : Nat) (a b : Fin 9), rel U (σ.symm a) (σ.symm b) ↔ rel (mapPairs σ U) a b :=
    fun U a b => by
      have := pm_mapPairs σ σ.injective U (σ.symm a) (σ.symm b)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      exact this.symm
  have hknown : ∀ U : Nat, (P.map σ.symm).known (rel U) = P.known (rel (mapPairs σ U)) := fun U => by
    ext i
    rw [Noisy.mem_known, Noisy.mem_known]
    exact not_congr (hrel U _ _)
  have hshown : ∀ U : Nat, (P.map σ.symm).shown (rel U) = P.shown (rel (mapPairs σ U)) := fun U => by
    ext i
    rw [Noisy.mem_shown, Noisy.mem_shown]
    exact not_congr (hrel U _ _)
  have hcut : ∀ W : Nat, (P.map σ.symm).cut (toSet W) = P.cut (toSet (mapSet σ W)) := fun W => by
    ext t
    simp only [Noisy.cut, mem_filter, mem_univ, true_and, Noisy.Crosses]
    exact not_congr (iff_congr (hset W _) (hset W _))
  cases k with
  | pay x y =>
    simp only [relabel, mkPay]
    split_ifs
    · simp only [keyVal, hC]
    · simp only [keyVal, hC]; ring
  | rate x y =>
    simp only [relabel, keyVal]
    symm
    refine sum_congr rfl fun t _ => ?_
    simp only [Noisy.map, Equiv.symm_apply_eq]
    rfl
  | q x y W U =>
    simp only [relabel, keyVal]
    symm
    refine sum_congr rfl fun t _ => ?_
    unfold Noisy.qcut
    rw [hcut, hknown, P.map_q]
    simp only [Noisy.map, Equiv.symm_apply_eq]
  | g F U =>
    simp only [relabel, keyVal, Noisy.G, Noisy.total]
    rw [hknown, hshown, P.map_h, P.map_h]

/-- Coordinates averaged over the isometries. -/
noncomputable def avg (D : Table) (P : Noisy (Fin 9) I τ) (k : Key) : ℝ :=
  ∑ σ ∈ isoms D, keyVal (P.map σ.symm) k

theorem avg_relabel {D : Table} (P : Noisy (Fin 9) I τ) {ρ : Equiv.Perm (Fin 9)}
    (hρ : ρ ∈ isoms D) (k : Key) : avg D P (relabel ρ k) = avg D P k := by
  have hρ' := mem_isoms.1 hρ
  unfold avg
  refine sum_equiv (Equiv.mulRight ρ) (fun σ => ?_) (fun σ _ => ?_)
  · rw [mem_isoms, mem_isoms]
    simp only [Equiv.coe_mulRight, Equiv.Perm.coe_mul, Function.comp_apply]
    constructor
    · intro h i j; rw [h, hρ']
    · intro h i j
      have := h (ρ.symm i) (ρ.symm j)
      have h2 := hρ' (ρ.symm i) (ρ.symm j)
      simp only [Equiv.apply_symm_apply] at this h2
      rw [this, h2]
  · rw [keyVal_relabel]
    rfl

theorem tsum_avg (D : Table) (P : Noisy (Fin 9) I τ) (l : List Term) :
    tsum (avg D P) l = ∑ σ ∈ isoms D, tsum (keyVal (P.map σ.symm)) l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨k, z⟩ := a
    simp only [tsum_cons, sum_add_distrib, avg, mul_sum] at ih ⊢
    rw [ih]

end Values

end Lossy

open Lossy in
/-- **General certificates.** -/
theorem checkGeneral_loss {D : Table} {c : GenCert} (h : checkGeneral D c = true) :
    ∃ K, PriceLoss (dist D) K := by
  unfold checkGeneral at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hmet, hscale⟩, hperm⟩, h⟩ := h
  obtain ⟨hd, hpos⟩ := isMetric_sound hmet
  split at h
  · exact absurd h (by simp)
  rename_i ts hts
  split at h
  · exact absurd h (by simp)
  rename_i tot htot
  have hsc : (0 : ℝ) < c.scale := by exact_mod_cast hscale
  obtain ⟨K, hK⟩ := allTerms_ge c.rows ts hts
  refine ⟨K / c.scale, priceLoss_of_reduced hd hpos ?_⟩
  intro I τ _ _ _ P hL hM
  set all := slackTerms D (pairMask (isPrim D)) (pairMask (isMax D)) c.scale ++ ts with hall
  set slots := (plan c.perms all).slots with hslots
  -- the averaged coordinates are constant on orbits
  have hinv : ∀ p ∈ c.perms, ∀ k, Lossy.avg D P (relabel p.fn k) = Lossy.avg D P k := by
    intro p hp k
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hp
    obtain ⟨ρ, h1, h2⟩ := perm_of_isIso hpos hd.self (Array.all_eq_true.1 hperm i hi)
    rw [← Lossy.avg_relabel P h1 k]
    congr 2
    funext i
    exact (h2 i).symm
  obtain ⟨hs, hv⟩ := addTerms_sound (v := Lossy.avg D P) hinv all _ _ tot (by simp) htot
  have h0 : val (Array.replicate slots.size (0 : Int)) (fun i => Lossy.avg D P (slots.getD i default))
      (Array.replicate slots.size (0 : Int)).size = 0 := by
    unfold val
    refine sum_eq_zero fun i hi => ?_
    have hi : i < slots.size := by simpa using hi
    simp [Array.getD, hi]
  have hnn : ∀ k, 0 ≤ Lossy.avg D P k := fun k => sum_nonneg fun σ _ => Lossy.keyVal_nonneg _ k
  have hle : tsum (Lossy.avg D P) all ≤ 0 := by
    rw [h0, zero_add] at hv
    rw [← hv]
    unfold val
    refine sum_nonpos fun i hi => ?_
    have hi := mem_range.1 hi
    have := of_decide_eq_true (Array.all_eq_true.1 h i hi)
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (hnn _)
    simp only [Array.getD, hi, dif_pos]
    exact_mod_cast this
  have hswap := Lossy.tsum_avg D P all
  have hterm : ∀ σ ∈ isoms D, (c.scale : ℝ) * (∑ i, dist D (P.src i) (P.dst i) * P.rate i -
      ∑ t, dist D (P.tail t) (P.head t) * P.cost t) - K * P.loss ≤ tsum (Lossy.keyVal (P.map σ.symm)) all := by
    intro σ hσ
    have hσ' : ∀ i j, dist D (σ.symm i) (σ.symm j) = dist D i j := fun i j => by
      have := mem_isoms.1 hσ (σ.symm i) (σ.symm j)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
      exact this.symm
    have hL' : ∀ t, Primitive (dist D) ((P.map σ.symm).tail t) ((P.map σ.symm).head t) :=
      fun t => primitive_iso hσ' (hL t)
    have hM' : ∀ i, (P.map σ.symm).src i = (P.map σ.symm).dst i ∨
        Maximal' (dist D) ((P.map σ.symm).src i) ((P.map σ.symm).dst i) := fun i => by
      rcases hM i with h | h
      · exact Or.inl (congrArg σ.symm h)
      · exact Or.inr (maximal_iso hσ' h)
    have h1 := hK (P.map σ.symm) (fun t => (pm_pairMask _ _ _).2 (isPrim_of (hL' t)))
    have h2 := Lossy.slackTerms_val hd (P.map σ.symm) hL' hM' c.scale
    rw [hall, tsum_append, h2]
    have e1 : ∑ i, dist D ((P.map σ.symm).src i) ((P.map σ.symm).dst i) * (P.map σ.symm).rate i =
        ∑ i, dist D (P.src i) (P.dst i) * P.rate i :=
      sum_congr rfl fun i _ => congrArg (· * P.rate i) (hσ' _ _)
    have e2 : ∑ t, dist D ((P.map σ.symm).tail t) ((P.map σ.symm).head t) * (P.map σ.symm).cost t =
        ∑ t, dist D (P.tail t) (P.head t) * P.cost t :=
      sum_congr rfl fun i _ => congrArg (· * P.cost i) (hσ' _ _)
    rw [e1, e2]
    have e3 : (P.map σ.symm).loss = P.loss := rfl
    rw [e3] at h1
    linarith
  have h3 := sum_le_sum hterm
  rw [← hswap, sum_const, nsmul_eq_mul] at h3
  have hcard : (0 : ℝ) < (isoms D).card := by
    have : (1 : Equiv.Perm (Fin 9)) ∈ isoms D := mem_isoms.2 fun i j => rfl
    exact_mod_cast card_pos.2 ⟨_, this⟩
  unfold Noisy.PriceIneq
  by_contra hn
  push Not at hn
  have h5 := mul_lt_mul_of_pos_left hn hsc
  have e5 : (c.scale : ℝ) * (∑ t, dist D (P.tail t) (P.head t) * P.cost t + K / c.scale * P.loss) =
      c.scale * ∑ t, dist D (P.tail t) (P.head t) * P.cost t + K * P.loss := by
    field_simp
  rw [e5] at h5
  have h4 := mul_pos hcard (sub_pos.2 h5)
  linarith

end Checker
end NineSites
