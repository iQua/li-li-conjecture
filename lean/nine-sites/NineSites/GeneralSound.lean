import NineSites.GeneralChecker
import NineSites.CheckerSound
import NineSites.Residual
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Perm

set_option autoImplicit false

/-! # Soundness of the checker for general certificates -/
namespace NineSites
open Finset
namespace Checker

/-! ### Masks -/

theorem testBit_or9 (b : Fin 9 → Nat) (n : Nat) :
    (or9 b).testBit n = true ↔ ∃ v, (b v).testBit n = true := by
  simp only [or9, Nat.testBit_or, Bool.or_eq_true]
  constructor
  · rintro ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩, ⟨4, h⟩, ⟨5, h⟩, ⟨6, h⟩, ⟨7, h⟩, ⟨8, h⟩]
  · rintro ⟨v, h⟩
    fin_cases v <;> simp_all

theorem or9_lt {b : Fin 9 → Nat} (h : ∀ v, b v < 2 ^ 9) : or9 b < 2 ^ 9 := by
  unfold or9
  repeat' apply Nat.or_lt_two_pow
  all_goals exact h _

theorem testBit_row {w : Nat} (hw : w < 2 ^ 9) (v i j : Fin 9) :
    (w <<< (9 * v.val)).testBit (9 * i.val + j.val) = true ↔ v = i ∧ w.testBit j.val = true := by
  rw [Nat.testBit_shiftLeft]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have hlt : 9 * i.val + j.val - 9 * v.val < 9 := by
      by_contra hn
      have : w < 2 ^ (9 * i.val + j.val - 9 * v.val) :=
        lt_of_lt_of_le hw (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hn))
      rw [Nat.testBit_lt_two_pow this] at h2
      exact absurd h2 (by simp)
    have hv : v = i := Fin.ext (by omega)
    subst hv
    exact ⟨rfl, by rwa [show 9 * v.val + j.val - 9 * v.val = j.val by omega] at h2⟩
  · rintro ⟨rfl, h2⟩
    exact ⟨by omega, by rwa [show 9 * v.val + j.val - 9 * v.val = j.val by omega]⟩

theorem testBit_single (a b : Fin 9) : (1 <<< a.val).testBit b.val = true ↔ a = b := by
  rw [Nat.testBit_shiftLeft]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have : b.val - a.val = 0 := by
      by_contra hn
      rw [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow hn)] at h2
      exact absurd h2 (by simp)
    exact Fin.ext (by omega)
  · rintro rfl
    exact ⟨le_rfl, by simp⟩

theorem single_lt (a : Fin 9) : 1 <<< a.val < 2 ^ 9 := by
  rw [Nat.one_shiftLeft]
  exact Nat.pow_lt_pow_right (by norm_num) a.isLt

theorem pm_pairMask (p : Fin 9 → Fin 9 → Bool) (i j : Fin 9) :
    pm (pairMask p) i j = true ↔ p i j = true := by
  unfold pm pairMask
  rw [testBit_or9]
  have hlt : ∀ v, (or9 fun j => if p v j then 1 <<< j.val else 0) < 2 ^ 9 := fun v =>
    or9_lt fun u => by split_ifs; exacts [single_lt u, by norm_num]
  constructor
  · rintro ⟨v, h⟩
    obtain ⟨hvi, h2⟩ := (testBit_row (hlt v) v i j).1 h
    obtain ⟨u, h3⟩ := (testBit_or9 _ _).1 h2
    split_ifs at h3 with hp
    · rwa [← (testBit_single u j).1 h3, ← hvi]
    · simp at h3
  · intro h
    exact ⟨i, (testBit_row (hlt i) i i j).2 ⟨rfl, (testBit_or9 _ _).2
      ⟨j, by rw [if_pos h]; exact (testBit_single j j).2 rfl⟩⟩⟩

theorem pm_rows (W : Nat) (i j : Fin 9) : pm (rows W) i j = true ↔ mem W i = true := by
  unfold pm rows
  rw [testBit_or9]
  have h511 : Nat.testBit 511 j.val = true := by fin_cases j <;> rfl
  constructor
  · rintro ⟨v, h⟩
    split_ifs at h with hv
    · obtain ⟨rfl, _⟩ := (testBit_row (by norm_num) v i j).1 h
      exact hv
    · simp at h
  · intro h
    exact ⟨i, by rw [if_pos h]; exact (testBit_row (by norm_num) i i j).2 ⟨rfl, h511⟩⟩

theorem pm_sq (W : Nat) (i j : Fin 9) :
    pm (sq W) i j = true ↔ mem W i = true ∧ mem W j = true := by
  unfold pm sq
  have hlt : W &&& 511 < 2 ^ 9 := lt_of_le_of_lt Nat.and_le_right (by norm_num)
  have h511 : Nat.testBit 511 j.val = true := by fin_cases j <;> rfl
  have hb : (W &&& 511).testBit j.val = true ↔ mem W j = true := by
    rw [Nat.testBit_and, h511, Bool.and_true]; rfl
  simp only
  rw [testBit_or9]
  constructor
  · rintro ⟨v, h⟩
    split_ifs at h with hv
    · obtain ⟨hvi, h2⟩ := (testBit_row hlt v i j).1 h
      exact ⟨hvi ▸ hv, hb.1 h2⟩
    · simp at h
  · rintro ⟨h1, h2⟩
    exact ⟨i, by rw [if_pos h1]; exact (testBit_row hlt i i j).2 ⟨rfl, hb.2 h2⟩⟩

theorem mapSet_lt (f : Fin 9 → Fin 9) (W : Nat) : mapSet f W < 2 ^ 9 :=
  or9_lt fun u => by split_ifs; exacts [single_lt _, by norm_num]

theorem mem_mapSet (f : Fin 9 → Fin 9) (hf : Function.Injective f) (W : Nat) (i : Fin 9) :
    mem (mapSet f W) (f i) = true ↔ mem W i = true := by
  unfold mapSet
  conv_lhs => unfold mem
  rw [testBit_or9]
  constructor
  · rintro ⟨v, h⟩
    split_ifs at h with hv
    · rwa [← hf ((testBit_single _ _).1 h)]
    · simp at h
  · intro h
    exact ⟨i, by rw [if_pos (show W.testBit i.val = true from h)]; exact (testBit_single _ _).2 rfl⟩

theorem pm_mapPairs (f : Fin 9 → Fin 9) (hf : Function.Injective f) (S : Nat) (i j : Fin 9) :
    pm (mapPairs f S) (f i) (f j) = true ↔ pm S i j = true := by
  have hs : ∀ v, mem (S >>> (9 * v.val)) j = pm S v j := fun v => by
    unfold mem pm; rw [Nat.testBit_shiftRight]
  unfold mapPairs
  conv_lhs => unfold pm
  rw [testBit_or9]
  constructor
  · rintro ⟨v, h⟩
    obtain ⟨h1, h2⟩ := (testBit_row (mapSet_lt _ _) (f v) (f i) (f j)).1 h
    have h3 := (mem_mapSet f hf _ j).1 h2
    rw [hs, hf h1] at h3
    exact h3
  · intro h
    exact ⟨i, (testBit_row (mapSet_lt _ _) (f i) (f i) (f j)).2
      ⟨rfl, (mem_mapSet f hf _ j).2 (by rw [hs]; exact h)⟩⟩

/-- The relation described by a mask. -/
def rel (S : Nat) (i j : Fin 9) : Prop := pm S i j = true

theorem rel_and (A B : Nat) : rel (A &&& B) = fun i j => rel A i j ∧ rel B i j := by
  ext i j; simp [rel, pm, Nat.testBit_and]
theorem rel_or (A B : Nat) : rel (A ||| B) = fun i j => rel A i j ∨ rel B i j := by
  ext i j; simp [rel, pm, Nat.testBit_or]

theorem rel_sub {A B : Nat} (h : (A &&& B == A) = true) {i j : Fin 9} (ha : rel A i j) : rel B i j := by
  rw [← beq_iff_eq.1 h, rel_and] at ha
  exact ha.2

theorem rel_on (F T : Nat) : rel (F &&& sq T) = Protocol.on (rel F) (toSet T) := by
  rw [rel_and]
  ext i j
  simp only [Protocol.on, mem_toSet]
  exact and_congr_right fun _ => pm_sq T i j

theorem toSet_compl (T : Nat) : toSet (511 ^^^ T) = (toSet T)ᶜ := by
  ext i; simp [mem_compl_mask]

/-! ### Coordinates and linear forms -/

section Values
variable {I τ : Type} [Fintype I] [Fintype τ] [LinearOrder τ]

/-- The value of a coordinate on a protocol. -/
noncomputable def keyVal (P : Protocol (Fin 9) I τ) : Key → ℝ
  | .pay x y => P.C x y + P.C y x
  | .rate x y => P.R x y
  | .q x y W U => P.Q x y (toSet W) (rel U)
  | .g F U => P.G (rel F) (rel U)

theorem keyVal_nonneg (P : Protocol (Fin 9) I τ) (k : Key) : 0 ≤ keyVal P k := by
  cases k
  · exact add_nonneg (P.C_nonneg _ _) (P.C_nonneg _ _)
  · exact sum_nonneg fun i _ => by split_ifs; exacts [P.rate_nonneg i, le_rfl]
  · exact P.Q_nonneg _ _ _ _
  · exact P.G_nonneg _ _

/-- The value of a list of terms. -/
def tsum (v : Key → ℝ) (ts : List Term) : ℝ := (ts.map fun t => ((t.2 : Int) : ℝ) * v t.1).sum

@[simp] theorem tsum_nil (v : Key → ℝ) : tsum v [] = 0 := by simp [tsum]
@[simp] theorem tsum_cons (v : Key → ℝ) (k : Key) (c : Int) (ts : List Term) :
    tsum v ((k, c) :: ts) = (c : ℝ) * v k + tsum v ts := by simp [tsum]
@[simp] theorem tsum_append (v : Key → ℝ) (a b : List Term) :
    tsum v (a ++ b) = tsum v a + tsum v b := by simp [tsum]

theorem fin9_sum (f : Fin 9 → ℝ) : (fin9.map f).sum = ∑ i, f i := by
  simp only [fin9, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Fin.sum_univ_succ,
    Fin.sum_univ_zero]
  rfl

theorem tsum_filterMap (v : Key → ℝ) (c : Fin 9 → Bool) (t : Fin 9 → Term) (l : List (Fin 9)) :
    tsum v (l.filterMap fun y => if c y then some (t y) else none) =
      (l.map fun y => if c y = true then (((t y).2 : Int) : ℝ) * v (t y).1 else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.filterMap_cons, List.map_cons, List.sum_cons, ← ih]
    by_cases h : c a = true
    · simp only [h, if_true]
      rw [show t a = ((t a).1, (t a).2) from rfl, tsum_cons]
    · simp [h]

theorem tsum_flatMap (v : Key → ℝ) (g : Fin 9 → List Term) (l : List (Fin 9)) :
    tsum v (l.flatMap g) = (l.map fun x => tsum v (g x)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, tsum_append, List.map_cons, List.sum_cons, ih]

theorem tsum_grid (v : Key → ℝ) (c : Fin 9 → Fin 9 → Bool) (k : Fin 9 → Fin 9 → Key)
    (a : Fin 9 → Fin 9 → Int) :
    tsum v (fin9.flatMap fun x => fin9.filterMap fun y => if c x y then some (k x y, a x y) else none) =
      ∑ x, ∑ y, if c x y = true then ((a x y : Int) : ℝ) * v (k x y) else 0 := by
  rw [tsum_flatMap, fin9_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [tsum_filterMap v (c x) (fun y => (k x y, a x y)), fin9_sum]

theorem grid_msgs (P : Protocol (Fin 9) I τ) (f : Fin 9 → Fin 9 → ℝ) :
    ∑ x, ∑ y, f x y * P.R x y = ∑ i, f (P.src i) (P.dst i) * P.rate i := by
  simp only [Protocol.R, mul_sum]
  rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [ite_and, mul_ite, mul_zero]
  simp [Finset.sum_ite_eq]

theorem grid_links (P : Protocol (Fin 9) I τ) (f : Fin 9 → Fin 9 → ℝ) :
    ∑ x, ∑ y, f x y * P.C x y = ∑ t, f (P.tail t) (P.head t) * P.cost t := by
  simp only [Protocol.C, mul_sum]
  rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [ite_and, mul_ite, mul_zero]
  simp [Finset.sum_ite_eq]

theorem rateTerms_val (P : Protocol (Fin 9) I τ) (a : Int) (U : Nat) :
    tsum (keyVal P) (rateTerms a U) = (a : ℝ) * P.hidden (rel U) := by
  classical
  unfold rateTerms
  rw [tsum_grid (keyVal P) (pm U) (fun x y => .rate x y) (fun _ _ => a)]
  have := grid_msgs P (fun x y => if pm U x y = true then (a : ℝ) else 0)
  simp only [ite_mul, zero_mul] at this
  simp only [keyVal]
  rw [this, Protocol.hidden, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : pm U (P.src i) (P.dst i) = true
  · rw [if_pos h, if_pos (show rel U _ _ from h)]
  · rw [if_neg h, if_neg (show ¬ rel U _ _ from h), mul_zero]

theorem app3_some {a b : Option (List Term)} {ts : List Term} (h : app3 a b = some ts) :
    ∃ x y, a = some x ∧ b = some y ∧ ts = x ++ y := by
  unfold app3 at h
  split at h
  · rename_i x y
    exact ⟨x, y, rfl, rfl, by simpa using h.symm⟩
  · simp at h

theorem splitTerms_val (P : Protocol (Fin 9) I τ) (a : Int) :
    ∀ (cs : List Nat) (F U : Nat) (ts : List Term), splitTerms a cs F U = some ts →
      tsum (keyVal P) ts = (a : ℝ) * P.G (rel F) (rel U)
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
    · rw [if_neg hF] at h; exact absurd h (by simp)
    rw [if_pos hF] at h
    have hcross : ∀ x y, rel F x y → (x ∈ toSet T ↔ y ∈ toSet T) := by
      intro x y hxy
      rw [beq_iff_eq.1 hF, rel_or] at hxy
      rcases hxy with h | h
      · rw [rel_on] at h; exact iff_of_true h.2.1 h.2.2
      · rw [rel_on, toSet_compl] at h
        exact iff_of_false (by simpa using h.2.1) (by simpa using h.2.2)
    split_ifs at h with hU0
    · have ih := splitTerms_val P a cs _ _ ts h
      have h0 : P.G (Protocol.on (rel F) (toSet T)) (Protocol.on (rel U) (toSet T)) = 0 := by
        rw [← rel_on U, beq_iff_eq.1 hU0]
        exact P.G_eq_zero fun x y h => by simp [rel, pm] at h
      rw [ih, P.G_split (U := rel U) (toSet T) hcross, h0, rel_on, rel_on, toSet_compl, zero_add]
    · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
      have ih := splitTerms_val P a cs _ _ r hr
      rw [tsum_cons, ih, P.G_split (U := rel U) (toSet T) hcross]
      simp only [keyVal]
      rw [rel_on, rel_on, rel_on, rel_on, toSet_compl]
      ring

variable {L : Nat}

theorem residualTerms_val (P : Protocol (Fin 9) I τ) (hL : ∀ t, rel L (P.tail t) (P.head t))
    {a : Int} {F U : Nat} {cs : List Nat} {ts : List Term}
    (h : residualTerms L a F U cs = some ts) :
    tsum (keyVal P) ts = (a : ℝ) * P.G (rel F) (rel U) := by
  unfold residualTerms at h
  split_ifs at h with hF
  · simp only [Option.some.injEq] at h
    subst h
    rw [beq_iff_eq.1 hF, rateTerms_val, P.G_all hL]
  · exact splitTerms_val P a cs F U ts h

/-- Every accepted row is a valid inequality. -/
theorem rowTerms_nonneg (P : Protocol (Fin 9) I τ) (hL : ∀ t, rel L (P.tail t) (P.head t))
    {r : Row} {ts : List Term} (h : rowTerms L r = some ts) : 0 ≤ tsum (keyVal P) ts := by
  cases r with
  | qord k x y W U W' U' =>
    simp only [rowTerms] at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true] at hc
    simp only [Option.some.injEq] at h
    subst h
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
    have e1 := P.prefix_identity (L := rel L) (U := rel U) hL (toSet W) hsrc
    rw [P.sum_out] at e1
    rw [tsum_append, tsum_append, rateTerms_val, residualTerms_val P hL hy, rel_on,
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
    rw [e2, e1]
    push_cast
    apply le_of_eq
    ring
  | budget k x y W U W' U' =>
    simp only [rowTerms, Option.some.injEq] at h
    subst h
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
    simp only [tsum_append]
    rw [residualTerms_val P hL h1, residualTerms_val P hL h2, residualTerms_val P hL h3,
      residualTerms_val P hL h4, rel_or, rel_or, rel_and, rel_and]
    have := mul_le_mul_of_nonneg_left (P.G_super (rel F) (rel F') (rel U) (rel U'))
      (Nat.cast_nonneg (α := ℝ) k)
    push_cast
    linarith
  | mon k F U F' U' c1 c2 =>
    simp only [rowTerms] at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨x, y, hx, hy, rfl⟩ := app3_some h
    rw [tsum_append, residualTerms_val P hL hx, residualTerms_val P hL hy]
    have := mul_le_mul_of_nonneg_left (P.G_mono (F := rel F) (F' := rel F') (U := rel U) (U' := rel U')
      (fun _ _ h => rel_sub hc.1 h) (fun _ _ h => rel_sub hc.2 h)) (Nat.cast_nonneg (α := ℝ) k)
    push_cast
    linarith

theorem allTerms_nonneg (P : Protocol (Fin 9) I τ) (hL : ∀ t, rel L (P.tail t) (P.head t)) :
    ∀ (rs : List Row) (ts : List Term), allTerms L rs = some ts → 0 ≤ tsum (keyVal P) ts
  | [], ts, h => by
    simp only [allTerms, Option.some.injEq] at h
    subst h
    simp
  | r :: rs, ts, h => by
    simp only [allTerms] at h
    obtain ⟨x, y, hx, hy, rfl⟩ := app3_some h
    rw [tsum_append]
    exact add_nonneg (rowTerms_nonneg P hL hx) (allTerms_nonneg P hL rs y hy)

theorem slackTerms_val {D : Table} (hd : Semimetric (dist D)) (P : Protocol (Fin 9) I τ)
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

theorem keyVal_relabel (P : Protocol (Fin 9) I τ) (σ : Equiv.Perm (Fin 9)) (k : Key) :
    keyVal P (relabel σ k) = keyVal (P.map σ.symm) k := by
  have hC : ∀ x y, (P.map σ.symm).C x y = P.C (σ x) (σ y) := fun x y => by
    refine sum_congr rfl fun t _ => ?_
    simp only [Protocol.map, Equiv.symm_apply_eq]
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
    rw [Protocol.mem_known, Protocol.mem_known]
    exact not_congr (hrel U _ _)
  have hshown : ∀ U : Nat, (P.map σ.symm).shown (rel U) = P.shown (rel (mapPairs σ U)) := fun U => by
    ext i
    rw [Protocol.mem_shown, Protocol.mem_shown]
    exact not_congr (hrel U _ _)
  have hcut : ∀ W : Nat, (P.map σ.symm).cut (toSet W) = P.cut (toSet (mapSet σ W)) := fun W => by
    ext t
    simp only [Protocol.cut, mem_filter, mem_univ, true_and, Protocol.Crosses]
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
    simp only [Protocol.map, Equiv.symm_apply_eq]
    rfl
  | q x y W U =>
    simp only [relabel, keyVal]
    symm
    refine sum_congr rfl fun t _ => ?_
    unfold Protocol.qcut
    rw [hcut, hknown, P.map_q]
    simp only [Protocol.map, Equiv.symm_apply_eq]
  | g F U =>
    simp only [relabel, keyVal, Protocol.G, Protocol.total]
    rw [hknown, hshown, P.map_h, P.map_h]

/-- The isometries of a table. -/
noncomputable def isoms (D : Table) : Finset (Equiv.Perm (Fin 9)) := by
  classical exact univ.filter fun σ => ∀ i j, dist D (σ i) (σ j) = dist D i j

theorem mem_isoms {D : Table} {σ : Equiv.Perm (Fin 9)} :
    σ ∈ isoms D ↔ ∀ i j, dist D (σ i) (σ j) = dist D i j := by
  classical simp [isoms]

/-- Coordinates averaged over the isometries. -/
noncomputable def avg (D : Table) (P : Protocol (Fin 9) I τ) (k : Key) : ℝ :=
  ∑ σ ∈ isoms D, keyVal (P.map σ.symm) k

theorem avg_relabel {D : Table} (P : Protocol (Fin 9) I τ) {ρ : Equiv.Perm (Fin 9)}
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

theorem tsum_avg (D : Table) (P : Protocol (Fin 9) I τ) (l : List Term) :
    tsum (avg D P) l = ∑ σ ∈ isoms D, tsum (keyVal (P.map σ.symm)) l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨k, z⟩ := a
    simp only [tsum_cons, sum_add_distrib, avg, mul_sum] at ih ⊢
    rw [ih]

theorem perm_of_isIso {D : Table} (hpos : ∀ x y, x ≠ y → 0 < dist D x y)
    (hself : ∀ x, dist D x x = 0) {p : Perm} (h : isIso D p = true) :
    ∃ ρ ∈ isoms D, ∀ i, ρ i = p.fn i := by
  simp only [isIso, all9_iff, beq_iff_eq] at h
  have hinj : Function.Injective p.fn := by
    intro i j hij
    by_contra hne
    have h1 := hpos i j hne
    have h2 : dist D i j = dist D (p.fn i) (p.fn j) := by simp only [dist, h i j]
    rw [h2, hij, hself] at h1
    exact lt_irrefl _ h1
  refine ⟨Equiv.ofBijective p.fn (Finite.injective_iff_bijective.1 hinj), ?_, fun i => rfl⟩
  rw [mem_isoms]
  intro i j
  simp only [Equiv.ofBijective_apply, dist, h i j]

theorem addTerms_sound {slots : Array Key} {perms : Array Perm} {v : Key → ℝ}
    (hv : ∀ p ∈ perms, ∀ k, v (relabel p.fn k) = v k) :
    ∀ (ts : List Term) (ws : List (Nat × Nat)) (tot tot' : Array Int), tot.size = slots.size →
      addTerms slots perms ts ws tot = some tot' → tot'.size = slots.size ∧
        val tot' (fun i => v (slots.getD i default)) tot'.size =
          val tot (fun i => v (slots.getD i default)) tot.size + tsum v ts
  | [], ws, tot, tot', hs, h => by
    simp only [addTerms, Option.some.injEq] at h
    subst h
    exact ⟨hs, by simp⟩
  | (k, c) :: ts, [], tot, tot', hs, h => by simp [addTerms] at h
  | (k, c) :: ts, (i, p) :: ws, tot, tot', hs, h => by
    simp only [addTerms] at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    have hs1 : (tot.modify i (· + c)).size = tot.size := by simp
    obtain ⟨r1, r2⟩ := addTerms_sound hv ts ws _ tot' (by rw [hs1, hs]) h
    refine ⟨r1, ?_⟩
    have hk : v (slots.getD i default) = v k := by
      rcases hc.2 with h | ⟨hp, h⟩
      · rw [← h]
      · rw [← h]
        refine hv _ ?_ k
        simp only [Array.getD, hp, dif_pos]
        exact Array.getElem_mem hp
    rw [r2, hs1, val_modify tot _ i c (· + c) (fun z => rfl) (by omega), hk, tsum_cons]
    ring

theorem primitive_iso {D : Table} {σ : Equiv.Perm (Fin 9)}
    (hσ : ∀ i j, dist D (σ i) (σ j) = dist D i j) {x y : Fin 9} (h : Primitive (dist D) x y) :
    Primitive (dist D) (σ x) (σ y) := by
  refine ⟨fun e => h.1 (σ.injective e), fun k h1 h2 => ?_⟩
  obtain ⟨k, rfl⟩ := σ.surjective k
  rw [hσ, hσ, hσ]
  exact h.2 k (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e]))

theorem maximal_iso {D : Table} {σ : Equiv.Perm (Fin 9)}
    (hσ : ∀ i j, dist D (σ i) (σ j) = dist D i j) {x y : Fin 9} (h : Maximal' (dist D) x y) :
    Maximal' (dist D) (σ x) (σ y) := by
  refine ⟨fun e => h.1 (σ.injective e), fun k h1 h2 => ?_⟩
  obtain ⟨k, rfl⟩ := σ.surjective k
  rw [hσ, hσ, hσ]
  exact h.2 k (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e]))

end Values

/-- **Soundness of the general checker.** -/
theorem checkGeneral_sound {D : Table} {c : GenCert} (h : checkGeneral D c = true) :
    PriceOK (dist D) := by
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
  refine priceOK_of_reduced hd hpos ?_
  intro I τ _ _ _ P hL hM
  set all := slackTerms D (pairMask (isPrim D)) (pairMask (isMax D)) c.scale ++ ts with hall
  set slots := (plan c.perms all).slots with hslots
  -- the averaged coordinates are constant on orbits
  have hinv : ∀ p ∈ c.perms, ∀ k, avg D P (relabel p.fn k) = avg D P k := by
    intro p hp k
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hp
    obtain ⟨ρ, h1, h2⟩ := perm_of_isIso hpos hd.self (Array.all_eq_true.1 hperm i hi)
    rw [← avg_relabel P h1 k]
    congr 2
    funext i
    exact (h2 i).symm
  obtain ⟨hs, hv⟩ := addTerms_sound (v := avg D P) hinv all _ _ tot (by simp) htot
  have h0 : val (Array.replicate slots.size (0 : Int)) (fun i => avg D P (slots.getD i default))
      (Array.replicate slots.size (0 : Int)).size = 0 := by
    unfold val
    refine sum_eq_zero fun i hi => ?_
    have hi : i < slots.size := by simpa using hi
    simp [Array.getD, hi]
  have hnn : ∀ k, 0 ≤ avg D P k := fun k => sum_nonneg fun σ _ => keyVal_nonneg _ k
  have hle : tsum (avg D P) all ≤ 0 := by
    rw [h0, zero_add] at hv
    rw [← hv]
    unfold val
    refine sum_nonpos fun i hi => ?_
    have hi := mem_range.1 hi
    have := of_decide_eq_true (Array.all_eq_true.1 h i hi)
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (hnn _)
    simp only [Array.getD, hi, dif_pos]
    exact_mod_cast this
  have hswap := tsum_avg D P all
  have hterm : ∀ σ ∈ isoms D, (c.scale : ℝ) * (∑ i, dist D (P.src i) (P.dst i) * P.rate i -
      ∑ t, dist D (P.tail t) (P.head t) * P.cost t) ≤ tsum (keyVal (P.map σ.symm)) all := by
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
    have h1 := allTerms_nonneg (P.map σ.symm) (L := pairMask (isPrim D))
      (fun t => (pm_pairMask _ _ _).2 (isPrim_of (hL' t))) c.rows ts hts
    have h2 := slackTerms_val hd (P.map σ.symm) hL' hM' c.scale
    rw [hall, tsum_append, h2]
    have e1 : ∑ i, dist D ((P.map σ.symm).src i) ((P.map σ.symm).dst i) * (P.map σ.symm).rate i =
        ∑ i, dist D (P.src i) (P.dst i) * P.rate i :=
      sum_congr rfl fun i _ => congrArg (· * P.rate i) (hσ' _ _)
    have e2 : ∑ t, dist D ((P.map σ.symm).tail t) ((P.map σ.symm).head t) * (P.map σ.symm).cost t =
        ∑ t, dist D (P.tail t) (P.head t) * P.cost t :=
      sum_congr rfl fun i _ => congrArg (· * P.cost i) (hσ' _ _)
    rw [e1, e2]
    linarith
  have h3 := sum_le_sum hterm
  rw [← hswap, sum_const, nsmul_eq_mul] at h3
  have hcard : (0 : ℝ) < (isoms D).card := by
    have : (1 : Equiv.Perm (Fin 9)) ∈ isoms D := mem_isoms.2 fun i j => rfl
    exact_mod_cast card_pos.2 ⟨_, this⟩
  have hsc : (0 : ℝ) < c.scale := by exact_mod_cast hscale
  unfold Protocol.PriceIneq
  by_contra hn
  push_neg at hn
  have h4 := mul_pos hcard (mul_pos hsc (sub_pos.2 hn))
  linarith

end Checker
end NineSites
