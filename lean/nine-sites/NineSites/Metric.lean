import NineSites.Obstruction
import NineSites.Threshold

set_option autoImplicit false

/-!
# The metric cone in centered coordinates

A point is a symmetric matrix `r` with constant diagonal `t`. The distances are proportional to
`t - r i j`. For every triple of sites and every pattern of signs there is one row. `slack t r`
lists the values of the rows and `En n` is the space of all such lists. A cut has entries `1`
and `-1` with `t = 1`.
-/
namespace NineSites.Met
open Finset Module NineSites.Mom NineSites.Cone

variable {n : ℕ}

/-- Rows: three sites in order and two signs. The first sign is positive. -/
abbrev RowT (n : ℕ) :=
  {q : Fin n × Fin n × Fin n × Bool × Bool // q.1 < q.2.1 ∧ q.2.1 < q.2.2.1}

def slack (t : ℝ) (r : Fin n → Fin n → ℝ) (q : RowT n) : ℝ :=
  rho t r q.1.1 q.1.2.1 q.1.2.2.1 false q.1.2.2.2.1 q.1.2.2.2.2

/-- Symmetric with constant diagonal. -/
structure Mat {V : Type} (t : ℝ) (r : V → V → ℝ) : Prop where
  symm : ∀ i j, r i j = r j i
  diag : ∀ i, r i i = t

def matSpace (n : ℕ) : Submodule ℝ (ℝ × (Fin n → Fin n → ℝ)) where
  carrier := {x | Mat x.1 x.2}
  add_mem' := fun ha hb => ⟨fun i j => congrArg₂ (· + ·) (ha.symm i j) (hb.symm i j),
    fun i => congrArg₂ (· + ·) (ha.diag i) (hb.diag i)⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl⟩
  smul_mem' := fun c _ ha => ⟨fun i j => congrArg (c * ·) (ha.symm i j),
    fun i => congrArg (c * ·) (ha.diag i)⟩

def slackL (n : ℕ) : (ℝ × (Fin n → Fin n → ℝ)) →ₗ[ℝ] (RowT n → ℝ) where
  toFun := fun x => slack x.1 x.2
  map_add' := fun x y => by
    funext q; simp only [slack, rho, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  map_smul' := fun c x => by
    funext q
    simp only [slack, rho, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]; ring

def En (n : ℕ) : Submodule ℝ (RowT n → ℝ) := (matSpace n).map (slackL n)

theorem mem_En {y : RowT n → ℝ} : y ∈ En n ↔ ∃ t r, Mat t r ∧ slack t r = y := by
  constructor
  · rintro ⟨⟨t, r⟩, h, rfl⟩; exact ⟨t, r, h, rfl⟩
  · rintro ⟨t, r, h, rfl⟩; exact ⟨(t, r), h, rfl⟩

theorem slack_mem {t : ℝ} {r : Fin n → Fin n → ℝ} (h : Mat t r) : slack t r ∈ En n :=
  mem_En.2 ⟨t, r, h, rfl⟩

theorem slack_smul (c t : ℝ) (r : Fin n → Fin n → ℝ) :
    slack (c * t) (fun i j => c * r i j) = fun q => c * slack t r q := by
  funext q; simp only [slack, rho]; ring

/-- A global change of signs. -/
theorem rho_flip {V : Type} (t : ℝ) (r : V → V → ℝ) (i j k : V) (a b c : Bool) :
    rho t r i j k (!a) (!b) (!c) = rho t r i j k a b c := by
  cases a <;> cases b <;> cases c <;> simp [rho, sg]

/-- Every triple of distinct sites with signs is one of the rows. -/
theorem exists_row {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b c : Bool) :
    ∃ q : RowT n, ∀ (t : ℝ) (r : Fin n → Fin n → ℝ), (∀ i j, r i j = r j i) →
      slack t r q = rho t r i j k a b c := by
  have sorted : ∀ (i j k : Fin n) (a b c : Bool), i < j → j < k →
      ∃ q : RowT n, ∀ (t : ℝ) (r : Fin n → Fin n → ℝ), (∀ i j, r i j = r j i) →
        slack t r q = rho t r i j k a b c := by
    intro i j k a b c h1 h2
    cases a
    · exact ⟨⟨(i, j, k, b, c), h1, h2⟩, fun t r _ => rfl⟩
    · refine ⟨⟨(i, j, k, !b, !c), h1, h2⟩, fun t r _ => ?_⟩
      exact rho_flip t r i j k true b c
  have s12 : ∀ {i j k : Fin n} {a b c : Bool}, (∃ q : RowT n, ∀ (t : ℝ) (r : Fin n → Fin n → ℝ),
      (∀ i j, r i j = r j i) → slack t r q = rho t r j i k b a c) →
      ∃ q : RowT n, ∀ (t : ℝ) (r : Fin n → Fin n → ℝ), (∀ i j, r i j = r j i) →
        slack t r q = rho t r i j k a b c := by
    rintro i j k a b c ⟨q, h⟩
    exact ⟨q, fun t r hs => (h t r hs).trans (rho_swap12 hs _ _ _ _ _ _)⟩
  have s23 : ∀ {i j k : Fin n} {a b c : Bool}, (∃ q : RowT n, ∀ (t : ℝ) (r : Fin n → Fin n → ℝ),
      (∀ i j, r i j = r j i) → slack t r q = rho t r i k j a c b) →
      ∃ q : RowT n, ∀ (t : ℝ) (r : Fin n → Fin n → ℝ), (∀ i j, r i j = r j i) →
        slack t r q = rho t r i j k a b c := by
    rintro i j k a b c ⟨q, h⟩
    exact ⟨q, fun t r hs => (h t r hs).trans (rho_swap23 hs _ _ _ _ _ _)⟩
  rcases lt_or_gt_of_ne hij with h1 | h1 <;> rcases lt_or_gt_of_ne hik with h2 | h2 <;>
    rcases lt_or_gt_of_ne hjk with h3 | h3
  · exact sorted _ _ _ _ _ _ h1 h3
  · exact s23 (sorted _ _ _ _ _ _ h2 h3)
  · exact absurd (h1.trans h3) (not_lt.2 h2.le)
  · exact s23 (s12 (sorted _ _ _ _ _ _ h2 h1))
  · exact s12 (sorted _ _ _ _ _ _ h1 h2)
  · exact absurd (h3.trans h1) (not_lt.2 h2.le)
  · exact s12 (s23 (sorted _ _ _ _ _ _ h3 h2))
  · exact s12 (s23 (s12 (sorted _ _ _ _ _ _ h3 h1)))

theorem exists_two (h3 : 3 ≤ n) (i j : Fin n) : ∃ k, i ≠ k ∧ j ≠ k := by
  by_contra h
  push Not at h
  have : (univ : Finset (Fin n)) ⊆ {i, j} := fun k _ => by
    by_cases hk : i = k
    · simp [hk]
    · simp [h k hk]
  have := card_le_card this
  rw [card_univ, Fintype.card_fin] at this
  have := card_le_two (a := i) (b := j)
  omega

/-- The rows determine the matrix. -/
theorem slack_inj (h3 : 3 ≤ n) {t : ℝ} {r : Fin n → Fin n → ℝ} (h : Mat t r)
    (h0 : slack t r = 0) : t = 0 ∧ ∀ i j, r i j = 0 := by
  have all : ∀ {i j k : Fin n}, i ≠ j → i ≠ k → j ≠ k → ∀ a b c, rho t r i j k a b c = 0 := by
    intro i j k h1 h2 h3 a b c
    obtain ⟨q, hq⟩ := exists_row h1 h2 h3 a b c
    rw [← hq t r h.symm, h0]; rfl
  have key : ∀ i j : Fin n, i ≠ j → t = 0 ∧ r i j = 0 := by
    intro i j hij
    obtain ⟨k, hik, hjk⟩ := exists_two h3 i j
    have h1 := all hij hik hjk false false false
    have h2 := all hij hik hjk false false true
    have h3 := all hij hik hjk false true false
    have h4 := all hij hik hjk false true true
    simp only [rho, sg, Bool.false_eq_true, if_true, if_false] at h1 h2 h3 h4
    constructor <;> linarith
  have ht : t = 0 := (key ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)).1
  refine ⟨ht, fun i j => ?_⟩
  by_cases hij : i = j
  · rw [hij, h.diag, ht]
  · exact (key i j hij).2

/-- A linear inverse on the space of matrices. -/
theorem exists_back (h3 : 3 ≤ n) : ∃ g : (RowT n → ℝ) →ₗ[ℝ] ℝ × (Fin n → Fin n → ℝ),
    ∀ t r, Mat t r → g (slack t r) = (t, r) := by
  let f : matSpace n →ₗ[ℝ] (RowT n → ℝ) := (slackL n).comp (matSpace n).subtype
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨⟨t, r⟩, h⟩ h0
    obtain ⟨h1, h2⟩ := slack_inj h3 h h0
    exact Subtype.ext (Prod.ext h1 (funext fun i => funext fun j => h2 i j))
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hf
  exact ⟨(matSpace n).subtype.comp g, fun t r h =>
    congrArg Subtype.val (LinearMap.congr_fun hg ⟨(t, r), h⟩)⟩

/-- The rows are nonnegative, also for repeated sites. -/
def Nn {V : Type} (t : ℝ) (r : V → V → ℝ) : Prop := ∀ i j k a b c, 0 ≤ rho t r i j k a b c

theorem nn_of_slack (h3 : 3 ≤ n) {t : ℝ} {r : Fin n → Fin n → ℝ} (h : Mat t r)
    (h0 : ∀ q, 0 ≤ slack t r q) : 0 ≤ t ∧ Nn t r := by
  have all : ∀ {i j k : Fin n}, i ≠ j → i ≠ k → j ≠ k → ∀ a b c, 0 ≤ rho t r i j k a b c := by
    intro i j k h1 h2 h3 a b c
    obtain ⟨q, hq⟩ := exists_row h1 h2 h3 a b c
    rw [← hq t r h.symm]; exact h0 q
  have key : ∀ i j : Fin n, i ≠ j → 0 ≤ t ∧ -t ≤ r i j ∧ r i j ≤ t := by
    intro i j hij
    obtain ⟨k, hik, hjk⟩ := exists_two h3 i j
    have h1 := all hij hik hjk false false false
    have h2 := all hij hik hjk false false true
    have h3 := all hij hik hjk false true false
    have h4 := all hij hik hjk false true true
    simp only [rho, sg, Bool.false_eq_true, if_true, if_false] at h1 h2 h3 h4
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have ht : 0 ≤ t := (key ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp)).1
  refine ⟨ht, fun i j k a b c => ?_⟩
  have deg : ∀ i k a b c, 0 ≤ rho t r i i k a b c := by
    intro i k a b c
    have h1 : -t ≤ r i k ∧ r i k ≤ t := by
      by_cases h' : i = k
      · rw [← h', h.diag]; constructor <;> linarith
      · exact (key i k h').2
    unfold rho
    rw [h.diag]
    cases a <;> cases b <;> cases c <;> norm_num [sg] <;> linarith [h1.1, h1.2]
  by_cases h1 : i = j
  · subst h1; exact deg _ _ _ _ _
  by_cases h2 : i = k
  · subst h2
    rw [← rho_swap23 h.symm]; exact deg _ _ _ _ _
  by_cases h4 : j = k
  · subst h4
    rw [← rho_swap12 h.symm, ← rho_swap23 h.symm]; exact deg _ _ _ _ _
  exact all h1 h2 h4 a b c

theorem Nn.abs_le {V : Type} {t : ℝ} {r : V → V → ℝ} (h : Nn t r) (hm : Mat t r) (i j : V) :
    |r i j| ≤ t := by
  have h1 := h i i j false false false
  have h2 := h i i j false false true
  unfold rho at h1 h2
  rw [hm.diag] at h1 h2
  simp only [sg, Bool.false_eq_true, if_true, if_false] at h1 h2
  rw [_root_.abs_le]
  constructor <;> linarith

/-- An entry `t` or `-t` makes two sites equal up to sign. -/
theorem Nn.dup {V : Type} {t : ℝ} {r : V → V → ℝ} (h : Nn t r) {i j : V} {s : Bool}
    (hs : r i j = sg s * t) (k : V) : r i k = sg s * r j k := by
  have h1 := h i j k false (!s) false
  have h2 := h i j k false (!s) true
  unfold rho at h1 h2
  rw [hs] at h1 h2
  cases s <;> simp only [sg, Bool.false_eq_true, Bool.not_false, Bool.not_true, if_true, if_false]
    at h1 h2 ⊢ <;> linarith

/-- Vanishing rows with a repeated site follow from the others. -/
theorem deg_rows (h3 : 3 ≤ n) {t s : ℝ} {r h : Fin n → Fin n → ℝ} (hr : Mat t r) (hn : Nn t r)
    (hh : Mat s h) (hz : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ a b c, rho t r i j k a b c = 0 →
      rho s h i j k a b c = 0) {i j k : Fin n} {a b c : Bool} (hdeg : ¬ (i ≠ j ∧ i ≠ k ∧ j ≠ k))
    (h0 : rho t r i j k a b c = 0) : rho s h i j k a b c = 0 := by
  have deg : ∀ i k a b c, rho t r i i k a b c = 0 → rho s h i i k a b c = 0 := by
    intro i k a b c h0
    by_cases hab : a = b
    swap
    · unfold rho
      rw [hh.diag]
      have : sg a * sg b = -1 := by
        cases a <;> cases b <;> first | exact absurd rfl hab | norm_num [sg]
      have h1 : sg b = -sg a := by
        cases a <;> cases b <;> first | exact absurd rfl hab | norm_num [sg]
      rw [this, h1]; ring
    subst hab
    have e := sg_mul_self a
    unfold rho at h0 ⊢
    rw [hr.diag] at h0
    rw [hh.diag]
    have h1 : t + sg a * sg c * r i k = 0 := by linear_combination (1 / 2) * h0 - (t / 2) * e
    suffices s + sg a * sg c * h i k = 0 by linear_combination 2 * this + s * e
    by_cases hik : i = k
    · subst hik
      rw [hr.diag] at h1
      rw [hh.diag]
      by_cases h5 : 1 + sg a * sg c = 0
      · linear_combination s * h5
      · have ht : t = 0 := (mul_eq_zero.1 (by linear_combination h1 :
          (1 + sg a * sg c) * t = 0)).resolve_left h5
        -- then all entries vanish, and so do those of `h`
        have hr0 : ∀ i j, r i j = 0 := fun i j => by
          have := hn.abs_le hr i j
          rw [ht] at this
          exact abs_nonpos_iff.1 this
        obtain ⟨j, hij, _⟩ := exists_two h3 i i
        obtain ⟨k, hik, hjk⟩ := exists_two h3 i j
        have z := fun a b c => hz i j k hij hik hjk a b c (by simp [rho, hr0, ht])
        have z1 := z false false false
        have z2 := z false false true
        have z3 := z false true false
        have z4 := z false true true
        simp only [rho, sg, Bool.false_eq_true, if_true, if_false] at z1 z2 z3 z4
        have : s = 0 := by linarith
        rw [this]; ring
    · obtain ⟨l, hil, hkl⟩ := exists_two h3 i k
      -- the two rows through a third site vanish
      have hrow : ∀ d, rho t r i k l a c d = 0 := by
        have p1 := hn i k l a c false
        have p2 := hn i k l a c true
        unfold rho at p1 p2
        simp only [sg, Bool.false_eq_true, if_true, if_false] at p1 p2 h1
        intro d
        unfold rho
        cases d <;> simp only [sg, Bool.false_eq_true, if_true, if_false] <;> linarith
      have q1 := hz i k l hik hil hkl a c false (hrow false)
      have q2 := hz i k l hik hil hkl a c true (hrow true)
      unfold rho at q1 q2
      simp only [sg, Bool.false_eq_true, if_true, if_false] at q1 q2 ⊢
      linarith
  by_cases h1 : i = j
  · subst h1; exact deg _ _ _ _ _ h0
  by_cases h2 : i = k
  · subst h2
    rw [← rho_swap23 hh.symm]
    exact deg _ _ _ _ _ ((rho_swap23 hr.symm _ _ _ _ _ _).trans h0)
  by_cases h4 : j = k
  · subst h4
    rw [← rho_swap12 hh.symm, ← rho_swap23 hh.symm]
    exact deg _ _ _ _ _ ((rho_swap23 hr.symm _ _ _ _ _ _).trans
      ((rho_swap12 hr.symm _ _ _ _ _ _).trans h0))
  exact absurd ⟨h1, h2, h4⟩ hdeg

/-- The rays of the metric cone in terms of matrices. -/
theorem ray_iff (h3 : 3 ≤ n) {t : ℝ} {r : Fin n → Fin n → ℝ} (h : Mat t r) :
    Cone.Ray (En n) univ (slack t r) ↔ 0 < t ∧ Nn t r ∧ Full t r := by
  constructor
  · intro hr
    obtain ⟨ht, hn⟩ := nn_of_slack h3 h fun q => hr.nonneg q (mem_univ _)
    have ht0 : 0 < t := by
      refine lt_of_le_of_ne ht fun h0 => ?_
      obtain ⟨q, _, hne⟩ := hr.ne
      refine hne ?_
      have : ∀ i j, r i j = 0 := fun i j => by
        have := hn.abs_le h i j
        rw [← h0] at this
        exact abs_nonpos_iff.1 this
      simp [slack, rho, this, ← h0]
    refine ⟨ht0, hn, fun h2 s hs hd hz => ?_⟩
    have hm : Mat s h2 := ⟨hs, hd⟩
    obtain ⟨c, hc⟩ := hr.ray (slack s h2) (slack_mem hm) fun q _ hq => hz _ _ _ _ _ _ hq
    have hm' : Mat (s - c * t) fun i j => h2 i j - c * r i j :=
      ⟨fun i j => by rw [hs i j, h.symm i j], fun i => by rw [hd, h.diag]⟩
    have h0 : slack (s - c * t) (fun i j => h2 i j - c * r i j) = 0 := by
      funext q
      have := hc q (mem_univ _)
      simp only [slack, rho] at this ⊢
      show _ = (0 : ℝ)
      linear_combination this
    exact ⟨c, fun i j => sub_eq_zero.1 ((slack_inj h3 hm' h0).2 i j)⟩
  · rintro ⟨ht, hn, hf⟩
    refine ⟨slack_mem h, fun q _ => hn _ _ _ _ _ _, ?_, fun y hy hz => ?_⟩
    · by_contra h0
      push Not at h0
      exact ht.ne' (slack_inj h3 h (funext fun q => h0 q (mem_univ _))).1
    · obtain ⟨s, h2, hm, rfl⟩ := mem_En.1 hy
      obtain ⟨c, hc⟩ := hf h2 s hm.symm hm.diag fun i j k a b c h0 => by
        by_cases hdeg : i ≠ j ∧ i ≠ k ∧ j ≠ k
        · obtain ⟨q, hq⟩ := exists_row hdeg.1 hdeg.2.1 hdeg.2.2 a b c
          rw [← hq s h2 hm.symm]
          exact hz q (mem_univ _) (by rw [hq t r h.symm]; exact h0)
        · exact deg_rows h3 h hn hm (fun i j k h1 h5 h4 a b c h0 => by
            obtain ⟨q, hq⟩ := exists_row h1 h5 h4 a b c
            rw [← hq s h2 hm.symm]
            exact hz q (mem_univ _) (by rw [hq t r h.symm]; exact h0)) hdeg h0
      have hs : s = c * t := by
        have := hc ⟨0, by omega⟩ ⟨0, by omega⟩
        rwa [hm.diag, h.diag] at this
      refine ⟨c, fun q _ => ?_⟩
      have : h2 = fun i j => c * r i j := funext fun i => funext fun j => hc i j
      rw [this, hs]
      exact congrFun (slack_smul c t r) q

/-! ### Pulling back along a map of sites with signs -/

def pull {V U : Type} (σ : V → Bool) (π : V → U) (r : U → U → ℝ) (i j : V) : ℝ :=
  sg (σ i) * sg (σ j) * r (π i) (π j)

theorem sg_xor (a b : Bool) : sg (xor a b) = sg a * sg b := by
  cases a <;> cases b <;> norm_num [sg]

theorem sg_not (a : Bool) : sg (!a) = -sg a := by cases a <;> norm_num [sg]

theorem rho_pull {V U : Type} (t : ℝ) (σ : V → Bool) (π : V → U) (r : U → U → ℝ) (i j k : V)
    (a b c : Bool) : rho t (pull σ π r) i j k a b c =
      rho t r (π i) (π j) (π k) (xor a (σ i)) (xor b (σ j)) (xor c (σ k)) := by
  simp only [rho, pull, sg_xor]; ring

theorem Mat.pull {V U : Type} {t : ℝ} {r : U → U → ℝ} (h : Mat t r) (σ : V → Bool) (π : V → U) :
    Mat t (pull σ π r) :=
  ⟨fun i j => by unfold Met.pull; rw [h.symm]; ring,
    fun i => by unfold Met.pull; rw [h.diag, sg_mul_self, one_mul]⟩

theorem Nn.pull {V U : Type} {t : ℝ} {r : U → U → ℝ} (h : Nn t r) (σ : V → Bool) (π : V → U) :
    Nn t (pull σ π r) := fun i j k a b c => by rw [rho_pull]; exact h _ _ _ _ _ _

theorem pull_pull {V U X : Type} (σ : V → Bool) (π : V → U) (τ : U → Bool) (ρ : U → X)
    (r : X → X → ℝ) : pull σ π (pull τ ρ r) = pull (fun i => xor (σ i) (τ (π i))) (ρ ∘ π) r := by
  funext i j; simp only [pull, sg_xor, Function.comp]; ring

/-- The pulled matrix determines the original one. -/
theorem pull_section {V U : Type} {σ : V → Bool} {π : V → U} {ι : U → V} (hι : ∀ x, π (ι x) = x)
    (r : U → U → ℝ) (x y : U) : r x y = sg (σ (ι x)) * sg (σ (ι y)) * pull σ π r (ι x) (ι y) := by
  unfold pull
  rw [hι, hι]
  have e := sg_mul_self (σ (ι x))
  have e' := sg_mul_self (σ (ι y))
  linear_combination (-(r x y)) * e - sg (σ (ι x)) * sg (σ (ι x)) * r x y * e'

/-- If the rows of a pulled matrix determine it, so do those of the original one. -/
theorem Full.of_pull {V U : Type} {t : ℝ} {σ : V → Bool} {π : V → U}
    (hπ : Function.Surjective π) {r : U → U → ℝ} (h : Full t (pull σ π r)) : Full t r := by
  intro h2 s hs hd hz
  have hm : Mat s h2 := ⟨hs, hd⟩
  obtain ⟨c, hc⟩ := h (pull σ π h2) s (hm.pull σ π).symm (hm.pull σ π).diag fun i j k a b c h0 => by
    rw [rho_pull] at h0 ⊢; exact hz _ _ _ _ _ _ h0
  obtain ⟨ι, hι⟩ := hπ.hasRightInverse
  refine ⟨c, fun i j => ?_⟩
  rw [pull_section (σ := σ) hι h2, pull_section (σ := σ) hι r, hc]; ring

/-- A matrix with at least the vanishing rows of a pulled matrix is pulled along the same map. -/
theorem pull_of_tight {V U : Type} {t s : ℝ} {σ : V → Bool} {π : V → U}
    (hπ : Function.Surjective π) {r : U → U → ℝ} (hr : Mat t r) {h : V → V → ℝ} (hh : Mat s h)
    (hz : ∀ i j k a b c, rho t (pull σ π r) i j k a b c = 0 → rho s h i j k a b c = 0) :
    ∃ r', Mat s r' ∧ h = pull σ π r' := by
  obtain ⟨ι, hι⟩ := hπ.hasRightInverse
  have key : ∀ x k, h x k = sg (σ x) * sg (σ (ι (π x))) * h (ι (π x)) k := by
    intro x k
    have hrow : ∀ d, rho t (pull σ π r) x (ι (π x)) k (σ x) (!(σ (ι (π x)))) d = 0 := by
      intro d
      have e := sg_mul_self (σ x)
      have e' := sg_mul_self (σ (ι (π x)))
      rw [rho_pull, hι]
      unfold rho
      rw [hr.diag]
      simp only [sg_xor, sg_not]
      linear_combination (-(sg (σ (ι (π x))) * sg (σ (ι (π x))) * t) +
        sg d * sg (σ k) * r (π x) (π k)) * e -
        (t + sg d * sg (σ k) * r (π x) (π k)) * e'
    have h1 := hz _ _ _ _ _ _ (hrow false)
    have h2 := hz _ _ _ _ _ _ (hrow true)
    unfold rho at h1 h2
    rw [sg_not] at h1 h2
    have e := sg_mul_self (σ x)
    have f1 : sg false = 1 := rfl
    have f2 : sg true = -1 := rfl
    rw [f1] at h1
    rw [f2] at h2
    linear_combination (sg (σ x) / 2) * h1 - (sg (σ x) / 2) * h2 - h x k * e
  refine ⟨fun x y => sg (σ (ι x)) * sg (σ (ι y)) * h (ι x) (ι y), ⟨fun i j => ?_, fun i => ?_⟩, ?_⟩
  · rw [hh.symm]; ring
  · rw [hh.diag, sg_mul_self, one_mul]
  · funext x y
    unfold pull
    rw [key x y, hh.symm, key y, hh.symm]
    ring

end NineSites.Met
