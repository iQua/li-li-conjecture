import NineSites.Loss.Cut

set_option autoImplicit false

/-!
# Residual entropies, with losses

`G F U` is the entropy that remains when the messages outside the list `U` and the symbols on the
links outside `F` are known. It is monotone and supermodular, it splits over the components of `F`,
and it measures the defect in the prefix identity for an arbitrary hidden list.
-/
namespace NineSites
open Finset
namespace Noisy
variable {V I τ : Type} [Fintype V] [DecidableEq V] [Fintype I] [Fintype τ] [LinearOrder τ]
  (P : Noisy V I τ)

open Classical in
/-- Messages outside the hidden list. -/
noncomputable def known (U : V → V → Prop) : Finset I := univ.filter fun i => ¬ U (P.src i) (P.dst i)

open Classical in
/-- Transmissions outside the link set. -/
noncomputable def shown (F : V → V → Prop) : Finset τ := univ.filter fun t => ¬ F (P.tail t) (P.head t)

@[simp] theorem mem_known {U : V → V → Prop} {i : I} :
    i ∈ P.known U ↔ ¬ U (P.src i) (P.dst i) := by simp [known]
@[simp] theorem mem_shown {F : V → V → Prop} {t : τ} :
    t ∈ P.shown F ↔ ¬ F (P.tail t) (P.head t) := by simp [shown]

/-- Total entropy. -/
noncomputable def total : ℝ := P.h univ univ

/-- The residual entropy. -/
noncomputable def G (F U : V → V → Prop) : ℝ := P.total - P.h (P.known U) (P.shown F)

open Classical in
/-- Total rate of the messages in `U`. -/
noncomputable def hidden (U : V → V → Prop) : ℝ := ∑ i, if U (P.src i) (P.dst i) then P.rate i else 0

theorem G_mono {F F' U U' : V → V → Prop} (hF : ∀ x y, F x y → F' x y)
    (hU : ∀ x y, U x y → U' x y) : P.G F U ≤ P.G F' U' := by
  refine sub_le_sub_left (P.h_mono (fun i hi => ?_) (fun t ht => ?_)) _
  · rw [mem_known] at hi ⊢; exact fun h => hi (hU _ _ h)
  · rw [mem_shown] at ht ⊢; exact fun h => ht (hF _ _ h)

theorem G_nonneg (F U : V → V → Prop) : 0 ≤ P.G F U :=
  sub_nonneg.2 (P.h_mono (subset_univ _) (subset_univ _))

theorem G_super (F F' U U' : V → V → Prop) :
    P.G F U + P.G F' U' ≤ P.G (fun x y => F x y ∨ F' x y) (fun x y => U x y ∨ U' x y) +
      P.G (fun x y => F x y ∧ F' x y) (fun x y => U x y ∧ U' x y) := by
  classical
  have h := P.h_submod (P.known U) (P.known U') (P.shown F) (P.shown F')
  have e1 : P.known (fun x y => U x y ∨ U' x y) = P.known U ∩ P.known U' := by
    ext i; simp [not_or]
  have e2 : P.known (fun x y => U x y ∧ U' x y) = P.known U ∪ P.known U' := by
    ext i; simp only [mem_known, mem_union]; tauto
  have e3 : P.shown (fun x y => F x y ∨ F' x y) = P.shown F ∩ P.shown F' := by
    ext i; simp [not_or]
  have e4 : P.shown (fun x y => F x y ∧ F' x y) = P.shown F ∪ P.shown F' := by
    ext i; simp only [mem_shown, mem_union]; tauto
  unfold G
  rw [e1, e2, e3, e4]
  linarith

/-- The messages determine the transcript. -/
theorem determined (ω ν : P.Ω) (h : ∀ i, P.msg i ω = P.msg i ν) (t : τ) : P.enc t ω = P.enc t ν := by
  rw [show ω = ν from P.inj _ _ h]

theorem h_univ (T : Finset τ) : P.h univ T = P.total :=
  P.h_congr fun ω ν => ⟨fun H => ⟨H.1, fun t _ => P.determined ω ν (fun i => H.1 i (mem_univ i)) t⟩,
    fun H => ⟨H.1, fun t _ => H.2 t (mem_univ t)⟩⟩

theorem G_eq_zero {F U : V → V → Prop} (hU : ∀ x y, ¬ U x y) : P.G F U = 0 := by
  have : P.known U = univ := by ext i; simp [hU]
  rw [G, this, h_univ, sub_self]

theorem total_sub_known (U : V → V → Prop) : P.hidden U - P.loss ≤ P.total - P.h (P.known U) ∅ ∧
    P.total - P.h (P.known U) ∅ ≤ P.hidden U := by
  classical
  have e : P.hidden U = ∑ i ∈ (P.known U)ᶜ, P.rate i := by
    unfold hidden
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext i; simp
  have h1 := P.h_add (P.known U) (P.known U)ᶜ
  have h2 := P.h_add_ge (P.known U) (P.known U)ᶜ disjoint_compl_right
  rw [union_compl, P.h_univ] at h1 h2
  rw [e]
  constructor <;> linarith

/-- With all links hidden the residual is nearly the total hidden rate. -/
theorem G_all {F U : V → V → Prop} (hF : ∀ t, F (P.tail t) (P.head t)) :
    P.hidden U - P.loss ≤ P.G F U ∧ P.G F U ≤ P.hidden U := by
  have : P.shown F = ∅ := by ext t; simp [hF]
  rw [G, this]
  exact P.total_sub_known U

/-- A pair relation restricted to one side. -/
def on (F : V → V → Prop) (T : Finset V) (x y : V) : Prop := F x y ∧ x ∈ T ∧ y ∈ T

/-- One side of a splitting: the other side is replayed and its messages are decoded. -/
theorem split_side {F U : V → V → Prop} (T : Finset V) (hF : ∀ x y, F x y → (x ∈ T ↔ y ∈ T)) :
    P.h (P.known fun x y => U x y ∧ x ∈ T) (P.shown F) = P.h (P.known (on U T)) (P.shown (on F T)) := by
  refine P.h_congr fun ω ν => ⟨fun H => ?_, fun H => ?_⟩
  · have hm : ∀ i, P.src i ∉ T → P.msg i ω = P.msg i ν := fun i hi => H.1 i (by simp [hi])
    have hr := P.replay T ω ν (fun _ => True) (fun _ _ _ _ => trivial) hm (fun v _ hcv =>
      H.2 v (by rw [mem_shown]; exact fun h => hcv (hF _ _ h)))
    refine ⟨fun i hi => ?_, fun t ht => ?_⟩
    · simp only [mem_known, on] at hi
      by_cases h1 : P.src i ∈ T
      · by_cases h2 : P.dst i ∈ T
        · exact H.1 i (by simp only [mem_known]; tauto)
        · exact P.decode i ω ν (fun j hj => hm j (by rwa [hj]))
            (fun u hu => hr u (Or.inl trivial) (Or.inr (by rwa [hu])))
      · exact hm i h1
    · simp only [mem_shown, on] at ht
      by_cases h1 : P.tail t ∈ T ∧ P.head t ∈ T
      · exact H.2 t (by simp only [mem_shown]; tauto)
      · exact hr t (Or.inl trivial) (by tauto)
  · refine ⟨fun i hi => H.1 i ?_, fun t ht => H.2 t ?_⟩
    · simp only [mem_known, on] at hi ⊢; tauto
    · simp only [mem_shown, on] at ht ⊢; tauto

/-- **Splitting.** The residual nearly splits along a set that no link of `F` crosses. -/
theorem G_split {F U : V → V → Prop} (T : Finset V) (hF : ∀ x y, F x y → (x ∈ T ↔ y ∈ T)) :
    P.G (on F T) (on U T) + P.G (on F Tᶜ) (on U Tᶜ) ≤ P.G F U ∧
      P.G F U ≤ P.G (on F T) (on U T) + P.G (on F Tᶜ) (on U Tᶜ) + P.loss := by
  classical
  have hF' : ∀ x y, F x y → (x ∈ Tᶜ ↔ y ∈ Tᶜ) := fun x y h => by
    simp only [mem_compl]; exact not_congr (hF x y h)
  have e1 := P.split_side (U := U) T hF
  have e2 := P.split_side (U := U) Tᶜ hF'
  unfold G
  rw [← e1, ← e2]
  set A := P.known fun x y => U x y ∧ x ∈ T with hA
  set B := P.known fun x y => U x y ∧ x ∈ Tᶜ with hB
  set K := P.known U with hK
  set S := P.shown F with hS
  have hAB : A ∪ B = univ := by
    ext i; simp only [hA, hB, mem_union, mem_known, mem_compl, mem_univ, iff_true]; tauto
  have hAB' : A ∩ B = K := by
    ext i; simp only [hA, hB, hK, mem_inter, mem_known, mem_compl]; tauto
  have hKA : K ⊆ A := by rw [← hAB']; exact inter_subset_left
  have hKB : K ⊆ B := by rw [← hAB']; exact inter_subset_right
  -- submodularity in one direction
  have h1 := P.h_submod A B S S
  rw [hAB, hAB', union_self, inter_self, h_univ] at h1
  -- the chain rule in the other
  have c1 := P.chain A S
  have c2 := P.chain B S
  have c3 := P.chain K S
  have c4 := P.chain univ S
  rw [h_univ] at c4
  have hcr : ∀ v, P.Crosses T v → v ∈ S := fun v hv => by
    rw [hS, mem_shown]; exact fun h => hv (hF _ _ h)
  have hterm : ∀ t ∈ S, P.q t A (S.filter (· < t)) + P.q t B (S.filter (· < t)) ≤
      P.q t univ (S.filter (· < t)) + P.q t K (S.filter (· < t)) := by
    intro t _
    have hn := P.q_nonneg t univ (S.filter (· < t))
    by_cases ht : P.tail t ∈ T
    · -- the sender is in `T`, and `B` contains every message from `T`
      have hz : P.q t B (S.filter (· < t)) = 0 := P.q_eq_zero t fun ω ν H =>
        P.replay Tᶜ ω ν (· < t) (fun a b hb hab => hab.trans hb)
          (fun i hi => H.1 i (by
            simp only [mem_compl, not_not] at hi
            simp [hB, hi]))
          (fun v hv hcv => H.2 v (by
            refine mem_filter.2 ⟨hcr v ?_, hv⟩
            unfold Crosses at hcv ⊢
            simp only [mem_compl] at hcv
            tauto)) t
          (Or.inr ⟨fun v hv => hv, by simpa using ht⟩) (Or.inl (by simpa using ht))
      have := P.q_antitone t hKA (subset_refl (S.filter (· < t)))
      linarith
    · have hz : P.q t A (S.filter (· < t)) = 0 := P.q_eq_zero t fun ω ν H =>
        P.replay T ω ν (· < t) (fun a b hb hab => hab.trans hb)
          (fun i hi => H.1 i (by simp [hA, hi]))
          (fun v hv hcv => H.2 v (mem_filter.2 ⟨hcr v hcv, hv⟩)) t
          (Or.inr ⟨fun v hv => hv, ht⟩) (Or.inl ht)
      have := P.q_antitone t hKB (subset_refl (S.filter (· < t)))
      linarith
  have h2 := sum_le_sum hterm
  rw [sum_add_distrib, sum_add_distrib, ← c1, ← c2, ← c3, ← c4] at h2
  -- the messages are nearly independent
  have h3 : P.h A ∅ + P.h B ∅ ≤ P.h univ ∅ + P.h K ∅ + P.loss := by
    have hBK : K ∪ B \ K = B := by rw [union_sdiff_of_subset hKB]
    have hAK : A ∪ B \ K = univ := by
      rw [← hAB]; ext i
      have : i ∈ K ↔ i ∈ A ∧ i ∈ B := by rw [← hAB', mem_inter]
      simp only [mem_union, mem_sdiff]; tauto
    have hd : Disjoint A (B \ K) := by
      rw [disjoint_left]
      intro i h1 h2
      rw [mem_sdiff, ← hAB', mem_inter] at h2
      exact h2.2 ⟨h1, h2.1⟩
    have h5 := P.h_add K (B \ K)
    have h6 := P.h_add_ge A (B \ K) hd
    rw [hBK] at h5
    rw [hAK] at h6
    linarith
  constructor <;> linarith

/-- **The prefix identity**, with a loss, for an arbitrary list of hidden messages from `W`. -/
theorem prefix_identity {L U : V → V → Prop} (hL : ∀ t, L (P.tail t) (P.head t)) (W : Finset V)
    (hU : ∀ x y, U x y → x ∈ W) :
    P.hidden U - P.G (on L W) U - P.loss ≤ ∑ t ∈ P.out W, P.qcut t W (P.known U) ∧
      ∑ t ∈ P.out W, P.qcut t W (P.known U) ≤ P.hidden U - P.G (on L W) U := by
  have hK : P.outsideMsgs W ⊆ P.known U := by
    intro i hi
    simp only [outsideMsgs, mem_filter, mem_univ, true_and] at hi
    rw [mem_known]
    exact fun h => hi (hU _ _ h)
  rw [P.sum_qcut W hK, G]
  have : P.h (P.known U) (P.cut W) = P.h (P.known U) (P.shown (on L W)) := by
    refine P.h_congr fun ω ν => ⟨fun H => ⟨H.1, fun t ht => ?_⟩, fun H => ⟨H.1, fun t ht => H.2 t ?_⟩⟩
    · simp only [mem_shown, on, hL, true_and] at ht
      exact P.replay W ω ν (fun _ => True) (fun _ _ _ _ => trivial)
        (fun i hi => H.1 i (hK (by simp [outsideMsgs, hi])))
        (fun v _ hcv => H.2 v (by simp [cut, hcv])) t (Or.inl trivial) (by tauto)
    · simp only [cut, mem_filter, mem_univ, true_and, Crosses] at ht
      simp only [mem_shown, on]
      tauto
  rw [this]
  have := P.total_sub_known U
  constructor <;> linarith

/-- Total prefix innovation on the link from `x` to `y`. -/
noncomputable def Q (x y : V) (W : Finset V) (U : V → V → Prop) : ℝ :=
  ∑ t, if P.tail t = x ∧ P.head t = y then P.qcut t W (P.known U) else 0

/-- Total budget from `x` to `y`. -/
noncomputable def C (x y : V) : ℝ := ∑ t, if P.tail t = x ∧ P.head t = y then P.cost t else 0

/-- Total rate from `x` to `y`. -/
noncomputable def R (x y : V) : ℝ :=
  ∑ i, if P.src i = x ∧ P.dst i = y then P.rate i else 0

theorem Q_nonneg (x y : V) (W : Finset V) (U : V → V → Prop) : 0 ≤ P.Q x y W U :=
  sum_nonneg fun t _ => by split_ifs; exacts [P.qcut_nonneg _ _ _, le_rfl]

theorem C_nonneg (x y : V) : 0 ≤ P.C x y :=
  sum_nonneg fun t _ => by split_ifs; exacts [P.cost_nonneg _, le_rfl]

theorem Q_le_C (x y : V) (W : Finset V) (U : V → V → Prop) : P.Q x y W U ≤ P.C x y :=
  sum_le_sum fun t _ => by split_ifs; exacts [P.qcut_le_cost _ _ _, le_rfl]

theorem Q_mono (x y : V) {W W' : Finset V} {U U' : V → V → Prop} (hW : W ⊆ W')
    (hU : ∀ a b, U a b → a ∈ W) (hUU : ∀ a b, U a b → U' a b) : P.Q x y W U ≤ P.Q x y W' U' := by
  refine sum_le_sum fun t _ => ?_
  split_ifs
  · refine P.qcut_mono t hW (fun i hi => ?_) (fun i hi => ?_)
    · simp only [outsideMsgs, mem_filter, mem_univ, true_and] at hi
      rw [mem_known]; exact fun h => hi (hU _ _ h)
    · rw [mem_known] at hi ⊢; exact fun h => hi (hUU _ _ h)
  · exact le_rfl

theorem Q_eq_zero (x y : V) (W : Finset V) {U : V → V → Prop} (hU : ∀ a b, ¬ U a b) :
    P.Q x y W U = 0 := by
  have : P.known U = univ := by ext i; simp [hU]
  refine sum_eq_zero fun t _ => ?_
  rw [this]
  split_ifs
  · exact P.q_eq_zero t fun ω ν H => P.determined ω ν (fun i => H.1 i (mem_univ i)) t
  · rfl

theorem sum_out (W : Finset V) (U : V → V → Prop) :
    ∑ t ∈ P.out W, P.qcut t W (P.known U) =
      ∑ x, ∑ y, if x ∈ W ∧ y ∉ W then P.Q x y W U else 0 := by
  have : ∀ x y, (if x ∈ W ∧ y ∉ W then P.Q x y W U else 0) =
      ∑ t, if P.tail t = x ∧ P.head t = y then
        (if P.tail t ∈ W ∧ P.head t ∉ W then P.qcut t W (P.known U) else 0) else 0 := by
    intro x y
    unfold Q
    split_ifs with h
    · refine sum_congr rfl fun t _ => ?_
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (by rw [h1.1, h1.2]; exact h) h2
      · rfl
    · symm
      refine sum_eq_zero fun t _ => ?_
      split_ifs with h1 h2
      · exact absurd (by rw [← h1.1, ← h1.2]; exact h2) h
      · rfl
      · rfl
  simp only [this]
  rw [out, sum_filter]
  symm
  rw [sum_congr rfl fun x _ => sum_comm, sum_comm]
  refine sum_congr rfl fun t _ => ?_
  simp only [ite_and]
  simp [Finset.sum_ite_eq]

end Noisy
end NineSites
