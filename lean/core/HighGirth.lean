import InputFamily
import ColoredCoverConnected
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.List.Infix
import Mathlib.Data.Fintype.Perm

/-!
# Finite permutation separation for the colored-cover existence obligation

Primary sources checked: HWZ v3 Lemma 3.4 and BGS Appendix D. BGS imports
high-girth biregular existence before its coloring lifts. This module develops
a finite permutation-cover route instead of asserting that imported existence
statement as an axiom. The finite separation, colored voltage cover, cycle
word argument, and connected-component restriction are all proved below or
in the imported component-restriction module.
-/

namespace LiLi.HighGirth

universe u

section PartialTranslations
variable {G : Type*} [Group G] [DecidableEq G]

/-- Extend the restriction of left translation to a permutation of a finite set. -/
theorem exists_partial_translation (S : Finset G) (g : G) :
    ∃ σ : Equiv.Perm S, ∀ x : S, g * x.val ∈ S → (σ x).val = g * x.val := by
  classical
  let D := {x : S // g * x.val ∈ S}
  let f : D → S := fun x => x.val
  let h : D → S := fun x => ⟨g * x.val.val, x.property⟩
  have hf : Function.Injective f := Subtype.val_injective
  have hh : Function.Injective h := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    exact mul_left_cancel (congrArg Subtype.val hab)
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f h hf hh
  refine ⟨σ, ?_⟩
  intro x hx
  exact congrArg Subtype.val (hσ ⟨x,hx⟩)

noncomputable def partialTranslation (S : Finset G) (g : G) : Equiv.Perm S :=
  Classical.choose (exists_partial_translation S g)

theorem partialTranslation_apply (S : Finset G) (g : G) (x : S) (hx : g * x.val ∈ S) :
    (partialTranslation S g x).val = g * x.val :=
  Classical.choose_spec (exists_partial_translation S g) x hx

theorem partialTranslation_inv_apply (S : Finset G) (g : G) (x : S)
    (hx : g⁻¹ * x.val ∈ S) :
    ((partialTranslation S g)⁻¹ x).val = g⁻¹ * x.val := by
  let y : S := ⟨g⁻¹ * x.val, hx⟩
  have hy : partialTranslation S g y = x := by
    apply Subtype.ext
    rw [partialTranslation_apply]
    · simp [y]
    · simpa [y] using x.property
  have h := congrArg (partialTranslation S g).symm hy
  simpa [y] using (congrArg Subtype.val h).symm

end PartialTranslations

section FreeWordSeparation
variable {A : Type u} [DecidableEq A]

noncomputable def finiteWordAction (S : Finset (FreeGroup A)) :
    FreeGroup A →* Equiv.Perm S :=
  FreeGroup.lift (fun a => partialTranslation S (FreeGroup.of a))

def letter (a : A × Bool) : FreeGroup A :=
  cond a.2 (FreeGroup.of a.1) (FreeGroup.of a.1)⁻¹

theorem mk_cons_letter (a : A × Bool) (w : List (A × Bool)) :
    FreeGroup.mk (a :: w) = letter a * FreeGroup.mk w := by
  rcases a with ⟨a,b⟩
  cases b <;> rfl

theorem finiteWordAction_cons (S : Finset (FreeGroup A)) (a : A × Bool)
    (w : List (A × Bool)) (x : S) :
    finiteWordAction S (FreeGroup.mk (a :: w)) x =
      (cond a.2 (partialTranslation S (FreeGroup.of a.1))
        (partialTranslation S (FreeGroup.of a.1))⁻¹)
        (finiteWordAction S (FreeGroup.mk w) x) := by
  simp only [finiteWordAction, FreeGroup.lift_mk, List.map_cons, List.prod_cons,
    Equiv.Perm.mul_apply]

theorem letter_action (S : Finset (FreeGroup A)) (a : A × Bool) (x : S)
    (hx : letter a * x.val ∈ S) :
    ((cond a.2 (partialTranslation S (FreeGroup.of a.1))
      (partialTranslation S (FreeGroup.of a.1))⁻¹) x).val = letter a * x.val := by
  rcases a with ⟨a,b⟩
  cases b
  · exact partialTranslation_inv_apply S (FreeGroup.of a) x hx
  · exact partialTranslation_apply S (FreeGroup.of a) x hx

/-- If all suffix products fit in S, the finite permutation action tracks the
word exactly at the identity point. No freeness or separation conclusion is assumed. -/
theorem finiteWordAction_tracks (S : Finset (FreeGroup A)) (w : List (A × Bool))
    (hw : ∀ u, u <:+ w → FreeGroup.mk u ∈ S) (x : S) (hx : x.val = 1) :
    (finiteWordAction S (FreeGroup.mk w) x).val = FreeGroup.mk w := by
  induction w with
  | nil => simpa [finiteWordAction, ← FreeGroup.one_eq_mk] using hx
  | cons a w ih =>
      have htail : ∀ u, u <:+ w → FreeGroup.mk u ∈ S :=
        fun u hu => hw u (hu.trans (List.suffix_cons a w))
      have ht := ih htail
      rw [finiteWordAction_cons, letter_action]
      · rw [ht, ← mk_cons_letter]
      · rw [ht, ← mk_cons_letter]
        exact hw _ (List.suffix_refl _)

noncomputable def suffixSet (w : List (A × Bool)) : Finset (FreeGroup A) :=
  (w.tails.map FreeGroup.mk).toFinset

theorem suffix_mem (w u : List (A × Bool)) (hu : u <:+ w) :
    FreeGroup.mk u ∈ suffixSet w := by
  simp only [suffixSet, List.mem_toFinset, List.mem_map]
  exact ⟨u, (List.mem_tails u w).mpr hu, rfl⟩

/-- Every nontrivial free-group element has a faithful witness in one finite
permutation group. The permutations are constructed by finite partial translation. -/
theorem exists_finite_permutation_separating (g : FreeGroup A) (hg : g ≠ 1) :
    ∃ (S : Finset (FreeGroup A)) (ρ : FreeGroup A →* Equiv.Perm S), ρ g ≠ 1 := by
  let S := suffixSet g.toWord
  have h1 : (1 : FreeGroup A) ∈ S := by
    simpa only [← FreeGroup.one_eq_mk] using suffix_mem g.toWord [] List.nil_suffix
  let x : S := ⟨1, h1⟩
  refine ⟨S, finiteWordAction S, ?_⟩
  intro heq
  have h := finiteWordAction_tracks S g.toWord (fun u hu => suffix_mem _ _ hu) x rfl
  rw [FreeGroup.mk_toWord, heq] at h
  exact hg (by simpa [x] using h.symm)

/-- Finitely many nontrivial words can be separated simultaneously by one finite group. -/
theorem exists_finite_group_separating (F : Finset (FreeGroup A)) (hF : ∀ g ∈ F, g ≠ 1) :
    ∃ (H : Type u) (_ : Group H) (_ : Fintype H) (ρ : FreeGroup A →* H),
      ∀ g ∈ F, ρ g ≠ 1 := by
  classical
  have hex (g : F) := exists_finite_permutation_separating g.val (hF g.val g.property)
  choose S ρ hρ using hex
  let H := (g : F) → Equiv.Perm (S g)
  let φ : FreeGroup A →* H := MonoidHom.pi ρ
  refine ⟨H, inferInstance, inferInstance, φ, ?_⟩
  intro g hg heq
  apply hρ ⟨g,hg⟩
  have hh := congrArg (fun f : H => f ⟨g,hg⟩) heq
  exact hh

variable [Fintype A]

abbrev ShortWord (n : ℕ) := (m : Fin (n + 1)) × (Fin m.val → A × Bool)

noncomputable def shortElements (n : ℕ) : Finset (FreeGroup A) :=
  Finset.univ.image (fun w : ShortWord (A := A) n => FreeGroup.mk (List.ofFn w.2))

theorem mem_shortElements (n : ℕ) (g : FreeGroup A) (hg : g.norm ≤ n) :
    g ∈ shortElements n := by
  classical
  let w : ShortWord (A := A) n :=
    ⟨⟨g.toWord.length, by change g.norm < n + 1; omega⟩, fun i => g.toWord[i]⟩
  apply Finset.mem_image.mpr
  refine ⟨w, Finset.mem_univ _, ?_⟩
  simp [w, List.ofFn_getElem, FreeGroup.mk_toWord]

/-- A genuine finite quotient that has no relation of bounded nonzero free-word length. -/
theorem exists_finite_group_short_word_separation (n : ℕ) :
    ∃ (H : Type u) (_ : Group H) (_ : Fintype H) (ρ : FreeGroup A →* H),
      ∀ g, g ≠ 1 → g.norm ≤ n → ρ g ≠ 1 := by
  classical
  let F := (shortElements (A := A) n).filter (fun g => g ≠ 1)
  obtain ⟨H, hG, hFin, ρ, hρ⟩ := exists_finite_group_separating F (by
    intro g hg
    exact (Finset.mem_filter.mp hg).2)
  refine ⟨H, hG, hFin, ρ, ?_⟩
  intro g hne hnorm
  exact hρ g (Finset.mem_filter.mpr ⟨mem_shortElements n g hnorm, hne⟩)

#print axioms exists_partial_translation
#print axioms exists_finite_permutation_separating
#print axioms exists_finite_group_short_word_separation

end FreeWordSeparation

section VoltageCover
open LiLi.InputFamily

variable {H : Type*} [Group H]

/-- The two colored descriptions of the same voltage-cover edge are bijective. -/
def voltageIncidence {I C : Type*} (voltage : I → C → H) :
    ((I × H) × C) ≃ ((C × H) × I) where
  toFun p := ((p.2, p.1.2 * voltage p.1.1 p.2), p.1.1)
  invFun p := ((p.2, p.1.2 * (voltage p.2 p.1.1)⁻¹), p.1.1)
  left_inv := by rintro ⟨⟨i,h⟩,c⟩; simp
  right_inv := by rintro ⟨⟨c,h⟩,i⟩; simp

variable [Fintype H]

/-- A finite group voltage assignment constructs the actual complementary-color
cover interface. This definition does not assume its girth or connectedness. -/
noncomputable def voltageCover (d k : ℕ) (hd : 0 < d) (hk : 0 < k)
    (voltage : Fin k → Fin d → H) : ColoredCover d k where
  nLeft := Fintype.card (Fin k × H)
  nRight := Fintype.card (Fin d × H)
  left_nonempty := by
    letI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
    exact Fintype.card_pos
  right_nonempty := by
    letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
    exact Fintype.card_pos
  edgeEquiv := ((Fintype.equivFin (Fin k × H)).symm.prodCongr (Equiv.refl (Fin d))).trans
    ((voltageIncidence voltage).trans
      ((Fintype.equivFin (Fin d × H)).prodCongr (Equiv.refl (Fin k))))
  leftType l := ((Fintype.equivFin (Fin k × H)).symm l).1
  rightType r := ((Fintype.equivFin (Fin d × H)).symm r).1
  first_color := by intro l c; simp [voltageIncidence]
  second_color := by intro l c; simp [voltageIncidence]

theorem voltageCover_edge (d k : ℕ) (hd : 0 < d) (hk : 0 < k)
    (voltage : Fin k → Fin d → H) (i : Fin k) (c : Fin d) (h : H) :
    (voltageCover d k hd hk voltage).edgeEquiv ((Fintype.equivFin (Fin k × H)) (i,h), c) =
      ((Fintype.equivFin (Fin d × H)) (c, h * voltage i c), i) := by
  let eL := Fintype.equivFin (Fin k × H)
  let eR := Fintype.equivFin (Fin d × H)
  change (eR (c, (eL.symm (eL (i,h))).2 * voltage (eL.symm (eL (i,h))).1 c),
    (eL.symm (eL (i,h))).1) = _
  simp only [Equiv.symm_apply_apply]
  rfl

theorem voltageCover_adj (d k : ℕ) (hd : 0 < d) (hk : 0 < k)
    (voltage : Fin k → Fin d → H) (i : Fin k) (c : Fin d) (x y : H) :
    (voltageCover d k hd hk voltage).graph.Adj
      (Sum.inl ((Fintype.equivFin (Fin k × H)) (i,x)))
      (Sum.inr ((Fintype.equivFin (Fin d × H)) (c,y))) ↔ y = x * voltage i c := by
  change (∃ c', ((voltageCover d k hd hk voltage).edgeEquiv
    ((Fintype.equivFin (Fin k × H)) (i,x), c')).1 =
      (Fintype.equivFin (Fin d × H)) (c,y)) ↔ _
  simp only [voltageCover_edge]
  constructor
  · rintro ⟨c', h⟩
    have hh := (Fintype.equivFin (Fin d × H)).injective h
    have hc := congrArg Prod.fst hh
    change c' = c at hc
    subst c'
    exact (congrArg Prod.snd hh).symm
  · intro h
    exact ⟨c, congrArg (Fintype.equivFin (Fin d × H)) (Prod.ext rfl h.symm)⟩

#print axioms voltageCover

end VoltageCover

section VoltageGirth
open SimpleGraph

variable {d k : ℕ} {H : Type*} [Group H]

abbrev VoltageVertex (d k : ℕ) (H : Type*) := (Fin k × H) ⊕ (Fin d × H)

def voltageGraph (v : Fin k → Fin d → H) : SimpleGraph (VoltageVertex d k H) where
  Adj a b := match a, b with
    | Sum.inl (i,x), Sum.inr (c,y) => y = x * v i c
    | Sum.inr (c,y), Sum.inl (i,x) => y = x * v i c
    | _, _ => False
  symm := ⟨by rintro (⟨i,x⟩ | ⟨c,y⟩) (⟨j,z⟩ | ⟨e,w⟩) <;> simp_all⟩
  loopless := ⟨by rintro (a | a) <;> simp⟩

def fiber : VoltageVertex d k H → H
  | Sum.inl p => p.2
  | Sum.inr p => p.2

def edgeLabel (v : Fin k → Fin d → H) {a b : VoltageVertex d k H}
    (h : (voltageGraph v).Adj a b) : (Fin k × Fin d) × Bool :=
  match a, b with
  | Sum.inl (i,_), Sum.inr (c,_) => ((i,c), true)
  | Sum.inr (c,_), Sum.inl (i,_) => ((i,c), false)
  | Sum.inl _, Sum.inl _ => False.elim h
  | Sum.inr _, Sum.inr _ => False.elim h

def walkWord (v : Fin k → Fin d → H) {a b : VoltageVertex d k H} :
    (voltageGraph v).Walk a b → List ((Fin k × Fin d) × Bool)
  | .nil => []
  | .cons h p => edgeLabel v h :: walkWord v p

theorem walkWord_length (v : Fin k → Fin d → H) {a b : VoltageVertex d k H}
    (p : (voltageGraph v).Walk a b) : (walkWord v p).length = p.length := by
  induction p with
  | nil => rfl
  | cons h p ih => simpa only [walkWord, List.length_cons, Walk.length_cons] using congrArg Nat.succ ih

/-- Equal consecutive base-edge labels in a cover necessarily retrace one lifted edge. -/
theorem same_label_retraces (v : Fin k → Fin d → H) {a b c : VoltageVertex d k H}
    (hab : (voltageGraph v).Adj a b) (hbc : (voltageGraph v).Adj b c)
    (hl : (edgeLabel v hab).1 = (edgeLabel v hbc).1) : a = c := by
  rcases a with ⟨i,x⟩ | ⟨i,x⟩ <;>
    rcases b with ⟨j,y⟩ | ⟨j,y⟩ <;>
    rcases c with ⟨q,z⟩ | ⟨q,z⟩
  all_goals try { exact hab.elim }
  all_goals try { exact hbc.elim }
  · have hi : i = q := congrArg Prod.fst hl
    subst q
    change y = x * v i j at hab
    change y = z * v i j at hbc
    have hx : x = z := mul_right_cancel (hab.symm.trans hbc)
    simp [hx]
  · have hi : i = q := congrArg Prod.snd hl
    subst q
    change x = y * v j i at hab
    change z = y * v j i at hbc
    have hx : x = z := hab.trans hbc.symm
    simp [hx]

theorem walkWord_reduced (v : Fin k → Fin d → H) {a b : VoltageVertex d k H}
    (p : (voltageGraph v).Walk a b) (hp : p.IsTrail) : FreeGroup.IsReduced (walkWord v p) := by
  induction p with
  | nil => exact FreeGroup.IsReduced.nil
  | @cons a b c hab p ih =>
      cases p with
      | nil => exact FreeGroup.IsReduced.singleton
      | @cons b c e hbc q =>
          apply FreeGroup.isReduced_cons_cons.mpr
          constructor
          · intro heq
            have hac := same_label_retraces v hab hbc heq
            have hn := (Walk.isTrail_cons hab (.cons hbc q)).mp hp |>.2
            exfalso
            apply hn
            simp [Walk.edges_cons, hac, Sym2.eq_swap]
          · exact ih (Walk.IsTrail.of_cons hp)

theorem voltage_step (ρ : FreeGroup (Fin k × Fin d) →* H)
    {a b : VoltageVertex d k H}
    (h : (voltageGraph (fun i c => ρ (FreeGroup.of (i,c)))).Adj a b) :
    fiber a * ρ (letter (edgeLabel (fun i c => ρ (FreeGroup.of (i,c))) h)) = fiber b := by
  rcases a with ⟨i,x⟩ | ⟨c,y⟩ <;> rcases b with ⟨j,z⟩ | ⟨e,w⟩
  · exact h.elim
  · change w = x * ρ (FreeGroup.of (i,e)) at h
    exact Eq.symm h
  · change y = z * ρ (FreeGroup.of (j,c)) at h
    change y * ρ ((FreeGroup.of (j,c))⁻¹) = z
    rw [map_inv, h]
    simp
  · exact h.elim

theorem walkWord_voltage (ρ : FreeGroup (Fin k × Fin d) →* H)
    {a b : VoltageVertex d k H}
    (p : (voltageGraph (fun i c => ρ (FreeGroup.of (i,c)))).Walk a b) :
    fiber a * ρ (FreeGroup.mk (walkWord (fun i c => ρ (FreeGroup.of (i,c))) p)) = fiber b := by
  induction p with
  | nil => simp [walkWord, ← FreeGroup.one_eq_mk]
  | cons h p ih =>
      rw [walkWord, mk_cons_letter, map_mul, ← mul_assoc, voltage_step]
      exact ih

theorem voltageGraph_girth (n : ℕ) (ρ : FreeGroup (Fin k × Fin d) →* H)
    (hρ : ∀ g, g ≠ 1 → g.norm ≤ n → ρ g ≠ 1)
    (a : VoltageVertex d k H)
    (p : (voltageGraph (fun i c => ρ (FreeGroup.of (i,c)))).Walk a a)
    (hp : p.IsCycle) : n < p.length := by
  let w := walkWord (fun i c => ρ (FreeGroup.of (i,c))) p
  have hred : FreeGroup.IsReduced w := walkWord_reduced _ p hp.isTrail
  have hn : FreeGroup.mk w ≠ 1 := by
    intro h
    have hw : w = [] := by
      have ht := congrArg FreeGroup.toWord h
      simpa [FreeGroup.toWord_mk, hred.reduce_eq] using ht
    have hlen : p.length = 0 := by simpa [w, hw] using (walkWord_length _ p).symm
    apply hp.not_nil
    cases p <;> simp_all
  have heq : ρ (FreeGroup.mk w) = 1 := by
    have h := walkWord_voltage ρ p
    exact mul_left_cancel (h.trans (mul_one (fiber a)).symm)
  by_contra hlt
  apply hρ (FreeGroup.mk w) hn _ heq
  exact (FreeGroup.norm_mk_le.trans (by simpa [w, walkWord_length] using (Nat.le_of_not_gt hlt)))

#print axioms walkWord_reduced
#print axioms voltageGraph_girth

end VoltageGirth

section FiniteColoredGirth
open SimpleGraph LiLi.InputFamily

variable {H : Type*} [Group H] [Fintype H]

/-- Finite indexing changes no adjacency or path geometry of the group cover. -/
noncomputable def voltageCoverIso (d k : ℕ) (hd : 0 < d) (hk : 0 < k)
    (voltage : Fin k → Fin d → H) :
    voltageGraph voltage ≃g (voltageCover d k hd hk voltage).graph where
  toEquiv := (Fintype.equivFin (Fin k × H)).sumCongr (Fintype.equivFin (Fin d × H))
  map_rel_iff' := by
    rintro (⟨i,x⟩ | ⟨c,y⟩) (⟨j,z⟩ | ⟨e,w⟩)
    · rfl
    · exact voltageCover_adj d k hd hk voltage i e x w
    · constructor
      · intro h
        exact (voltageCover_adj d k hd hk voltage j c z y).mp h.symm
      · intro h
        exact ((voltageCover_adj d k hd hk voltage j c z y).mpr h).symm
    · rfl

theorem voltageCover_girth (d k n : ℕ) (hd : 0 < d) (hk : 0 < k)
    (ρ : FreeGroup (Fin k × Fin d) →* H)
    (hρ : ∀ g, g ≠ 1 → g.norm ≤ n → ρ g ≠ 1) :
    (voltageCover d k hd hk (fun i c => ρ (FreeGroup.of (i,c)))).GirthAtLeast n := by
  intro a p hp
  let iso := voltageCoverIso d k hd hk (fun i c => ρ (FreeGroup.of (i,c)))
  have hcycle : (p.map iso.symm.toHom).IsCycle := hp.map iso.symm.injective
  have hlen := voltageGraph_girth n ρ hρ (iso.symm a) (p.map iso.symm.toHom) hcycle
  simpa only [Walk.length_map] using Nat.le_of_lt hlen

/-- Unconditional finite complementary-color covers of arbitrary girth.
Connectedness is deliberately not asserted here; it is a separate component restriction. -/
theorem exists_coloredCover_girth (d k n : ℕ) (hd : 0 < d) (hk : 0 < k) :
    ∃ C : ColoredCover d k, C.GirthAtLeast n := by
  obtain ⟨H, hGroup, hFinite, ρ, hρ⟩ :=
    exists_finite_group_short_word_separation (A := Fin k × Fin d) n
  letI := hGroup
  letI := hFinite
  exact ⟨voltageCover d k hd hk (fun i c => ρ (FreeGroup.of (i,c))),
    voltageCover_girth d k n hd hk ρ hρ⟩

#print axioms exists_coloredCover_girth

end FiniteColoredGirth

/-- The exact connected complementary-color existence obligation used by the
input-family recursion, now proved rather than imported as an axiom. -/
theorem highGirthExistence : LiLi.InputFamily.HighGirthExistence := by
  intro d k γ hd hk hγ
  have hdpos : 0 < d := by omega
  have hkpos : 0 < k := by omega
  obtain ⟨C,hC⟩ := exists_coloredCover_girth d k (2 * γ) hdpos hkpos
  exact LiLi.ColoredCoverConnected.connected_cover_of_cover C hdpos hkpos hC

#print axioms highGirthExistence

end LiLi.HighGirth
