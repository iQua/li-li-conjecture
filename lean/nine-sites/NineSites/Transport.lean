import NineSites.Homology

set_option autoImplicit false

/-! # Vanishing homology under a map of rows -/

namespace NineSites.Sep
open Finset

section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

theorem sum_image_compl {P : Finset I} {f : I → J} (hf : Set.InjOn f P) {τ : Finset I}
    (hτ : τ ⊆ P) (F : J → ZMod 2) (hF : ∀ j ∉ P.image f, F j = 0) :
    ∑ j ∈ (τ.image f)ᶜ, F j = ∑ i ∈ P \ τ, F (f i) := by
  rw [← sum_image (s := P \ τ) (g := f) (f := F) fun a ha b hb h =>
    hf (mem_sdiff.1 ha).1 (mem_sdiff.1 hb).1 h]
  refine (sum_subset (fun j hj => ?_) fun j hj hn => hF j fun hW => hn ?_).symm
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hi
    refine mem_compl.2 fun h => ?_
    obtain ⟨i', h3, h4⟩ := mem_image.1 h
    exact h2 (hf (hτ h3) h1 h4 ▸ h3)
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hW
    exact mem_image_of_mem _ (mem_sdiff.2 ⟨hi, fun h => (mem_compl.1 hj) (mem_image_of_mem _ h)⟩)

theorem sum_compl_of {P τ : Finset I} (F : I → ZMod 2) (hF : ∀ i ∉ P, F i = 0) :
    ∑ i ∈ τᶜ, F i = ∑ i ∈ P \ τ, F i := by
  refine (sum_subset (fun i hi => mem_compl.2 (mem_sdiff.1 hi).2) fun i hi hn => hF i fun h =>
    hn (mem_sdiff.2 ⟨h, mem_compl.1 hi⟩)).symm

/-- Vanishing homology is transported by an injective map of rows. -/
theorem vanishes_image {P : Finset I} {f : I → J} (hf : Set.InjOn f P) {K : Set (Finset I)}
    (hK : ∀ A ∈ K, A ⊆ P) {k : ℕ} (h : Vanishes (Gen K) k) :
    Vanishes (Gen ((·.image f) '' K)) k := by
  intro z hz hbd
  let g : Finset J → Finset I := fun σ => P.filter fun i => f i ∈ σ
  have hgP : ∀ σ, g σ ⊆ P := fun σ => filter_subset _ _
  have hfg : ∀ σ ⊆ P.image f, (g σ).image f = σ := by
    intro σ hσ
    ext j
    rw [mem_image]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact (mem_filter.1 hi).2
    · intro hj
      obtain ⟨i, hi, rfl⟩ := mem_image.1 (hσ hj)
      exact ⟨i, mem_filter.2 ⟨hi, hj⟩, rfl⟩
  have hgf : ∀ τ ⊆ P, g (τ.image f) = τ := by
    intro τ hτ
    ext i
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨hi, i', hi', e⟩; exact hf (hτ hi') hi e ▸ hi'
    · intro hi; exact ⟨hτ hi, i, hi, rfl⟩
  have hgen : ∀ τ ∈ Gen ((·.image f) '' K), τ ⊆ P.image f ∧ g τ ∈ Gen K := by
    rintro τ ⟨_, ⟨A, hA, rfl⟩, hs⟩
    refine ⟨hs.trans (image_subset_image (hK A hA)), A, hA, fun i hi => ?_⟩
    obtain ⟨h1, h2⟩ := mem_filter.1 hi
    obtain ⟨i', hi', e⟩ := mem_image.1 (hs h2)
    exact hf (hK A hA hi') h1 e ▸ hi'
  let z' : Chain I := fun τ => if τ ⊆ P then z (τ.image f) else 0
  have hcard : ∀ τ ⊆ P, (τ.image f).card = τ.card := fun τ hτ =>
    card_image_of_injOn (hf.mono (by exact_mod_cast hτ))
  have hz' : On (Gen K) k z' := by
    intro τ hτ
    by_cases hP : τ ⊆ P
    · have h1 : z (τ.image f) ≠ 0 := by simpa [z', hP] using hτ
      obtain ⟨hc, hm⟩ := hz _ h1
      refine ⟨by rw [← hc, hcard τ hP], ?_⟩
      have := (hgen _ hm).2
      rwa [hgf τ hP] at this
    · exact absurd (by simp [z', hP]) hτ
  have hbd' : bd z' = 0 := by
    funext τ
    by_cases hP : τ ⊆ P
    · have h1 := congrFun hbd (τ.image f)
      rw [bd, sum_image_compl hf hP _ fun j hj => ?_] at h1
      · rw [bd, sum_compl_of (P := P) _ fun i hi => ?_]
        · refine Eq.trans (sum_congr rfl fun i hi => ?_) h1
          have hs : insert i τ ⊆ P := insert_subset (mem_sdiff.1 hi).1 hP
          simp only [z', ite_eq_left hs, image_insert]
        · exact ite_eq_right fun hs => hi (hs (mem_insert_self _ _))
      · by_contra hne
        exact hj ((hgen _ (hz _ hne).2).1 (mem_insert_self _ _))
    · exact sum_eq_zero fun j _ => ite_eq_right fun hs => hP ((subset_insert _ _).trans hs)
  obtain ⟨w, hw, hbw⟩ := h z' hz' hbd'
  have hwP : ∀ τ, w τ ≠ 0 → τ ⊆ P := fun τ hτ => by
    obtain ⟨_, A, hA, hs⟩ := hw τ hτ
    exact hs.trans (hK A hA)
  refine ⟨fun σ => if σ ⊆ P.image f then w (g σ) else 0, fun σ hσ => ?_, ?_⟩
  · by_cases hs : σ ⊆ P.image f
    · have h1 : w (g σ) ≠ 0 := by simpa [hs] using hσ
      obtain ⟨hc, A, hA, h2⟩ := hw _ h1
      refine ⟨by rw [← hc, ← hcard _ (hgP σ), hfg σ hs], _, ⟨A, hA, rfl⟩, ?_⟩
      rw [← hfg σ hs]; exact image_subset_image h2
    · exact absurd (by simp [hs]) hσ
  · funext σ
    by_cases hs : σ ⊆ P.image f
    · have h1 := congrFun hbw (g σ)
      rw [bd, sum_compl_of (P := P) _ fun i hi => ?_] at h1
      · simp only [z', ite_eq_left (hgP σ), hfg σ hs] at h1
        rw [← h1, bd, ← hfg σ hs, sum_image_compl hf (hgP σ) _ fun j hj => ?_, hfg σ hs]
        · refine sum_congr rfl fun i hi => ?_
          have h2 : insert (f i) σ ⊆ P.image f :=
            insert_subset (mem_image_of_mem _ (mem_sdiff.1 hi).1) hs
          rw [ite_eq_left h2]
          congr 1
          have h3 : insert i (g σ) ⊆ P := insert_subset (mem_sdiff.1 hi).1 (hgP σ)
          rw [← hgf _ h3, image_insert, hfg σ hs]
        · exact ite_eq_right fun hs => hj (hs (mem_insert_self _ _))
      · by_contra hne
        exact hi (hwP _ hne (mem_insert_self _ _))
    · have h1 : z σ = 0 := by
        by_contra hne; exact hs (hgen _ (hz _ hne).2).1
      rw [h1]
      exact sum_eq_zero fun j _ => ite_eq_right fun h => hs ((subset_insert _ _).trans h)

end
end NineSites.Sep
