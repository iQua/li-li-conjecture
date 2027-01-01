import NineSites.Components
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false

/-!
# The number of components

`betti G k` is the dimension of the homology modulo two of the complex `G` in its sets with `k`
elements, that is, of the reduced homology in degree `k - 1`. `card_components`: outside a finite
set `H` of marks in a cone of rank `d + 2`, the number of components of the graph of the rays is
one more than `betti (Gen H) d`, unless every ray is covered.
-/
namespace NineSites.Sep
open Finset Module

variable {J : Type} [Fintype J] [DecidableEq J]

theorem bd_smul (a : ZMod 2) (c : Chain J) : bd (a • c) = a • bd c := by
  funext τ
  simp [bd, mul_sum]

/-- The boundary as a linear map. -/
def bdL : Chain J →ₗ[ZMod 2] Chain J where
  toFun := bd
  map_add' := bd_add
  map_smul' := bd_smul

/-- The chains on the `k`-element members of `G`. -/
def chains (G : Set (Finset J)) (k : ℕ) : Submodule (ZMod 2) (Chain J) where
  carrier := {c | On G k c}
  add_mem' := On.add
  zero_mem' := fun _ h => absurd rfl h
  smul_mem' := fun a c hc τ h => hc τ fun h0 => h (by simp [h0])

/-- The cycles. -/
def cycles (G : Set (Finset J)) (k : ℕ) : Submodule (ZMod 2) (Chain J) :=
  chains G k ⊓ LinearMap.ker bdL

/-- The boundaries. -/
def boundaries (G : Set (Finset J)) (k : ℕ) : Submodule (ZMod 2) (Chain J) :=
  (chains G (k + 1)).map bdL

theorem mem_cycles {G : Set (Finset J)} {k : ℕ} {c : Chain J} :
    c ∈ cycles G k ↔ On G k c ∧ bd c = 0 := Iff.rfl

theorem mem_boundaries {G : Set (Finset J)} {k : ℕ} {c : Chain J} :
    c ∈ boundaries G k ↔ ∃ w, On G (k + 1) w ∧ bd w = c := Iff.rfl

/-- The reduced homology modulo two in the sets with `k` elements: cycles modulo boundaries. -/
abbrev Homology (G : Set (Finset J)) (k : ℕ) : Type :=
  cycles G k ⧸ (boundaries G k).comap (cycles G k).subtype

/-- Its dimension. -/
noncomputable def betti (G : Set (Finset J)) (k : ℕ) : ℕ := finrank (ZMod 2) (Homology G k)

theorem betti_eq_zero {G : Set (Finset J)} {k : ℕ} : betti G k = 0 ↔ Vanishes G k := by
  rw [betti, finrank_zero_iff, Submodule.Quotient.subsingleton_iff, eq_top_iff]
  exact ⟨fun h z h1 h2 => h (x := ⟨z, h1, h2⟩) trivial, fun h z _ => h z.1 z.2.1 z.2.2⟩

end NineSites.Sep

namespace NineSites.Cone
open Finset Module NineSites.Sep

variable {J : Type} [Fintype J] [DecidableEq J] {E : Submodule ℝ (J → ℝ)} {W : Finset J}

/-- The uncovered rays. -/
abbrev Out (E : Submodule ℝ (J → ℝ)) (W : Finset J) (G : Set (Finset J)) : Type :=
  {Z : Finset J // (∃ v, Ray E W v ∧ zset W v = Z) ∧ Z ∉ G}

/-- Their graph along the uncovered edges. -/
def outGraph (E : Submodule ℝ (J → ℝ)) (W : Finset J) (G : Set (Finset J)) :
    SimpleGraph (Out E W G) where
  Adj Z Y := Y.1 ≠ Z.1 ∧ dim (face E (Z.1 ∩ Y.1)) W = 2 ∧ Z.1 ∩ Y.1 ∉ G
  symm := ⟨fun Z Y h => ⟨h.1.symm, by rw [inter_comm]; exact h.2.1, by rw [inter_comm]; exact h.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The boundary of the selections at a union of components is covered. -/
theorem Piece.on_bd {b : J → ℝ} (hb : Gnr E b) {d : ℕ} (hd : dim E W = d + 2)
    {F K : Set (Finset J)} (hK : Piece E W (Gen F) K) : On (Gen F) d (bd (cha E b W K)) := by
  have h1 : On (Smp W) (d + 1) (cha E b W K) := by
    have : Smp W = Gen {W} := by ext τ; simp [Gen]
    rw [this]
    exact on_cha hd fun v _ _ => ⟨W, rfl, zset_subset _ _⟩
  intro τ hτ
  refine ⟨((h1.bd (down_smp W)) τ hτ).1, ?_⟩
  by_contra hn
  obtain ⟨j, -, h2⟩ := bd_ne hτ
  obtain ⟨u, hu, huK, hs⟩ := cha_ne h2
  have hτu : τ ⊆ zset W u := (subset_insert _ _).trans hs.sub
  have h3 := bd_cha_univ hb W
  rw [cha_compl hb K, bd_add] at h3
  have huK' : zset W u ∉ Kᶜ := fun h => h huK
  rw [add_cancel h3, bd_cha_at hb hu huK' hτu] at hτ
  obtain ⟨s, hs, ⟨c, hc, huc, hcK, e⟩, hsl⟩ := cha_ne hτ
  refine hcK (hK.closed u c hu hc huK huc fun h => hn ?_)
  rw [e] at h
  exact down_gen F _ _ hsl.sub h

/-- **The number of components** outside a set of marks. -/
theorem card_components {x0 : J → ℝ} (hx0 : x0 ∈ E) (h0 : ∀ j ∈ W, 0 < x0 j) {d : ℕ}
    (hd : dim E W = d + 2) {H : Finset (Finset J)} (hH : ∀ Z ∈ H, Mark E W Z)
    (hne : Nonempty (Out E W (Gen (H : Set (Finset J))))) :
    Nat.card (outGraph E W (Gen (H : Set (Finset J)))).ConnectedComponent =
      1 + betti (Gen (H : Set (Finset J))) d := by
  classical
  obtain ⟨b, hb⟩ := exists_gnr E
  set G := Gen (H : Set (Finset J)) with hG
  let Γ := outGraph E W G
  have : Finite Γ.ConnectedComponent := Quot.finite _
  have : Fintype Γ.ConnectedComponent := Fintype.ofFinite _
  let mk : Out E W G → Γ.ConnectedComponent := Γ.connectedComponentMk
  -- a function on the components gives a set of rays
  let S : (Γ.ConnectedComponent → ZMod 2) → Set (Finset J) :=
    fun f => {Z | ∃ h : (∃ v, Ray E W v ∧ zset W v = Z) ∧ Z ∉ G, f (mk ⟨Z, h⟩) ≠ 0}
  have mS : ∀ f Z (h : (∃ v, Ray E W v ∧ zset W v = Z) ∧ Z ∉ G), f (mk ⟨Z, h⟩) ≠ 0 → Z ∈ S f :=
    fun f Z h h1 => ⟨h, h1⟩
  have hS : ∀ f, Piece E W G (S f) := by
    refine fun f => ⟨fun Z hZ => hZ.1.2, ?_⟩
    rintro v c hv hc ⟨h, hf⟩ hn hcov
    have hcG : zset W c ∉ G := fun h' => hcov (down_gen _ _ _ inter_subset_right h')
    refine ⟨⟨⟨c, hc, rfl⟩, hcG⟩, ?_⟩
    have : mk ⟨zset W v, h⟩ = mk ⟨zset W c, ⟨c, hc, rfl⟩, hcG⟩ :=
      SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable ⟨hn.1, hn.2, hcov⟩)
    rw [← this]; exact hf
  let ψ : (Γ.ConnectedComponent → ZMod 2) →ₗ[ZMod 2] Chain J :=
    ∑ u : Out E W G, (LinearMap.proj (mk u)).smulRight (slc E b u.1)
  have hψ' : ∀ f, ψ f = ∑ u : Out E W G, f (mk u) • slc E b u.1 := fun f => by simp [ψ]
  have hψ : ∀ f, ψ f = cha E b W (S f) := by
    intro f
    funext β
    rw [hψ', Finset.sum_apply]
    by_cases h : ∃ u : Out E W G, Slc E b u.1 β
    · obtain ⟨⟨_, ⟨v, hv, rfl⟩, hvG⟩, hs⟩ := h
      rw [sum_eq_single ⟨zset W v, ⟨v, hv, rfl⟩, hvG⟩]
      · simp only [Pi.smul_apply, smul_eq_mul, slc]
        rw [ite_eq_left hs, mul_one]
        by_cases h1 : f (mk ⟨zset W v, ⟨v, hv, rfl⟩, hvG⟩) = 0
        · rw [h1]; symm
          refine cha_zero fun w hw hwS hs' => ?_
          have e := hs.eq_ray hb hv hw hs'.sub
          obtain ⟨h2, h3⟩ := hwS
          refine h3 ?_
          have : (⟨zset W w, h2⟩ : Out E W G) = ⟨zset W v, ⟨v, hv, rfl⟩, hvG⟩ := Subtype.ext e
          rw [this]; exact h1
        · rw [cha_one hv (mS f _ ⟨⟨v, hv, rfl⟩, hvG⟩ h1) hs]
          have : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
          exact this _ h1
      · rintro ⟨_, ⟨w, hw, rfl⟩, hwG⟩ _ hne
        simp only [Pi.smul_apply, smul_eq_mul, slc]
        rw [ite_eq_right, mul_zero]
        intro hs'
        exact hne (Subtype.ext (hs.eq_ray hb hv hw hs'.sub))
      · exact fun h => absurd (mem_univ _) h
    · push Not at h
      rw [cha_zero fun v hv hvS hs => h ⟨zset W v, hvS.1⟩ hs]
      refine sum_eq_zero fun u _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, slc]
      rw [ite_eq_right (h u), mul_zero]
  have hcyc : ∀ f, bdL (ψ f) ∈ cycles G d := fun f => by
    refine ⟨?_, bd_bd _⟩
    show On G d (bd (ψ f))
    rw [hψ f]; exact (hS f).on_bd hb hd
  let Φ : (Γ.ConnectedComponent → ZMod 2) →ₗ[ZMod 2] Homology G d :=
    (Submodule.mkQ _).comp ((bdL.comp ψ).codRestrict (cycles G d) hcyc)
  have hΦ : ∀ f, Φ f = 0 ↔ ∃ w, On G (d + 1) w ∧ bd w = bd (cha E b W (S f)) := by
    intro f
    rw [← hψ f]
    simp only [Φ, LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.mk_eq_zero]
    exact Iff.rfl
  -- all homology classes come from components
  have hsurj : LinearMap.range Φ = ⊤ := by
    rw [eq_top_iff]
    rintro q -
    obtain ⟨⟨z, hz, hbz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨K, hK, w, hw, hbw⟩ := spans hx0 hb d W h0 hd H hH z hz hbz
    have hconst : ∀ u u' : Out E W G, Γ.Reachable u u' → u.1 ∈ K → u'.1 ∈ K := by
      rintro u u' ⟨p⟩
      induction p with
      | nil => exact id
      | @cons u v w h _ ih =>
        refine fun hu => ih ?_
        obtain ⟨_, ⟨a, ha, rfl⟩, _⟩ := u
        obtain ⟨_, ⟨c, hc, rfl⟩, _⟩ := v
        exact hK.closed a c ha hc hu ⟨h.1, h.2.1⟩ h.2.2
    let f : Γ.ConnectedComponent → ZMod 2 := fun C => if ∃ u, mk u = C ∧ u.1 ∈ K then 1 else 0
    have hf : ∀ u, f (mk u) ≠ 0 ↔ u.1 ∈ K := by
      intro u
      constructor
      · intro h
        by_contra hn
        refine h (ite_eq_right ?_)
        rintro ⟨u', e, hu'⟩
        exact hn (hconst u' u (SimpleGraph.ConnectedComponent.exact e) hu')
      · intro h
        have : f (mk u) = 1 := ite_eq_left ⟨u, rfl, h⟩
        rw [this]; exact one_ne_zero
    have hSf : cha E b W (S f) = cha E b W K := by
      funext β
      by_cases h : ∃ v, Ray E W v ∧ zset W v ∈ K ∧ Slc E b (zset W v) β
      · obtain ⟨v, hv, hvK, hs⟩ := h
        rw [cha_one hv hvK hs,
          cha_one hv (mS f _ ⟨⟨v, hv, rfl⟩, hK.out _ hvK⟩ ((hf _).2 hvK)) hs]
      · push Not at h
        rw [cha_zero h, cha_zero fun v hv hvS hs => h v hv ((hf ⟨_, hvS.1⟩).1 hvS.2) hs]
    refine ⟨f, ?_⟩
    simp only [Φ, LinearMap.comp_apply, Submodule.mkQ_apply]
    refine (Submodule.Quotient.eq _).2 ?_
    refine ⟨w, hw, ?_⟩
    show bd w = bd (ψ f) - z
    rw [hbw, hψ f, hSf, add_comm]
    funext τ
    rw [Pi.add_apply, Pi.sub_apply, CharTwo.sub_eq_add]
  -- only the constant functions vanish
  have hker : LinearMap.ker Φ = Submodule.span (ZMod 2) {(fun _ => 1 : Γ.ConnectedComponent → ZMod 2)} := by
    refine le_antisymm (fun f hf => ?_) ?_
    · obtain ⟨w, hw, hbw⟩ := (hΦ f).1 (LinearMap.mem_ker.1 hf)
      by_cases h : ∃ C, f C ≠ 0
      · obtain ⟨C, hC⟩ := h
        obtain ⟨⟨_, ⟨k, hk, rfl⟩, hkG⟩, rfl⟩ := C.exists_rep
        refine Submodule.mem_span_singleton.2 ⟨1, ?_⟩
        rw [one_smul]
        funext C'
        obtain ⟨⟨_, ⟨u, hu, rfl⟩, huG⟩, rfl⟩ := C'.exists_rep
        have h1 := const_side (d := d + 1) hx0 h0 hb hd hH hw hbw hk (mS f _ ⟨⟨k, hk, rfl⟩, hkG⟩ hC) hkG
          hu huG
        have : ∀ c : ZMod 2, c ≠ 0 → 1 = c := by decide
        exact this _ h1.2
      · push Not at h
        have : f = 0 := funext h
        rw [this]; exact zero_mem _
    · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, hΦ]
      have h1 : cha E b W (S fun _ => 1) = cha E b W Gᶜ := by
        funext β
        by_cases h : ∃ v, Ray E W v ∧ zset W v ∉ G ∧ Slc E b (zset W v) β
        · obtain ⟨v, hv, hvG, hs⟩ := h
          rw [cha_one (K := Gᶜ) hv hvG hs, cha_one hv (mS (fun _ => 1) _ ⟨⟨v, hv, rfl⟩, hvG⟩ one_ne_zero) hs]
        · push Not at h
          rw [cha_zero (K := Gᶜ) h, cha_zero fun v hv hvS hs => h v hv hvS.1.2 hs]
      refine ⟨cha E b W G, on_cha hd fun v _ h => h, ?_⟩
      have h3 := bd_cha_univ hb W
      rw [cha_compl hb G, bd_add] at h3
      rw [h1]; exact add_cancel h3
  have hone : (fun _ => 1 : Γ.ConnectedComponent → ZMod 2) ≠ 0 := fun h => by
    obtain ⟨u⟩ := hne
    exact one_ne_zero (congrFun h (mk u))
  have h1 := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hsurj, finrank_top, hker, finrank_span_singleton hone, finrank_fintype_fun_eq_card] at h1
  rw [Nat.card_eq_fintype_card, ← h1, betti, add_comm]

end NineSites.Cone
