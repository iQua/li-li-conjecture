import NineSites.MatchSound

set_option autoImplicit false

/-!
# Orbits under relabelings with signs

`relabel` realizes a relabeling as a permutation of the rows. `closed_of_visits` combines the
checks of single points: the orbits of the listed points are closed under passing to neighbors.
-/
namespace NineSites.Cone
open Finset Module

section
variable {J : Type} [Fintype J] [DecidableEq J] {E : Submodule ℝ (J → ℝ)}

def twL (γ : Equiv.Perm J) : (J → ℝ) →ₗ[ℝ] (J → ℝ) where
  toFun := tw γ
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

omit [DecidableEq J] in
theorem img_univ (γ : Equiv.Perm J) : img γ univ = univ := by
  ext j; simp [mem_img]

theorem zset_univ_tw (γ : Equiv.Perm J) (y : J → ℝ) :
    zset univ (tw γ y) = img γ (zset univ y) := by
  rw [← zset_tw, img_univ]

omit [DecidableEq J] in
theorem dim_tw_le (γ : Equiv.Perm J) (F : Submodule ℝ (J → ℝ)) :
    dim (F.map (twL γ)) univ ≤ dim F univ := by
  let g : ({j // j ∈ (univ : Finset J)} → ℝ) →ₗ[ℝ] ({j // j ∈ (univ : Finset J)} → ℝ) :=
    LinearMap.funLeft ℝ ℝ fun p : {j // j ∈ (univ : Finset J)} =>
      (⟨γ.symm p.val, mem_univ _⟩ : {j // j ∈ (univ : Finset J)})
  have e : (F.map (twL γ)).map (res univ) = (F.map (res univ)).map g := by
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    rfl
  rw [dim, e]
  exact Submodule.finrank_map_le _ _

theorem face_tw {γ : Equiv.Perm J} (hγ : γ ∈ Pres E) (A : Finset J) :
    face E (img γ A) = (face E A).map (twL γ) := by
  ext y
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨tw γ⁻¹ y, ⟨Pres.inv hγ y h1, fun j hj => ?_⟩, ?_⟩
    · exact h2 (γ j) (mem_img.2 (by simpa using hj))
    · funext j
      show y (γ (γ.symm j)) = y j
      rw [Equiv.apply_symm_apply]
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩
    exact ⟨hγ z h1, fun j hj => h2 _ (mem_img.1 hj)⟩

theorem dim_face_tw {γ : Equiv.Perm J} (hγ : γ ∈ Pres E) (A : Finset J) :
    dim (face E (img γ A)) univ = dim (face E A) univ := by
  refine le_antisymm (by rw [face_tw hγ]; exact dim_tw_le _ _) ?_
  have := face_tw (Pres.inv hγ) (img γ A)
  rw [img_inv] at this
  rw [this]; exact dim_tw_le _ _

theorem Nbr.congr {x y x' y' : J → ℝ} (h : Nbr E univ x y) (hx : zset univ x = zset univ x')
    (hy : zset univ y = zset univ y') : Nbr E univ x' y' := by
  unfold Nbr at h ⊢; rwa [← hx, ← hy]

theorem Nbr.tw {γ : Equiv.Perm J} (hγ : γ ∈ Pres E) {x y : J → ℝ} (h : Nbr E univ x y) :
    Nbr E univ (tw γ x) (tw γ y) := by
  unfold Nbr at h ⊢
  rw [zset_univ_tw, zset_univ_tw, ← img_inter, dim_face_tw hγ]
  exact ⟨fun e => h.1 (img_inj e), h.2⟩

theorem Ray.tw_univ {γ : Equiv.Perm J} (hγ : γ ∈ Pres E) {y : J → ℝ} (h : Ray E univ y) :
    Ray E univ (Cone.tw γ y) := by
  have := h.tw hγ
  rwa [img_univ] at this

omit [Fintype J] [DecidableEq J] in
theorem tw_inv (γ : Equiv.Perm J) (y : J → ℝ) : tw γ (tw γ⁻¹ y) = y := by
  funext j; show y (γ (γ.symm j)) = y j; rw [Equiv.apply_symm_apply]

omit [Fintype J] [DecidableEq J] in
theorem inv_tw (γ : Equiv.Perm J) (y : J → ℝ) : tw γ⁻¹ (tw γ y) = y := by
  funext j; show y (γ.symm (γ j)) = y j; rw [Equiv.symm_apply_apply]

end
end NineSites.Cone

namespace NineSites.Topo
open Finset Module NineSites.Cone NineSites.Met NineSites.Mom

/-- Different powers of three. -/
def ternary : Array Int := (Array.range 37).map fun i => if i = 0 then 0 else (3 ^ i : Int)

theorem ternary_nodup : (codes.map fun c => ev ternary c.row).Nodup := by decide +kernel

theorem row_sep {q q' : RowT 9} (h : ∀ t r, Mat t r → slack t r q = slack t r q') : q = q' := by
  have h1 := h _ _ (matOf_mat 9 ternary)
  change vecOf 9 ternary q = vecOf 9 ternary q' at h1
  rw [← ev_enc, ← ev_enc, ← codeOf_row, ← codeOf_row] at h1
  exact codeOf_inj (List.inj_on_of_nodup_map ternary_nodup (codeOf_mem q) (codeOf_mem q')
    (by exact_mod_cast h1))

theorem pull_inv {π : Fin 9 → Fin 9} (hπ : Function.Bijective π) (σ : Fin 9 → Bool)
    (r : Fin 9 → Fin 9 → ℝ) : ∃ (τ : Fin 9 → Bool) (ρ : Fin 9 → Fin 9), Function.Bijective ρ ∧
      pull σ π (pull τ ρ r) = r := by
  let e := Equiv.ofBijective π hπ
  have e1 : ∀ i, e.symm (π i) = i := fun i => e.symm_apply_apply i
  refine ⟨fun i => σ (e.symm i), e.symm, e.symm.bijective, ?_⟩
  rw [pull_pull]
  funext i j
  simp only [pull, Function.comp, e1, Bool.xor_self]
  simp [sg]

/-- A relabeling with signs permutes the rows. -/
theorem relabel (σ : Fin 9 → Bool) {π : Fin 9 → Fin 9} (hπ : Function.Bijective π) :
    ∃ γ : Equiv.Perm (RowT 9), γ ∈ Pres (En 9) ∧
      ∀ t r, Mat t r → tw γ (slack t r) = slack t (pull σ π r) := by
  have h1 : ∀ q : RowT 9, ∃ q' : RowT 9, ∀ t r, Mat t r →
      slack t r q' = slack t (pull σ π r) q := by
    rintro ⟨⟨i, j, k, b, c⟩, hij, hjk⟩
    have hij : i < j := hij
    have hjk : j < k := hjk
    obtain ⟨q', hq'⟩ := exists_row (hπ.injective.ne hij.ne) (hπ.injective.ne (hij.trans hjk).ne)
      (hπ.injective.ne hjk.ne) (xor false (σ i)) (xor b (σ j)) (xor c (σ k))
    exact ⟨q', fun t r hr => by rw [hq' t r hr.symm]; exact (rho_pull t σ π r i j k false b c).symm⟩
  choose f hf using h1
  have hinj : Function.Injective f := fun q q' h => row_sep fun t r hr => by
    obtain ⟨τ, ρ, -, e⟩ := pull_inv hπ σ r
    have h2 := hf q t _ (hr.pull τ ρ)
    have h3 := hf q' t _ (hr.pull τ ρ)
    rw [e] at h2 h3
    rw [← h2, ← h3, h]
  let γ : Equiv.Perm (RowT 9) := (Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)).symm
  have key : ∀ t r, Mat t r → tw γ (slack t r) = slack t (pull σ π r) := fun t r hr =>
    funext fun q => hf q t r hr
  refine ⟨γ, ?_, key⟩
  intro y hy
  obtain ⟨t, r, hr, rfl⟩ := mem_En.1 hy
  rw [key t r hr]; exact slack_mem (hr.pull _ _)

/-- The zero sets of all relabelings of a point. -/
def Orbit (z : Array Int) : Set (Finset (RowT 9)) :=
  {Z | ∃ σ π, Function.Bijective π ∧ Z = zset univ (slack (z.getD 0 0 : ℝ) (pull σ π (matOf 9 z)))}

/-- A set of zero sets that contains all relabelings of its members. -/
def Stable (T : Set (Finset (RowT 9))) : Prop := ∀ σ π, Function.Bijective π → ∀ t r, Mat t r →
  zset univ (slack t r) ∈ T → zset univ (slack t (pull σ π r)) ∈ T

theorem orbit_inv (z : Array Int) : Stable (Orbit z) := by
  rintro σ π hπ t r hr ⟨τ, ρ, hρ, e⟩
  obtain ⟨γ, -, hγ⟩ := relabel σ hπ
  refine ⟨fun i => xor (σ i) (τ (π i)), ρ ∘ π, hρ.comp hπ, ?_⟩
  rw [← hγ t r hr, zset_univ_tw, e, ← zset_univ_tw, hγ _ _ ((matOf_mat 9 z).pull τ ρ), pull_pull]

theorem orbit_ray {z : Array Int} (h : Cone.Ray (En 9) univ (vecOf 9 z)) {Z : Finset (RowT 9)}
    (hZ : Z ∈ Orbit z) : ∃ v, Cone.Ray (En 9) univ v ∧ zset univ v = Z := by
  obtain ⟨σ, π, hπ, rfl⟩ := hZ
  exact ⟨_, ray_pull (matOf_mat 9 z) h σ hπ, rfl⟩

theorem self_orbit (z : Array Int) : zset univ (vecOf 9 z) ∈ Orbit z := by
  refine ⟨fun _ => false, id, Function.bijective_id, ?_⟩
  have : pull (fun _ => false) id (matOf 9 z) = matOf 9 z := by funext i j; simp [pull, sg]
  rw [this]; rfl

/-- The orbits of the points with index in a set. -/
def Orbits (data : Array (Array Int)) (I : Set ℕ) : Set (Finset (RowT 9)) :=
  {Z | ∃ i ∈ I, Z ∈ Orbit (data.getD i #[])}

/-- **The list is closed under passing to neighbors.** `H` contains the indices of the removed
points; all other points have been checked. -/
theorem closed_of_visits {data : Array (Array Int)} {H : Set ℕ} (h37 : dim (En 9) univ ≤ 37)
    (hray : ∀ j ∈ H, Cone.Ray (En 9) univ (vecOf 9 (data.getD j #[])))
    (hvisit : ∀ i < data.size, i ∉ H → Visited data (data.getD i #[])) :
    Closed (En 9) univ (Orbits data H) (Orbits data {i | i < data.size ∧ i ∉ H}) := by
  set K := Orbits data {i | i < data.size ∧ i ∉ H} with hK
  have hrays : ∀ i < data.size, Cone.Ray (En 9) univ (vecOf 9 (data.getD i #[])) := by
    intro i hi
    by_cases h : i ∈ H
    · exact hray i h
    · obtain ⟨_, _, h, _⟩ := visited_sound (hvisit i hi h) h37
      exact h
  have hinv : Stable (K ∪ Orbits data H) := by
    rintro σ π hπ t r hr (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    · exact Or.inl ⟨i, hi, orbit_inv _ σ π hπ t r hr h⟩
    · exact Or.inr ⟨i, hi, orbit_inv _ σ π hπ t r hr h⟩
  rintro v w hv hw ⟨i, ⟨hi, hiH⟩, σ, π, hπ, e⟩ hn
  obtain ⟨auts, l, -, -, hall⟩ := visited_sound (hvisit i hi hiH) h37
  obtain ⟨γ, hγ, hrel⟩ := relabel σ hπ
  rw [← hrel _ _ (matOf_mat 9 _)] at e
  have h1 := (hn.congr e rfl).tw (Pres.inv hγ)
  rw [inv_tw] at h1
  have h2 := hall (K ∪ Orbits data H) (fun j s hs => ?_) (fun s _ hs t r hr _ h =>
    hinv _ _ (Signed.bij hs) t r hr h) _ (hw.tw_univ (Pres.inv hγ)) h1
  · obtain ⟨t, r, hr, e'⟩ := mem_En.1 (hw.tw_univ (Pres.inv hγ)).mem
    rw [← e'] at h2
    have h3 := hinv σ π hπ t r hr h2
    rw [← hrel t r hr, e', tw_inv] at h3
    exact h3
  · have hm : zset univ (vecOf 9 (pulled (data.getD j #[]) s)) ∈ Orbit (data.getD j #[]) :=
      ⟨_, _, Signed.bij hs.ok, by rw [pulled_vec _ hs.ok]⟩
    refine ⟨?_, ?_⟩
    · rw [pulled_vec _ hs.ok]
      exact ray_pull (matOf_mat 9 _) (hrays j hs.lt) _ (Signed.bij hs.ok)
    · by_cases hj : j ∈ H
      · exact Or.inr ⟨j, hj, hm⟩
      · exact Or.inl ⟨j, ⟨hs.lt, hj⟩, hm⟩

end NineSites.Topo
