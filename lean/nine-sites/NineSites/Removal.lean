import NineSites.Polygon

set_option autoImplicit false

/-!
# Removing a set of rays

`Conn E W B`: the graph on the rays outside `B` is connected, stated as a closure property.
`same_side` shows that the unmarked neighbors of a ray `u` lie in one component when the
complex of the common zero sets at `u` has no homology in degree `dim - 4`. `Conn.remove` is the
correctness of the three tests for the removal of an orbit.
-/
namespace NineSites.Cone
open Finset Module NineSites.Sep

variable {J : Type} [Fintype J] [DecidableEq J] {E : Submodule ℝ (J → ℝ)} {W : Finset J}

/-- `K` is closed under adjacency outside `B`. -/
def Closed (E : Submodule ℝ (J → ℝ)) (W : Finset J) (B K : Set (Finset J)) : Prop :=
  ∀ v w, Ray E W v → Ray E W w → zset W v ∈ K → Nbr E W v w → zset W w ∈ K ∨ zset W w ∈ B

def Conn (E : Submodule ℝ (J → ℝ)) (W : Finset J) (B : Set (Finset J)) : Prop :=
  ∀ K : Set (Finset J), Closed E W B K → (∃ k, Ray E W k ∧ zset W k ∈ K ∧ zset W k ∉ B) →
    ∀ u, Ray E W u → zset W u ∈ K ∨ zset W u ∈ B

/-- The complex at `u` of the other marked rays. -/
def Lk (H : Set (Finset J)) (U : Finset J) : Set (Finset J) := (U ∩ ·) '' {Z ∈ H | Z ≠ U}

omit [Fintype J] in
theorem trace_eq {u y : J → ℝ} : zset (zset W u) y = zset W u ∩ zset W y :=
  zset_trace (zset_subset W u) y

omit [Fintype J] in
/-- Neighbors of `u` with the same trace on its zero set coincide. -/
theorem Nbr.eq_of_trace {u y w : J → ℝ} (hu : Ray E W u) (hy : Ray E W y) (hw : Ray E W w)
    (h : Nbr E W u y) (hne : zset W w ≠ zset W u)
    (e : zset (zset W u) y ⊆ zset (zset W u) w) : zset W w = zset W y :=
  h.third hu hy hw (by
    rw [← trace_eq]; exact e.trans (by rw [trace_eq]; exact inter_subset_right)) hne

/-- **One side.** All unmarked neighbors of `u` lie in the same closed set. -/
theorem same_side {x0 : J → ℝ} (hx0 : x0 ∈ E) (h0 : ∀ j ∈ W, 0 < x0 j) (hdim : 3 ≤ dim E W)
    {H K : Set (Finset J)} (hH : ∀ Z ∈ H, ∃ h, Ray E W h ∧ zset W h = Z)
    (hK : Closed E W H K) (hKH : ∀ Z ∈ K, Z ∉ H) {u : J → ℝ} (hu : Ray E W u)
    (hvan : Vanishes (Gen (Lk H (zset W u))) (dim E W - 3)) {v w : J → ℝ} (hv : Ray E W v)
    (hw : Ray E W w) (huv : Nbr E W u v) (huw : Nbr E W u w) (hvK : zset W v ∈ K)
    (hwH : zset W w ∉ H) : zset W w ∈ K := by
  have hd := dim_tangent hu
  have key := sep (E := E) (W := zset W u) hx0 (fun j hj => h0 j (zset_subset _ _ hj)) (by omega)
    {Z | ∃ y, Ray E W y ∧ Nbr E W u y ∧ zset W y ∈ K ∧ zset (zset W u) y = Z}
    (Lk H (zset W u)) ?_ ?_ (by rw [show dim E (zset W u) - 2 = dim E W - 3 by omega]; exact hvan)
    (hu.tangent hv huv) ⟨v, hv, huv, hvK, rfl⟩ ?_ (hu.tangent hw huw)
  · rcases key with ⟨y, hy, huy, hyK, e⟩ | ⟨Z, ⟨hZ, hZu⟩, e⟩
    · rw [huy.eq_of_trace hu hy hw huw.1 e.le]; exact hyK
    · obtain ⟨h, hh, rfl⟩ := hH Z hZ
      have e' : zset (zset W u) w = zset (zset W u) h := by rw [trace_eq (y := h)]; exact e.symm
      exact absurd (huw.eq_of_trace hu hw hh hZu e'.le ▸ hZ) hwH
  · rintro _ ⟨Z, ⟨hZ, hZu⟩, rfl⟩
    obtain ⟨h, hh, rfl⟩ := hH Z hZ
    refine ⟨h, hh.mem, fun j hj => hh.nonneg j (zset_subset _ _ hj), ?_, trace_eq⟩
    by_contra hn
    push Not at hn
    exact hZu (hu.eq_of_subset hh fun j hj => mem_zset.2 ⟨zset_subset _ _ hj, hn j hj⟩)
  · -- going around the polygon at `u`
    rintro t t' ht ht' ⟨y, hy, huy, hyK, e⟩ hne hd2
    obtain ⟨m, hy', huy', e'⟩ := hu.pivot ht'
    set y' : J → ℝ := fun j => t' j - m * u j
    rw [← trace_eq] at e'
    set p : J → ℝ := u + y + y' with hp
    have hpE : p ∈ E := E.add_mem (E.add_mem hu.mem hy.mem) hy'.mem
    have hp0 : ∀ j ∈ W, 0 ≤ p j := fun j hj =>
      add_nonneg (add_nonneg (hu.nonneg j hj) (hy.nonneg j hj)) (hy'.nonneg j hj)
    have hpz : zset W p = zset W u ∩ zset W y ∩ zset W y' := by
      ext j
      simp only [mem_inter, mem_zset]
      constructor
      · rintro ⟨hj, h⟩
        have h1 := hu.nonneg j hj; have h2 := hy.nonneg j hj; have h3 := hy'.nonneg j hj
        have h4 : u j + y j + y' j = 0 := h
        exact ⟨⟨⟨hj, by linarith⟩, hj, by linarith⟩, hj, by linarith⟩
      · rintro ⟨⟨⟨hj, h1⟩, _, h2⟩, _, h3⟩
        exact ⟨hj, by simp only [hp, Pi.add_apply, h1, h2, h3, add_zero]⟩
    have hcom : zset (zset W u) t ∩ zset (zset W u) t' = zset W p := by
      rw [← e, ← e', trace_eq, trace_eq, hpz]
      ext j; simp only [mem_inter]; tauto
    by_cases hmark : ∃ Z ∈ H, Z ≠ zset W u ∧ zset W p ⊆ Z
    · obtain ⟨Z, hZ, hZu, hs⟩ := hmark
      refine Or.inr ⟨_, ⟨Z, ⟨hZ, hZu⟩, rfl⟩, ?_⟩
      rw [hcom]
      exact subset_inter (by rw [hpz]; exact inter_subset_left.trans inter_subset_left) hs
    push Not at hmark
    left
    have hpu : zset W p ⊆ zset W u := by
      rw [hpz]; exact inter_subset_left.trans inter_subset_left
    have hpy : zset W p ⊆ zset W y := by
      rw [hpz]; exact inter_subset_left.trans inter_subset_right
    have hpy' : zset W p ⊆ zset W y' := by rw [hpz]; exact inter_subset_right
    -- the face has dimension three
    have hd3 : dim (face E (zset W p)) W = 3 := by
      have hu' : Ray (face E (zset W p)) W u :=
        ⟨mem_face.2 ⟨hu.mem, fun j hj => (mem_zset.1 (hpu hj)).2⟩, hu.nonneg, hu.ne,
          fun w hw h => hu.ray w hw.1 h⟩
      rw [← dim_tangent hu', ← hcom, hd2]
    have hgo := walk hpE hp0 (by omega) K {zset W u}
      (by rintro _ rfl; exact ⟨u, hu, hpu, rfl⟩) (fun a b ha hb hpa hpb haK hab => ?_)
      (by
        rw [Set.image_singleton, hd3]
        exact vanishes_few 1 [zset W u \ zset W p] one_pos le_rfl |>.congr
          (by rintro τ ⟨_, rfl, h⟩ _; exact ⟨_, by simp, h⟩)
          (by rintro τ ⟨Z, hZ, h⟩ _; exact ⟨Z, by simpa using hZ, h⟩))
      hy hpy hyK huy.1 hy' hpy'
    · exact ⟨y', hy', huy', hgo.resolve_right huy'.1, e'⟩
    · rcases hK a b ha hb haK hab with h | h
      · exact Or.inl h
      · right
        by_contra hne
        exact hmark _ h hne hpb
  · rintro ⟨Z, ⟨hZ, hZu⟩, e⟩
    obtain ⟨h, hh, rfl⟩ := hH Z hZ
    have e' : zset (zset W u) v = zset (zset W u) h := by rw [trace_eq (y := h)]; exact e.symm
    exact hKH _ hvK (huv.eq_of_trace hu hv hh hZu e'.le ▸ hZ)

/-- **Removing an orbit.** `B` has been removed before, `O` is removed now. -/
theorem Conn.remove {x0 : J → ℝ} (hx0 : x0 ∈ E) (h0 : ∀ j ∈ W, 0 < x0 j) (hdim : 3 ≤ dim E W)
    {B O : Set (Finset J)} (hB : ∀ Z ∈ B ∪ O, ∃ h, Ray E W h ∧ zset W h = Z)
    (hconn : Conn E W B)
    (hvan : ∀ u, Ray E W u → zset W u ∈ O →
      Vanishes (Gen (Lk (B ∪ O) (zset W u))) (dim E W - 3))
    (hpoly : ∀ u v, Ray E W u → Ray E W v → zset W u ∈ O → zset W v ∈ O → Nbr E W u v →
      ∃ p ∈ E, (∀ j ∈ W, 0 ≤ p j) ∧ zset W p ⊆ zset W u ∧ zset W p ⊆ zset W v ∧
        dim (face E (zset W p)) W = 3 ∧ ∀ y, Ray E W y → zset W p ⊆ zset W y →
          zset W y ∈ B ∪ O → zset W y = zset W u ∨ zset W y = zset W v) :
    Conn E W (B ∪ O) := by
  rintro K hK ⟨k, hk, hkK, hkH⟩ u hu
  set H := B ∪ O with hH
  let K1 : Set (Finset J) := {Z ∈ K | Z ∉ H}
  have hK1 : Closed E W H K1 := fun v w hv hw h hn => by
    by_cases hwH : zset W w ∈ H
    · exact Or.inr hwH
    · exact Or.inl ⟨(hK v w hv hw h.1 hn).resolve_right hwH, hwH⟩
  have side := fun {u : J → ℝ} (hu : Ray E W u) (huO : zset W u ∈ O) {v w : J → ℝ} =>
    same_side (v := v) (w := w) hx0 h0 hdim hB hK1 (fun Z h => h.2) hu (hvan u hu huO)
  -- removed rays take the side of their unmarked neighbors
  let K2 : Set (Finset J) :=
    {Z | Z ∈ K1 ∨ (Z ∈ O ∧ ∃ u y, Ray E W u ∧ zset W u = Z ∧ Ray E W y ∧ Nbr E W u y ∧
      zset W y ∈ K1)}
  have hK2 : Closed E W B K2 := by
    intro v w hv hw hvK hn
    by_cases hwB : zset W w ∈ B
    · exact Or.inr hwB
    left
    rcases hvK with hvK | ⟨hvO, v', y, hv', e, hy, hny, hyK⟩
    · rcases hK1 v w hv hw hvK hn with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.resolve_left hwB, w, v, hw, rfl, hv, hn.symm, hvK⟩
    · have hny : Nbr E W v y := by unfold Nbr at hny ⊢; rwa [e] at hny
      by_cases hwO : zset W w ∈ O
      swap
      · exact Or.inl (side hv hvO hy hw hny hn hyK fun h => h.elim hwB hwO)
      right
      obtain ⟨p, hpE, hp0, hpv, hpw, hd3, hother⟩ := hpoly v w hv hw hvO hwO hn
      set σ := zset W p with hσ
      -- a further neighbor in the polygon
      have second : ∀ {a b : J → ℝ}, Ray E W a → Ray E W b → σ ⊆ zset W a → σ ⊆ zset W b →
          Nbr E W a b → ∃ c, Ray E W c ∧ σ ⊆ zset W c ∧ Nbr E W a c ∧ zset W c ≠ zset W b := by
        intro a b ha hb haσ hbσ hab
        have ha' := ray_face ha fun j hj => (mem_zset.1 (haσ hj)).2
        have hb' := ray_face hb fun j hj => (mem_zset.1 (hbσ hj)).2
        have hab' := (nbr_face ha hb haσ hbσ).2 hab
        have hd := dim_tangent ha'
        rw [dim_face, hd3] at hd
        obtain ⟨t, ht, hne⟩ := exists_second (E := face E σ) (W := zset (W \ σ) a) (x0 := p)
          (mem_face.2 ⟨hpE, fun j hj => (mem_zset.1 hj).2⟩)
          (fun j hj => by
            have h1 := mem_sdiff.1 (zset_subset _ _ hj)
            exact lt_of_le_of_ne (hp0 j h1.1) fun h => h1.2 (mem_zset.2 ⟨h1.1, h.symm⟩))
          (by omega) (ha'.tangent hb' hab')
        obtain ⟨m, hc, hac, e⟩ := ha'.pivot ht
        have hcσ : σ ⊆ zset W (fun j => t j - m * a j) := fun j hj =>
          mem_zset.2 ⟨zset_subset _ _ hj, hc.mem.2 j hj⟩
        have hc' := ray_of_face hc hcσ
        refine ⟨_, hc', hcσ, (nbr_face ha hc' haσ hcσ).1 hac, fun h => hne ?_⟩
        have h2 : zset (W \ σ) (fun j => t j - m * a j) = zset (W \ σ) b := by
          rw [zset_sdiff, zset_sdiff, h]
        rw [← e, trace_eq (y := b), h2]
      obtain ⟨a, ha, haσ, hva, haw⟩ := second hv hw hpv hpw hn
      obtain ⟨b, hb, hbσ, hwb, hbv⟩ := second hw hv hpw hpv hn.symm
      have haH : zset W a ∉ H := fun h => (hother a ha haσ h).elim hva.1 haw
      have haK := side hv hvO hy ha hny hva hyK haH
      have hgo := walk hpE hp0 (show 2 ≤ dim (face E σ) W by omega) K1 {zset W v, zset W w}
        (by
          rintro _ (rfl | rfl)
          · exact ⟨v, hv, hpv, rfl⟩
          · exact ⟨w, hw, hpw, rfl⟩)
        (fun c d hc hd _ hdσ hcK hcd => (hK1 c d hc hd hcK hcd).imp_right fun h =>
          hother d hd hdσ h) ?_ ha haσ haK
        (fun h => h.elim hva.1 haw) hb hbσ
      · exact ⟨hwO, w, b, hw, rfl, hb, hwb, hgo.resolve_right fun h => h.elim hbv hwb.1⟩
      · -- the two marked rays share a side of the polygon
        rw [← hσ, hd3]
        have hnv := (nbr_face hv hw hpv hpw).2 hn
        obtain ⟨j, hj⟩ : (zset (W \ σ) v ∩ zset (W \ σ) w).Nonempty := by
          rw [nonempty_iff_ne_empty]
          intro h
          have h1 := hnv.2
          rw [h] at h1
          have h2 : face (face E σ) ∅ = face E σ := by
            ext x; exact ⟨fun h => h.1, fun h => ⟨h, fun j hj => absurd hj (notMem_empty _)⟩⟩
          rw [h2, dim_face, hd3] at h1
          omega
        obtain ⟨h1, h2⟩ := mem_inter.1 hj
        rw [zset_sdiff] at h1 h2
        refine vanishes_of_common j ?_ _
        rintro _ ⟨_, rfl | rfl, rfl⟩
        exacts [h1, h2]
  have hkH' : zset W k ∉ B ∧ zset W k ∉ O := ⟨fun h => hkH (Or.inl h), fun h => hkH (Or.inr h)⟩
  rcases hconn K2 hK2 ⟨k, hk, Or.inl ⟨hkK, hkH⟩, hkH'.1⟩ u hu with (h | h) | h
  · exact Or.inl h.1
  · exact Or.inr (Or.inr h.1)
  · exact Or.inr (Or.inl h)

end NineSites.Cone
