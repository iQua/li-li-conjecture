import PlanarGap.Tight

/-!
# Optimal lengths in Section VI

The paper minimizes a ratio over nonnegative lengths with positive denominator.
The separation proof in `Tight` uses two vectors, one for edges and one for
sessions. For positive capacities and demands, the second vector of any tight
inequality is exactly the vector of distances for the first.
-/

open Finset

namespace PlanarGap.Paper

variable {V E J : Type} [Fintype E] [Fintype J] [DecidableEq E] [DecidableEq J]

noncomputable def distances (N : Net V E) (S : Sess V J) (l : E → ℝ) (j : J) : ℝ :=
  N.dist l (S.src j) (S.dst j)

def Admissible (N : Net V E) (S : Sess V J) (w : J → ℝ) (l : E → ℝ) : Prop :=
  (∀ e, 0 ≤ l e) ∧ 0 < ∑ j, w j * distances N S l j

noncomputable def ratio (N : Net V E) (S : Sess V J) (C : E → ℝ) (w : J → ℝ) (l : E → ℝ) : ℝ :=
  (∑ e, l e * C e) / ∑ j, w j * distances N S l j

def ratios (N : Net V E) (S : Sess V J) (C : E → ℝ) (w : J → ℝ) : Set ℝ :=
  {x | ∃ l, Admissible N S w l ∧ ratio N S C w l = x}

/-- A minimizer in the distance formula, with its domain restriction. -/
def Optimal (N : Net V E) (S : Sess V J) (C : E → ℝ) (w : J → ℝ) (l : E → ℝ) : Prop :=
  Admissible N S w l ∧ IsLeast (ratios N S C w) (ratio N S C w l)

variable {N : Net V E} {S : Sess V J} {C : E → ℝ} {w : J → ℝ}
  {l : E → ℝ} {b : J → ℝ} {r : ℝ}

private theorem valid_distances (hcon : ∀ j, ∃ p, N.IsPath (S.src j) p (S.dst j))
    (hl : ∀ e, 0 ≤ l e) : IsValid N S l (distances N S l) := by
  have hn (j : J) : ∀ x ∈ {x | ∃ p, N.IsPath (S.src j) p (S.dst j) ∧ len l p = x}, 0 ≤ x := by
    rintro _ ⟨p, _, rfl⟩
    exact len_nonneg hl p
  refine isValid_iff.mpr ⟨hl, fun j => ?_, fun j p hp => ?_⟩
  · obtain ⟨p, hp⟩ := hcon j
    exact le_csInf ⟨_, p, hp, rfl⟩ (hn j)
  · exact csInf_le ⟨0, hn j⟩ ⟨p, hp, rfl⟩

private theorem route_le (hcon : ∀ j, ∃ p, N.IsPath (S.src j) p (S.dst j))
    (hr : RouteRate N S C w r) (hl : Admissible N S w l) : r ≤ ratio N S C w l := by
  obtain ⟨ha, hb, hp⟩ := isValid_iff.mp (valid_distances hcon hl.1)
  rw [ratio, le_div_iff₀ hl.2, Finset.mul_sum]
  refine le_trans (le_of_eq ?_) (hr.weighted ha hb hp)
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [Finite V]

private theorem tight_ratio (hcon : ∀ j, ∃ p, N.IsPath (S.src j) p (S.dst j))
    (hC : ∀ e, 0 < C e) (hw : ∀ j, 0 < w j) (hr : IsGreatest {s | RouteRate N S C w s} r)
    (ht : IsTight N S C w l b) :
    b = distances N S l ∧ Admissible N S w l ∧ ratio N S C w l = r := by
  have hd : b = distances N S l := funext fun j => ((ht.shortest hC hw hcon j).csInf_eq).symm
  subst b
  obtain ⟨⟨hl, hb, _⟩, ⟨j, hj⟩, r', hr', heq⟩ := ht
  obtain rfl := hr.unique hr'
  have hp : 0 < ∑ i, w i * distances N S l i :=
    Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (hb i))
      ⟨j, mem_univ _, mul_pos (hw j) (lt_of_le_of_ne (hb j) (Ne.symm hj))⟩
  refine ⟨rfl, ⟨hl, hp⟩, ?_⟩
  rw [ratio, div_eq_iff hp.ne', heq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable [Nonempty J]

/-- The best routing rate is the minimum of the distance ratios. -/
theorem duality (hne : ∀ j, S.src j ≠ S.dst j)
    (hcon : ∀ j, ∃ p, N.IsPath (S.src j) p (S.dst j))
    (hC : ∀ e, 0 < C e) (hw : ∀ j, 0 < w j) (hr : IsGreatest {s | RouteRate N S C w s} r) :
    IsLeast (ratios N S C w) r := by
  refine ⟨?_, by rintro _ ⟨l, hl, rfl⟩; exact route_le hcon hr.1 hl⟩
  rcases beats_or (N := N) hne 0 0 hC hw with ⟨s, _, R, _, hv, hc, hs, h⟩ | ⟨l, b, ht, _⟩
  · exact (lt_irrefl s (h s ⟨R, hv, by simpa using hs, by simpa using hc⟩)).elim
  · exact ⟨l, (tight_ratio hcon hC hw hr ht).2⟩

/-- The tight inequalities are exactly the optimal lengths paired with their distances. -/
theorem tight_iff_optimal (hne : ∀ j, S.src j ≠ S.dst j)
    (hcon : ∀ j, ∃ p, N.IsPath (S.src j) p (S.dst j))
    (hC : ∀ e, 0 < C e) (hw : ∀ j, 0 < w j) :
    IsTight N S C w l b ↔ Optimal N S C w l ∧ b = distances N S l := by
  obtain ⟨s, hs⟩ := exists_flow (N := N) hne (fun e => (hC e).le) hw
  have hmin := duality hne hcon hC hw hs
  constructor
  · intro ht
    obtain ⟨he, ha, hrat⟩ := tight_ratio hcon hC hw hs ht
    exact ⟨⟨ha, hrat.symm ▸ hmin⟩, he⟩
  · rintro ⟨⟨⟨hl, hp⟩, hm⟩, rfl⟩
    refine ⟨valid_distances hcon hl, ?_, s, hs, ?_⟩
    · by_contra! h
      simp [h] at hp
    · have he := hm.unique hmin
      rw [ratio, div_eq_iff hp.ne', Finset.mul_sum] at he
      exact he.trans (Finset.sum_congr rfl fun _ _ => by ring)

/-- Saving relative to shortest paths for every minimizing length assignment. -/
def SavesAll (N : Net V E) (S : Sess V J) (C : E → ℝ) (w : J → ℝ)
    (u : E → ℕ) (v : J → ℕ) : Prop :=
  ∀ l, Optimal N S C w l → Improves u v l (distances N S l)

private theorem saves_iff (hne : ∀ j, S.src j ≠ S.dst j)
    (hcon : ∀ j, ∃ p, N.IsPath (S.src j) p (S.dst j))
    (hC : ∀ e, 0 < C e) (hw : ∀ j, 0 < w j) {u : E → ℕ} {v : J → ℕ} :
    SavesAll N S C w u v ↔ ∀ a b, IsTight N S C w a b → Improves u v a b := by
  constructor
  · intro h a b ht
    obtain ⟨ha, rfl⟩ := (tight_iff_optimal hne hcon hC hw).mp ht
    exact h a ha
  · intro h a ha
    exact h a _ ((tight_iff_optimal hne hcon hC hw).mpr ⟨ha, rfl⟩)

/-- Theorem 4. The same protocol must save at every optimal length.
No positive lower bound is imposed on its per-session counts. -/
theorem theorem4 (hne : ∀ j, S.src j ≠ S.dst j)
    (hcon : ∀ j, ∃ p, N.IsPath (S.src j) p (S.dst j))
    (hC : ∀ e, 0 < C e) (hw : ∀ j, 0 < w j) :
    (Gain N S C w ↔ ∃ q u v, 2 ≤ q ∧ Ach N S q u v ∧ SavesAll N S C w u v) ∧
    ∀ q u v, 2 ≤ q → Ach N S q u v → SavesAll N S C w u v →
      Beats N S u v C w ∧ Gain N S C w := by
  constructor
  · simp only [saves_iff hne hcon hC hw]
    exact gain_iff hne hC hw
  · intro q u v hq hP h
    have hb := beats_of_improves hne hC hw ((saves_iff hne hcon hC hw).mp h)
    exact ⟨hb, hb.gain hq hP (fun j => (hw j).le) (exists_flow hne (fun e => (hC e).le) hw)⟩

/-- Corollary 1. The two finite sets are chosen before capacities and demands.
In the equality case one listed minimizer rules out savings by *all* protocols,
including those outside the finite list and over any finite alphabet. -/
theorem corollary1 (hne : ∀ j, S.src j ≠ S.dst j)
    (hcon : ∀ j, ∃ p, N.IsPath (S.src j) p (S.dst j)) :
    ∃ (Ps : Set (ℕ × (E → ℕ) × (J → ℕ))) (Ls : Set (E → ℝ)), Ps.Finite ∧ Ls.Finite ∧
      (∀ p ∈ Ps, 2 ≤ p.1 ∧ Ach N S p.1 p.2.1 p.2.2) ∧ (∀ l ∈ Ls, ∀ e, 0 ≤ l e) ∧
      ∀ (C : E → ℝ) (w : J → ℝ), (∀ e, 0 < C e) → (∀ j, 0 < w j) →
        (Gain N S C w → ∃ p ∈ Ps, Beats N S p.2.1 p.2.2 C w) ∧
        (∀ r, IsGreatest {s | RouteRate N S C w s} r → IsLUB {s | CodeRate N S C w s} r →
          ∃ l ∈ Ls, Optimal N S C w l ∧
            ∀ q u v, 2 ≤ q → Ach N S q u v → ¬ Improves u v l (distances N S l)) := by
  obtain ⟨Ps, Ls, hP, hL, hp, hl, hall⟩ := finite_list_certificates (N := N) hne
  refine ⟨Ps, Ls, hP, hL, hp, hl, fun C w hC hw => ?_⟩
  rcases hall C w hC hw with ⟨p, hm, hb⟩ | ⟨l, hm, b, ht, hno⟩
  · refine ⟨fun _ => ⟨p, hm, hb⟩, fun r hr hc => ?_⟩
    obtain ⟨hq, hach⟩ := hp p hm
    obtain ⟨s, hs, hgt⟩ := hb.gain hq hach (fun j => (hw j).le) ⟨r, hr⟩
    exact (not_lt_of_ge (hc.1 hs) (hgt r hr.1)).elim
  · refine ⟨fun hg => ?_, fun _ _ _ => ?_⟩
    · obtain ⟨q, u, v, hq, hach, himp⟩ := (gain_iff hne hC hw).mp hg
      exact (hno q u v hq hach (himp l b ht)).elim
    · obtain ⟨ho, rfl⟩ := (tight_iff_optimal hne hcon hC hw).mp ht
      exact ⟨l, hm, ho, hno⟩

end PlanarGap.Paper

#print axioms PlanarGap.Paper.duality
#print axioms PlanarGap.Paper.tight_iff_optimal
#print axioms PlanarGap.Paper.theorem4
#print axioms PlanarGap.Paper.corollary1
