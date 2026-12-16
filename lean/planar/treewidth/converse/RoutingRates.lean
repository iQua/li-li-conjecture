
import FiniteGraphRouting
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace FractionalRouting.GraphMetric

open SimpleGraph
open scoped BigOperators
noncomputable section
variable {S V A : Type} [Fintype S] [Fintype V] [DecidableEq V] {G : SimpleGraph V}
variable [DecidableRel G.Adj]

private theorem sum_div_local {J : Type} [Fintype J] (f : J → ℝ) (d : ℝ) :
    (∑ i, f i) / d = ∑ i, f i / d := by
  simp only [div_eq_mul_inv,Finset.sum_mul]

abbrev SessionFlow (G : SimpleGraph V) (src dst : S → V) :=
  (s : S) → G.Path (src s) (dst s) → ℝ

/-- The sum of path rates on one original undirected physical link. -/
def sessionLinkLoad (src dst : S → V) (f : SessionFlow G src dst) (e : Link G) : ℝ :=
  ∑ s, ∑ q : G.Path (src s) (dst s), f s q * (visits e (walkEdges q.val) : ℝ)

/-- Group the independently packed scalar paths by session and divide by the
    actual duration. Both orientations charge the same link and real capacities
    are allowed; sessions may have unequal scalar counts or be absent. -/
theorem mixture_to_session_rates [Fintype A]
    (src dst : S → V) (size : S → Nat) (dur : ℝ) (hd : 0 < dur)
    (cap : Link G → ℝ) (p : A → ℝ)
    (pnonneg : ∀ a, 0 ≤ p a) (psum : ∑ a, p a = 1)
    (rs : A → RouteAssignment G (fun i : Σ s, Fin (size s) => src i.1)
      (fun i : Σ s, Fin (size s) => dst i.1))
    (hcap : ∀ e, (∑ a, p a * (routeLoad _ _ (rs a) e : ℝ)) ≤ dur * cap e) :
    ∃ f : SessionFlow G src dst, (∀ s q, 0 ≤ f s q) ∧
      (∀ s, ∑ q, f s q = (size s : ℝ) / dur) ∧
      ∀ e, sessionLinkLoad src dst f e ≤ cap e := by
  classical
  let mass (s : S) (q : G.Path (src s) (dst s)) : ℝ :=
    ∑ k : Fin (size s), ∑ a, if rs a ⟨s,k⟩ = q then p a else 0
  let flow : SessionFlow G src dst := fun s q => mass s q / dur
  refine ⟨flow, ?_, ?_, ?_⟩
  · intro s q
    apply div_nonneg _ (le_of_lt hd)
    exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun a _ => by
      split <;> simp [pnonneg]
  · intro s
    have weight (k : Fin (size s)) : ∑ q : G.Path (src s) (dst s),
        ∑ a, (if rs a ⟨s,k⟩ = q then p a else 0) = 1 := by
      rw [Finset.sum_comm]
      simpa using psum
    have hm : ∑ q : G.Path (src s) (dst s), mass s q = (size s : ℝ) := by
      unfold mass
      rw [Finset.sum_comm]
      simp only [weight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
    simpa only [flow, sum_div_local] using congrArg (fun x : ℝ => x / dur) hm
  · intro e
    let cost (s : S) (q : G.Path (src s) (dst s)) : ℝ := visits e (walkEdges q.val)
    have hrow (s : S) (k : Fin (size s)) :
        (∑ q : G.Path (src s) (dst s), ∑ a, (if rs a ⟨s,k⟩ = q then p a else 0) * cost s q) =
        ∑ a, p a * cost s (rs a ⟨s,k⟩) := by
      rw [Finset.sum_comm]
      simp [ite_mul]
    have hmass (s : S) :
        (∑ q : G.Path (src s) (dst s), mass s q * cost s q) =
          ∑ k : Fin (size s), ∑ a, p a * cost s (rs a ⟨s,k⟩) := by
      simp only [mass,Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [hrow]
    have htotal :
        (∑ s, ∑ q : G.Path (src s) (dst s), mass s q * cost s q) =
          ∑ a, p a * (routeLoad _ _ (rs a) e : ℝ) := by
      simp only [hmass]
      rw [← Fintype.sum_sigma']
      rw [Finset.sum_comm]
      simp only [routeLoad,Nat.cast_sum,Finset.mul_sum,cost]
    have heq : sessionLinkLoad src dst flow e =
        (∑ a, p a * (routeLoad _ _ (rs a) e : ℝ)) / dur := by
      rw [← htotal]
      simp only [sessionLinkLoad,flow,div_mul_eq_mul_div,sum_div_local,cost]
    rw [heq, div_le_iff₀ hd, mul_comm]
    exact hcap e

end
end FractionalRouting.GraphMetric

#print axioms FractionalRouting.GraphMetric.mixture_to_session_rates

