
import WidthTwoGeneral
import RoutingRates

namespace WidthTwoV2

open SimpleGraph
open FractionalRouting.GraphMetric
open WidthTwoV2.CausalTape WidthTwoV2.TensorBudget WidthTwoV2.ScalarExtension
open WidthTwoV2.Decomposition WidthTwoV2.CodedToRouting
open scoped BigOperators
noncomputable section

variable {F : Type*} {S B V : Type} [Field F] [Fintype S] [DecidableEq S]
variable [Fintype V] [Fintype B] [DecidableEq V] {G : SimpleGraph V}
variable {T : SimpleGraph B} [Fintype (Link G)] [DecidableRel G.Adj]

/-- Literal V2 Theorem 2 in rate units, without assuming connected supply.
    The tree-decomposition assumption refers to bags of size at most three.
    Every scalar of the actual zero-error causal code is delivered instead by
    genuine path rates, with exactly the same per-session rates and shared-link
    capacities. Arbitrary fields, finite dimensions, and real capacities apply. -/
theorem width_two_linear_rates_route
    (D : WidthTwo G T)
    (src dst : S → V) (size : S → Nat)
    (steps : List (PhysicalSend G (Σ s, Fin (size s)) F))
    (z : Local F V (Σ s, Fin (size s)))
    (run : PhysicalRun (start (K:=F) (fun i : Σ s, Fin (size s) => src i.1)) steps z)
    (decode : ∀ (i : Σ s, Fin (size s)) (x y : (Σ s, Fin (size s)) → F),
      (∀ a ∈ z (dst i.1), DecodeSpan.evaluateRow a x = DecodeSpan.evaluateRow a y) → x i = y i)
    (dur : ℝ) (hd : 0 < dur) (cap : Link G → ℝ)
    (budget : ∀ e, (visits e (wireLedger steps) : ℝ) ≤ dur * cap e) :
    ∃ f : SessionFlow G src dst, (∀ s q, 0 ≤ f s q) ∧
      (∀ s, ∑ q, f s q = (size s : ℝ) / dur) ∧
      ∀ e, sessionLinkLoad src dst f e ≤ cap e := by
  classical
  obtain ⟨A,afin,p,rs,p0,p1,h⟩ := width_two_linear_coding_le_fractional_routing_general D
    (fun i : Σ s, Fin (size s) => src i.1) (fun i : Σ s, Fin (size s) => dst i.1)
    steps z run decode (fun e => visits e (wireLedger steps)) (fun _ => le_rfl)
  exact mixture_to_session_rates src dst size dur hd cap p p0 p1 rs
    (fun e => (h e).trans (budget e))

end
end WidthTwoV2

#print axioms WidthTwoV2.width_two_linear_rates_route

