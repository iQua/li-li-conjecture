import PricesLink
import Proof189
import Proof226
import ProofQuick
import ProofHeavy
import ProofOrdinary
import ProofRemove
import ProofExtract
import ProofBind
import ProofPay0
import ProofPay1
import ProofPay2
import ProofPay3
import ProofPay4
import ProofPay5

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 32768

/-!
# Nine coding sites

Every premise of complete_from_checks is discharged by a theorem here.
The fourteen decisions are visible in the printed axiom lists.
Input strings in different modules must agree by definitional equality.
-/
namespace NineSites.Replay
open Topo Checker Supplement Batches Finset Filter

theorem completeNine : Completeness Certified := by
  have hb : bindInput actualExtract (price actualTable) = true := by
    rw [← bind_eq]
    exact acceptBind
  apply complete_from_checks (d := actualExtract) (b := actualTable) (t := tracesText)
    hb acceptOrdinary acceptQuick acceptHeavy accept189 accept226 acceptRemove acceptExtract
  exact six_paid acceptPay0 acceptPay1 acceptPay2 acceptPay3 acceptPay4 acceptPay5

open Classical in
/-- In an undirected network with at most nine coding sites, arbitrary
zero-error interactive protocols on the given walks yield fractionally
routable rates under the same capacities. -/
theorem no_coding_advantage_nine
    {U V I τ : Type} [Fintype U] [Fintype V] [Fintype I] [Fintype τ] [LinearOrder τ]
    (hV : Fintype.card V ≤ 9) (P : Protocol V I τ) (G : SimpleGraph U) (ι : V → U)
    (walk : ∀ t, G.Walk (ι (P.tail t)) (ι (P.head t))) (cap : Sym2 U → ℝ)
    (hcap : ∀ e, ∑ t, ((walk t).edges.count e : ℝ) * P.cost t ≤ cap e) :
    (∀ i, ¬ G.Reachable (ι (P.src i)) (ι (P.dst i)) → P.rate i = 0) ∧
    ∃ (B : Type) (_ : Fintype B) (weight : B → ℝ)
      (route : B → ∀ i : {i // G.Reachable (ι (P.src i)) (ι (P.dst i))},
        G.Path (ι (P.src i.1)) (ι (P.dst i.1))),
      (∀ b, 0 ≤ weight b) ∧ ∑ b, weight b = 1 ∧
      ∀ e, ∑ b, weight b * ∑ i, ((route b i).1.edges.count e : ℝ) * P.rate i.1 ≤ cap e :=
  no_coding_advantage completeNine hV P G ι walk cap hcap

open Classical in
/-- **Success bound for nine sites.** There is a constant `C` such that every randomized protocol
with at most nine coding sites and joint success probability `p > 0` has the following property. When each rate `r`
is replaced by `max (r - C * log (1 / p)) 0`, the rates are fractionally routable within the same
capacities. -/
theorem success_bound_nine :
    ∃ C, 0 ≤ C ∧ ∀ {U V I τ : Type} [Fintype U] [Fintype V] [Fintype I] [Fintype τ] [LinearOrder τ],
      Fintype.card V ≤ 9 → ∀ (P : Scheme V I τ), 0 < P.success →
      ∀ (G : SimpleGraph U) (ι : V → U) (walk : ∀ t, G.Walk (ι (P.tail t)) (ι (P.head t)))
        (cap : Sym2 U → ℝ), (∀ e, ∑ t, ((walk t).edges.count e : ℝ) * P.cost t ≤ cap e) →
        Routable G ι P.src P.dst (fun i => max (P.rate i - C * Real.log (1 / P.success)) 0) cap :=
  success_bound completeNine

open Classical in
/-- **Vanishing error for nine sites.** Take randomized protocols for the same demands with
blocklengths `N k ≥ 1` whose joint success probability tends to one. If the load on every edge is
at most `N k * cap e` and the rates per unit of blocklength tend to `R`, then `R` is fractionally
routable within the capacities `cap`. -/
theorem vanishing_error_nine {U V I : Type} [Fintype U] [Fintype V] [Fintype I]
    (hV : Fintype.card V ≤ 9) (G : SimpleGraph U) (ι : V → U) (src dst : I → V) (R : I → ℝ)
    (cap : Sym2 U → ℝ) (τ : ℕ → Type) [∀ k, Fintype (τ k)] [∀ k, LinearOrder (τ k)]
    (P : ∀ k, Scheme V I (τ k)) (hsrc : ∀ k, (P k).src = src) (hdst : ∀ k, (P k).dst = dst)
    (N : ℕ → ℝ) (hN : ∀ k, 1 ≤ N k)
    (walk : ∀ k t, G.Walk (ι ((P k).tail t)) (ι ((P k).head t)))
    (hcap : ∀ k e, ∑ t, ((walk k t).edges.count e : ℝ) * (P k).cost t ≤ N k * cap e)
    (hR : ∀ i, Tendsto (fun k => (P k).rate i / N k) atTop (nhds (R i)))
    (hs : Tendsto (fun k => (P k).success) atTop (nhds 1)) :
    Routable G ι src dst R cap :=
  routable_of_vanishing completeNine hV G ι src dst R cap τ P hsrc hdst N hN walk hcap hR hs


#print axioms completeNine
#print axioms no_coding_advantage_nine
#print axioms success_bound_nine
#print axioms vanishing_error_nine

end NineSites.Replay
