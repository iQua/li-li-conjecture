import NineSites.Assembly
import NineSites.Noncut
import NineSites.Loss.Main

set_option autoImplicit false

/-!
# Nine coding sites, without the completeness hypothesis

The only hypothesis besides the network is `Runs data n tab`: the verified programs have accepted
the list of points and the tables.
-/
namespace NineSites
open Finset Filter

theorem completeness {data : Array (Array Int)} {n : ℕ} {tab : ℕ → Checker.Table}
    (h : Topo.Runs data n tab) : Completeness Certified := h.complete Met.conn_cuts

open Classical in
/-- **Nine coding sites.** Suppose the programs have accepted a list of points and a list of tables.
Consider any zero-error protocol with at most nine coding sites, any number of demands and
arbitrary nonlinear interactive coding, placed in an undirected network `G`, with each
transmission sent along a walk of `G`. If every edge carries at most its capacity, then the same
rates are fractionally routable within the same capacities. Demands between different components
have rate zero. -/
theorem no_coding_advantage_nine {data : Array (Array Int)} {n : ℕ} {tab : ℕ → Checker.Table}
    (h : Topo.Runs data n tab)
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
  no_coding_advantage (completeness h) hV P G ι walk cap hcap

open Classical in
/-- **Success bound for nine sites.** There is a constant `C` such that every randomized protocol
with at most nine coding sites and joint success probability `p > 0` satisfies: when each rate `r`
is replaced by `max (r - C * log (1 / p)) 0`, the rates are fractionally routable within the same
capacities. -/
theorem success_bound_nine {data : Array (Array Int)} {n : ℕ} {tab : ℕ → Checker.Table}
    (h : Topo.Runs data n tab) :
    ∃ C, 0 ≤ C ∧ ∀ {U V I τ : Type} [Fintype U] [Fintype V] [Fintype I] [Fintype τ] [LinearOrder τ],
      Fintype.card V ≤ 9 → ∀ (P : Scheme V I τ), 0 < P.success →
      ∀ (G : SimpleGraph U) (ι : V → U) (walk : ∀ t, G.Walk (ι (P.tail t)) (ι (P.head t)))
        (cap : Sym2 U → ℝ), (∀ e, ∑ t, ((walk t).edges.count e : ℝ) * P.cost t ≤ cap e) →
        Routable G ι P.src P.dst (fun i => max (P.rate i - C * Real.log (1 / P.success)) 0) cap :=
  success_bound (completeness h)

open Classical in
/-- **Vanishing error for nine sites.** Take randomized protocols for the same demands with
blocklengths `N k ≥ 1` whose joint success probability tends to one. If the load on every edge is
at most `N k * cap e` and the rates per unit of blocklength tend to `R`, then `R` is fractionally
routable within the capacities `cap`. -/
theorem vanishing_error_nine {data : Array (Array Int)} {n : ℕ} {tab : ℕ → Checker.Table}
    (h : Topo.Runs data n tab) {U V I : Type} [Fintype U] [Fintype V] [Fintype I]
    (hV : Fintype.card V ≤ 9) (G : SimpleGraph U) (ι : V → U) (src dst : I → V) (R : I → ℝ)
    (cap : Sym2 U → ℝ) (τ : ℕ → Type) [∀ k, Fintype (τ k)] [∀ k, LinearOrder (τ k)]
    (P : ∀ k, Scheme V I (τ k)) (hsrc : ∀ k, (P k).src = src) (hdst : ∀ k, (P k).dst = dst)
    (N : ℕ → ℝ) (hN : ∀ k, 1 ≤ N k)
    (walk : ∀ k t, G.Walk (ι ((P k).tail t)) (ι ((P k).head t)))
    (hcap : ∀ k e, ∑ t, ((walk k t).edges.count e : ℝ) * (P k).cost t ≤ N k * cap e)
    (hR : ∀ i, Tendsto (fun k => (P k).rate i / N k) atTop (nhds (R i)))
    (hs : Tendsto (fun k => (P k).success) atTop (nhds 1)) :
    Routable G ι src dst R cap :=
  routable_of_vanishing (completeness h) hV G ι src dst R cap τ P hsrc hdst N hN walk hcap hR hs

end NineSites
