import NineSites.Main
import NineSites.GeneralSound

set_option autoImplicit false

/-!
# The theorem with certificates

`Certified T` says that the table `T` is accepted by one of the two verified checkers, for some
certificate and, in the signed case, some transports. By soundness such a price holds for all protocols, so the only remaining hypothesis of the
nine-site theorem is that the certified tables contain every positive extreme semimetric.
-/
namespace NineSites
open Finset

/-- Tables carrying an accepted certificate. -/
def Certified : Set Checker.Table :=
  {T | (∃ flow c, Checker.checkWith flow T c = true) ∨ ∃ c, Checker.checkGeneral T c = true}

theorem Certified.price {T : Checker.Table} (h : T ∈ Certified) : PriceOK (Checker.dist T) := by
  rcases h with ⟨flow, c, h⟩ | ⟨c, h⟩
  exacts [Checker.check_sound h, Checker.checkGeneral_sound h]

open Classical in
/-- **Nine coding sites.** Suppose every positive extreme semimetric on nine points is, up to
relabeling and scaling, a table accepted by one of the checkers. Consider any zero-error
protocol with at most nine coding sites, any number of demands and arbitrary nonlinear
interactive coding, placed in an undirected network `G`, with each transmission sent along a
walk of `G`. If every edge carries at most its capacity, then the same rates are fractionally
routable within the same capacities. Demands between different components have rate zero. -/
theorem no_coding_advantage (hcomplete : Completeness Certified)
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
  nine_sites hcomplete (fun _ h => Certified.price h) hV P G ι walk cap hcap

end NineSites
