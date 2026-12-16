import DisconnectedConverse
import LiteralAppendixA

/-! The completely connected and disconnected finite-block converse called
out in Theorem 2 of the V2 manuscript. -/
namespace WidthTwoV2

open SimpleGraph
open WidthTwoV2.CausalTape WidthTwoV2.ScalarExtension WidthTwoV2.CodedToRouting
open WidthTwoV2.Decomposition WidthTwoV2.DisconnectedConverse
open FractionalRouting.GraphMetric
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] {B V I : Type} [Fintype B] [Fintype V] [Fintype I]
variable {G : SimpleGraph V} {T : SimpleGraph B}

/-- Restrict the bags of the same tree, using only the component's vertices.
Coverage, width, and vertex-occurrence connectivity are preserved. -/
def component_decomposition (D : WidthTwo G T) (c : G.ConnectedComponent) :
    WidthTwo c.toSimpleGraph T := by
  let : Fintype c := Fintype.ofFinite c
  let bset (b : B) : Finset c := Finset.univ.filter (fun v => v.val ∈ D.bag b)
  have hmem (b : B) (v : c) : v ∈ bset b ↔ v.val ∈ D.bag b := by simp [bset]
  exact {
    isTree := D.isTree
    bag := bset
    covered := fun v => by
      obtain ⟨b,hb⟩ := D.covered v.val
      exact ⟨b,(hmem _ _).mpr hb⟩
    edgeBag := fun u v huv => by
      obtain ⟨b,hb,hb'⟩ := D.edgeBag u.val v.val huv
      exact ⟨b,(hmem _ _).mpr hb,(hmem _ _).mpr hb'⟩
    bagCard := fun b => by
      have hle : (bset b).card ≤ (D.bag b).card :=
        Finset.card_le_card_of_injOn (Subtype.val : c → V)
          (fun v hv => (hmem _ _).mp hv)
          (fun _ _ _ _ h => Subtype.ext h)
      exact hle.trans (D.bagCard b)
    connectedOccurrence := fun v a b ha hb => by
      obtain ⟨p,hp⟩ := D.connectedOccurrence v.val a b ((hmem _ _).mp ha) ((hmem _ _).mp hb)
      exact ⟨p,fun t ht => (hmem _ _).mpr (hp t ht)⟩
  }

/-- No connectivity hypothesis is needed. Same fixed schedule, zero error,
field, physical capacity, and strict causality conventions as the paper. -/
theorem width_two_linear_coding_le_fractional_routing_general
    [DecidableEq V] [DecidableEq I] [Fintype (Link G)]
    (D : WidthTwo G T)
    (src dst : I → V) (steps : List (PhysicalSend G I F)) (z : Local F V I)
    (run : PhysicalRun (start (K:=F) src) steps z)
    (decode : ∀ i (x y : I → F),
      (∀ a ∈ z (dst i), DecodeSpan.evaluateRow a x = DecodeSpan.evaluateRow a y) → x i = y i)
    (cap : Link G → Nat) (budget : ∀ e, visits e (wireLedger steps) ≤ cap e) :
    ∃ (A : Type) (_ : Fintype A) (p : A → ℝ) (routes : A → RouteAssignment G src dst),
      (∀ β, 0 ≤ p β) ∧ ∑ β, p β = 1 ∧
      ∀ e, ∑ β, p β * (routeLoad src dst (routes β) e : ℝ) ≤ (cap e : ℝ) := by
  apply route_disconnected (fun c => ?_) src dst steps z run decode cap budget
  let : Fintype c := Fintype.ofFinite c
  exact width_two_embeddings (component_decomposition D c) c.connected_toSimpleGraph

#print axioms component_decomposition
#print axioms width_two_linear_coding_le_fractional_routing_general

end
end WidthTwoV2

