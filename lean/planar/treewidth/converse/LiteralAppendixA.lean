import DecompEmbedding
import RootedGeometryAdapter
import CodedToRouting

/-! # Literal Appendix A: width-two undirected linear coding converse

The graph hypothesis is an ordinary finite tree decomposition with bags of
size at most three. All other geometry is constructed, not assumed: root
paths in the bag tree, rooted Hamming banks, masked matrix specialization,
and the rank-valued metric realization. An arbitrary finite list of field
symbols follows one fixed causal schedule on the actual darts. -/

namespace WidthTwoV2

open SimpleGraph
open WidthTwoV2.CausalTape WidthTwoV2.ScalarExtension WidthTwoV2.CodedToRouting
open WidthTwoV2.Decomposition WidthTwoV2.VertexNumbering
open FractionalRouting.GraphMetric
open scoped BigOperators
set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] {B V I : Type} [Fintype B] [Fintype V] [Fintype I]
variable {G : SimpleGraph V} {T : SimpleGraph B}

theorem width_two_embeddings (D : WidthTwo G T) (hconn : G.Connected) :
    Embeddings F G := by
  intro w
  apply D.embedding_from_certificates hconn (fun e => 2*w e)
  intro r
  let b := D.home r
  have hzero : D.word b (D.firstBag b r)=[] := by
    rw [D.first_at_root b r (D.home_mem r),D.word_root]
  exact rooted_geometry r D.bag (D.word b) (D.firstBag b) (D.word_inj b) hzero
    (D.first_mem b) (D.first_prefix b) (D.arbitrary_convex b) D.edgeBag D.bagCard hconn w

/-- Full fixed-schedule, zero-error converse in exact finite-block units:
every scalar delivered by any linear code over any field is delivered by a
real fractional path mixture on the same shared undirected edges. -/
theorem width_two_linear_coding_le_fractional_routing
    [DecidableEq V] [DecidableEq I] [Fintype (Link G)]
    (D : WidthTwo G T) (hconn : G.Connected)
    (src dst : I → V) (steps : List (PhysicalSend G I F)) (z : Local F V I)
    (run : PhysicalRun (start (K:=F) src) steps z)
    (decode : ∀ i (x y : I → F),
      (∀ a ∈ z (dst i), DecodeSpan.evaluateRow a x = DecodeSpan.evaluateRow a y) → x i = y i)
    (cap : Link G → Nat) (budget : ∀ e, visits e (wireLedger steps) ≤ cap e) :
    ∃ (A : Type) (_ : Fintype A) (p : A → ℝ) (routes : A → RouteAssignment G src dst),
      (∀ β, 0 ≤ p β) ∧ ∑ β, p β = 1 ∧
      ∀ e, ∑ β, p β * (routeLoad src dst (routes β) e : ℝ) ≤ (cap e : ℝ) :=
  route_physical_execution hconn (width_two_embeddings D hconn) src dst steps z run decode cap budget

#print axioms width_two_embeddings
#print axioms width_two_linear_coding_le_fractional_routing
end WidthTwoV2
