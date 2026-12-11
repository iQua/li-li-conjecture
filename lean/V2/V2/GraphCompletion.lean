import V2.Relaxed174Witness
import V2.Relaxed165Witness
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! Bridge ranked spanning-tree certificates to the actual coding graphs.
The induction is a mathematical proof; only concrete parent data use
native_decide. -/
namespace V2.Completion
open LiLi.InputFamily

def joins {V E : Type*} (G : EdgeGraph V E) (e : E) (u v : V) : Prop :=
  (G.endpoint e false = u ∧ G.endpoint e true = v) ∨
  (G.endpoint e true = u ∧ G.endpoint e false = v)

instance {V E : Type*} [DecidableEq V] (G : EdgeGraph V E) (e : E) (u v : V) :
    Decidable (joins G e u v) :=
  inferInstanceAs (Decidable
    ((G.endpoint e false = u ∧ G.endpoint e true = v) ∨
     (G.endpoint e true = u ∧ G.endpoint e false = v)))

theorem connectedOfRankedParent {V E : Type*} (G : EdgeGraph V E)
    (root : V) (rank : V → Nat) (parent : V → V) (cable : V → E)
    (hparent : ∀ u, u ≠ root →
      joins G (cable u) (parent u) u ∧ rank (parent u) < rank u) :
    (G.deleted ∅).Connected := by
  classical
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨root, fun u => ?_⟩
  have h : ∀ d, ∀ v : V, rank v = d → (G.deleted ∅).Reachable root v := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro v hd
      by_cases hv : v = root
      · subst v
        exact SimpleGraph.Reachable.refl root
      · obtain ⟨he, hr⟩ := hparent v hv
        have reachable := ih (rank (parent v)) (by omega) (parent v) rfl
        have adjacent : (G.deleted ∅).Adj (parent v) v := by
          change ∃ e, e ∉ (∅ : Set E) ∧ joins G e (parent v) v
          exact ⟨cable v, by simp, he⟩
        exact reachable.trans adjacent.reachable
  exact h (rank u) u rfl

end V2.Completion

namespace V2.Relaxed174
open LiLi.InputFamily
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def completionRoot : Vertex := 0

private def completionRank (u : Vertex) : Nat :=
  if u = completionRoot then 0 else 1 + witness.tree.findIdx (fun x => x.1 == u.val)

private def completionCable (u : Vertex) : Cable :=
  Fin.ofNat 389 (((witness.tree.find? (fun x => x.1 == u.val)).getD (0,0)).2)

private def completionParent (u : Vertex) : Vertex :=
  if physicalGraph.endpoint (completionCable u) false = u then
    physicalGraph.endpoint (completionCable u) true
  else physicalGraph.endpoint (completionCable u) false

private theorem completionParentData : ∀ u : Vertex, u ≠ completionRoot →
    V2.Completion.joins physicalGraph (completionCable u) (completionParent u) u ∧
      completionRank (completionParent u) < completionRank u := by native_decide

theorem codingPhysicalGraph_connected : (physicalGraph.deleted ∅).Connected :=
  V2.Completion.connectedOfRankedParent physicalGraph completionRoot completionRank
    completionParent completionCable completionParentData

theorem codingPhysicalGraph_no_parallel :
    ∀ e f : Cable,
      V2.Completion.joins physicalGraph f (physicalGraph.endpoint e false)
        (physicalGraph.endpoint e true) → e = f := by native_decide

theorem demandEndpointsDistinct : ∀ i : Name, sourceSite i ≠ sinkSite i := by
  native_decide

#print axioms codingPhysicalGraph_connected
#print axioms codingPhysicalGraph_no_parallel
#print axioms demandEndpointsDistinct
end V2.Relaxed174

namespace V2.Relaxed165
open LiLi.InputFamily
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def completionRoot : Vertex := 0

private def completionRank (u : Vertex) : Nat :=
  if u = completionRoot then 0 else 1 + Relaxed165Metric.metricCase.tree.findIdx (fun x => x.1 == u.val)

private def completionCable (u : Vertex) : Cable :=
  Fin.ofNat 349 (((Relaxed165Metric.metricCase.tree.find? (fun x => x.1 == u.val)).getD (0,0)).2)

private def completionParent (u : Vertex) : Vertex :=
  if physicalGraph.endpoint (completionCable u) false = u then
    physicalGraph.endpoint (completionCable u) true
  else physicalGraph.endpoint (completionCable u) false

private theorem completionParentData : ∀ u : Vertex, u ≠ completionRoot →
    V2.Completion.joins physicalGraph (completionCable u) (completionParent u) u ∧
      completionRank (completionParent u) < completionRank u := by native_decide

theorem codingPhysicalGraph_connected : (physicalGraph.deleted ∅).Connected :=
  V2.Completion.connectedOfRankedParent physicalGraph completionRoot completionRank
    completionParent completionCable completionParentData

theorem codingPhysicalGraph_no_parallel :
    ∀ e f : Cable,
      V2.Completion.joins physicalGraph f (physicalGraph.endpoint e false)
        (physicalGraph.endpoint e true) → e = f := by native_decide

theorem demandEndpointsDistinct : ∀ i : Name, sourceSite i ≠ sinkSite i := by
  native_decide

theorem distinctOrderedPairCount :
    (Finset.univ.image (fun i : Name => (sourceSite i, sinkSite i))).card = 388 := by
  native_decide

#print axioms codingPhysicalGraph_connected
#print axioms codingPhysicalGraph_no_parallel
#print axioms demandEndpointsDistinct
#print axioms distinctOrderedPairCount
end V2.Relaxed165
