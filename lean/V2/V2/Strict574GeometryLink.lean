import V2.Strict574Geometry
import V2.Strict574Witness

/-! Identity of the physical cable graph used by the finite code, all-routing
bound, and strict geometry. These are equality proofs, not a second graph
reconstruction or an application to a quotient. -/

namespace V2.Strict574

open LiLi.InputFamily
set_option maxRecDepth 40000
set_option maxHeartbeats 0

private theorem edgeGraph_ext {A B : Type} (G H : EdgeGraph A B)
    (he : G.endpoint = H.endpoint) : G = H := by
  cases G with
  | mk g hg =>
    cases H with
    | mk h hh =>
      dsimp at he
      subst h
      rfl

theorem codingGraph_eq_geometryGraph : physicalGraph = graph := by
  apply edgeGraph_ext
  funext e b
  have h := edgeEndpointsMatch e
  cases b
  · exact Fin.ext h.1
  · exact Fin.ext h.2

theorem codingTerminals_eq_geometryTerminals (i : Name) :
    sourceSite i = source i ∧ sinkSite i = sink i :=
  ⟨Fin.ext (matchedTerminals i).1, Fin.ext (matchedTerminals i).2.1⟩

theorem codingPhysicalGraph_connected : (physicalGraph.deleted ∅).Connected := by
  rw [codingGraph_eq_geometryGraph]
  exact graph_connected

#print axioms codingGraph_eq_geometryGraph
#print axioms codingTerminals_eq_geometryTerminals
#print axioms codingPhysicalGraph_connected

end V2.Strict574
