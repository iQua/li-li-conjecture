import Generalizations.BGS.VertexSize

/-! Exact physical-port handshake identity and the subcubic edge/vertex bound. -/

namespace LiLi.Generalizations.BGS.ScalarInstance

open scoped BigOperators

def incidenceSumEquiv (S : ScalarInstance) :
    (Σ v : S.Vertex, IncidentPort S.graph v) ≃ (Fin S.m × Bool) where
  toFun p := p.2.val
  invFun p := ⟨S.graph.endpoint p.1 p.2,⟨p,rfl⟩⟩
  left_inv := by
    rintro ⟨v,⟨p,h⟩⟩
    subst v
    rfl
  right_inv _ := rfl

theorem sum_degrees (S : ScalarInstance) :
    (∑ v : S.Vertex, incidenceDegree S.graph v) = 2*S.m := by
  classical
  have h := Fintype.card_congr (incidenceSumEquiv S)
  simpa [incidenceDegree,Nat.card_eq_fintype_card,Nat.mul_comm] using h

theorem two_m_le_three_vertices (S : ScalarInstance) : 2*S.m ≤ 3*S.vertexCount := by
  have h : (∑ v : S.Vertex, incidenceDegree S.graph v) ≤ ∑ _v : S.Vertex, 3 :=
    Finset.sum_le_sum (fun v _ => S.degree v)
  rw [sum_degrees] at h
  simpa [vertexCount,Nat.mul_comm] using h

#print axioms sum_degrees
#print axioms two_m_le_three_vertices

end LiLi.Generalizations.BGS.ScalarInstance
