import UnitWidthLiftChunk
import UnitWidthEdges0
import UnitWidthEdges1
import UnitWidthEdges2
import UnitWidthEdges3
import UnitWidthEdges4
import UnitWidthEdges5
import UnitWidthEdges6
import UnitWidthEdges7
namespace ThreeFansUnit.Bipartite374
open PlanarV2
set_option maxRecDepth 16000
set_option maxHeartbeats 0

private theorem chunk_cases : ∀ i : Fin 36, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 := by decide
theorem edgesFit : links.all edgeFits = true := by
  have h : links.length ≤ 0 + 36 * 16 := by decide
  have checked : ∀ i : Fin 36, ((links.drop (0 + i.val * 16)).take 16).all edgeFits = true := by
    intro i
    rcases chunk_cases i with q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q | q <;> subst i
    · exact linkChunk0
    · exact linkChunk1
    · exact linkChunk2
    · exact linkChunk3
    · exact linkChunk4
    · exact linkChunk5
    · exact linkChunk6
    · exact linkChunk7
    · exact linkChunk8
    · exact linkChunk9
    · exact linkChunk10
    · exact linkChunk11
    · exact linkChunk12
    · exact linkChunk13
    · exact linkChunk14
    · exact linkChunk15
    · exact linkChunk16
    · exact linkChunk17
    · exact linkChunk18
    · exact linkChunk19
    · exact linkChunk20
    · exact linkChunk21
    · exact linkChunk22
    · exact linkChunk23
    · exact linkChunk24
    · exact linkChunk25
    · exact linkChunk26
    · exact linkChunk27
    · exact linkChunk28
    · exact linkChunk29
    · exact linkChunk30
    · exact linkChunk31
    · exact linkChunk32
    · exact linkChunk33
    · exact linkChunk34
    · exact linkChunk35
  exact attach_all_chunks edgeFits links 36 0 h checked

private theorem endFitsToLift (u v : Fin 374) (h : endFits u.val v.val = true) :
    ∃ (j : Fin 347) (a : Fin 27), a ∈ liftedneighbors j.val ∧
      u = Fin.castAdd 347 a ∧ v = Fin.natAdd 27 j := by
  unfold endFits at h
  rcases (Bool.and_eq_true _ _).mp h with ⟨hb, hn⟩
  have hv : 27 ≤ v.val ∧ v.val < 374 := of_decide_eq_true hb
  let j : Fin 347 := ⟨v.val - 27, by omega⟩
  rcases List.any_eq_true.mp hn with ⟨a,ha,he⟩
  refine ⟨j,a,ha,Fin.ext (beq_iff_eq.mp he).symm,Fin.ext ?_⟩
  simp [j]
  omega

theorem supplyOnlyAttaches {G : Graph 27} (u v : Fin 374) (h : supply u v = true) :
    LiftEdge (k := 347) G liftedneighbors u v := by
  unfold supply graphOf at h
  rcases List.any_eq_true.mp h with ⟨ab,hab,hdir⟩
  rcases List.mem_map.mp hab with ⟨e,he,rfl⟩
  have ok := List.all_eq_true.mp edgesFit e he
  simp only [edgeFits, Bool.or_eq_true] at ok
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hdir
  have either : endFits u.val v.val = true ∨ endFits v.val u.val = true := by
    rcases hdir with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · simpa only [ha,hb] using ok
    · exact Or.symm (by simpa only [ha,hb] using ok)
  rcases either with h | h
  · rcases endFitsToLift u v h with ⟨j,a,hm,hx,hy⟩
    exact Or.inr ⟨j,a,hm,Or.inl ⟨hx,hy⟩⟩
  · rcases endFitsToLift v u h with ⟨j,a,hm,hy,hx⟩
    exact Or.inr ⟨j,a,hm,Or.inr ⟨hx,hy⟩⟩

#print axioms supplyOnlyAttaches

end ThreeFansUnit.Bipartite374

