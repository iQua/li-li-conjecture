import Unit374Positive
import UnitStructuralCertificate

namespace ThreeFansUnit.Bipartite374
open PlanarV2

/-- The signed causal code and the strict shared-capacity routing
    obstruction concern the exact graph certified by this rotation. -/
theorem verified_planar_width_three_positive :
    WidthExactlyThree supply ∧
    (∃ r : RotationData, r.physical = links.map (fun e => (e.u,e.v)) ∧
      r.vertexCount = 374 ∧ r.faceCount = 202 ∧ SphericalRotation r) ∧
    (∀ {F : Type} [Lean.Grind.Field F] (x : Nat → F) (i : Nat), i < 60 →
      runSigned data signed x (data.program (data.outputs+i)).stage (data.outputs+i)=x i) ∧
    (∀ {W : Type} (L : Amounts W) (bit : W),
      (∀ k, ¬ L.le (L.copies (k+1) bit) (L.copies k bit)) → ∀ ps,
      ¬ L.feasible data ps (L.copies 2044 bit) (L.copies 2053 bit)) :=
  ⟨structuralCertificate.1,structuralCertificate.2,causal_signed_gap,finite_strict_gap⟩

#print axioms verified_planar_width_three_positive
end ThreeFansUnit.Bipartite374
