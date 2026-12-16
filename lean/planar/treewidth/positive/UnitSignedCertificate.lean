import UnitSignedData
import UnitCertCode
namespace ThreeFansUnit.Bipartite374
set_option maxRecDepth 40000
set_option maxHeartbeats 80000000
theorem signedCertificate : SignedChecks data signed := by
  constructor <;> decide +kernel

theorem all_fields_decode {F : Type} [Lean.Grind.Field F] (x : Nat → F)
    (i : Nat) (hi : i < data.inputs) :
    runSigned data signed x (data.program (data.outputs+i)).stage (data.outputs+i) = x i :=
  signed_recovery data signed code signedCertificate x i hi

theorem all_fields_signed_local (i : Nat) (hl : data.inputs ≤ i)
    (hi : i < data.size) (b : Nat) (p : Nat×Int) (hp : p ∈ signed.args i) :
    p.1 < data.outputs ∧ (data.program p.1).dst = (data.program i).src ∧
    timeAt data b p.1 < timeAt data b i :=
  signed_local data signed signedCertificate i hl hi b p hp

#print axioms signedCertificate
#print axioms all_fields_decode
#print axioms all_fields_signed_local
end ThreeFansUnit.Bipartite374
