import LiLi
import AuditSupport

/-!
This verification harness audits every theorem originating in the project modules,
including generated/private declarations selected by their actual module.
-/

#audit_project

def main : IO Unit :=
  IO.println "Compilation and axiom audit completed."
