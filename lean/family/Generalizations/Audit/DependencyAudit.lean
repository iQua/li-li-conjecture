import Lean

/-!
# Generalization dependency audit

This command checks declarations and axiom closures. It does not prove that a
theorem's assumptions are satisfiable, that a numeric interface represents an
actual graph, or that every desired theorem has been implemented. Those checks
are recorded separately in the semantic dependency checklist.

The utility is intentionally excluded from the mathematical modules it audits.
-/

open Lean Elab Command

namespace LiLi.Generalizations.Audit

private def allowedFoundations : List Name :=
  [`propext, `Quot.sound, `Classical.choice]

private def selectedModule (moduleName : Name) : Bool :=
  (`Generalizations).isPrefixOf moduleName &&
    moduleName != `Generalizations.Audit.DependencyAudit

private def belongsToSelectedModule (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some idx => selectedModule (env.header.moduleNames[idx.toNat]!)
  | none => false

/-- Audit every imported mathematical extension declaration and print the
full signatures of explicitly selected targets. At least one target is required. -/
elab "#audit_generalizations" "[" targets:ident,+ "]" : command => do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc name _ =>
    if belongsToSelectedModule env name then acc.push name else acc
  let mut theoremCount : Nat := 0
  let mut declarationCount : Nat := 0
  for name in names.qsort Name.lt do
    let info ← getConstInfo name
    if info.isUnsafe then
      throwError "Unsafe generalization declaration: {name}"
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowedFoundations.contains axiomName do
        throwError "Unapproved axiom {axiomName} in declaration {name}"
    match info with
    | .axiomInfo _ =>
      throwError "Generalization axiom declaration: {name}"
    | .thmInfo _ => theoremCount := theoremCount + 1
    | _ => pure ()
    declarationCount := declarationCount + 1
  if theoremCount == 0 then
    throwError "Audit selected no imported generalization theorems"
  for target in targets.getElems do
    let name := target.getId
    let info ← getConstInfo name
    unless belongsToSelectedModule env name do
      throwError "Requested target is not in an imported mathematical extension module: {name}"
    match info with
    | .thmInfo _ => pure ()
    | _ => throwError "Requested target is not a theorem: {name}"
    let axioms ← collectAxioms name
    logInfo m!"GENERALIZATION TARGET {name}\nTYPE {info.type}\nAXIOMS {axioms.toList}"
  logInfo m!"GENERALIZATION AXIOM AUDIT PASS: {declarationCount} declarations and {theoremCount} theorems; semantic coverage must be checked separately"

end LiLi.Generalizations.Audit
