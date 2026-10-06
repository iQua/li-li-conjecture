import Lean

/-! Independent closure audit for the imported preserved extension and new modules. -/
open Lean Elab Command
namespace LiLiFurtherAudit

private def allowedFoundations : List Name :=
  [`propext, `Quot.sound, `Classical.choice]

private def selectedModule (moduleName : Name) : Bool :=
  ((`Generalizations).isPrefixOf moduleName &&
    moduleName != `Generalizations.Audit.DependencyAudit) || (`Further).isPrefixOf moduleName

private def belongsToSelectedModule (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some idx => selectedModule (env.header.moduleNames[idx.toNat]!)
  | none => false

elab "#audit_further" "[" targets:ident,+ "]" : command => do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc name _ =>
    if belongsToSelectedModule env name then acc.push name else acc
  let mut theoremCount : Nat := 0
  let mut declarationCount : Nat := 0
  for name in names.qsort Name.lt do
    let info ← getConstInfo name
    if info.isUnsafe then
      throwError "Unsafe mathematical declaration: {name}"
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowedFoundations.contains axiomName do
        throwError "Unapproved axiom {axiomName} in declaration {name}"
    match info with
    | .axiomInfo _ => throwError "Mathematical axiom declaration: {name}"
    | .thmInfo _ => theoremCount := theoremCount + 1
    | _ => pure ()
    declarationCount := declarationCount + 1
  if theoremCount == 0 then
    throwError "Audit selected no imported mathematical theorems"
  for target in targets.getElems do
    let name := target.getId
    let info ← getConstInfo name
    unless belongsToSelectedModule env name do
      throwError "Requested target is outside imported mathematical modules: {name}"
    match info with
    | .thmInfo _ => pure ()
    | _ => throwError "Requested target is not a theorem: {name}"
    let axioms ← collectAxioms name
    logInfo m!"FURTHER TARGET {name}\nTYPE {info.type}\nAXIOMS {axioms.toList}"
  logInfo m!"FURTHER AXIOM AUDIT PASS: {declarationCount} declarations and {theoremCount} theorems; semantic coverage reviewed separately"
end LiLiFurtherAudit
