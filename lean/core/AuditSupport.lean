import Lean

/-!
Independent build auditor. It declares no mathematical assumptions and does not
synthesize proofs. It prints final target signatures and computes every project declaration's
transitive axiom closures using Lean's `collectAxioms`, the same mechanism used
by `#print axioms`.
-/

open Lean Elab Command

private def projectModules : List Name :=
  [`Algebra, `RoutingMetric, `WireNetwork, `InputFamily, `InputFamilyProduct, `InputFamilyDistance, `WireCode, `AlgebraWireBridge, `CodeAlgebra, `CodeCircuit, `LiftCircuit, `PhaseBridge, `PhaseMetric, `Reduction, `InputFamilyProductCode, `InputFamilyProductFull, `InputFamilyConnected, `InputNormalization, `SubdivisionCode, `SubdivisionMetric, `InputFamilyRecursion, `HighGirth, `ColoredCoverConnected, `InputFamilyRootExcursions, `ComponentCode, `SimpleReduction, `ComponentMetric, `ConnectedWitness, `LeafCapacity, `PathCompleteness, `InputFamilyTreeBridge, `CompleteReduction, `FinalTheorem, `ThroughputOne, `ThroughputFinal, `FullStatement, `LiLi]

private def permittedFoundations : List Name :=
  [`propext, `Quot.sound, `Classical.choice]

elab "#audit_project" : command => do
  let env ← getEnv
  let mut count : Nat := 0
  let names := env.constants.fold (init := #[]) fun acc name _ =>
    let selected := match env.getModuleIdxFor? name with
      | some idx => projectModules.contains (env.header.moduleNames[idx.toNat]!)
      | none => false
    if selected then acc.push name else acc
  for name in names.qsort Name.lt do
    let info ← getConstInfo name
    if info.isUnsafe then
      throwError "Unsafe project declaration: {name}"
    let axs ← collectAxioms name
    for ax in axs do
      unless permittedFoundations.contains ax do
        throwError "Unapproved axiom {ax} in declaration {name}"
    match info with
    | .axiomInfo _ => throwError "Project axiom declaration: {name}"
    | .thmInfo _ =>
      -- All declarations are checked above. Print the final public targets in
      -- full, avoiding megabytes of generated equation-theorem signatures.
      if (`LiLi.FinalTheorem).isPrefixOf name || (`LiLi.FullStatement).isPrefixOf name then
        logInfo m!"AUDIT theorem {name}\nTYPE {info.type}\nAXIOMS {axs.toList}"
      count := count + 1
    | _ => pure ()
  if count == 0 then
    throwError "Audit selected no project theorems"
  logInfo m!"AUDIT PASS: {count} project theorem declarations; only declared standard foundations"
