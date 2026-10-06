# Lean proofs for the Li–Li conjecture counterexample

This repository contains the Lean 4 proofs accompanying the paper *Network Coding Can Beat Routing in Undirected Multiple-Unicast Networks: A Formally Verified Counterexample to the Li–Li Conjecture*: the finite counterexample and the family theorem, together with the exact finite-block region and the near-linear-girth family.

- `lean/core`: the network model, fractional routing and distance certificates, the auxiliary completion-time code, the reversible integer circuit, and the wire graph.
- `lean/family`: the seed instance and its finite separation, tensor amplification, colored covers, even subdivision, and the two main theorems.
- `lean/extensions`: the exact finite-block region and the near-linear-girth family.

Each directory is a Lake project pinned to Lean 4.34.1 and Mathlib; `family` depends on `core`, and `extensions` on `family`. To build and audit everything:

```
cd lean/core       && lake exe cache get && lake build && lake exe verify
cd ../family       && lake exe cache get && lake build && lake exe audit_generalizations
cd ../extensions   && lake exe cache get && lake build Further FurtherAudit
for f in AuditFurther AuditExactRegions AuditPaperCoverage; do lake env lean $f.lean; done
```

Every audit prints its declaration counts and confirms that the proofs depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
