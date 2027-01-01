# Lean proofs for the Li–Li conjecture counterexample

This repository contains the Lean 4 proofs accompanying the paper *Network Coding Can Beat Routing in Undirected Multiple-Unicast Networks: A Formally Verified Counterexample to the Li–Li Conjecture*: the finite counterexample and the family theorem, together with the exact finite-block region, the near-linear-girth family, and the three explicit finite witnesses.

- `lean/core`: the network model, fractional routing and distance certificates, the auxiliary completion-time code, the reversible integer circuit, and the wire graph.
- `lean/family`: the seed instance and its finite separation, tensor amplification, colored covers, even subdivision, and the two main theorems.
- `lean/extensions`: the exact finite-block region and the near-linear-girth family.
- `lean/V2`: the explicit 574-, 174- and 165-vertex witnesses, with their codes, routing certificates, exact routing optima and coding capacities; see `lean/V2/README.md`.
- [`lean/compact`](lean/compact/): witnesses on 15, 21 and 22 vertices, a 24-vertex witness with three sessions on six distinct terminals, and [two degree-three witnesses](lean/compact/subcubic/) on 142 and 344 vertices with distinct leaf terminals. Each has a finite binary code that beats the exact fractional routing rate.
- `lean/planar`: the 25-, 27- and 29-vertex planar witnesses of the paper *Planar Counterexamples to the Li–Li Conjecture*, each with a finite binary code that beats the exact fractional routing rate on a planar supply graph, and in `lean/planar/treewidth` a proof of Theorem 2 of that paper on the least treewidth for a linear coding gain; see `lean/planar/README.md`.
- [`lean/planar-gap`](lean/planar-gap/): the proofs for the paper *Undirected Planar Networks That Need Coding*. They cover a 29-vertex planar network and its extension to any number of fans, the exact ranges of one edge capacity and of the redirected demand for which coding beats routing, and a necessary and sufficient condition for a coding advantage; see `lean/planar-gap/README.md`.
- [`lean/nine-sites`](lean/nine-sites/): proofs that coding does not beat fractional routing with at most nine coding sites, endpoints included. The main statements have as a hypothesis that certain programs, proved correct in Lean, have accepted their inputs; the recorded outputs are included. See `lean/nine-sites/README.md`.
- [`lean/nine-sites-native`](lean/nine-sites-native/): the theorems of `nine-sites` without that hypothesis, including the numbers of vertices of the metric polytope and of extreme rays of the metric cone on nine points. Lean evaluates the checks itself with `native_decide`, about 90 hours of processor time in all. See `lean/nine-sites-native/README.md`.

Two supplements to [*Small Counterexamples to the Li–Li Conjecture*](https://arxiv.org/abs/2612.32008v1) extend the 15-vertex example.

- [Exact Rates for Three-Step Circulant-Line Networks](lean/three-step/three-step.pdf) gives optimal routings, the least common denominator and a uniform code for the entire family. The [Lean proofs and examples](lean/three-step/) form an independent Lake project using Lean and Mathlib 4.34.1.
- [Full Openings on at Most Fifteen Sites](supplements/full-openings/full-openings.pdf) proves the 14-site threshold for full recovery in one pass and classifies the unit-width step sets at 15 sites. The [finite certificates](supplements/full-openings/) use exact arithmetic in Python.

The directories `core`, `family`, `extensions` and `V2` are Lake projects pinned to Lean 4.34.1 and Mathlib; `family` and `V2` depend on `core`, and `extensions` on `family`. `compact` is standalone: plain Lean files pinned to Lean 4.19.0, without Mathlib, checked by one script per directory. `planar` is standalone in the same way, pinned to Lean 4.35.0, with one script per directory; the treewidth-two direction in `planar/treewidth` also needs a pinned Mathlib build, as its README describes. `planar-gap` is a Lake project pinned to Lean 4.35.0 and Mathlib, independent of the others. `nine-sites` is an independent Lake project pinned to Lean 4.34.1 and Mathlib. `nine-sites-native` builds on `nine-sites` and needs [large input files](https://github.com/iQua/li-li-conjecture/releases/tag/nine-sites-inputs), so it is not part of the commands below; its README describes the build. To build and audit everything:

```
cd lean/core       && lake exe cache get && lake build && lake exe verify
cd ../family       && lake exe cache get && lake build && lake exe audit_generalizations
cd ../extensions   && lake exe cache get && lake build Further FurtherAudit
for f in AuditFurther AuditExactRegions AuditPaperCoverage; do lake env lean $f.lean; done
cd ../V2           && lake exe cache get && lake build
cd ../compact      && bash vertex15/check-kernel.sh && bash vertex21/check-kernel.sh && bash vertex22/check-kernel.sh && bash terminal6/check-kernel.sh
bash subcubic/check-kernel.sh
cd ../planar       && (cd vertex25 && sh check.sh) && (cd fans && sh check.sh) && (cd treewidth && sh check.sh positive)
cd ../planar-gap   && lake exe cache get && lake build
cd ../nine-sites   && lake exe cache get && lake build && lake env lean RestrictedExample.lean
cd ../three-step   && lake exe cache get && lake build
python3 -I -S -B -W error examples/check.py
python3 -I -S -B -W error ../../supplements/full-openings/certificates/check.py
```

Every audit prints its declaration counts and confirms that the proofs depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). The explicit witnesses in `lean/V2` are not covered by these audits: their large finite data checks use `native_decide`, as described in `lean/V2/README.md`. The theorems in `lean/nine-sites-native` also depend on `native_decide`, as its README describes. The compact witnesses in `lean/compact` print their own axiom reports, which contain only the standard axioms; they do not use native evaluation. The same holds for the planar witnesses in `lean/planar`. The builds of `lean/planar-gap`, `lean/nine-sites` and `lean/three-step` also print axiom reports containing only the standard axioms.
