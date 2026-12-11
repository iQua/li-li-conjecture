# Explicit finite witnesses

Lean 4 proofs for the three explicit networks of the section *Small Explicit
Counterexamples* of the paper. The statements are for general undirected
networks, not for the planar conjecture, and none of the sizes is claimed to
be smallest possible.

| Instance | Physical unit edges | Independent sessions | Certified finite code rate | Coding capacity | Fractional routing optimum |
|---|---:|---:|---:|---:|---:|
| 574 vertices, maximum degree 3, 84 distinct terminal leaves | 777 | 42 | 54838/54847 | 1 | 537/538 |
| 174 vertices | 389 | 42 | 109676/109687 | 1 | 603/604 |
| 165 vertices, with added sessions | 349 | 2108 | 100000/700147 | 1/7 | 563/3942 |

## Statements

Each `codingBeatsAllFractionalRouting` theorem constructs a fixed-schedule
binary-linear block code on the exact same edge-labelled graph as the routing
inequality. Code bits are independent per session and per frame. Each
undirected physical edge has a single shared budget. The routing bound applies
to arbitrary real nonnegative weights on finite supported families of
undirected paths or walks, not only to integral routing, a chosen path list,
or the code's time order.

| Result | 574 vertices | 174 vertices | 165 vertices |
|---|---|---|---|
| A finite code beats every fractional routing | `V2.Strict574.codingBeatsAllFractionalRouting` | `V2.Relaxed174.codingBeatsAllFractionalRouting` | `V2.Relaxed165.codingBeatsAllFractionalRouting` |
| Exact fractional routing optimum on the coding graph | `V2.Strict574.exactPhysicalFractionalOptimum` | `V2.Relaxed174.exactPhysicalFractionalOptimum` | `V2.Relaxed165.exactPhysicalFractionalOptimum` |
| Exact coding capacity, for deterministic and for binary-linear codes | `V2.Strict574.exactCodingCapacity` | `V2.Relaxed174.exactCodingCapacity` | `V2.Relaxed165.exactCodingCapacity` |
| The coding graph is connected | `V2.Strict574.codingPhysicalGraph_connected` | `V2.Relaxed174.codingPhysicalGraph_connected` | `V2.Relaxed165.codingPhysicalGraph_connected` |
| No two cables join the same pair of sites | `V2.Strict574.no_parallel` with `V2.Strict574.codingGraph_eq_geometryGraph` | `V2.Relaxed174.codingPhysicalGraph_no_parallel` | `V2.Relaxed165.codingPhysicalGraph_no_parallel` |

For the 574-vertex graph, `V2.Strict574.max_degree_eq_three` and
`V2.Strict574.all_terminal_roles_own_distinct_leaves` give the degree bound
and the 84 distinct terminal leaves. `V2.Relaxed165.distinctOrderedPairCount`
counts the 388 distinct ordered terminal pairs of the 165-vertex instance.

Each routing optimum combines an integer metric certificate (the upper bound)
with an explicit path packing (attainment): 332 paths with common denominator
1076 for 574 vertices, 366 paths for 174 vertices, and 2392 paths with common
denominator 7884 for 165 vertices. `PackingTransport.lean` and
`Relaxed174PackingLink.lean` move a packing from the numbered certificate onto
the coding graph, preserving every cable use.

Each coding capacity combines a cut bound with a family of block codes. The
cut bound is proved in an extensional model of deterministic fixed-schedule
binary protocols (`V2.Completion.LocalBinaryCode`): a payload is an arbitrary
Boolean function determined by the sender's inputs and strictly earlier
receipts, and a demanded bit is determined by the sink's local view. No
linearity is assumed. The 574 cut is the single cable at the source leaf of
session 0; the 174 cut is site 0 with five cables and five sessions; the 165
cut is site 0 with five cables and 35 sessions, so every protocol needs seven
rounds per bit. The lower bounds are the frame-shifted binary-linear codes.

## Trust boundary

The general code, frame-shift, metric, routing, packing-transport and capacity
arguments are checked by the Lean kernel and use only Lean's standard axioms.
Most concrete finite data checks, including every large table, use
`native_decide` and therefore trust Lean's native evaluator and compiler for
those propositions. Each module prints the axiom dependencies of its main
theorems; the `_native.native_decide.ax_*` entries listed there are exactly
this trust boundary. The cut data of the 165-vertex capacity theorem are
checked by the kernel. No proof uses `sorry`.

## Build

This directory is a Lake project pinned to Lean 4.34.1 and Mathlib, and it
depends on `../core`.

```
cd lean/V2 && lake exe cache get && lake build
```
