# Planar finite witnesses

This directory contains Lean 4 certificates for the three finite
separations in the paper *Planar Counterexamples to the Li–Li Conjecture*.
Every supply graph is planar. Each edge has one capacity shared between
both directions. The directory `treewidth` contains a proof of Theorem 2
of the same paper, described below.

| Instance | Files | Vertices | Edges | Messages | Exact fractional routing rate | Achievable finite coding rate |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| J | `vertex25/Witness25.lean`, `vertex25/Exact25.lean` | 25 | 44 | 68 | 251/252 | 754/757 |
| G₃ | `fans/Joined.lean` | 27 | 50 | 60 | 227/228 | 682/685 |
| F₃ | `fans/Instance.lean` | 29 | 52 | 72 | 275/276 | 826/829 |

All messages are independent. In G₃ the 60 ordered pairs are distinct.
In J the 68 messages use 44 ordered pairs, and in F₃ some pairs also
carry two messages.

Each gap theorem states the code and the routing bound for one graph
with one list of capacities and demands. It checks

- integer tests for a straight-line drawing without crossings,
- binary execution of the code, with every XOR operand present at its
  sender in an earlier round and every demand decoded,
- the timing of the schedule and its use of each shared edge,
- a routing upper bound from integer potentials, valid for all walks
  and for weights in any type with the listed addition and order laws.

A list of weighted paths attains the routing bound and saturates every
edge. For G₃ and F₃ this is part of the gap theorem. For J it is the
separate theorem `routing_attainment`.

In each instance `coding_upper` bounds every zero-error binary protocol
across one tight cut. This gives coding capacity at most one. The cut
is at vertex 3 in G₃ and F₃, which is C₁ in the paper, and at vertex 16
in J, which is F₇.

## Treewidth threshold

Theorem 2 of the paper says that three is the least treewidth of a supply
graph on which fixed-schedule zero-error linear coding can beat fractional
routing. The directory `treewidth` proves both directions.

- `treewidth/converse` takes any tree decomposition with bags of size at
  most three and any causal linear code over a field, with an arbitrary
  zero-error decoder. It returns a fractional routing with the same rate
  for every session within the same shared capacities. The proof follows
  Appendix A of the paper and uses Mathlib. The theorem is
  `WidthTwoV2.width_two_linear_rates_route`.
- `treewidth/positive` checks the bipartite graph of Corollary 9, with 374
  vertices, 574 unit edges and 120 distinct terminal leaves. Its treewidth
  is exactly three. A code delivers 2,044 symbols per demand in 2,053
  rounds over every field, and the routing optimum is 227/228. A connected
  rotation system with 202 faces certifies a spherical embedding. This
  part needs no Mathlib. The theorem is
  `ThreeFansUnit.Bipartite374.planar_positive_with_routing_attainment`.

The converse concerns linear encoding only. See `treewidth/README.md` for
details and for the pinned Mathlib commit.

## Reproduce

Use Lean 4.35.0, pinned in `lean-toolchain`. No Mathlib is required
for the three finite certificates. From this directory:

```sh
(cd vertex25 && sh check.sh)
(cd fans && sh check.sh)
```

For Theorem 2, the second command needs a built Mathlib at the commit
named in `treewidth/README.md`:

```sh
(cd treewidth && sh check.sh positive)
(cd treewidth && MATHLIB_ROOT=/path/to/pinned/mathlib sh check.sh converse)
```

Each script compiles the modules from source in a fresh temporary
directory with warnings treated as errors. The top-level declarations
of the three finite certificates are:

- `ThreeFans.Witness25.gap`, `ThreeFans.Witness25.routing_attainment` and
  `ThreeFans.Witness25.coding_upper`
- `ThreeFans.Joined.gap`, `ThreeFans.Joined.coding_upper` and
  `ThreeFans.Joined.distinct_pairs`
- `ThreeFans.Original.gap` and `ThreeFans.Original.coding_upper`

The closed finite tests are evaluated in the Lean kernel. The axiom
reports printed by the scripts contain only the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`. There is no native
evaluation.

## Layout

The modules `Base`, `Xor`, `Drawing`, `Distance`, `Amounts`, `Routing`
and `Matching` are the same in both directories. `fans/Strict.lean`
proves the separation criterion with a matching flow, and
`vertex25/GapCore.lean` is the same criterion without it. `Cut.lean`
proves the cut bound and is also the same in both directories.

`vertex25/sites25.txt` relates the Lean indices of J to the vertex
names in the paper. The paper shows a different drawing of the same 44
edges. `vertex25/data` holds the instance and its matching flow as JSON
for reference. Lean does not read these files.

## Scope

The geometric meaning of the integer drawing tests, the specialization
to real flows, the passage to suprema and the two infinite families are
mathematical arguments in the paper. So is the topological reading of the
rotation system in `treewidth/positive`.
