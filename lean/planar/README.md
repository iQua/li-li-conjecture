# Planar finite witnesses

This directory contains Lean 4 certificates for the three finite
separations in the paper *A Planar Counterexample to the Li–Li Conjecture*.
Every supply graph is planar. Each edge has one capacity shared between
both directions.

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

## Reproduce

Use Lean 4.35.0, pinned in `lean-toolchain`. No Mathlib is required
for these certificates. From this directory:

```sh
(cd vertex25 && sh check.sh)
(cd fans && sh check.sh)
```

Each script compiles the modules from source in a fresh temporary
directory with warnings treated as errors. The top-level declarations are:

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
mathematical arguments in the paper.
