# Compact finite witnesses

This directory contains independent Lean 4 certificates for four finite
coding-versus-routing separations in undirected multiple unicast.
Each edge has one capacity shared between both directions. It is one unit
in the first three instances and an integer of at most three in the last.

| Instance | Edges | Demands | Exact fractional routing rate | Achievable finite coding rate |
| --- | ---: | ---: | ---: | ---: |
| 15 vertices | 34 | 11 | 27/28 | 758/786 |
| 21 vertices | 38 | 9 | 59/61 | 828/856 |
| 22 vertices | 39 | 9 | 45/47 | 766/800 |
| 24 vertices, six terminals | 44 | 3 | 82/21 | 7896/2021 = 168/43 |

The top-level theorems check that the code and routing proof use the same
instance. They check local decoding, causal scheduling, shared-edge capacity,
a routing upper bound, and a legal path allocation attaining that bound.
The finite coding schedules strictly exceed the corresponding routing rates.
These are ordinary undirected separations, not planar counterexamples.

The 15-vertex instance is given by one rule: on the sites 0 to 14, a step
of size 1, 4 or 6 from site v is the edge (v, v+d) if v+d ≤ 14 and the
demand from v+d−15 to v otherwise. Its top-level theorem also checks that
the edges and demands are exactly those of the rule, and
`FifteenSchedule.k33_subdivision` checks a subdivision of K(3,3) in it.

The 24-vertex instance has three demands on six distinct terminals:
i→a′, a→i′ and S→T. Each demand sends four streams of 1,974 bits, and all
7,896 bits arrive within 2,021 rounds; `SixCode.decodeIn2021` proves this
for arbitrary inputs. The code has feedback. `SixCodeData.lean` lists its
106 stream variables with their locations and 150 taps, and
`SixCode.gateCorrect` and `SixCode.originalCircuit` check every relation.
`SixRouting.Amounts.fractional_routing_upper` bounds the routing rate by
82/21 for any nonnegative ordered additive weights; it uses this interface
abstractly, so no real-number library is needed.
`SixRouting.scaled_routing_witness` routes 164 units per demand under
capacities scaled by 42. The certificate does not formalize the supremum of
coding rates or any minimality statement.

`terminal6/check6.py` is a Python script with the same code and its own
checks, including the routing optimum by linear programming. The vertices,
edges, capacities, stream variables and taps of the Lean files agree with it.

## Reproduce

Use Lean 4.19.0, pinned in `lean-toolchain`. No Mathlib is required
for these certificates. From this directory:

```sh
bash vertex15/check-kernel.sh
bash vertex21/check-kernel.sh
bash vertex22/check-kernel.sh
bash terminal6/check-kernel.sh
```

Each script compiles the relevant modules from source in a fresh temporary
directory at trust level zero. The top-level declarations are:

- `FifteenKernel.strict_binary_coding_over_routing`
- `TwentyOneKernel.strict_binary_coding_over_routing`
- `TwentyTwoKernel.strict_binary_coding_over_routing`
- `SixTerminal.strict_binary_coding_over_routing`

The top-level axiom reports contain only the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`. The finite comparisons
do not depend on native evaluation.

The Python checks run with `python3 terminal6/check6.py` (Python 3.9 or
later, standard library; the linear-programming step needs numpy and scipy
and is skipped without them).
