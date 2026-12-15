# Compact finite witnesses

This directory contains independent Lean 4 certificates for three finite
coding-versus-routing separations in undirected multiple unicast.
Each edge has one unit of capacity shared between both directions.

| Instance | Edges | Demands | Exact fractional routing rate | Achievable finite coding rate |
| --- | ---: | ---: | ---: | ---: |
| 15 vertices | 34 | 11 | 27/28 | 758/786 |
| 21 vertices | 38 | 9 | 59/61 | 828/856 |
| 22 vertices | 39 | 9 | 45/47 | 766/800 |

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

## Reproduce

Use Lean 4.19.0, pinned in `lean-toolchain`. No Mathlib is required
for these certificates. From this directory:

```sh
bash vertex15/check-kernel.sh
bash vertex21/check-kernel.sh
bash vertex22/check-kernel.sh
```

Each script compiles the relevant modules from source in a fresh temporary
directory at trust level zero. The top-level declarations are:

- `FifteenKernel.strict_binary_coding_over_routing`
- `TwentyOneKernel.strict_binary_coding_over_routing`
- `TwentyTwoKernel.strict_binary_coding_over_routing`

The top-level axiom reports contain only the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`. The finite comparisons
do not depend on native evaluation.
