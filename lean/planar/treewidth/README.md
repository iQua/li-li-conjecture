# Treewidth threshold for linear coding

This is the self-contained Lean source for the two directions of Theorem 2 in
the paper *Planar Counterexamples to the Li–Li Conjecture*. The namespace
`WidthTwoV2` and the label V2 in comments refer to the version of the paper
that states this theorem.

- **Treewidth at most two.** `converse/WidthTwoRateTheorem.lean`,
  `WidthTwoV2.width_two_linear_rates_route`, takes an ordinary tree
  decomposition and a finite causal linear code over any field. Its conclusion
  is fractional routing on the original shared undirected links at the same
  rate for each session, even with unequal block lengths. The finite-block theorem
  `WidthTwoV2.width_two_linear_coding_le_fractional_routing_general` also
  applies with no connectivity hypothesis. The decoder need not be linear.
  The proof constructs the subspace metric from the bags, extends coefficients
  to an infinite field, bounds each transmission, and obtains a real path
  mixture by the finite routing separation argument.
- **Treewidth three.** `positive/Unit374Primal.lean`,
  `ThreeFansUnit.Bipartite374.planar_positive_with_routing_attainment`,
  checks the 374-vertex bipartite supply graph of Corollary 9: 574 shared unit links, fixed
  bipartition and 120 distinct terminal leaves for 60 independent unicasts.
  The exact combinatorial treewidth is three. The checked connected spherical
  rotation has 202 faces and 1,148 darts. The signed causal code works over
  every field and delivers 2,044 symbols per demand in 2,053 rounds; routing
  has optimum 454/456, with an attained lower bound using 279 paths.
  The graph's topological planarity follows by the standard interpretation
  of the checked spherical rotation. The package does not formalize a
  general classification of surfaces.

The lower-width converse is **for fixed-schedule zero-error linear encoding**,
not a converse for nonlinear encoding. This source does not formalize all
infinite-family or reporting results elsewhere in the paper.

## Replay

Use Lean **4.35.0**, pinned in `../lean-toolchain`. The positive proof
uses the standard library only. The converse uses Mathlib at Git commit
`56a005855ea17e0b0958f73ec801ae140b0a1679` and the dependency manifest from
that commit.

Prepare the pinned Mathlib build with `lake exe cache get` in its checkout,
or use a matching local build. Then run:

```sh
MATHLIB_ROOT=/path/to/pinned/mathlib sh check.sh
```

`LEAN_BIN` optionally overrides the Lean executable. The checker uses
kernel trust level zero and warnings as errors, and it creates temporary
olean outputs. `sh check.sh positive` needs no Mathlib;
`MATHLIB_ROOT=… sh check.sh converse` checks only the converse. No project
proof uses `sorry`, native evaluation, or an extra axiom.

