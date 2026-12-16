# Appendix A: routing linear codes at treewidth two

This Lean formalization follows the subspace-based proof in Appendix A of the
paper.

The rate-level entry point is
`WidthTwoV2.width_two_linear_rates_route` in `WidthTwoRateTheorem.lean`.
Its input is a finite undirected simple supply graph, an ordinary finite
tree decomposition with bags of size at most three, and a fixed causal
schedule of linear field transmissions. The graph need not be connected.
Transmit events carry physical darts; both directions charge the same
edge. The decoder may be nonlinear, but must distinguish every demanded
scalar without error. The output is a real-valued fractional routing of
the same per-session rates on actual simple paths, with the original
shared edge capacities.

The finite-block theorem
`WidthTwoV2.width_two_linear_coding_le_fractional_routing_general` in
`WidthTwoGeneral.lean` produces a finite nonnegative real-weighted mixture
of scalar-specific path assignments. The normalized theorem aggregates
coordinates of a session and divides by the block duration.

`WidthTwoV2.width_two_embeddings` first constructs a Grassmann-distance
embedding of all weighted shortest-path distances. It includes the rooted
set-bank induction, three-bag coordinate agreement, pair-specific
telescoping, and one common generic polynomial specialization. Later
modules extend the field, derive the tape-dimensional inequality, and
recover paths by finite convex separation.

For a clean replay, use Lean 4.35.0 with Mathlib v4.35.0 at commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`. From a Mathlib project with its
dependencies and oleans available, run:

```sh
lake env sh /path/to/this/folder/check-kernel.sh
```

The script emits dependency declarations and rebuilds the 39 listed modules
in a fresh directory with Lean trust level 0 and warnings treated as errors.
The top-level theorem uses only the standard Lean axioms reported by
`#print axioms`: propext, Classical.choice, and Quot.sound.
