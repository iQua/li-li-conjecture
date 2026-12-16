# Verified finite positive direction at treewidth 3

ThreeFansUnit.Bipartite374.width_three_all_fields packages the exact width of
one concrete supply graph with a signed causal code over every field and an
obstruction to routing at that code's finite batch rate. The graph has 374
vertices, 574 simple bipartite unit links, and 120 distinct degree-one terminals.
The code delivers 2,044 symbols for every one of its 60 demands in 2,053
rounds. The shared-edge routing bound charges only the 454 core links and
forces 456 times the routed demand volume to be at most 454 times the capacity
unit. These are exact inequalities.

The same edge list has a kernel-checked connected spherical rotation with
202 faces and 1,148 darts. The standard surface interpretation of that
combinatorial witness supplies geometric planarity; this is not a formal
classification of topological surfaces. The same unit graph attains routing rate 454/456: the package checks 279 paths,
each per-demand sum, and each shared edge budget. The final theorem
`ThreeFansUnit.Bipartite374.planar_positive_with_routing_attainment` combines
these facts on the same data. This package does not claim the treewidth-two converse.

Use Lean 4.35.0, run `sh check.sh`, and set `LEAN_BIN` if needed. Builds use
the standard library and trust level zero. The code contains no native
decision procedure, extra axiom, or admitted proof. The local `Joined.lean` is a metric-only extract of `../../fans/Joined.lean`:
the same edge, demand, and potential tables, with only the needed 27-vertex
metric certificate proved again in independent rows. Unused drawing, code,
and matching fields are empty.
