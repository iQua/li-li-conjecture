# Lean proofs for "Undirected Planar Networks That Need Coding"

Lean 4.35.0 with Mathlib v4.35.0. To build:

```
lake exe cache get   # prebuilt Mathlib
lake build
```

[Main.lean](PlanarGap/Main.lean) and [Optimal.lean](PlanarGap/Optimal.lean) state the main
results and print their axioms. Only `propext`,
`Classical.choice` and `Quot.sound` are used. There is no `sorry` and no `native_decide`.

| Paper | Lean (in the `PlanarGap` namespace) |
| --- | --- |
| Network, capacities, Table I | `net_fans`, `sess_pairs`, `net_basic` in `Network.lean` |
| Lemma 1 | `lemma1`, and `planar` in `Planar.lean` |
| Theorem 1 | `theorem1` |
| Theorem 2 | `theorem3` |
| Theorem 3 | `theorem4` |
| Section VI, minimum over edge lengths | `Paper.duality`, `Paper.tight_iff_optimal` |
| Theorem 4 | `Paper.theorem4` in `Optimal.lean` |
| Corollary 1 | `Paper.corollary1` in `Optimal.lean` |
| Section VI, minimizing lengths on the network | `Paper.optimal_interval`, `interval` |
| Section VII, minimizing lengths below the critical fraction | `Paper.optimal_below_critical`, `below_critical` |
| Formula (1), any number `m` of fans | `more_fans` |
| Largest ratio 200/199 for `m = 4` | `best_fans` |
| Remark in Section V (27 vertices, 50 edges) | `fewer_vertices` |

The original names `theorem2a`, `theorem2b`, `theorem3` and `theorem4` keep the numbering
of an earlier draft. The first two remain available in the language of tight inequalities.

## Optimal lengths and cost savings

For positive capacities and demands and connected terminal pairs with distinct endpoints,
`Paper.duality` proves the distance formula, including attainment and positivity of the
denominator. By `Paper.tight_iff_optimal`, a tight inequality consists of a minimizing length
assignment and the shortest-path distances it induces.

`Paper.theorem4` uses a single protocol for all minimizers, allowing zero payload for some
sessions. In `Paper.corollary1`, the finite sets are chosen before capacities and demands.
When both rates agree, one listed minimizer rules out cost savings by every protocol over
every finite alphabet of size at least two. The proof is existential.

## Supplement to the traffic experiment

For 0 < θ < 1 the 72 ordered pairs all have positive demand. Write D for the unit-length
distance inequality and K₁ and K₂ for the two fan cuts. In addition to the paper's results,
[Transition.lean](PlanarGap/Transition.lean) proves the following characterization.

| Fraction exchanged | Generators of the tight routing inequalities |
| --- | --- |
| 0 < θ < 634/681 | D |
| θ = 634/681 | D, K₁, K₂ |
| 634/681 < θ < 1 | K₁, K₂ |

In each row every nonzero nonnegative combination is tight, and every tight inequality
has a unique such representation. See `PlanarGap.Critical.transition_iff` and
`PlanarGap.Critical.unique_weights`. The endpoints have zero demands on some pairs.

[Critical.lean](PlanarGap/Critical.lean) uses a routing with 143 distinct positive paths at the
breakpoint. The path equalities determine every edge length from the lengths of OZ, U₁O and
U₂O. One path for each session then determines the corresponding demand coefficient. The
alternative paths Bᵢ Vᵢ O Uᵢ for i = 1, 2 show that both cut coefficients are nonnegative.

For θ ≥ 634/681 the routing rate is 39/(28 + 12θ). Multiplying the slack of a valid routing
inequality by 28 + 12θ gives an affine, nonnegative function of θ. If it vanishes at an
interior point of this interval, it also vanishes at the breakpoint. Substituting the
breakpoint decomposition reduces this function to 2724(θ − 634/681) times the coefficient
of D. This explains the third row.

## What the definitions say

* `Model.lean`: graphs, simple paths, fractional routing (finite lists of paths with real amounts),
  and codes. A code has a fixed schedule. Every transmitted symbol is an arbitrary function of what
  its sender knows, over an arbitrary finite alphabet, and every destination decodes without error.
  `CodeRate` counts transmissions in total. `Gain` means that some code beats every routing.
* `Rounds.lean`: codes that run for `T` rounds with at most `c e` symbols on the edge `e` in each
  round. For integral capacities, `RoundRate.codeRate` and `roundRate_of_codeRate` show that both
  notions of rate have the same supremum, and `gain_rounds` that they give the same gains. `LinRate`
  is the version for linear codes over a field.
* `Tight.lean`: valid and tight inequalities, protocols that improve them, and protocols combined with
  paths (`Beats`).
* `Planar.lean`: a plane drawing with straight edges. Edges meet only in common ends.
* `Fans.lean`: the network with `m` fans, its capacities and its sessions. The two sides of a fan are
  numbered by `false` and `true`, so `A false` is `A` and `A true` is `B`. For `m = 3`, `fans_three`
  shows that this is the 29-vertex network with the same capacities and sessions.

## Details of the formalization

* For real capacities, `CodeRate` compares the number of transmissions with `T * C e` directly. Section II describes
  how this count relates to rational approximation and frame scheduling. Theorem 1, Theorem 3 and the version with 27
  vertices have integral capacities and are also stated for codes in rounds.
* Planarity is proved with other coordinates than those of Fig. 1.
* The routings are explicit lists of paths with rational amounts, which Lean checks. Lemma 3 of the
  paper (completion of bypasses) is not formalized, because it is not needed then. For `m` fans, the
  traffic that does not use bypasses is spread over the edges of each far vertex in fixed proportions
  (`complete` in `FanFlow.lean`), and the bypasses from `A'` are shared equally by all other fans.
* Lemma 2 (what the hub can compute) is contained in the certificates of the code in `Data.lean`.
* Lemma 4 appears as `separate`, and its two uses as `beats_or` and `gain_or`.
* The code is checked with integer coefficients, so it works over every abelian group. For `m` fans it is
  a linear code over an arbitrary field.

`Data.lean` is written by `scripts/gen.py` (needs numpy and scipy; run `python3 scripts/gen.py PlanarGap/Data.lean`). Lean checks every certificate independently, including the edge identities in criticalT.

| File | Content |
| --- | --- |
| `Bounds`, `Compose`, `Mix`, `Flow` | cut bound for codes, weighted distance bound, combining codes with paths, best routing rate is attained |
| `Separate`, `Tight`, `Optimal` | separation, optimal lengths, Theorem 4 and Corollary 1 |
| `Linear`, `Network`, `Planar` | codes with integer coefficients, the 29-vertex network, its drawing |
| `Combine`, `Curve`, `Capacity` | routing tables, time sharing, Theorems 1 and 2 |
| `Traffic`, `Slack`, `Merged` | Theorem 3, tight inequalities on the network, the 27-vertex version |
| `Critical`, `Transition` | Supplementary characterization of all tight inequalities for 0 < θ < 1 |
| `Fans`, `FanBounds`, `FanCode`, `FanRates` | `m` fans: the network, upper bounds, the code, its rates |
| `FanRoute`, `FanFlow`, `FanPlanar`, `FanThree` | `m` fans: the best routing, a plane drawing, the case `m = 3` |
