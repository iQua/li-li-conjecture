# Exact rates for three-step circulant-line networks

[Read the five-page supplement](three-step.pdf) · [LaTeX source](three-step.tex) · [Lean entry points](CirculantLines.lean)

Supplement to [*Small Counterexamples to the Li–Li Conjecture*](https://arxiv.org/abs/2612.32008v1).
The first three pages give the results, the structure of an optimal routing
and the coding proof. Appendix A constructs the path weights and rounds them
to the least possible denominator.

The network $G_m$ has $3m$ vertices and steps $1,m-1,m+1$. The 15-vertex
example in the paper is $G_5$. The 21-vertex member $G_7$ has 48 edges and
15 demands. The [other 21-vertex example](../compact/vertex21/) has 38 edges
and nine demands.

The binary coding supremum is one for every $m\ge 3$. The maximum common
fractional routing rate is one for $m=3,4$. For $m\ge5$ the routing rate and
the least common denominator of optimal path weights are

$$
R_m=\frac{4m^2-9m-1}{4m^2-7m-9},\qquad
C_m=\frac{4m^2-7m-9}{\gcd(27,m-4)}.
$$

The unique minimum is $R_7=22/23$. At $m=7$, a capacity of 23 would require
a nonintegral backward load on a short edge. Capacity 46 suffices, with 44
units delivered to each demand.

## Relation to earlier work

Our research notes dated 15 December 2026 contain an independent derivation
of the three-step family and the routing upper bound for $m\ge5$,
subsequently studied by [Jung](https://doi.org/10.5281/zenodo.25618386).
These notes also contain the uniform coding matrix and the determinant
factorization used in Section 3.

Jung established the unique minimum of the routing upper bound, certified
the exact routing rates for $3\le m\le7$, and verified the fixed ternary
coding rule for $3\le m\le12$.

This supplement gives matching routings for the entire family, determines
the least common denominator of optimal routings, and proves the coding
identity for every $m\ge3$.

## Lean proofs

Run these commands in this directory. The project is independent of the
other Lake projects in this repository and pins Lean and Mathlib to 4.34.1.

```sh
lake exe cache get
lake build
```

The [root module](CirculantLines.lean) prints the axiom dependencies of 30
declarations. They use only subsets of Lean's standard axioms
(`propext`, `Classical.choice` and `Quot.sound`).
The names below are relative to the `CirculantLines` namespace.

| Result | Lean declarations |
| --- | --- |
| Both rates and the correspondence between demands and ports | [`exact_rates`, `port_lengths`, `port_wraps`](CirculantLines/Rates.lean) |
| Fractional optimum and its unique minimum | [`exact_routing`, `unique_minimum`](CirculantLines/Exact.lean) |
| Lemma 2, backward traffic on every edge | [`oriented_iff`, `no_reverse_long`, `reverse_short`](CirculantLines/Reverse.lean) |
| Least denominator and fewer than $12m$ weighted walks at that capacity | [`exact_denominator`, `sparse_minimum_packing`](CirculantLines/Integral.lean) |
| Equivalence with simple paths and the exact routing rate | [`paths_iff_feasible`, `exact_path_routing`](CirculantLines/Paths.lean) |
| Least denominator with and without the path bound | [`sparse_path_denominator`, `exact_path_denominator`](CirculantLines/Paths.lean) |
| Lemma 3 and the ternary rule | [`gate_identity`, `fixed_gate_identity`](CirculantLines/Queue.lean), [`Line.ternary_paired`](CirculantLines/Wiring.lean) |
| Causal binary protocol and rate | [`Line.interleaved`](CirculantLines/Transmission.lean), [`Line.achieved`, `Line.coding_supremum`](CirculantLines/Capacity.lean) |
| Upper bound for arbitrary fixed schedules | [`Line.cut`](CirculantLines/Protocol.lean) |

The [routing model](CirculantLines/Network.lean) uses finite nonnegative
combinations of walks. [Cycle erasure](CirculantLines/Paths.lean) preserves
the demand amounts and cannot increase edge loads or support. Lean proves denominator
necessity by [parity at vertex zero](CirculantLines/Parity.lean). The paper
uses the backward loads on the first two short edges. For the coding proof
the parameter in the `Line` namespace is $s=m-2$. Lean derives the
[scalar recurrence](CirculantLines/Code.lean) directly.

The project also proves [`price_rigidity`](CirculantLines/Rigidity.lean).
Under the hypotheses of [`TightPrice`](CirculantLines/Complementarity.lean),
every tight price is proportional to the one used in Section 2.

## Reproducible examples

With Python 3.9 or later, run the following in this directory. These
checks use only the standard library and work offline.

```sh
python3 -I -S -B -W error examples/check.py
python3 -B examples/flow.py 7 --minimum
python3 -B examples/flow.py --read examples/G8.json --minimum
python3 -B examples/coding.py 7 --strict
```

[`G7.json`](examples/G7.json) contains 81 weighted paths at capacity 46.
For example, `[15, [1, 9, 8, 16]]` sends 15 units from 1 to 16, using the
edge from 9 to 8 backwards. [`G8.json`](examples/G8.json) contains 94 paths
at capacity 191. Each demand receives 183 units.

The checker reconstructs the flows, verifies both witnesses and rejects
two altered copies. It checks routing and coding for $3\le m\le100$ and the
first strictly separating bit schedules for $5\le m\le12$. For $m=7$,
210 batches send 420 bits per demand in 439 rounds.

The [full-opening classification](../../supplements/full-openings/) has
its own paper and exact arithmetic checks.
