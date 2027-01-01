# Nine coding sites, with the computations inside Lean

The theorems of [nine-sites](../nine-sites/) without the hypothesis on program runs. In that directory the
main statements assume `Topo.Runs data n tab`: programs written in Lean have accepted a list of points and a
list of tables. Here Lean evaluates the same checks itself, on input files that it reads as string literals.
The theorems below have no hypothesis about a computation.

This directory uses `native_decide`. It is a separate development on top of `nine-sites`, which contains no
`native_decide`.

The project is pinned to Lean 4.34.1 and uses the Mathlib v4.34.1 of `nine-sites`.

## What is proved

| Statement | Lean | Decisions |
| --- | --- | --- |
| The rates of every zero-error protocol with at most nine coding sites are fractionally routable | `no_coding_advantage_nine` in [CompleteNine.lean](proofs/CompleteNine.lean) | 14 |
| The same for rates attained in the limit with vanishing joint error | `vanishing_error_nine` in [CompleteNine.lean](proofs/CompleteNine.lean) | 14 |
| The coding region equals the routing region, for zero error and for vanishing error | `coding_eq_routing_nine` in [CompleteSharp.lean](proofs/CompleteSharp.lean) | 14 |
| Success bound with the constant two | `success_bound_two`, `success_bound_two_pairs` in [CompleteSharp.lean](proofs/CompleteSharp.lean) | 14 |
| `SuccessBound C` holds if and only if `2 ≤ C` | `successBound_iff` in [CompleteSharp.lean](proofs/CompleteSharp.lean) | 14 |
| The metric polytope on nine sites has 1,056,368 orbits of vertices under permutations and switchings, each listed once, and 91,726,276,684,800 vertices | `list_nine`, `orbits_nine`, `vertices_nine` in [CompleteCount.lean](proofs/CompleteCount.lean) | 8 |
| The metric cone on nine sites has 2,550,642,533,560 extreme rays | `extreme_rays_nine` in [CompleteCount.lean](proofs/CompleteCount.lean) | 8 |

The coding sites include all endpoints of the messages. The network may have any number of forwarding nodes.
`SuccessBound` and the model are described in the [README of nine-sites](../nine-sites/README.md).

## What is trusted

Each decision is a statement `f input = true`, where `f` is a Boolean function written in Lean and `input` is
a literal. `native_decide` compiles `f`, runs it, and adds an axiom with this statement. Lean names each of
these axioms after the theorem that uses it, and `#print axioms` lists them. Apart from them the theorems use
only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`.

The axioms are true if the Lean compiler, the C compiler, the Lean runtime and the machine evaluate `f`
correctly. The kernel does not check this, and `leanchecker` accepts the axioms as they are. The kernel does
check that the functions are correct, that is, what a successful decision implies.

The scripts and the origin of the input files are not trusted. A wrong certificate or a wrong list could only
make a decision fail.

## The decisions

| Module in [checks](checks/) | What it establishes |
| --- | --- |
| `ProofBind` | the list has 1,056,368 points, and the last point, its nine neighbors and the last two tables are the ones treated explicitly in the proofs |
| `ProofRemove` | nine orbits can be removed from the graph of extreme rays without disconnecting the rest |
| `ProofOrdinary` | every neighbor of each of 1,055,485 points is in the orbit of a listed point |
| `ProofQuick`, `ProofHeavy`, `Proof189`, `Proof226` | the same for the other 874 points: 810, 62, and the points 189 and 226 |
| `ProofExtract` | every positive extreme semimetric in the orbit of a listed point is a copy of a table |
| `ProofPay0` to `ProofPay5` | each of the first 7,254,923 tables has a certificate |
| `ProofSharp0` to `ProofSharp5` | each of these tables has a certificate whose loss is small enough for the constant two |
| `ProofCount` | no two points are in the same orbit, and the sums over the list that give the numbers of vertices and rays |

The kernel checks the certificates of the last two tables, and that the blocks of points and tables leave no
gap.

`CompleteNine` uses all decisions except `ProofCount` and the six `ProofSharp`. `CompleteSharp` uses
`ProofSharp` in place of `ProofPay`. `CompleteCount` uses `ProofBind`, `ProofRemove`, the five modules with
the visits and `ProofCount`.

## How the parts fit

| Part | Content |
| --- | --- |
| [checks](checks/) | the Boolean functions, readers for the input files, and the 21 decisions |
| [proofs](proofs/) | the functions are correct, and the theorems follow from the decisions |
| [scripts](scripts/) | packing of the input files, evaluation of the decisions, linking, audit of the axioms |
| [runs](runs/) | digests of the packed input files, printed axioms, output of `leanchecker` |

The functions in `checks` import only modules of `nine-sites` that do not use Mathlib. They are compiled to
machine code before the decisions are evaluated. The visits use the enumeration of `nine-sites` with a
different schedule.

| Step | Lean |
| --- | --- |
| Enumeration in parallel batches, proved to cover all neighbors | `Frontier.lean`, `Nested.lean`; `FrontSound.lean`, `NestedSound.lean` |
| Filter for the minimal image under the symmetries, proved equal to the plain search | `MaskFilter.lean`, `ParallelMasks.lean` |
| The last point of the list and its neighbors, without a visit | `SupplementRay.lean`, `Endpoints.lean`, `Actual.lean`, `Fan.lean`, `Closure.lean` |
| Extraction at the last point, and the certificates of the last two tables | `SupplementPoint.lean`, `SupplementCuts.lean`, `Supplement.lean` |
| Some point is not in a removed orbit | `Seed.lean` |
| Completeness of the list and of the tables from the decisions | `Mixed.lean`, `Joined.lean`, `PricesLink.lean` |
| The same for the loss and for the numbers of vertices and rays | `SharpLink.lean`, `SharpBridge.lean`; `CountSound.lean`, `CountCover.lean`, `CountFromCover.lean` |

## Input files

The input files are not in this repository. They are the files that the scripts in
[nine-sites/tools](../nine-sites/tools/) take.

| File | Content | SHA-256 |
| --- | --- | --- |
| `augmented.txt` | the 1,056,368 orbits: the 1,056,367 rows of a [public table](https://www.cas.mcmaster.ca/~deza/metric.html) and one more | `03e55e4893e1c9edcc1d688f968d8d5662d502747fd7cb55de3faa32b28431a2` |
| `prices.bin` | 7,254,923 tables of 36 bytes each | `f77b1252ed7b457bc908ea47f909e79bb8fc7dca1917022d3e0c7d44b1187b9e` |
| `removal/rm*.out` | hints for the removals, eight files | in [nine-sites/runs/sha256.txt](../nine-sites/runs/sha256.txt) |
| `metric9/weights`, `metric9/extensions/added.json` | the certificates | through the packed files |

[pack.py](scripts/pack.py) turns them into 18 printable files in `checks/inputs`, 1.4 GB in all, and compares
their digests with [runs/inputs.sha256](runs/inputs.sha256).

## Build

```
(cd ../nine-sites && lake exe cache get && lake build)
python3 scripts/pack.py augmented.txt removal prices.bin metric9
scripts/decide.sh        # the 21 decisions
scripts/link.sh          # the theorems, their axioms, leanchecker
```

`decide.sh` needs about 90 hours of processor time in all. `Proof189` and `ProofHeavy` take most of it,
followed by `ProofRemove`, `ProofQuick`, `ProofOrdinary` and `Proof226`. The other 15 take about two hours
together. Each decision runs in parallel. `decide.sh -j 8` limits the number of threads, and
`decide.sh ProofCount` evaluates one decision. The decisions are independent of each other, so they can be
evaluated on different machines and the files `.lake/build/lib/lean/Proof*.olean` collected before
`link.sh`. This is safe only for machines that are trusted.

`link.sh` takes about an hour on one core. Its steps were run on a machine with 64 GB of memory; `leanchecker` maps
the files of all decisions, 7 GB, more than once. Most of the time goes into `SupplementCuts.lean`, where the
kernel checks the extraction at the last point, first when the file is compiled and again in `leanchecker`. At
the end `link.sh` runs [audit.sh](scripts/audit.sh), which stops if the axioms of a theorem are not exactly
those of the decisions named above. Its outputs are in [runs/axioms.txt](runs/axioms.txt) and
[runs/kernel.txt](runs/kernel.txt).
