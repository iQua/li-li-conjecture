# Nine coding sites

Lean proofs that coding does not beat fractional routing in undirected multiple-unicast networks with
at most nine coding sites. The coding sites include all endpoints of the messages. The network may
have any number of forwarding nodes, and the two directions of an edge share its capacity. Protocols
have a fixed schedule and may be nonlinear and interactive.

The project is pinned to Lean 4.34.1 and Mathlib v4.34.1.

```
lake exe cache get   # prebuilt Mathlib
lake build           # all proofs; prints the axioms of the main statements
lake env leanchecker -v Entropy NineSites
lake env lean RestrictedExample.lean
```

There is no `sorry`, no `native_decide` and no added axiom. [Audit.lean](NineSites/Audit.lean) prints
only `propext`, `Classical.choice` and `Quot.sound`.

## What is proved

The main statements have the hypothesis

```lean
Topo.Runs data n tab
```

It says that the programs listed below have accepted a list of points `data` and a list of `n` tables.
The programs are written in Lean and Lean proves that they are correct. They are then compiled and run.
This step trusts the Lean compiler and runtime, the reading of the input files and the scripts in
[tools](tools/) that assemble the inputs and check coverage. The recorded outputs are in [runs](runs/).

| Statement | Lean | Hypotheses on runs |
| --- | --- | --- |
| The coding region equals the routing region, for zero error and for vanishing error | `coding_eq_routing_nine` in `Region.lean` | `Runs` |
| The rates of every zero-error protocol are fractionally routable | `no_coding_advantage_nine` in `Complete.lean` | `Runs` |
| The same for rates attained in the limit with vanishing joint error | `vanishing_error_nine` in `Complete.lean` | `Runs` |
| Success bound with the constant two | `success_bound_two`, `success_bound_two_pairs` in `Loss/Strong.lean` | `Runs`, and `ninecharge` accepts all tables |
| The constant two is the least possible | `two_le_of_successBound` in `Loss/Strong.lean` | none |
| Number of components of the skeleton of a polytope without some of its vertices | `Polytope.card_components` in `Polytope.lean` | none |
| The metric polytope on nine sites has 1,056,368 orbits of vertices under permutations and switchings, each listed once, and 91,726,276,684,800 vertices | `list_nine`, `orbits_nine`, `vertices_nine` in `Count9.lean` | `Runs`, `Census` |
| The metric cone on nine sites has 2,550,642,533,560 extreme rays | `extreme_rays_nine` in `Count9.lean` | `Runs`, `Census` |

`SuccessBound C` says the following for every randomized protocol with at most nine coding sites and
joint success probability `p > 0`. For each pair of sites let `R` be the total size of the messages
between them, in both directions. Then all demands are fractionally routable within the same capacities
whose total for each pair is at most `max (R - C * log₂ (1 / p)) 0` and which give no message more than
its own size.

`Polytope.card_components` holds for any bounded polytope of dimension `p ≥ 1` given by finitely many
linear inequalities that are all strict at some point, and for any set of its vertices except the set of
all of them. The number of connected components of the skeleton without these vertices is one more than
the dimension of the reduced homology modulo two, in degree `p - 2`, of the complex of the sets of
inequalities that are tight at a removed vertex.

## The programs

| Field of `Runs` | Program | What it establishes |
| --- | --- | --- |
| `start` | `ninestart` | the first point is a cut, and some point is not in a removed orbit |
| `removed` | `nineremove` | nine orbits can be removed from the graph of extreme rays without disconnecting the rest |
| `visits` | `ninevisit`, `ninequick` | every neighbor of each other point is in the orbit of a listed point |
| `points` | `nineextract` | every positive extreme semimetric in the orbit of a listed point is a copy of a table |
| `tables` | `ninecheck`, `ninegeneral` | every table has a certificate |

`ninecensus` establishes `Census`: no two points are in the same orbit, and the two sums over the list
have the stated values. `ninecharge` checks every certificate again together with its loss. `ninetopo`
checks homology certificates and is not part of the proof.

`Runs.complete` in `Assembly.lean` derives from `Runs` that every positive extreme semimetric on nine
sites is a copy of a certified table. Neither the completeness of the list nor the validity of the hints
for the removals is assumed.

| Recorded output | Content |
| --- | --- |
| [visit.txt](runs/visit.txt) | 1,055,485 points visited with `ninevisit` |
| [hard.txt](runs/hard.txt), [quick.txt](runs/quick.txt) | the 874 longer visits, 181 with `ninevisit` and 693 with `ninequick` |
| [remove.txt](runs/remove.txt) | the removals of eight orbits after the cuts |
| [extract.txt](runs/extract.txt) | the extraction from all 1,056,368 points |
| [certificates.txt](runs/certificates.txt), [charges.txt](runs/charges.txt) | the certificates of all 7,254,925 tables, and their losses |
| [census.txt](runs/census.txt) | the census of the list |
| [leanchecker.txt](runs/leanchecker.txt) | the 116 modules replayed by the kernel with `leanchecker` |
| [sha256.txt](runs/sha256.txt) | digests of the input files and of the programs used |

No check failed. The proofs do not need the input files of the programs. To repeat the runs, get them as
follows.

| File | Content | Source |
| --- | --- | --- |
| `augmented.txt` | the list of 1,056,368 points | [make_points.py](tools/make_points.py), from [Orbits.zip](https://www.cas.mcmaster.ca/~deza/Orbits.zip) on the [page of A. Deza](https://www.cas.mcmaster.ca/~deza/metric.html) |
| `prices.bin` | 7,254,923 tables of 36 bytes each | [release](https://github.com/iQua/li-li-conjecture/releases/tag/nine-sites-inputs) |
| `removal/` | hints for the removals | `removal.tar.gz` in the same release |
| `metric9/` | the certificates | `metric9.tar` in the same release |

```
curl -LO https://www.cas.mcmaster.ca/~deza/Orbits.zip
python3 tools/make_points.py Orbits.zip augmented.txt
base=https://github.com/iQua/li-li-conjecture/releases/download/nine-sites-inputs
for f in prices.bin removal.tar.gz metric9.tar; do curl -LO $base/$f; done
tar xzf removal.tar.gz && tar xf metric9.tar
```

The digests of `augmented.txt`, `prices.bin` and the files in `removal/` are in [sha256.txt](runs/sha256.txt).

To build the programs, run

```
lake build ninestart ninevisit ninequick nineremove nineextract ninecheck ninegeneral ninecensus ninecharge
```

The scripts `run_completeness.sh`, `run_certificates.sh`, `run_census.sh` and `run_charges.sh` in
[tools](tools/) run them. Each script describes its arguments in its first lines.

## Where to find the steps of the proof

| Step | Lean |
| --- | --- |
| Protocols with a fixed schedule, entropy of uniform messages | `Protocol.lean`, `Values.lean`, `Entropy/` |
| Flow dual, forwarding nodes | `routing_of_price` in `Main.lean` |
| Extreme semimetrics, merging of sites at distance zero | `priceIneq_of_extreme`, `exists_quotient` in `Extreme.lean` |
| Primitive and maximal pairs | `priceOK_of_reduced` in `Reduce.lean` |
| Residual entropy: splitting over components, prefix identity | `Protocol.G_split`, `Protocol.prefix_identity` in `Residual.lean` |
| Signed cuts | `signed_price`, `priceOK_of_signed` |
| Exact test of a signed certificate by a transport | `Checker.checkWith`, `Checker.check_sound` |
| General certificates, averaged over the symmetries of the metric | `Checker.checkGeneral`, `Checker.checkGeneral_sound` |
| Local obstruction | `obstruction` in `Obstruction.lean` |
| The extreme rays that are not cuts are connected | `Met.conn_cuts` in `Noncut.lean` |
| Connectivity from vanishing homology, for pointed cones | `Sep.separation` in `Separation.lean` |
| Removal of an orbit | `RankRule.lean`, `Topo.remove_orbit` in `OrbitStep.lean` |
| Enumeration of neighbors | `InsertionSound.lean`, `TraverseSound.lean`, `WallSound.lean`, `SwiftSound.lean`, `VisitSound.lean` |
| Extraction of the extreme metrics | `Topo.extract` in `ExtractSound.lean` |
| Extension of a metric on fewer sites to nine sites | `extend_to_nine`, `four_positions` in `Extension.lean` |
| Counting vertices and rays by orbits | `CensusOrbit.lean`, `CensusSound.lean` |
| Loss of a certificate | `Loss/SharpSigned.lean`, `Loss/SharpGeneral.lean`, `Loss/ChargeChecker.lean` |

In the Lean model the network is a simple graph. A symbol travels from one coding site to another along a
prescribed walk, and its cost is charged to every edge of the walk. A message with equal source and
destination is allowed and costs nothing, so private uniform randomness is covered.

[RestrictedExample.lean](RestrictedExample.lean) is a separate example, checked by the kernel on explicit
data. It gives a certificate whose ratio of loss to total distance of the maximal pairs rises from 5/3 to
two when one site is deleted.

## Words used in the Lean files

| Word | Meaning |
| --- | --- |
| site | coding node; also a point of a semimetric |
| request | message, as an ordered pair of sites |
| budget | capacity |
| price | semimetric used as a weight on the edges |
| point (of the list) | representative of an orbit of vertices of the metric polytope |
| table | integral metric on nine sites |
| row | inequality |
| charge | loss of a certificate |
| marked, removed | taken out of the skeleton |
