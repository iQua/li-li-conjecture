# Two degree-three counterexamples to the Li–Li conjecture

Both networks are simple, connected and undirected. Every session has its
own source and sink, both leaves. All other vertices have degree three.
Each edge carries at most one bit per round, shared between the two
directions.

| Vertices | Edges | Sessions | Leaves | Bits per session | Rounds | Optimal fractional routing rate |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| [142](Subcubic142Data.lean) | 191 | 11 | 22 | 3,242 | 3,362 | 27/28 |
| [344](Subcubic344Data.lean) | 472 | 22 | 44 | 1,621 | 1,681 | 27/28 |

Both finite codes achieve $1621/1681 > 27/28$. The smaller graph sends
a pair of bits over each edge in two successive rounds. The larger graph
gives the two coordinates separate edges and separate sessions, so each
local operation acts on single bits. Neither vertex count is claimed to
be minimal.

## Verify the results

From this directory, run the following command with Lean 4.19.0.

```sh
bash check-kernel.sh
```

The script builds from source in a temporary directory at trust level zero.
Only Lean and its standard library are needed. The two theorems in
[SubcubicKernel.lean](SubcubicKernel.lean) are
`Subcubic.strict_binary_coding_over_routing_142` and
`Subcubic.strict_binary_coding_over_routing_344`. The script prints the
axioms of each theorem. Neither proof uses native evaluation.

For a short executable description of the graphs, see [verify.py](verify.py).
These optional commands use only the Python 3.9+ standard library.

```sh
python3 -B verify.py           # Build both graphs and check the codes and routings
python3 -B verify.py --export  # Also write network142.json and network344.json
python3 -B generate.py         # Compare the generated Lean tables with the files here
```

The JSON files list the sessions, edges, vertex frame offsets and weighted
paths. An edge record gives the sender, receiver, price and a row-major
matrix applied by the receiver. The sender and receiver specify the coding
direction. A routing path can use the edge in either direction.
`python3 -B generate.py --write` regenerates both Lean data files.
The kernel proofs check the data directly and do not run Python.

## The 142-vertex graph

Start with the [15-site network](../vertex15/) from
[*Small Counterexamples to the Li–Li Conjecture: Fifteen Vertices and Six Terminals*](https://arxiv.org/abs/2612.32008v1).
Each site has three input ports and three output ports, indexed by steps
1, 4 and 6. At site $v$, an output of step $d$ connects to the corresponding
input at $v+d$ when $v+d<15$. Otherwise, attach a new source leaf to the
input at $v+d-15$ and a new sink leaf to the output at $v$. These two
leaves form one demand.

Replace every site by two four-cycles joined by the edge $DE$.

```text
        Z ----- A       R ----- C
        |       |       |       |
        B ----- D ----- E ----- S
```

The input ports for steps 1, 6 and 4 are $A,B,C$, respectively.
The corresponding output ports are $R,S,Z$. The graph has
$15\cdot 8+22=142$ vertices and
$15\cdot 9+34+22=191$ edges.

Write $a,b,c$ for the input pairs at $A,B,C$. Set $W(x,y)=(y,-x-y)$.
Vertex $D$ computes $q=a-b$ and passes it to $E$. The three outputs are

```math
R=q+Wc,\qquad S=c-q,\qquad Z=-W^2a-b.
```

The resulting integer linear map from the 22 source coordinates to the
22 sink coordinates is the identity. Reducing the local sums modulo two
gives a binary XOR code.

## The 344-vertex graph

Split each vertex, including each terminal, into two vertices, one per
coordinate. On an edge that carries the identity or its negative, each
coordinate travels along its own edge. Two edges per site mix coordinates,
$AZ$ and $CR$. Each requires two extra vertices.

For example, on $CR$ one new vertex receives $y$ and sends it both to the
first output and to the other new vertex. That vertex combines it with
$x$ to give the second output $-x-y$. On $AZ$, the first new vertex
passes $x$ to the second output and to the other new vertex, which adds
$y$ for the first output. Negating the second output gives
$-W^2(x,y)=(x+y,-x)$. Each replacement uses five edges
in place of two. This gives $2\cdot 142+2\cdot 30=344$ vertices and
$2\cdot 191+3\cdot 30=472$ edges.

## Why the rates differ

**Coding.** In both graphs the longest directed path has 61 edges. Let
$h(v)$ be the length of a longest path from a source to $v$. Vertex $v$
sends block $b$ in frame $b+h(v)$, with frames numbered from zero. Every
input arrives before it is needed. The last transmission for block $b$
occurs in frame $b+60$, so $B$ blocks take $B+60$ frames. With $B=1621$,
the strict comparison follows from $28\cdot 1621-27\cdot 1681=1$.
As $B$ grows, the rate approaches one, the upper bound given by the
single edge at each source.

**Routing upper bound.** Charge one unit for each step of size 1, two for
each step of size 4 or 6, and zero for the remaining edges. The prices
sum to 54 in the smaller graph. Ten demands have displacement 9 or 11.
At cost at most four, a walk can move farther than eight sites only by
taking two long steps, which give an even displacement. Each of these
ten demands therefore costs at least five. The remaining demand has
displacement 14, beyond the maximum of 13 at cost five. Thus a common
rate $r$ requires $56r \le 54$. Splitting the coordinates
doubles both totals. The [Lean proof](SubcubicUpper.lean) uses the triangle
inequality on the 15 sites and works for arbitrary nonnegative path weights
through the [finite-sum interface](../terminal6/SixAmounts.lean).

**Matching routing.** Each data file ends with a list of weighted paths
in units of $1/56$. The 73 paths in the smaller graph avoid $AZ$ and $CR$,
so each lifts to two paths in the larger graph. The
[packing check](SubcubicPacking.lean) gives every session 54 units and
charges at most 56 units to any one physical edge, counting traversals
in both directions. This attains the upper bound in both graphs.
