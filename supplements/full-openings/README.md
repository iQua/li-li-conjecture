# Full openings on at most fifteen sites

[Read the eight-page supplement](full-openings.pdf) · [LaTeX source](full-openings.tex) · [Certificate checker](certificates/check.py)

Supplement to [*Small Counterexamples to the Li–Li Conjecture*](https://arxiv.org/abs/2612.32008v1).
In a **full opening** a single forward pass must recover each independent
input at its prescribed endpoint. The local maps may vary across sites and
may be nonlinear. The multiplicity of each step is constant across sites.

* Through 14 sites, a full opening implies unit fractional routing for
  arbitrary nonnegative integer multiplicities.
* At 15 sites, exactly 1,751 of the 16,383 nonempty sets of distinct
  steps admit a full opening. Of these, 1,735 admit unit routing. The other
  16 consist of $\{1,4,6\}$ and any subset of the four complementary pairs
  $\{d,15-d\}$ for $d\in\{2,3,5,7\}$. The paper gives both rates for every
  exception.

This threshold concerns full recovery in the stated model. The minimum size
of a counterexample with general interactive protocols is a separate question.

## Checking the finite proofs

The proofs use mathematical reductions and exact integer and rational
certificates. They have no Lean formalization here. The separate
[three-step project](../../lean/three-step/) proves the rates for that
family in Lean.

From this directory run Python 3.9 or later. The checker uses only the
standard library, works offline and writes no files.

```sh
python3 -I -S -B -W error certificates/check.py
```

The last line should read `PASS   all full-opening certificates`. The
checker also rejects four deliberately altered copies held in memory.

| Part of the proof | Files and coverage |
| --- | --- |
| Theorem 1, Sections 2.2–2.6 | [`periodic.py`](certificates/periodic.py) enumerates 100 price rays for periods 3 through 14. [`certificates.json`](certificates/certificates.json) covers 72 by orders, 26 by entropy inequalities and two by the stream arguments in the paper. |
| Theorem 2, Sections 3.1–3.3 | [`unit15.py`](certificates/unit15.py) checks all step sets. [`sets.json`](certificates/sets.json) gives 25 orders excluding 14,545 sets and 15 entropy contradictions excluding 87 more. [`covers.json`](certificates/covers.json) supplies 1,735 pattern decompositions. |
| Three distinct steps | [`triples.py`](certificates/triples.py) and [`triples.json`](certificates/triples.json) give a shorter check for all 364 triples. |
| Independent entropy check | [`expanded.py`](certificates/expanded.py) expands the rotations and reflections on labelled sites and wires. It checks all $471+2{,}082+128=2{,}681$ rows. |
| Theorem 2, Section 3.4 | [`matched.py`](certificates/matched.py) checks the [base routing](certificates/base15.json) and [1,429 weighted paths](certificates/matched.json) for 56 representative pairs. Reflection gives all 105 pairs. Superposition yields all 16 rates. |

## Reading a certificate

A pattern decomposition lists the steps, a common denominator and the
patterns with their integer multiplicities. A path in `matched.json` starts
with its multiplicity, followed by its vertices. In `base15.json` the vertex
list is the second element of each pair.

In an entropy row the positive multiplier and the tag are followed by set
masks. Bit $i$ selects site $i$. For example, 18 denotes $\{1,4\}$. In the
nine-site example of Section 2.5, the last submodularity row uses tag `S`
and masks 35, 16 and 64 for $\{0,1,5\}$, $\{4\}$ and $\{6\}$.

| Tag | Inequality |
| --- | --- |
| `C`, `J` | Recovery and shared wires |
| `M`, `m` | Monotonicity of $F$ and $G$ |
| `S`, `s` | Submodularity of $F$ and $G$ |
| `B` | $G(A)-G(A\cap B)\ge0$ |
| `K` | Local recovery at the root |
| `L` | Independent wires, with masks for $A$ and $\{i\}$ |
| `I` | A shared bundle, with masks for $A,\{i\},\{j\}$ and a zero-based index into the tight orders |
