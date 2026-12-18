"""Checks of the six-terminal instance: three unicast sessions on 24 vertices.

Python 3.9 or later, run with assertions enabled. The LP check at the end
needs numpy and scipy and is skipped when they are missing.

gates() is the complete code: every stream variable with its location and
its linear relation. A location "u" is a value kept at vertex u, and "u v"
is a stream sent from u to v on one unit of capacity. Coefficient tuples
(u, a, b) mean D^a (1+D)^b times u over GF(2), where D is the delay written
tau in the paper.

Each bit position in a mask is one input-coordinate impulse.
"""

from collections import Counter
from math import inf


def edge(u, v):
    return tuple(sorted((u, v)))


def site(x, prime):
    return x if x in "ohST" or not prime else x + "'"


def edges(word, prime):
    return [edge(site(x, prime), site(y, prime)) for x, y in zip(word, word[1:])]


def check_supply():
    caps, prices = Counter(), {}
    rows = (
        "39axco 12azco 12azso", "24axbyh 18axcyh 6azbyh 6azsyh 30azgqh 15azsqh",
        "1azgqS 1axT", "3ibxco 6igqso 24ibzco 6ibzso 18igyso 6igyco",
        "33igqh 48ibyh 18igyh", "1igqS 1ibxT",
        "2xbigq 2xazgq 6xbyhq", "45xbzgq 3xbzsq 6xczgq 18xcysq",
    )
    loads = Counter()
    for prime in (False, True):
        base = edges("xbigqsocx", prime)
        for x in "zy":
            for y in "bgsc":
                base += edges(x + y, prime)
        base += edges("xaz", prime) + edges("qhy", prime)
        assert len(set(base)) == len(base) == 20
        caps.update(base)
        for word in ("az", "yh", "ibyh", "igqh", "axco", "qgzbx"):
            caps.update(edges(word, prime))
        for word in ("Sq", "xT"):
            e, = edges(word, prime)
            caps[e] = 2
            prices[e] = 1 if word == "Sq" else 2
        amount = Counter()
        for row in rows:
            for term in row.split():
                word = term.lstrip("0123456789")
                w = int(term[:-len(word)])
                amount[word[0] + word[-1]] += w
                for e in edges(word, prime):
                    loads[e] += w
        assert amount == {"ao": 63, "ah": 99, "aS": 1, "aT": 1,
                          "io": 63, "ih": 99, "iS": 1, "iT": 1, "xq": 82}
        for word in ("Sq", "xT"):
            e, = edges(word, prime)
            loads[e] += amount["xq"]
    assert loads == {e: 42 * k for e, k in caps.items()}
    vertices = {u for e in caps for u in e}
    assert len(vertices) == 24 and len(caps) == 44 and max(caps.values()) == 3
    assert sum(c * prices.get(e, 1) for e, c in caps.items()) == 82
    dist = {(u, v): 0 if u == v else inf for u in vertices for v in vertices}
    for u, v in caps:
        dist[u, v] = dist[v, u] = prices.get((u, v), 1)
    for k in vertices:
        for u in vertices:
            for v in vertices:
                dist[u, v] = min(dist[u, v], dist[u, k] + dist[k, v])
    assert dist["i", "a'"] == dist["a", "i'"] == dist["S", "T"] == 7
    assert sum(c for e, c in caps.items() if "S" in e) == 4
    assert all(edge(a, b) in caps for a in "yzq" for b in "gsc" if a + b != "qc")
    chain = ("q", "h", "q'", "s'", "o", "c")
    assert all(edge(a, b) in caps for a, b in zip(chain, chain[1:]))
    return caps


def gates():
    loc, eq, count, inputs, outputs = {}, {}, Counter(), {}, {}

    def gate(v, where, *args):
        assert v not in loc and args
        loc[v] = where.split()
        assert len(loc[v]) in (1, 2)
        if len(loc[v]) == 2:
            count[edge(*loc[v])] += 1
        eq[v] = [a if isinstance(a, tuple) else (a, 0, 0) for a in args]
        return v

    def forward(u, extra):
        for x in extra.split():
            v = u + "."
            gate(v, loc[u][-1] + " " + x, u)
            u = v
        return u

    def start(name, path):
        site, *rest = path.split()
        u = "in_" + name
        inputs[u] = len(inputs)
        loc[u] = [site]
        return forward(u, " ".join(rest))

    def finish(name, u, path=""):
        outputs["in_" + name] = forward(u, path)

    # The same i-to-a', a-to-i', S-to-T order as the twelve-row table.
    V = start("V", "i")
    w = start("w", "i")
    t1r = start("t1r", "i b y h y'")
    t2r = start("t2r", "i g q h")
    p = start("p", "a")
    wr = start("wr", "a x c o")
    t1 = start("t1", "a")
    t2 = start("t2", "a z")
    d = start("d", "S q")
    dr = start("dr", "S q'")
    finish("raw", start("raw", "S q g z b x T"))
    finish("rawr", start("rawr", "S q' g' z' b' x' T"))

    # Left half, with d reversed. F is the only feedback variable.
    gate("e", "i b", w, (V, 1, 0))
    gate("g", "i g", V, "e")
    gate("AX1", "a x", t1, p)
    gate("AZ1", "a z", (p, -1, 1), (t1, -1, 0))
    gate("BZ1", "z b", "F", "AZ1")
    gate("ZC1", "z c", "AZ1", ("BZ1", 1, 0))
    gate("XB1", "b x", ("BZ1", 1, 0), ("e", 1, 0))
    gate("BY1", "b y", "e", "XB1")
    finish("d", gate("out_d", "x", "XB1", "AX1"), "T")
    gate("XC1", "x c", "AX1", ("XB1", 1, 0))
    gate("P", "c o", "ZC1", ("XC1", -1, 0))
    gate("CY1", "c y", "P", "XC1")
    gate("H", "y", "CY1", ("BY1", 0, 1))
    finish("t1", gate("out_t1", "y", "CY1", ("BY1", 1, 0)), "h y' b' i'")
    gate("AX2", "z g", t2, "F")
    gate("XB2", "g y", ("g", -1, 1), "AX2")
    gate("XC2", "g q", "AX2", ("XB2", 1, 0))
    gate("BY2", "y h", ("H", -1, 0), "XB2")
    gate("BZ2", "y s", ("H", -1, 0), ("XB2", 1, 0))
    gate("ZC2", "q s", (d, -1, 1), ("XC2", 1, 0))
    gate("CY2", "q h", (d, -1, 1), "XC2")
    gate("AZ2", "s z", "ZC2", ("BZ2", 1, 0))
    gate("F", "z", ("AZ2", 0, -1), (t2, 1, -1))
    gate("k", "s o", ("AZ2", 1, -1), ("BZ2", 1, -1))
    gate("J", "h", ("CY2", 1, -1), ("BY2", 1, 0))
    finish("t2", gate("out_t2", "h", "CY2", ("BY2", 1, 0)), "q' g' i'")
    finish("w", gate("out_w", "o", "P", "k"), "c' x' a'")
    gate("ell", "o", "P", ("out_w", 1, 0))

    # Right half, inverse at L'=1/D. Its two contact inputs are local.
    gate("Pr", "o c'", ("ell", -2, 0), (wr, -1, 0))
    gate("kr", "o s'", "Pr", wr)
    gate("BY2r", "h y'", ("J", 0, 1), t2r)
    gate("CY2r", "h q'", t2r, ("BY2r", -1, 0))
    gate("XC2r", "q' g'", "CY2r", (dr, 0, 1))
    gate("ZC2r", "q' s'", (dr, 0, 1), ("XC2r", -1, 0))
    gate("BZ2r", "s' y'", ("ZC2r", 1, -1), ("kr", 1, 0))
    gate("AZ2r", "s' z'", ("kr", 0, 1), "BZ2r")
    gate("XB2r", "y' g'", ("BZ2r", 1, -1), ("BY2r", 1, -1))
    gate("Hr", "y'", ("BY2r", -1, 0), ("XB2r", -1, 0))
    gate("AX2r", "g' z'", "XC2r", ("XB2r", -1, 0))
    gate("gr", "g' i'", ("XB2r", 0, -1), ("AX2r", 0, -1))
    gate("Fr", "z'", "AZ2r", ("AX2r", -1, 0))
    finish("t2r", gate("out_t2r", "z'", "AX2r", "Fr"), "a'")
    gate("BY1r", "y' b'", "Hr", t1r)
    gate("CY1r", "y' c'", t1r, ("BY1r", -1, 0))
    gate("XC1r", "c' x'", "CY1r", "Pr")
    gate("ZC1r", "c' z'", "Pr", ("XC1r", 1, 0))
    gate("BZ1r", "z' b'", ("ZC1r", 1, -1), ("Fr", 1, -1))
    gate("AZ1r", "z' a'", "Fr", "BZ1r")
    gate("XB1r", "b' x'", ("BY1r", 0, -1), ("BZ1r", 0, -1))
    gate("er", "b' i'", "BY1r", "XB1r")
    gate("AX1r", "x' a'", "XC1r", ("XB1r", -1, 0))
    finish("dr", gate("out_dr", "x'", "XB1r", "AX1r"), "T")
    finish("V", gate("out_V", "a'", "AZ1r", ("AX1r", 1, 0)))
    finish("t1r", gate("out_t1r", "a'", "AX1r", "out_V"))
    finish("p", gate("out_p", "i'", "er", "gr"))
    finish("wr", gate("out_wr", "i'", ("er", -1, 1), ("gr", -1, 0)))

    assert len(inputs) == len(outputs) == 12 and inputs.keys() == outputs.keys()
    for i, v in enumerate(inputs):
        assert (loc[v][0], loc[outputs[v]][-1]) == (
            ("i", "a'"), ("a", "i'"), ("S", "T"))[i // 4]
    for v, terms in eq.items():
        for u, a, b in terms:
            assert loc[v][0] in loc[u] and b in (-1, 0, 1)
    assert count == check_supply()
    return inputs, outputs, eq


def check_delay(inputs, outputs, eq):
    M = 9
    R = {v: 0 for v in [*inputs, *eq]}
    for _ in range(len(R)):
        for v, terms in eq.items():
            for u, a, b in terms:
                R[v] = max(R[v], R[u] + 1 - M * a)
    taps = [(v, u, M * a + R[v] - R[u], b)
            for v in eq for u, a, b in eq[v]]
    assert all(k >= 1 for v, u, k, b in taps)
    assert all(R[u] == 0 for u in inputs)
    B = max(R[v] for v in outputs.values())
    assert len(R) == 106 and len(taps) == 150
    delays = [R[outputs[u]] for u in inputs]
    assert delays == [44, 20, 46, 44, 37, 46, 18, 24, 12, 47, 6, 6]
    # Each tap needs at most k delay bits and, if b is nonzero, M more
    # for (1+z^M) or its inverse. The time-invariant state dimension is
    # at most U per input. A run of U zero outputs after the last desired
    # impulse therefore certifies the infinite tail by Cayley-Hamilton.
    U = sum(k + M * abs(b) for v, u, k, b in taps)
    assert U == 875
    length = 1 + B + U
    bits = {v: [0] * length for v in R}
    inv = {u: [0] * length for v, u, k, b in taps if b == -1}
    for u, i in inputs.items():
        bits[u][0] = 1 << i
    for t in range(length):
        for v, u, k, b in taps:
            j = t - k
            if j >= 0:
                bits[v][t] ^= inv[u][j] if b == -1 else bits[u][j]
                if b == 1 and j >= M:
                    bits[v][t] ^= bits[u][j - M]
        for u in inv:
            inv[u][t] = bits[u][t] ^ (inv[u][t - M] if t >= M else 0)
        for u, v in outputs.items():
            expected = 1 << inputs[u] if t == R[v] else 0
            assert bits[v][t] == expected, (t, u, v, bits[v][t], expected)
    N = 42 * B
    assert 4 * N * 21 > 82 * (N + B) and 4 * N * 43 == 168 * (N + B)
    print("24 vertices, 44 edges, 3 sessions, 6 terminals. Flow 164/42.")
    print(f"{len(R)} variables, {len(taps)} taps, M={M}, B={B}, U={U}")
    print("Impulse delays:", delays)
    print(f"Binary rate {4*N}/{N+B} = 168/43, no unwanted output.")


def check_random(inputs, outputs, eq, runs=3, seed=20261216):
    """Run the finite protocol on random messages, bit by bit."""
    import random
    M = 9
    R = {v: 0 for v in [*inputs, *eq]}
    for _ in range(len(R)):
        for v, terms in eq.items():
            for u, a, b in terms:
                R[v] = max(R[v], R[u] + 1 - M * a)
    B = max(R[v] for v in outputs.values())
    N = 42 * B
    rounds = N + B
    taps = [(v, u, M * a + R[v] - R[u], b) for v in eq for u, a, b in eq[v]]
    assert all(k >= 1 for v, u, k, b in taps)
    rng = random.Random(seed)
    for _ in range(runs):
        msg = {u: [rng.getrandbits(1) for _ in range(N)] for u in inputs}
        bits = {v: [0] * rounds for v in R}
        for u in inputs:
            bits[u][:N] = msg[u]
        inv = {u: [0] * rounds for v, u, k, b in taps if b == -1}
        for t in range(rounds):
            for v, u, k, b in taps:
                j = t - k
                if j >= 0:
                    bits[v][t] ^= inv[u][j] if b == -1 else bits[u][j]
                    if b == 1 and j >= M:
                        bits[v][t] ^= bits[u][j - M]
            for u in inv:
                inv[u][t] = bits[u][t] ^ (inv[u][t - M] if t >= M else 0)
        for u, v in outputs.items():
            assert bits[v][R[v]:R[v] + N] == msg[u], (u, v)
    print(f"{runs} random runs: {4*N} bits per demand in {rounds} rounds, "
          "all recovered.")


def check_lp():
    """Routing optimum by linear programming."""
    try:
        import numpy as np
        from scipy.optimize import linprog
    except ImportError:
        print("LP check skipped (numpy and scipy not installed).")
        return
    caps = check_supply()
    vertices = sorted({u for e in caps for u in e})
    demands = (("i", "a'"), ("a", "i'"), ("S", "T"))
    arcs = [e for e in caps] + [e[::-1] for e in caps]
    n = len(arcs)
    cost = np.zeros(len(demands) * n + 1)
    cost[-1] = -1
    a_eq, a_ub = [], []
    for k, (s, t) in enumerate(demands):
        for v in vertices:
            row = np.zeros_like(cost)
            for j, (x, y) in enumerate(arcs):
                row[k * n + j] = (x == v) - (y == v)
            row[-1] = (v == t) - (v == s)
            a_eq.append(row)
    for e in caps:
        row = np.zeros_like(cost)
        for j, arc in enumerate(arcs):
            if edge(*arc) == e:
                for k in range(len(demands)):
                    row[k * n + j] = 1
        a_ub.append(row)
    res = linprog(cost, A_ub=np.array(a_ub), b_ub=list(caps.values()),
                  A_eq=np.array(a_eq), b_eq=[0] * len(a_eq),
                  bounds=(0, None), method="highs")
    assert res.status == 0 and abs(-res.fun - 82 / 21) < 1e-8, res
    print(f"LP optimum of fractional routing = {-res.fun:.10f} = 82/21.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without optimization.")
    code = gates()
    check_delay(*code)
    check_random(*code)
    check_lp()
