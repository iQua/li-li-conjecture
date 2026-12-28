"""Two subcubic realizations of the 15-site Li-Li counterexample.

Python 3.9+, standard library only. Run python3 verify.py. The optional
--export flag writes network142.json and network344.json next to this file.
No solver, manuscript files or internet access are needed.
"""
import argparse
from collections import Counter, deque
from fractions import Fraction
from heapq import heappop, heappush
import json
from pathlib import Path

# Paths on sites. A token "w:abcd" means w/56 on the path a,b,c,d in hex.
# This packing is chosen to lift along the seven-edge tree of each gadget.
PACKING = """
18:0128e 6:048e 19:04ae 7:067de 4:06ae 21:015b 3:017b
2:04ab 7:065b 21:06ab 21:126c 4:15bc 7:176c 4:178c
18:17bc 2:217d 20:237d 1:267d 3:26cd 5:287d 22:28cd
1:28ed 2:328e 20:348e 1:34ae 3:37de 6:398e 22:39de
8:01239 3:0159 21:0459 8:04a9 4:0659 9:06789 1:06a9
3:106a 1:1234a 3:126a 24:156a 4:15ba 14:1789a 5:17ba
3:217b 10:2345b 2:237b 8:239ab 23:267b 5:26cb 1:289ab
2:28cb 5:328c 15:3456c 4:376c 18:378c 2:37bc 4:37dc
5:398c 1:39dc 3:437d 6:439d 6:487d 21:489d 1:48ed
1:4a9d 15:4abcd 1:4aed 2:548e 8:54ae 5:567de 1:56cde
23:59ae 5:59de 10:5bcde
"""
A, B, C, Z, D, E, R, S = range(8)
INPUT, OUTPUT = {1: A, 6: B, 4: C}, {1: R, 6: S, 4: Z}
IDENTITY = (1, 0, 0, 1)
NEGATE = (-1, 0, 0, -1)
W = (0, 1, -1, -1)
NEG_W2 = (1, 1, -1, 0)
TREE = (A, D, B, Z), (C, S, E, R)
# The two chains above are joined by D--E.
LOCAL = [(A, Z, NEG_W2), (B, Z, NEGATE), (A, D, IDENTITY),
         (B, D, NEGATE), (D, E, IDENTITY), (C, R, W),
         (C, S, IDENTITY), (E, R, IDENTITY), (E, S, NEGATE)]


def make142():
    edges, sessions, sites = [], [], {}
    for v in range(15):
        for u, w, m in LOCAL:
            edges.append((8*v+u, 8*v+w, 0, m))
        for d in (1, 4, 6):
            outp = 8*v + OUTPUT[d]
            inp = 8*((v+d) % 15) + INPUT[d]
            if v+d < 15:
                edges.append((outp, inp, 1 if d == 1 else 2, IDENTITY))
            else:
                s = 120 + 2*len(sessions)
                t = s+1
                edges.extend([(s, inp, 0, IDENTITY), (outp, t, 0, IDENTITY)])
                sessions.append((s, t))
                sites[(v+d-15, v)] = (s, t)
    return edges, sessions, sites


def unpack(edges, pairs):
    """Expand paired symbols into separate scalar sessions, including the mixers."""
    out = []
    nxt = 284
    for u, v, price, mat in edges:
        a, b, x, y = 2*u, 2*u+1, 2*v, 2*v+1
        if mat in (IDENTITY, NEGATE):
            out.extend([(a, x, price, (mat[0],)), (b, y, price, (mat[0],))])
            continue
        assert price == 0
        f, g = nxt, nxt+1
        nxt += 2
        if mat == NEG_W2:  # (a+b,-a)
            terms = [(a, f, 1), (f, y, -1), (f, g, 1), (b, g, 1), (g, x, 1)]
        else:  # (b,-a-b)
            assert mat == W
            terms = [(b, f, 1), (f, x, 1), (f, g, 1), (a, g, 1), (g, y, -1)]
        out.extend((i, j, 0, (k,)) for i, j, k in terms)
    assert nxt == 344
    return out, [(2*s+j, 2*t+j) for s, t in pairs for j in (0, 1)]


def tree_path(u, v):
    """The unique path between two ports, avoiding both matrix edges."""
    site = u//8
    assert v//8 == site
    a, b = u % 8, v % 8
    def segment(part, x, y):
        i, j = part.index(x), part.index(y)
        step = 1 if i <= j else -1
        return [part[k] for k in range(i, j+step, step)]
    first, last = (TREE if a in TREE[0] else TREE[::-1])
    if b in first:
        seq = segment(first, a, b)
    else:
        seq = segment(first, a, D if D in first else E)
        seq += segment(last, E if E in last else D, b)
    return [8*site + x for x in seq]


def route(sites, scalar):
    for word in PACKING.split():
        amount, letters = word.split(':')
        p = [int(ch, 16) for ch in letters]
        s, t = sites[p[0], p[-1]]
        d = 15+p[0]-p[-1]
        cur = 8*p[0]+INPUT[d]
        path = [s, cur]
        for i, j in zip(p, p[1:]):
            span = abs(j-i)
            x, y = (OUTPUT, INPUT) if i < j else (INPUT, OUTPUT)
            path.extend(tree_path(cur, 8*i+x[span])[1:])
            cur = 8*j+y[span]
            path.append(cur)
        path.extend(tree_path(cur, 8*p[-1]+OUTPUT[d])[1:])
        path.append(t)
        if scalar:
            for lane in (0, 1):
                yield int(amount), [2*v+lane for v in path]
        else:
            yield int(amount), path


def verify(n, edges, pairs, paths, width):
    if not __debug__:
        raise SystemExit('Run without -O or PYTHONOPTIMIZE.')
    expected = {142: (191, 11, 73, 2), 344: (472, 22, 146, 1)}
    assert (len(edges), len(pairs), len(paths), width) == expected[n]
    # All physical edges are undirected. Order specifies the coding direction.
    adj = [[] for _ in range(n)]
    out = [[] for _ in range(n)]
    incoming = [0]*n
    prices = {}
    for u, v, price, m in edges:
        e = tuple(sorted((u, v)))
        assert 0 <= e[0] < e[1] < n and e not in prices and price >= 0
        assert len(m) == width**2 and all(c in (-1, 0, 1) for c in m)
        prices[e] = price
        adj[u].append((v, price))
        adj[v].append((u, price))
        incoming[v] += 1
        out[u].append((v, m))
    endpoints = {i for pair in pairs for i in pair}
    assert len(endpoints) == 2*len(pairs)
    assert all(len(adj[i]) == (1 if i in endpoints else 3) for i in range(n))
    assert set(i for i in range(n) if not incoming[i]) == {s for s, _ in pairs}
    assert set(i for i in range(n) if not out[i]) == {t for _, t in pairs}
    # Integer price upper bound with exact shortest distances.
    def distance(s, t):
        dist, heap = {s: 0}, [(0, s)]
        while heap:
            cost, u = heappop(heap)
            if cost > dist[u]:
                continue
            for v, price in adj[u]:
                if cost+price < dist.get(v, 10**9):
                    dist[v] = cost+price
                    heappush(heap, (cost+price, v))
        assert len(dist) == n
        return dist[t]
    ds = [distance(s, t) for s, t in pairs]
    scale = len(pairs)//11
    assert sorted(ds) == [5]*(10*scale) + [6]*scale
    assert sum(prices.values()) == 54*scale
    upper = Fraction(sum(prices.values()), sum(ds))
    # Lower bound. Add the loads of BOTH directions of each physical edge.
    served, loads = Counter(), Counter()
    for amount, path in paths:
        assert isinstance(amount, int) and amount > 0 and len(set(path)) == len(path)
        served[path[0], path[-1]] += amount
        for u, v in zip(path, path[1:]):
            key = tuple(sorted((u, v)))
            assert key in prices
            loads[key] += amount
    assert served == {pair: 54 for pair in pairs}
    assert max(loads.values()) == 56 and upper == Fraction(54, 56)
    # The receiver sums the signed or matrix-weighted contributions of all
    # incoming wires. Compute every coefficient on all 22 independent inputs.
    k = len(pairs)*width
    assert k == 22
    values = [[[0]*k for _ in range(width)] for _ in range(n)]
    for idx, (s, _) in enumerate(pairs):
        for j in range(width):
            values[s][j][idx*width+j] = 1
    times, queue, seen = [0]*n, deque(s for s, _ in pairs), set()
    while queue:
        u = queue.popleft()
        assert u not in seen
        seen.add(u)
        for v, m in out[u]:
            for row in range(width):
                for col in range(width):
                    c = m[row*width+col]
                    for j in range(k):
                        values[v][row][j] += c*values[u][col][j]
            times[v] = max(times[v], times[u]+1)
            incoming[v] -= 1
            if not incoming[v]:
                queue.append(v)
    assert len(seen) == n and all(times[u] < times[v] for u, v, _, _ in edges)
    assert all(values[s] == values[t] for s, t in pairs)
    depth = max(times)
    assert depth == 61
    blocks = 27*(depth-1)+1
    bits = width*blocks
    rounds = width*(blocks+depth-1)
    assert Fraction(bits, rounds) > upper
    print(f'{n} vertices, {len(edges)} unit edges, {len(pairs)} sessions, '
          f'{len(endpoints)} distinct leaves; every internal degree is 3.')
    print(f'  Routing: {sum(prices.values())}/{sum(ds)} = {upper}; '
          f'{len(paths)} paths, 54/56 each session, maximum load 56/56.')
    print(f'  Coding: identity on Z^{k}, depth {depth}. '
          f'{bits} bits per session in {rounds} rounds, '
          f'rate {Fraction(bits, rounds)} > {upper}.')
    return times


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--export', action='store_true', help='write both JSON files')
    options = parser.parse_args()
    e, pairs, sites = make142()
    expanded, split = unpack(e, pairs)
    for n, width, cables, sessions in [(142, 2, e, pairs), (344, 1, expanded, split)]:
        paths = list(route(sites, width == 1))
        times = verify(n, cables, sessions, paths, width)
        if options.export:
            data = dict(vertices=n, frame_width=width, sessions=sessions,
                        edge_fields=['sender', 'receiver', 'price', 'receiver_matrix_row_major'],
                        edges=cables, vertex_frame_offsets=times, path_denominator=56,
                        path_fields=['numerator', 'vertices'], paths=paths)
            Path(__file__).with_name(f'network{n}.json').write_text(
                json.dumps(data, separators=(',', ':'))+'\n', encoding='utf-8')


if __name__ == '__main__':
    main()
