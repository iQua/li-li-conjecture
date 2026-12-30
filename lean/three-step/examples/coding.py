#!/usr/bin/env python3
"""Check the fixed ternary queues and the binary bit schedule by exact linear forms.

Only the Python standard library is used.  Every independent input bit or
trit is a distinct basis position.  No random input sampling is involved.
"""

from argparse import ArgumentParser
from collections import deque
from fractions import Fraction


def require(ok, *info):
    if not ok:
        raise ValueError(info)


def delays(m):
    return (1, m + 1, m - 1)


def ternary(m):
    # A pair of disjoint masks gives the coefficients +1 and -1 on inputs.
    # Addition is performed at all basis positions simultaneously.
    def add(x, y):
        p, q = x
        r, s = y
        return (
            (p & ~(r | s)) | (r & ~(p | q)) | (q & s),
            (q & ~(r | s)) | (s & ~(p | q)) | (p & r),
        )

    def neg(x):
        return x[1], x[0]

    for i in range(3):
        for j in range(3):
            enc = [(0, 0), (1, 0), (0, 1)]
            require(add(enc[i], enc[j]) == enc[(i + j) % 3], "F3 addition", i, j)
    bits = iter(range(2 * m + 1))
    initial = [[(1 << next(bits), 0) for _ in range(d)] for d in delays(m)]
    queues = [deque(v) for v in initial]
    for _ in range(3 * m):
        x, y, z = (q.popleft() for q in queues)
        # The fixed ternary rule in order 1, m+1, m-1.
        out = (add(add(z, x), neg(y)), add(add(z, neg(x)), y), neg(add(x, y)))
        for q, v in zip(queues, out):
            q.append(v)
    require([list(q) for q in queues] == initial, m, "F3 transfer identity")


def binary(m, batches):
    """Simulate rounds. Read only previous rounds, then deliver all pending writes.

    Each integer encodes a linear form on the entire binary input vector.
    The pivot bit for a source is identified by (batch, delay, head, bit).
    A physical input is delivered to (batch, delay, destination, bit).
    """
    n, ds = 3 * m, delays(m)
    k = sum(ds)
    offsets = {d: sum(ds[:i]) for i, d in enumerate(ds)}

    def source(b, d, head, bit):
        require(0 <= head < d, "local source address")
        return 1 << (2 * (b * k + offsets[d] + head) + bit)

    received = {}
    used = set()
    count, decoded = 0, 0
    rounds = 2 * batches + n - 2

    def read(b, d, j, bit):
        if j < d:
            return source(b, d, j, bit)
        key = b, d, j, bit
        require(key in received, "noncausal read", m, key)
        used.add(key)
        return received[key]

    # The final iteration contains only a local decoding at the last site.
    for time in range(rounds + 1):
        pending = {}
        edges = set()
        for j in range(max(0, time - 2 * batches + 1), min(n, time + 1)):
            b, bit = divmod(time - j, 2)
            require(0 <= b < batches, "batch", b)
            x = read(b, 1, j, bit)
            y = [read(b, m + 1, j, coordinate) for coordinate in (0, 1)]
            z = [read(b, m - 1, j, coordinate) for coordinate in (0, 1)]
            # In basis (1,a), a^2 = a+1.  These are a*z and (a+1)*y.
            az = z[1], z[0] ^ z[1]
            uy = y[0] ^ y[1], y[0]
            out = x ^ y[bit] ^ z[bit], x ^ y[bit] ^ az[bit], x ^ uy[bit]
            for d, value in zip(ds, out):
                if j + d >= n:
                    require(value == source(b, d, j + d - n, bit), "wrong output", m, b, d, j, bit)
                    decoded += 1
                else:
                    e = j, j + d
                    require(time < rounds and e not in edges, "edge collision", time, e)
                    edges.add(e)
                    key = b, d, j + d, bit
                    require(key not in received and key not in pending, "duplicate", key)
                    pending[key] = value
                    count += 1
            # At the second coordinate all reads of this site's inputs are done.
            if bit:
                for d in ds:
                    if j >= d:
                        for coordinate in (0, 1):
                            key = b, d, j, coordinate
                            require(key in used, "unread bit", key)
                            used.remove(key)
                            del received[key]
        received.update(pending)
    require(not received and not used, "unconsumed input")
    require(count == 2 * batches * (7 * m - 1) and decoded == 2 * batches * k, m, count, decoded)
    return rounds


def thresholds(m):
    p = 4 * m * m - 9 * m - 1
    s = 4 * m * m - 7 * m - 9
    n = 3 * m
    rate = Fraction(p, s)
    frame = (n - 1) * p // (2 * (m - 4)) + 1
    bit = (n - 2) * p // (4 * (m - 4)) + 1
    for b, overhead in [(frame, 2 * (n - 1)), (bit, n - 2)]:
        require(
            Fraction(2 * b, 2 * b + overhead) > rate >= Fraction(2 * b - 2, 2 * b - 2 + overhead),
            "batch threshold",
            m,
            b,
        )
    return frame, bit


def main():
    ap = ArgumentParser(description=__doc__)
    group = ap.add_mutually_exclusive_group(required=True)
    group.add_argument("m", nargs="?", type=int)
    group.add_argument("--through", type=int)
    ap.add_argument("--batches", type=int, default=3, help="binary batches to simulate")
    ap.add_argument("--strict", action="store_true", help="simulate the first strict bit schedule")
    args = ap.parse_args()
    start = 3 if args.m is None else args.m
    stop = args.through if args.m is None else args.m
    if stop < 3 or args.batches < 1 or (args.strict and args.m is not None and args.m < 5):
        ap.error("m >= 3 and batches >= 1 are required. A strict gain needs m >= 5.")
    for m in range(start, stop + 1):
        ternary(m)
        info = ""
        batches = args.batches
        if m >= 5:
            frame, bit = thresholds(m)
            info = f"   first strict B (frame,bit)=({frame},{bit})"
            if args.strict:
                batches = bit
        rounds = binary(m, batches)
        print(f"PASS   m={m}   F3 identity   binary {2 * batches}/{rounds}{info}")


if __name__ == "__main__":
    main()
