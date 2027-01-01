"""Check that the prices left by the signed streams are those with a separate certificate.

Usage: coverage.py general.txt *.rest
"""
import sys

text, rest = sys.argv[1], sys.argv[2:]
left = set()
for name in rest:
    raw = open(name, "rb").read()
    if len(raw) % 36:
        raise ValueError(f'Truncated record in {name}')
    for i in range(0, len(raw), 36):
        key = raw[i:i + 36]
        if key in left:
            raise ValueError(f'Duplicate uncovered price in {name}')
        left.add(key)
have = set()
for name in (text, text + ".signed"):
    for line in open(name):
        key = bytes(map(int, line.split(maxsplit=37)[1:37]))
        if len(key) != 36 or key in have:
            raise ValueError(f'Invalid or repeated separate price in {name}')
        have.add(key)
print("left by the streams", len(left), "certified separately", len(have))
if left != have or len(left) != 2413:
    raise ValueError('Expected exactly the 2,413 separately certified prices')
print("coverage complete")
