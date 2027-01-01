"""Write the input files of the decisions to checks/inputs.

Usage: pack.py points.txt removal prices.bin path/to/metric9

The arguments are those of the scripts in ../nine-sites/tools:
  points.txt  the 1,056,368 orbits
  removal     directory with rm1.out, rm3.out, ... with the hints for the removals
  prices.bin  7,254,923 tables of 36 bytes each
  metric9     directory with weights/ and extensions/added.json

Lean reads each file as a string literal, so every byte is mapped to a printable character. The digests
of the results are compared with runs/inputs.sha256. Nothing in the proof depends on this script: the
theorems are about the strings that Lean has read.
"""
from hashlib import sha256
from math import gcd
from pathlib import Path
import gzip
import json
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = ROOT.parent / 'nine-sites'
OUT = ROOT / 'checks' / 'inputs'
POINTS, TABLES = 1056368, 7254923
REMOVED = (1, 3, 2, 9, 10, 11, 190, 191)


def digest(path):
    h = sha256()
    with open(path, 'rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()


def listed(path):
    lines = (line.split(maxsplit=1) for line in path.read_text().splitlines() if line.strip())
    return {name: h for h, name in lines}


def require(path, expected):
    if digest(path) != expected:
        sys.exit(f'Unexpected content of {path}')


def pack_points(path):
    """37 entries for each point, each stored as the entry plus 64."""
    rows = path.read_bytes().splitlines()[2:]
    if len(rows) != POINTS:
        sys.exit('Wrong number of points')
    # Lean lists the pairs i < j by j first. The file lists them by i first.
    pairs = [(j, i) for i in range(9) for j in range(i + 1, 9)]
    order = sorted(range(36), key=lambda k: pairs[k])
    out = bytearray()
    for row in rows:
        a = list(map(int, row.replace(b'|', b' ').split()))
        d = a[37]
        x = [d] + [d - 2 * a[1 + k] for k in order]
        g = gcd(*x)
        out.extend(z // g + 64 for z in x)
    (OUT / 'points.dat').write_bytes(out)


def pack_tables(prices, added):
    """36 entries for each table, each stored as the entry plus 40. Two tables are appended."""
    rows = [bytes(z['distance']) for z in json.loads(added.read_text())]
    data = prices.read_bytes() + b''.join(rows)
    if len(data) != 36 * (TABLES + 2) or max(data) > 80:
        sys.exit('Wrong tables')
    (OUT / 'table.dat').write_bytes(data.translate(bytes((i + 40) % 256 for i in range(256))))


def pack_certificates(weights, start, stop):
    """Offsets of five characters for each table, then the certificates with two characters per byte."""
    records, index = bytearray(), bytearray()
    for j in range(start, stop, 250000):
        raw = gzip.decompress((weights / f'{j:08d}.pay.gz').read_bytes())
        base, off = len(records), 0
        for _ in range(j, min(stop, j + 250000)):
            index.extend(40 + (((base + off) >> k) & 63) for k in (0, 6, 12, 18, 24))
            count = raw[off]
            off += 1
            if count:
                while raw[off] >= 128:
                    off += 1
                off += 1
            for _ in range(count):
                off += 1
                while raw[off] >= 128:
                    off += 1
                off += 1
        if off != len(raw):
            sys.exit(f'Wrong length of the certificates from {j}')
        records.extend(raw)
    text = records.hex().encode().translate(bytes.maketrans(b'0123456789abcdef', b'ABCDEFGHIJKLMNOP'))
    (OUT / f'pay{start}.dat').write_bytes(index + text)


def main():
    if len(sys.argv) != 5:
        sys.exit(__doc__)
    points, removal, prices, metric9 = map(Path, sys.argv[1:])
    known = listed(LIBRARY / 'runs' / 'sha256.txt')
    require(points, known['augmented.txt'])
    require(prices, known['prices.bin'])
    for i in REMOVED:
        require(removal / f'rm{i}.out', known[f'removal/rm{i}.out'])
    OUT.mkdir(exist_ok=True)
    for i in REMOVED:
        shutil.copyfile(removal / f'rm{i}.out', OUT / f'rm{i}.txt')
    weights = metric9 / 'weights'
    subprocess.run([sys.executable, LIBRARY / 'tools' / 'general_to_text.py', OUT / 'general.txt',
                    *sorted(weights.glob('*.extra.json.gz'))], check=True)
    (OUT / 'general.txt.signed').rename(OUT / 'signed.txt')
    pack_points(points)
    pack_tables(prices, metric9 / 'extensions' / 'added.json')
    for start in range(0, TABLES, 1250000):
        pack_certificates(weights, start, min(start + 1250000, TABLES))
    for name, expected in listed(ROOT / 'runs' / 'inputs.sha256').items():
        require(OUT / name, expected)
        print(expected, name)


if __name__ == '__main__':
    main()
