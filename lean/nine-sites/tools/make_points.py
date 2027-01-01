"""Write the list of points, augmented.txt, from the public table of orbits.

Usage: make_points.py Orbits.zip augmented.txt

Orbits.zip is the table for nine nodes at https://www.cas.mcmaster.ca/~deza/metric.html. It contains
Orbits.txt with two header lines and 1,056,367 rows `incidence a_1 ... a_36 | d`. One row is added at the
end. The digest of the result is compared with runs/sha256.txt.
"""
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile
import sys

ROW = b'42 1 2 3 3 3 3 2 4 3 2 4 2 4 3 3 3 1 3 5 4 4 2 4 2 5 3 4 4 3 5 2 3 1 5 3 2 | 7\n'


def main():
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    with ZipFile(sys.argv[1]) as z:
        data = z.read('Orbits.txt') + ROW
    digests = (Path(__file__).resolve().parents[1] / 'runs' / 'sha256.txt').read_text()
    expected = {name: h for h, name in (line.split(maxsplit=1) for line in digests.splitlines() if line.strip())}
    if sha256(data).hexdigest() != expected['augmented.txt']:
        sys.exit('The table differs from the one used here.')
    Path(sys.argv[2]).write_bytes(data)
    print(sys.argv[2], len(data), 'bytes, digest as recorded')


if __name__ == '__main__':
    main()
