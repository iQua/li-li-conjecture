"""Bind cached blocks to the exact inputs and programs of a Lean driver.

The first file is the common list of points. A second file named as
the table input by the driver must match the payment check as well.
All other digests are local to the results directory.
"""
from hashlib import sha256
from pathlib import Path
import sys


def digest(path):
    h = sha256()
    with path.open('rb') as f:
        for block in iter(lambda: f.read(1 << 20), b''):
            h.update(block)
    return h.hexdigest()


def main():
    mode, *files = sys.argv[1:]
    keys = {'census': ['augmented.txt'], 'completeness': ['augmented.txt', 'tables.bin']}[mode]
    pinned = Path(__file__).resolve().parents[1] / 'runs' / 'sha256.txt'
    expected = {name: h for h, name in
                (line.split(maxsplit=1) for line in pinned.read_text().splitlines() if line.strip())}
    hashes = [digest(Path(f)) for f in files]
    for index, name in enumerate(keys):
        if index >= len(hashes) or expected[name] != hashes[index]:
            sys.exit(f'Unexpected content or order for {name}')
    current = mode + '\n' + ''.join(h + '\n' for h in hashes)
    record = Path('inputs.sha256')
    if record.exists():
        if record.read_text() != current:
            sys.exit('Inputs or programs have changed. Use a fresh results directory.')
    elif Path('distinct.txt').exists() or any(Path('.').glob('*/*.out')):
        sys.exit('Cannot identify cached outputs. Use a fresh results directory.')
    else:
        record.write_text(current)


if __name__ == '__main__':
    main()
