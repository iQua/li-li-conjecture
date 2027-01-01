"""Compare the printed axioms of every theorem with the expected sets.

Usage: audit.py axioms.txt

The argument is the output of proofs/Audit.lean. Every theorem may use propext, Classical.choice and
Quot.sound. A theorem that depends on decisions must name exactly these decisions, each as the axiom that
`native_decide` introduced for it.
"""
from pathlib import Path
import re
import sys

STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
COVER = ['Bind', 'Ordinary', 'Quick', 'Heavy', '189', '226', 'Remove']
ROUTING = COVER + ['Extract'] + [f'Pay{i}' for i in range(6)]
SHARP = COVER + ['Extract'] + [f'Sharp{i}' for i in range(6)]
COUNT = COVER + ['Count']
EXPECTED = {
    'Replay.completeNine': ROUTING,
    'Replay.no_coding_advantage_nine': ROUTING,
    'Replay.success_bound_nine': ROUTING,
    'Replay.vanishing_error_nine': ROUTING,
    'Replay.Sharp.charged': SHARP,
    'Replay.Sharp.coding_eq_routing_nine': SHARP,
    'Replay.Sharp.success_bound_two': SHARP,
    'Replay.Sharp.success_bound_two_pairs': SHARP,
    'Replay.Sharp.successBound_iff': SHARP,
    'two_le_of_successBound': [],
    'Replay.Count.checked': ['Count'],
    'Replay.Count.covered': COUNT,
    'Replay.Count.list_nine': COUNT,
    'Replay.Count.orbits_nine': COUNT,
    'Replay.Count.vertices_nine': COUNT,
    'Replay.Count.extreme_rays_nine': COUNT,
}


def axiom(step):
    group = 'Sharp.' if step.startswith('Sharp') else ''
    return f'NineSites.Replay.{group}accept{step}._native.native_decide.ax_1_1'


def main():
    text = Path(sys.argv[1]).read_text()
    if 'sorryAx' in text or 'error:' in text:
        sys.exit('An error or a missing proof')
    pattern = r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]"
    found = re.findall(pattern, text)
    if sorted(name for name, _ in found) != sorted('NineSites.' + name for name in EXPECTED):
        sys.exit('Unexpected list of theorems')
    for name, body in found:
        steps = EXPECTED[name.removeprefix('NineSites.')]
        axioms = [a.strip() for a in body.split(',')]
        if sorted(axioms) != sorted(STANDARD | {axiom(s) for s in steps}):
            sys.exit(f'Unexpected axioms of {name}: {axioms}')
        print(f'{name}: standard axioms and {len(steps)} decisions')


if __name__ == '__main__':
    main()
