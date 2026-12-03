#!/usr/bin/env python3
"""Check the rules of NES/Spec/README.md that can be checked by reading the source: the
model imports nothing but itself and Lean, and holds definitions only.

Run from the repository root: python3 scripts/check_layering.py
"""
import pathlib, re, sys

BANNED_ALL = ['sorry', 'axiom', 'opaque', 'unsafe', 'implemented_by', 'extern']
BANNED_SPEC = BANNED_ALL + ['theorem', 'lemma', 'partial']


def code_lines(text):
    """Lines of `text` with comments and string literals blanked out."""
    text = re.sub(r'/-.*?-/', lambda m: re.sub(r'[^\n]', ' ', m.group()), text, flags=re.S)
    text = re.sub(r'--.*', '', text)
    text = re.sub(r'"(\\.|[^"\\])*"', '""', text)
    return text.split('\n')


def main():
    bad = []
    for path in sorted(pathlib.Path('NES').rglob('*.lean')):
        spec = 'Spec' in path.parts
        for n, line in enumerate(code_lines(path.read_text()), 1):
            m = re.match(r'\s*import\s+(\S+)', line)
            if spec and m and not re.match(r'(NES\.Spec(\.\w+)*|Lean|Std(\.\w+)*|Init(\.\w+)*)$', m.group(1)):
                bad.append(f'{path}:{n}: the model imports {m.group(1)}')
            for word in (BANNED_SPEC if spec else BANNED_ALL):
                if re.search(r'(?<![\w.])' + word + r'(?![\w.])', line):
                    bad.append(f'{path}:{n}: `{word}`')
    print('\n'.join(bad) if bad else 'layering ok')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
