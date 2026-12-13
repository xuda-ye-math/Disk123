"""Exercise the Lean dependency audit, including deliberate failures.

Run after lake build Certified. Inputs are temporary in-memory edits of
the tests and the map as read by the tests. No source file or compiled
proof module is changed. If the optional Computed library is present, also test fast-path imports.
"""
from __future__ import annotations
import argparse
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
SOURCE = (ROOT / 'tests/Audit.lean').read_text(encoding='utf-8')
ALIGNMENT = (ROOT / 'tests/Alignment.lean').read_text(encoding='utf-8')
REFINEMENT = (ROOT / 'tests/Refinement.lean').read_text(encoding='utf-8')
INDEPENDENT = (ROOT / 'tests/Independent.lean').read_text(encoding='utf-8')
MATRIX = (ROOT / 'tests/Paths.lean').read_text(encoding='utf-8')
EXAMPLES = (ROOT / 'tests/Examples.lean').read_text(encoding='utf-8')
ROWS = (ROOT / 'tests/Rows.lean').read_text(encoding='utf-8')
BINARY = (ROOT / 'tests/BinaryExample.lean').read_text(encoding='utf-8')
ARTICLE = (ROOT / 'tests/Article.lean').read_text(encoding='utf-8')
MAP = (ROOT / 'tests/Correspondence.lean').read_text(encoding='utf-8')
START = "  checkClosure env #[`Disk123.Certified.euclidean]"

def replace(s: str, before: str, after: str) -> str:
    if s.count(before) != 1:
        raise ValueError('unexpected source: ' + before)
    return s.replace(before, after)

def run_case(name: str, source: str, expected: str, *, accept: bool = False) -> None:
    p = subprocess.run(['lake', 'env', 'lean', '--stdin'], input=source, cwd=ROOT,
                       text=True, encoding='utf-8', stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if (p.returncode == 0) != accept or expected not in p.stdout:
        raise RuntimeError(f"{name} gave an unexpected response\n{p.stdout[-2000:]}")
    print('PASS', name, 'accepted' if accept else 'rejected', flush=True)

def main() -> None:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--also-computed', action='store_true',
                     help='require the separate Computed library to be built')
    args = cli.parse_args()
    run_case('original', SOURCE, 'PASS 45 theorem(s)', accept=True)
    run_case('wrong optimum',
             replace(SOURCE, '(7*π/24)', '(7*π/25)'), 'Type mismatch')
    run_case('wrong boundary constant',
             replace(ALIGNMENT, '+ 24*L', '+ 23*L'), 'Type mismatch')
    run_case('wrong center frequency',
             replace(ALIGNMENT, '(1/48)', '(1/49)'), 'Type mismatch')
    run_case('wrong unit-disk offset',
             replace(ALIGNMENT, '= 16*σ n', '= 15*σ n'), 'mismatch')
    run_case('wrong periodic padding',
             replace(ALIGNMENT, '(L-B)^2', '(L-2*B)^2'), 'Type mismatch')
    run_case('omitted condition on four equal minima',
             replace(REFINEMENT, '⟨⟨?_,?_⟩,ties,stable⟩', '⟨⟨?_,?_⟩,stable,stable⟩'),
             'mismatch')
    run_case('wrong fourth weight in a lifted cell',
             replace(INDEPENDENT, 'Q (x - a) - w i ≠ Q (x - d) - w l',
                     'Q (x - a) - w i ≠ Q (x - d) - w k'), 'mismatch')
    run_case('wrong common tag on an opposite fan',
             replace(INDEPENDENT, 'A : z.X = x.A', 'A : z.X = x.B'), 'error')
    run_case('wrong empty path',
             replace(MATRIX, 'if a = b then 0 else ⊤', 'if a = b then 0 else 0'), 'error')
    run_case('wrong tight transfer',
             replace(EXAMPLES, 'raw (alt.patch 0) = 13442', 'raw (alt.patch 0) = 13443'), 'error')
    run_case('wrong rectangular count scale',
             replace(ROWS, '(L-24)^2 ≤ centerCount', '(L-23)^2 ≤ centerCount'), 'mismatch')
    run_case('wrong binary lattice density',
             replace(BINARY, 'def rate := 30*π', 'def rate := 31*π'), 'error')
    run_case('changed fundamental area',
             replace(ARTICLE, ' / volume.real (f.cell 0)', ' / (volume.real (f.cell 0)+1)'),
             'unsolved goals')
    run_case('incorrect inner square for a parallelogram',
             replace(ARTICLE, 'f.rate * (L-2*f.pad)^2', 'f.rate * (L-f.pad)^2'),
             'could not unify')
    run_case('omitted length defect',
             replace(ARTICLE, '((t n).b + (t n).M + (t n).Gamma)', '((t n).b + (t n).M)'),
             'not definitionally equal')
    run_case('wrong mixed-window frequency',
             replace(ARTICLE, 'F (𝓝 (1/48))', 'F (𝓝 (1/49))'), 'Type mismatch')
    # Edit the lines just after reading the map. The Markdown file never changes.
    read_map = '← IO.FS.lines "docs/correspondence.md"'
    for name, change, message in [
        ('out-of-range source line', '.map (·.replace ".lean#L" ".lean#L888888")',
         'line out of range'),
        ('inconsistent anchor', '.map (·.replace "[packing]" "[packing_changed]")',
         'inconsistent written proof reference'),
        ('missing map row', '.filter (!·.startsWith "| [packing]")',
         'unexpected correspondence counts')
    ]:
        run_case(name, replace(MAP, read_map, '(' + read_map + ')' + change), message)
    # The other checks start from a modified dependency graph. They must
    # fail at the requested point, before the check of the other roots.
    prefix = SOURCE.split(START)[0]
    if prefix == SOURCE:
        raise ValueError('missing root array')
    run_case('unproved assumption',
             replace(prefix, 'namespace Disk123Audit',
                     'axiom unsoundTest : True\ntheorem spurious : True := unsoundTest\n'
                     'namespace Disk123Audit') +
             "  checkClosure env #[`spurious]\nend Disk123Audit\n",
             'unexpected assumption: unsoundTest')
    run_case('incomplete proof graph',
             prefix + "  checkClosure env #[`Disk123.isPacking_iff]\nend Disk123Audit\n",
             'missing proof: Plans.Long')
    run_case('native evaluation',
             replace(prefix, 'namespace Disk123Audit',
                     'theorem nativeTest : (1:Nat) + 1 = 2 := by native_decide\n'
                     'namespace Disk123Audit') +
             "  checkClosure env #[`nativeTest]\nend Disk123Audit\n",
             'unexpected assumption:')
    if args.also_computed or (ROOT / '.lake/build/lib/lean/Computed.olean').is_file():
        run_case('fast-path import', 'import Computed\n' + SOURCE,
                 'unexpected fast-path import: Computed')

if __name__ == '__main__':
    main()
