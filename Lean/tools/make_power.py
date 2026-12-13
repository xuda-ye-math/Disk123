"""Check or regenerate the 41 by 24 power-diagram table used in Lean."""
from pathlib import Path
from argparse import ArgumentParser
root = Path(__file__).resolve().parents[1]

def read(p):
    rows=[list(map(int,line.split())) for line in p.read_text().splitlines()]
    if [row[0] for row in rows]!=list(range(0,201,5)) or any(len(row)!=25 for row in rows):
        raise ValueError("unexpected table dimensions")
    return rows

rows = read(root.parent/"Pseudo-Proofs"/"certificate"/"data"/"geometry.txt")
if rows[:13]!=read(root/"tools"/"data"/"geometry-fm.txt")[:13]:
    raise ValueError("the profiles must coincide on [0,3/5]")
entries=[a for line in rows for a in line[1:]]
if not all(0<=a<2**20 for a in entries):
    raise ValueError("power coefficient outside 20-bit range")
bits=sum(x<<(20*i) for i,x in enumerate(entries))
if [((bits>>(20*i))&0xfffff) for i in range(len(entries))]!=entries:
    raise ValueError("power profile encoding")
src=f"""-- Generated from the Pseudo-Proofs side profiles by tools/make_power.py.
-- Each entry occupies 20 bits, with the first entry in the low bits.
namespace Disk123.Power
def powerKnots : Nat := 0x{bits:x}
end Disk123.Power
"""
target=root/"Engine"/"PowerData.lean"
parser=ArgumentParser(description=__doc__)
parser.add_argument("--write",action="store_true")
if parser.parse_args().write:
    target.write_text(src)
elif target.read_text()!=src:
    raise ValueError("The Pseudo-Proofs geometry table does not match its Lean encoding")
print("PASS power table, 41 rows and 984 entries. The first 13 rows coincide with the FM table.")
