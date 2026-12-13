import Std
import Engine.TableData
import Engine.PowerData

/-! Radius letters, the directed patch and the integer tables. -/
namespace Disk123.Table
abbrev Letter := Fin 3
structure Patch where
  i : Letter
  j : Letter
  k : Letter
  l : Letter
  a : Letter
  b : Letter
  c : Letter
  d : Letter

def Patch.side (t : Patch) := Patch.mk t.i t.j t.l t.k t.b t.a t.d t.c
def Patch.rev (t : Patch) := Patch.mk t.j t.i t.k t.l t.c t.d t.a t.b

def block (n p : Nat) : Nat := (n >>> (16*p)) % 65536

def state (a k j l c : Letter) : Nat :=
  (((a.val*3+k.val)*3+j.val)*3+l.val)*3+c.val

def raw (t : Patch) :=
  block transfers (((state t.i t.j t.k t.l t.a*3+t.b.val)*3+t.c.val)*3+t.d.val)

def pair (j k : Letter) := (j.val+1)*(k.val+1)
def rowIndex (i j : Letter) :=
  let p := pair i j
  if p = 1 then 0 else if p = 2 then 1 else if p = 3 then 2 else
    if p = 4 then 3 else if p = 6 then 4 else 5

end Disk123.Table

namespace Disk123.Power
def entry (c n : Nat) : Nat := (powerKnots >>> (20*(24*n+c))) % 1048576

end Disk123.Power
