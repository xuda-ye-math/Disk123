import Engine.Shape

/-! Executable test for the long-edge region. Only integer computations
on the 41-row table and recursive bisection of closed boxes. -/
namespace Disk123.Fixed
open Disk123.Power Disk123.Table

structure Region where
  i : Letter
  j : Letter
  k : Letter
  a : B
  b : B
  c : B
  deriving Repr

def whole : B := ⟨0,200000000⟩
def B.left (a : B) : B := ⟨a.l,(a.l+a.u)/2⟩
def B.right (a : B) : B := ⟨(a.l+a.u)/2,a.u⟩

namespace Region
variable (v : Region)
def turn : Region := ⟨v.j,v.k,v.i,v.b,v.c,v.a⟩
@[simp] theorem turn_three : v.turn.turn.turn = v := rfl

def side := radB v.i + radB v.j + v.a
def lower := radB v.i + radB v.j + B.point v.a.l
def four := fourA v.side v.turn.side v.turn.turn.side
def den (A : B) := double * A * v.side
def offset := moment v.i v.j v.k v.side v.turn.side v.turn.turn.side
def invalid (A : B) : Bool :=
  let m := v.offset
  decide ((A*A*cap v.i v.j v.side).u < (m*m).l)

def slope (A : B) :=
  let p := radB v.i
  let q := radB v.j
  let t := radB v.k
  (scaledNum opt (p*p) (q*q) (t*t) v.side v.turn.side v.turn.turn.side / v.den A).l

def line (A : B) : Line :=
  ⟨3*rowIndex v.i v.j+v.k.val, 18+rowIndex v.i v.j,
    (v.offset / v.den A).u, v.slope A, v.a⟩

def corner := energyBox v.k v.i v.j v.lower v.turn.lower v.turn.turn.lower

def check (baseU : Int) : Bool :=
  let A := v.four
  v.invalid A || v.turn.invalid A || v.turn.turn.invalid A ||
  (decide (0 < (v.den A).l ∧ 0 < (v.turn.den A).l ∧ 0 < (v.turn.turn.den A).l) &&
    decide (baseU + ((v.line A).bill + (v.turn.line A).bill + (v.turn.turn.line A).bill) ≤
      v.corner.l))

def small : Bool := decide (v.a.u ≤ 60000000 ∧ v.b.u ≤ 60000000 ∧ v.c.u ≤ 60000000)
def branch (x : B) := ({v with a := x} : Region).turn

def run (baseU : Int) : Nat → Region → Bool
  | 0, v => v.small || v.check baseU
  | n+1, v => v.small || v.check baseU ||
      (run baseU n (v.branch v.a.left) && run baseU n (v.branch v.a.right))

def test (i j k : Letter) := run (tight i j k).u 51 ⟨i,j,k,whole,whole,whole⟩

end Region
end Disk123.Fixed
