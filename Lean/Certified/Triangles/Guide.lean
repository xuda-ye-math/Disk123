import Engine.Long

/-!
A binary subdivision tree with angle hints. No external evaluation is
required for its validation. Each internal node checks BOTH children.
Discarded leaves must be outside the power locus or in the short cube.
Regular leaves check the three cosine polynomials and the area estimate.
-/
namespace Disk123.Guided
open Disk123.Fixed Disk123.Table

def bound (q : Int) (n : Nat) : Bool :=
  decide (314159266 ≤ n ∨ polynomial n ≤ q * unitCos)
def approx (q : Int) (n : Nat) : B :=
  ⟨0,if bound q n then (n:Int) else 314159266⟩
def digit (p : Nat) : Nat := p % 536870912
def lower (v : Region) (p : Nat) : B :=
  let x := v.lower
  let y := v.turn.lower
  let z := v.turn.turn.lower
  let t := radB v.k
  let u := radB v.i
  let w := radB v.j
  opt*(fourA x y z*quart) -
    (t*t*approx (cosBox y x z).l (digit p) +
     u*u*approx (cosBox x y z).l (digit (p >>> 29)) +
     w*w*approx (cosBox x z y).l (digit (p >>> 58)))*half

def discarded (v : Region) : Bool :=
  v.small || v.invalid v.four || v.turn.invalid v.four || v.turn.turn.invalid v.four
def good (u : Int) (v : Region) (p : Nat) : Bool :=
  let A := v.four
  decide (0 < (v.den A).l ∧ 0 < (v.turn.den A).l ∧ 0 < (v.turn.turn.den A).l) &&
    decide (u + ((v.line A).bill + (v.turn.line A).bill + (v.turn.turn.line A).bill) ≤
      (lower v p).l)

/-- Prefix code, least significant bit first. Return 0 on failure.
A success leaves the suffix for the next subtree. -/
def tree (u : Int) : Nat → Region → Nat → Nat
  | 0, _, _ => 0
  | n+1, v, p =>
    if p % 2 = 0 then
      let q := tree u n (v.branch v.a.left) (p >>> 1)
      if q = 0 then 0 else tree u n (v.branch v.a.right) q
    else if p % 4 = 1 then
      if discarded v then p >>> 2 else 0
    else if good u v (p >>> 2) then p >>> 89 else 0

end Disk123.Guided
