import Certified.Fans.Lookup

/-! The upper bound for a simultaneous request. Natural arithmetic
suffices here. Monotonicity and the exchange of the two maxima are
proved in PayProof. -/
namespace Disk123.Catalog
open Disk123.Word Disk123.Fan Disk123.Fixed Disk123.Table
def upperN (x y : Nat) := bif Nat.ble x y then y else x
def lowerN (x y : Nat) := bif Nat.ble x y then x else y
def quoteN (first : Bool) (g : Nat) (x : Bid) :=
  let a := x.rate.toNat*g
  if first then a else lowerN (x.cap.toNat*100000000) a
def best (first : Bool) (g : Nat) : List Bid → Nat
  | [] => 0
  | x::xs => upperN (quoteN first g x) (best first g xs)
def totalN (b : Bool) (g : Nat) (k s : Nat) :=
  bif g == 0 then 0 else best b g (atSlot k s)
def allowance (first : Bool) (p : Patch) (l : Ends) (s : Nat) :=
  let down := l.down.toNat
  upperN ((limit p.i).toNat*down)
    (upperN (totalN first down (downKey p) s) (totalN first l.up.toNat (upKey p) s))

structure Prices where
  x : Nat → Nat
  y : Nat → Nat
  z : Nat → Nat
  t : Nat → Nat

def estimate (l : Limits) (p : Patch) : Prices :=
  let q := p.rev.side
  ⟨allowance l.first p l.x, allowance l.first q l.y,
    totalN l.first l.z.toNat (outer q),totalN l.first l.t.toNat (outer p)⟩

def max3 (f : Letter → Nat) := upperN (f 0) (upperN (f 1) (f 2))
def max9 (f : Tag → Nat) := max3 (fun a => max3 (fun b => f (a,b)))
def free (v : Prices) (b : Nat) :=
  Nat.ble (v.x 81 + v.y 81 + v.z 81 + v.t 81) b

def bind (v : Prices) (b : Nat) :=
  all9 fun a => all9 fun c =>
    Nat.ble (max9 (fun t => v.x (row a t) + v.t (row t c)) +
             max9 (fun s => v.y (row c s) + v.z (row s a))) b
end Disk123.Catalog
