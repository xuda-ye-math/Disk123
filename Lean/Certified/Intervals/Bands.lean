import Certified.Intervals.Pay
import Certified.Fans.Search

/-!
A certificate cuts one of the forty knot intervals in two. Labels
can be discharged before the cut. The other labels must be covered
on both halves. The two possible tests use the same price.
-/
namespace Disk123.Catalog
open Disk123.Word Disk123.Fan Disk123.Fixed Disk123.Table

def chargeSheet (first : Bool) (x u y v z t price : Nat) : Limits :=
  ⟨first,⟨x,u⟩,⟨y,v⟩,z,t,price⟩
def authentic (l t : Limits) : Bool :=
  decide (l.first=t.first ∧ l.x.down=t.x.down ∧ l.x.up=t.x.up ∧
    l.y.down=t.y.down ∧ l.y.up=t.y.up ∧ l.z=t.z ∧ l.t=t.t ∧ l.price=t.price ∧
    0 ≤ l.x.down ∧ 0 ≤ l.x.up ∧ 0 ≤ l.y.down ∧ 0 ≤ l.y.up ∧
    0 ≤ l.z ∧ 0 ≤ l.t ∧ 0 ≤ l.price)

def selected (m : Nat) (s : Four) : Bool := m.testBit (number s)
def audit (w : Core) (l : Limits) (hard : Bool) (m : Nat) : Bool :=
  quads.all fun s => if selected m s then
      let v := estimate l (w.patch s)
      if hard then bind v l.price.toNat else free v l.price.toNat
    else true

inductive Accepted (w : Core) (l : Limits) : Nat → Prop where
  | one (hard : Bool) (m : Nat) (ok : audit w l hard m) : Accepted w l m
  | merge {u v : Nat} (a : Accepted w l u) (b : Accepted w l v) : Accepted w l (u ||| v)

inductive Covered (w : Core) (n : Nat) : Int → Int → Nat → Prop where
  | here {a b : Int} {m : Nat} {l : Limits} (t : Accepted w l m)
      (check : authentic l (limits w n a b)) : Covered w n a b m
  | both {a b : Int} {m r s : Nat} (atTop : Covered w n a b m)
      (x : Covered w n a ((a+b)/2) r) (y : Covered w n ((a+b)/2) b s) :
        Covered w n a b (m ||| (r &&& s))

def every : Nat := 2417851639229258349412351
def Band (w : Core) (n : Nat) : Prop :=
  Covered w n (5000000*n) (5000000*((n:Int)+1)) every
inductive Complete (w : Core) : Nat → Prop where
  | start : Complete w 0
  | step {n : Nat} (p : Complete w n) (h : Band w n) : Complete w (n+1)

def Trio (p : Letter → Prop) := p 0 ∧ p 1 ∧ p 2
def coveredAll := Trio fun i => Trio fun j => Trio fun k => Trio fun l =>
  Complete ⟨i,j,k,l⟩ 40
end Disk123.Catalog
