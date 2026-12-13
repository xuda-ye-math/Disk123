import Engine.Words
import Engine.Shape

/-!
The one-dimensional check uses a derivative estimate only for intervals
touching zero. Everywhere else use the values at the right endpoint and
monotonicity, including the limiting case h = 2.
-/
namespace Disk123.Fan
open Disk123.Word Disk123.Fixed Disk123.Table Disk123.Power

def one : B := B.num 1
def span (i j : Letter) := radB i + radB j
def guard (b : B) : B := ⟨max 1 b.l,b.u⟩
def angle (x y z : B) :=
  ((x*x+z*z-y*y)/guard (double*x*z)).acos

def tightB (i j k : Letter) : B :=
  let a := turn i j k
  ⟨a/10000,a/10000+1⟩
def low (i j k : Letter) := floorQ i j k / 10000

structure Growth where
  down : Int
  up : Int
  opp : Int
  deriving Repr

def initial (i j k : Letter) (b : Int) : Growth :=
  let x := span i j + B.mk 0 b
  let y := span j k
  let z := span i k
  let A := fourA x y z
  let g := (x*x+y*y-z*z)/guard (x*A)
  ⟨max 0 g.u,max 0 (-g.l),max 0 (double*x/guard A).u⟩

def minB (x y : B) : B := ⟨min x.l y.l,min x.u y.u⟩
def positive (i j k : Letter) (b : Int) : Growth :=
  let x := span i j + B.point b
  let y := span j k
  let z := span i k
  let t := tightB i j k
  let p := angle x y z
  let q := angle z x y
  let a := if i.val=2 ∧ j.val=0 ∧ k.val=2 then
              (angle (minB x (B.num 20).sqrt) y z).u - t.l else 0
  ⟨max 0 (t.u - max p.l (low i j k)),max 0 a,
    max 0 (min q.u (B.pi.u - low i j k - low j k i) - (tightB k i j).l)⟩

def growth (i j k : Letter) (a b : Int) :=
  if a = 0 then initial i j k b else positive i j k b

structure Ends where
  down : Int
  up : Int
  deriving Repr

def twoEnds (g h : Growth) : Ends := ⟨g.down+h.down,g.up+h.up⟩

structure Core where
  i : Letter
  j : Letter
  k : Letter
  l : Letter
  deriving Repr

def Core.patch (r : Core) (s : Four) : Patch := ⟨r.i,r.j,r.k,r.l,s.p,s.a,s.k,s.j⟩
def Core.sum (r : Core) (n : Nat) : Int :=
  let q := 3 * rowIndex r.i r.j
  (entry (q+r.k.val) n : Int) + entry (q+r.l.val) n

/-- The budget has scale 10^16. -/
def powerAt (t : Core) (n : Nat) (a : Int) :=
  let x := t.sum n
  let y := t.sum (n+1)
  ((S - (20*a-n*S))*x + (20*a-n*S)*y) * 1000
def budget (t : Core) (n : Nat) (a b : Int) :=
  if a = 0 then (t.sum 1*20000-10000)*S
  else min (powerAt t n a) (powerAt t n b) - 10000*b

structure Limits where
  first : Bool
  x : Ends
  y : Ends
  z : Int
  t : Int
  price : Int
  deriving Repr

def limits (w : Core) (n : Nat) (a b : Int) : Limits :=
  let p := growth w.i w.j w.k a b
  let q := growth w.i w.j w.l a b
  let u := growth w.j w.i w.l a b
  let v := growth w.j w.i w.k a b
  ⟨decide (a=0),twoEnds p q,twoEnds u v,v.opp,q.opp,budget w n a b⟩

def due (first : Bool) (g : Int) (v : Bid) :=
  if first then v.rate*g else min (v.cap*S) (v.rate*g)
def claim (first : Bool) (g : Int) : List Bid → Int
  | [] => 0
  | b::bs => max (due first g b) (claim first g bs)

def radial (b : Book) (first : Bool) (p : Patch) (l : Ends) (n : Nat) :=
  max (limit p.i*l.down) (max (claim first l.down (b.read (downKey p) n))
    (claim first l.up (b.read (upKey p) n)))
def opposite (b : Book) (first : Bool) (key : Nat) (g : Int) (n : Nat) :=
  claim first g (b.read key n)

def outer (p : Patch) := (state p.l p.b p.i p.j p.d)*3+p.k.val + 13122

/-- Four independent upper bounds as functions of the row numbers. -/
structure FourCosts where
  x : Nat → Int
  y : Nat → Int
  z : Nat → Int
  t : Nat → Int

def costs (b : Book) (l : Limits) (p : Patch) : FourCosts :=
  let q := p.rev.side
  ⟨radial b l.first p l.x, radial b l.first q l.y,
    opposite b l.first (outer q) l.z, opposite b l.first (outer p) l.t⟩

def tabulate (f : Nat → Int) :=
  Word.grid (fun x => f (row (x.p,x.a) (x.k,x.j)))
@[inline] def read (t : Grid Int) (a b : Tag) := fetch t ⟨a.1,a.2,b.1,b.2⟩

@[inline] def high3 (f : Letter → Int) := max (f 0) (max (f 1) (f 2))
def high (f : Tag → Int) := high3 (fun x => high3 (fun y => f (x,y)))
def all3 (f : Letter → Bool) := f 0 && f 1 && f 2
def all9 (f : Tag → Bool) := all3 (fun x => all3 (fun y => f (x,y)))

/-- Rows for the four oriented roles are AB, CD, DA, BC respectively. -/
def joint (f : FourCosts) (price : Int) :=
  let x := tabulate f.x
  let y := tabulate f.y
  let z := tabulate f.z
  let t := tabulate f.t
  all9 fun A => all9 fun C =>
    decide (high (fun B => read x A B + read t B C) +
            high (fun D => read y C D + read z D A) ≤ price)

def passes (b : Book) (l : Limits) (p : Patch) :=
  let f := costs b l p
  decide (f.x 81 + f.y 81 + f.z 81 + f.t 81 ≤ l.price) || joint f l.price

def quads := ([0,1,2] : List Letter).flatMap fun p =>
  ([0,1,2] : List Letter).flatMap fun a =>
    ([0,1,2] : List Letter).flatMap fun k =>
      ([0,1,2] : List Letter).map fun j => Four.mk p a k j

def pending (b : Book) (w : Core) (n : Nat) (a c : Int) (t : List Four) :=
  let L := limits w n a c
  t.filter (fun s => !passes b L (w.patch s))

def split (b : Book) (w : Core) (n : Nat) : Nat → Int → Int → List Four → Bool
  | 0, a, c, t => (pending b w n a c t).isEmpty
  | k+1, a, c, t =>
    let rest := pending b w n a c t
    let m := (a+c)/2
    rest.isEmpty || (split b w n k a m rest && split b w n k m c rest)

def pieces (b : Book) (w : Core) := (List.range 40).all (fun n =>
  split b w n 16 (5000000*n) (5000000*((n:Int)+1)) quads)

def check (b : Book) :=
  all3 fun i => all3 fun j => all3 fun k => all3 fun l => pieces b ⟨i,j,k,l⟩

end Disk123.Fan
