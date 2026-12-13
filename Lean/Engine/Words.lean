import Engine.Book

/-!
Computable generator. After the three prescribed transitions, a path
of length <4 is forced by its terminal state. Each longer path has an
arbitrary prefix followed by four forced transitions. The recursion
only prunes when every such completion is out of range.
-/
namespace Disk123.Word
open Disk123.Table Disk123.Fixed

structure Seed where
  i : Letter
  s : Four
  l : Letter
  b : Letter
  o : Letter
  deriving Repr

namespace Seed
variable (w : Seed)
def t1 := w.s.next w.l
def t2 := w.t1.next w.b
def t3 := w.t2.next w.o
def patch (c e : Letter) := w.t1.patch w.i w.b c e
def left (e : Letter) : Tag := (w.s.p,e)
def right (f : Letter) : Tag := (w.o,f)
def before (c : Letter) : Tag := (c,w.s.a)
def after (f : Letter) : Tag := (f,w.o)
end Seed

structure Front where
  w : Seed
  m1 : Mat
  m2 : Mat
  m3 : Mat
  summary : Data
  deriving Repr

def front (g : Graph) (w : Seed) : Front :=
  let a := readArc g w.s w.l
  let b := readArc g w.t1 w.b
  let c := readArc g w.t2 w.o
  ⟨w,a.m,b.m,c.m,(a.mul b).mul c⟩

def Four.back (s : Four) (n : Nat) : Letter :=
  if n=0 then s.j else if n=1 then s.k else if n=2 then s.a else s.p

def pad (g : Graph) (t : Four) : Nat → Four → Data
  | 0, _ => Data.unit
  | n+1, s => (readArc g s (t.back n)).mul (pad g t n (s.next (t.back n)))

def dest (t : Four) : Nat → Four → Four
  | 0, s => s
  | n+1, s => dest t n (s.next (t.back n))

/-- Omit a negative balance if the default tail rate can pay it in full. -/
def needed (i : Letter) (neg : Bool) (gap cost : Int) : Bool :=
  decide (cost < 0) && (!neg || decide (limit i * gap < -cost * S))

def quoted (gap cost : Int) : Bid := ⟨-(cost/10000),-((cost*S)/gap)⟩

def register (w : Seed) (neg : Bool) (gap cost : Int) (e c u f : Letter) : Action :=
  if needed w.i neg gap cost then
    let t := w.patch c u
    let b := quoted gap cost
    let r := row (w.left e) (w.right f)
    if neg then Action.save (downKey t) r b
    else Action.seq (Action.save (upKey t) r b)
      (Action.save (opKey t) (row (w.before c) (w.after f)) b)
  else Action.skip

def actual (a : Front) (m : Mat) (e c u f : Letter) : Int :=
  Mat.atPos a.m1 e c + Mat.atPos a.m2 c u + Mat.atPos a.m3 u f + Mat.atPos m f e

def collect (a : Front) (m : Mat) (neg : Bool) (gap : Int) : Action :=
  Action.all fun e => Action.all fun c => Action.all fun u => Action.all fun f =>
    register a.w neg gap (actual a m e c u f) e c u f

def exclude (i : Letter) (l fl : Int) : Bool :=
  decide (circle+1 < fl ∨ (i.val ≠ 0 ∧ circle+1+cutoff i < l))

def inspect (a : Front) (m : Data) : Action :=
  let l := a.summary.lo + m.lo
  let h := a.summary.hi + m.hi
  let neg := decide (circle+1 < l)
  let gap := if neg then l-(circle+1) else circle-h
  if !exclude a.w.i l (a.summary.fl + m.fl) && decide (0 < gap) &&
      needed a.w.i neg gap (Mat.closed a.summary.m m.m) then
    collect a m.m neg gap
  else Action.skip

def brief (g : Graph) (a : Front) (n : Nat) : Action :=
  if dest a.w.s n a.w.t3 = a.w.s then inspect a (pad g a.w.s n a.w.t3)
  else Action.skip

def barrier (g : Graph) (a : Front) (s : Four) (m : Data) : Bool :=
  let t := a.w.s
  let p := readArc g s 0
  let q := readArc g ⟨0,0,t.p,t.a⟩ 0
  let v := readArc g ⟨0,0,t.a,t.k⟩ 0
  exclude a.w.i (a.summary.lo+m.lo+p.lo+q.lo+v.lo)
    (a.summary.fl+m.fl+p.fl+q.fl+v.fl)

/-- For a payable deficit the sum of cost + limit * angle is
strictly smaller than limit * 2π. Minimize a lower bound on this
sum over every possible continuation of the current state. -/
def least (f : Letter → Int) := min (f 0) (min (f 1) (f 2))
def score (i : Letter) (x : Data) : Int :=
  least (fun c => least (Mat.atPos x.m c)) + x.lo*limit i / S

def relax (g : Graph) (i : Letter) (tab : Grid Data) : Nat → Grid Int
  | 0 => grid fun s => score i (fetch tab s)
  | n+1 =>
    let p := relax g i tab n
    grid fun s => min (score i (fetch tab s))
      (least fun j => score i (readArc g s j) + fetch p (s.next j))

def prune (a : Front) (s : Four) (m : Data) (lb : Grid Int) : Bool :=
  let i := a.w.i
  decide ((circle+1)*limit i ≤ (score i a.summary + score i m + fetch lb s)*S)

def scan (g : Graph) (a : Front) (tab : Grid Data) (lb : Grid Int) : Nat → Four → Data → Action
  | 0, s, m => inspect a (m.mul (fetch tab s))
  | n+1, s, m =>
    if barrier g a s m || prune a s m lb then Action.skip
    else Action.seq (inspect a (m.mul (fetch tab s))) (Action.all fun v =>
      scan g a tab lb n (s.next v) (m.mul (readArc g s v)))

def perSeed (g : Graph) (tab : Grid Data) (lb : Grid Int) (w : Seed) : Action :=
  let a := front g w
  Action.seq (Action.all (fun n => brief g a n.val)) (Action.seq (brief g a 3)
    (scan g a tab lb 18 w.t3 Data.unit))

def perState (g : Graph) (i : Letter) (s : Four) : Action :=
  let tab := grid (pad g s 4)
  let lb := relax g i tab 18
  Action.all fun l => Action.all fun b => Action.all fun o =>
    perSeed g tab lb ⟨i,s,l,b,o⟩

def perCenter (i : Letter) : Action :=
  let g := graph i
  Action.all fun p => Action.all fun a => Action.all fun k => Action.all fun j =>
    perState g i ⟨p,a,k,j⟩

def everything : Action := Action.all perCenter
end Disk123.Word
