import Certified.Fans.Lookup
import Certified.Fans.Routes

/-! Finite tests for the upper envelope of all local requests.
The reference algorithm has a persistent array. Here each state can
be checked independently against its proposed upper bounds. -/
namespace Disk123.Catalog
open Disk123.Word Disk123.Fan Disk123.Fixed Disk123.Table

def number (s : Four) := ((s.p.val*3+s.a.val)*3+s.k.val)*3+s.j.val
def potential (i : Letter) (t s : Four) : Int :=
  ((route ((i.val-1)*81 + number t) >>> (42*number s)) % 4398046511104 : Nat)
def pathCheck (i : Letter) (t : Four) : Bool :=
  i.val == 0 || quads.all fun s =>
    decide (potential i t s ≤ score i (pad (graph i) t 4 s)) &&
      all3 fun j => decide (potential i t s ≤ score i (readArc (graph i) s j) + potential i t (s.next j))

def skip (a : Front) (s : Four) (m : Data) : Bool :=
  let i := a.w.i
  decide (i.val ≠ 0) && decide ((circle+1)*limit i ≤
    (score i a.summary + score i m + potential i a.w.s s)*S)

def visit (g : Graph) (a : Front) (tab : Grid Data) : Nat → Four → Data → Bool
  | 0, s, m => inspectOK a (m.mul (fetch tab s))
  | n+1, s, m =>
    if barrier g a s m || skip a s m then true
    else inspectOK a (m.mul (fetch tab s)) && all3 fun v =>
      visit g a tab n (s.next v) (m.mul (readArc g s v))

def seed (w : Seed) : Bool :=
  let g := graph w.i
  let a := front g w
  (all3 (fun n => briefOK g a n.val)) && briefOK g a 3 &&
    visit g a (grid (pad g w.s 4)) 18 w.t3 Data.unit

def start (i : Letter) (s : Four) : Bool :=
  pathCheck i s && (all3 fun l => all3 fun b => all3 fun o => seed ⟨i,s,l,b,o⟩)

def full : Bool :=
  all3 fun i => all3 fun p => all3 fun a => all3 fun k => all3 fun j => start i ⟨p,a,k,j⟩

theorem three {f : Letter → Bool} (h₀ : f 0) (h₁ : f 1) (h₂ : f 2) : all3 f := by
  simp only [all3,h₀,h₁,h₂,Bool.true_and]

theorem stateDone {i : Letter} {s : Four} (h : pathCheck i s)
    (p : all3 fun l => all3 fun b => all3 fun o => seed ⟨i,s,l,b,o⟩) : start i s :=
  by simp only [start,h,p,Bool.true_and]
end Disk123.Catalog
