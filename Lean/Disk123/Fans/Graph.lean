import Engine.Labels
import Disk123.Fans.TableData
import Disk123.Fans.Allocation

/-!
The transfer table is exactly antisymmetric. We also check graph
potentials for very long negative-defect crowns and for zero defect.
All 3^8 tests reduce by the kernel. No call to a native code evaluator.
-/
noncomputable section
open Real Finset
namespace Disk123.Table

def R (x : Letter) : ℝ := x.val + 1

lemma size (x : Letter) : radius (R x) := by fin_cases x <;> norm_num [R,radius]

def W (t : Patch) : ℝ := ((raw t:ℝ)-10000)/100000

def allowed (i j k : Letter) : Bool :=
  let p := pair j k
  if i.val == 0 then p == 1 || p == 6
  else if i.val == 1 then p == 3 || p == 4 || p == 9
  else p == 2 || p == 6 || p == 9

def testZero (t : Patch) :=
  allowed t.i t.a t.k && allowed t.i t.k t.j &&
  allowed t.i t.j t.l && allowed t.i t.l t.b

/-- At zero defect add an offset 10000 to the adjusted charge. -/
def zcost (i j k : Letter) : ℕ :=
  let p := pair j k
  if i.val == 0 then (if p == 1 then 10538 else 5029)
  else if i.val == 1 then (if p == 3 then 11645 else if p == 4 then 12166 else 10000)
  else (if p == 2 then 13326 else if p == 6 then 10000 else 14627)

/-- For the tail the lower bound is positive and no offset is used. -/
def tcost (i j k : Letter) : ℕ :=
  let p := pair j k
  if i.val == 1 then
    if p == 1 then 6385 else if p == 2 then 5648 else if p == 3 then 5643
    else if p == 4 then 8020 else if p == 6 then 6779 else 9566
  else
    if p == 1 then 1914 else if p == 2 then 3986 else if p == 3 then 4150
    else if p == 4 then 9301 else if p == 6 then 7330 else 9957

def zlabel (i : Letter) (u : ℕ) := block zeroLabels (i.val*243+u)
def tlabel (i : Letter) (u : ℕ) := block tailLabels ((i.val-1)*243+u)
def source (t : Patch) := state t.a t.k t.j t.l t.c
def target (t : Patch) := state t.k t.j t.l t.b t.d

def pass (t : Patch) : Bool :=
  (raw t == raw t.side) && (raw t + raw t.rev == 20000) &&
  (!testZero t || decide (zlabel t.i (target t) + 20000 ≤
    zlabel t.i (source t) + zcost t.i t.j t.l + raw t)) &&
  (t.i.val == 0 || decide (tlabel t.i (target t) + 10000 ≤
    tlabel t.i (source t) + tcost t.i t.j t.l + raw t))

private def each (p : Letter → Bool) := p 0 && p 1 && p 2

private lemma all_letters {p : Letter → Bool} (h : each p = true) (x : Letter) :
    p x = true := by
  simp only [each,Bool.and_eq_true] at h
  fin_cases x
  · exact h.1.1
  · exact h.1.2
  · exact h.2

private def group (i : Letter) :=
  each fun j => each fun k => each fun l => each fun a =>
  each fun b => each fun c => each fun d => pass ⟨i,j,k,l,a,b,c,d⟩

set_option maxHeartbeats 4000000 in
private theorem all_ok : each group = true := by decide +kernel

theorem verified (t : Patch) : pass t = true := by
  obtain ⟨i,j,k,l,a,b,c,d⟩ := t
  have h := all_letters all_ok i
  unfold group at h
  exact all_letters (all_letters (all_letters (all_letters
    (all_letters (all_letters (all_letters h j) k) l) a) b) c) d

theorem transfer_symmetry (t : Patch) : W t = W t.side ∧ W t = -W t.rev := by
  have h := verified t
  simp only [pass,Bool.and_eq_true,beq_iff_eq] at h
  have e : (raw t : ℝ) + raw t.rev = 20000 := by exact_mod_cast h.1.1.2
  unfold W
  exact ⟨by rw [h.1.1.1],by linarith only [e]⟩

lemma zarc (t : Patch) (h : testZero t = true) :
    zlabel t.i (target t) + 20000 ≤ zlabel t.i (source t)+zcost t.i t.j t.l+raw t := by
  have g := verified t
  simp only [pass,Bool.and_eq_true,h,Bool.not_true,Bool.false_or,decide_eq_true_eq] at g
  exact g.1.2

lemma tarc (t : Patch) (h : t.i.val ≠ 0) :
    tlabel t.i (target t) + 10000 ≤ tlabel t.i (source t)+tcost t.i t.j t.l+raw t := by
  have g := verified t
  simp only [pass,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at g
  exact g.2.resolve_left h

end Disk123.Table
