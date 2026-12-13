import Disk123.Edges.Joint

/-! Exact conversion of the linear power-diagram profile to the budget of
an edge, both on a segment with a positive left endpoint and at zero. -/
noncomputable section
namespace Disk123.Fan
open Real Set Disk123.Word Disk123.Fixed Disk123.Table Disk123.Power

theorem knot_zero (i j k : Letter) : entry (3*rowIndex i j + k.val) 0 = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel

def charge (w : Core) (n : ℕ) (x : ℝ) :=
  ((1-(20*x-n))*(w.sum n:ℝ)+(20*x-n)*(w.sum (n+1):ℝ))/100000

lemma charge_eq (w : Core) (h : ℝ) :
    charge w ⌊20*h⌋₊ h = pricing.f w.i w.j w.k h + pricing.f w.i w.j w.l h := by
  dsimp only [charge,pricing,Core.sum,curve]
  push_cast
  ring

lemma endpoint (w : Core) (n : ℕ) (a : ℤ) :
    cash (powerAt w n a) = charge w n (r a) := by
  dsimp only [cash,powerAt,charge,r,S]
  push_cast
  ring

lemma charge_min (w : Core) (n : ℕ) {x y h : ℝ} (l : x ≤ h) (u : h ≤ y) :
    min (charge w n x) (charge w n y) ≤ charge w n h := by
  unfold charge
  rcases le_total (w.sum n:ℝ) (w.sum (n+1):ℝ) with t|t
  · refine (min_le_left _ _).trans ?_
    linarith only [mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr t)]
  · refine (min_le_right _ _).trans ?_
    linarith only [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr t)]

structure Interval (n : ℕ) (a b : ℤ) (h : ℝ) : Prop where
  which : n = ⌊20*h⌋₊
  start : 5000000*(n:ℤ) ≤ a
  stop : b ≤ 5000000*((n:ℤ)+1)
  mem : h ∈ Icc (r a) (r b)

variable {n : ℕ} {a b : ℤ} {h : ℝ}

theorem Interval.nn (e : Interval n a b h) : 0 ≤ h :=
  (r_nonneg.mpr (le_trans (by positivity) e.start)).trans e.mem.1
theorem Interval.initial (e : Interval n a b h) (q : a=0) : n=0 ∧ r b ≤ 1/20 := by
  have c := e.start
  have w : n=0 := by omega
  have v : (b:ℝ) ≤ 5000000 := by exact_mod_cast (show b ≤ 5000000 by have := e.stop; omega)
  exact ⟨w,by unfold r; linarith⟩

lemma budget_ok (w : Core) (e : Interval n a b h) :
    cash (budget w n a b) * factor (decide (a=0)) h ≤
      pricing.f w.i w.j w.k h + pricing.f w.i w.j w.l h - h/10000 := by
  rw [← charge_eq,← e.which]
  unfold budget factor
  by_cases p : a=0
  · rw [ite_eq_left p,decide_eq_true p,ite_eq_left rfl,(e.initial p).1]
    have z : w.sum 0 = 0 := by simp [Core.sum,knot_zero]
    unfold charge cash S
    rw [z]
    push_cast
    exact le_of_eq (by ring)
  · rw [ite_eq_right p,decide_eq_false p,ite_eq_right (by decide : ¬false=true),mul_one]
    rw [show ∀ x y, cash (x-y) = cash x - cash y by
      intros; simp [cash,sub_div],cash_min,endpoint,endpoint]
    apply sub_le_sub (charge_min w n e.mem.1 e.mem.2)
    have u := e.mem.2
    simp only [r,cash,Int.cast_mul,Int.cast_ofNat] at u ⊢
    linarith only [u]

lemma change_bounds (i j k : Letter) (e : Interval n a b h) :
    rhoMinus i j k h ≤ r (growth i j k a b).down * factor (decide (a=0)) h ∧
    rhoPlus i j k h ≤ r (growth i j k a b).up * factor (decide (a=0)) h ∧
    vartheta k i j h ≤ r (growth i j k a b).opp * factor (decide (a=0)) h := by
  by_cases p : a=0
  · simp only [growth,p,ite_true,decide_true,factor]
    have u := (e.initial p).2
    exact ⟨init_down _ _ _ e.nn e.mem.2 u,init_up _ _ _ e.nn e.mem.2 u,init_opp _ _ _ e.nn e.mem.2 u⟩
  · simp only [growth,p,ite_false,decide_false,Bool.false_eq_true,factor,mul_one]
    exact ⟨pos_down _ _ _ e.nn e.mem.2,pos_up _ _ _ e.nn e.mem.2,pos_opp _ _ _ e.nn e.mem.2⟩

lemma radial_ok (p : Patch) (e : Interval n a b h) :
    EndOK (decide (a=0)) h p (twoEnds (growth p.i p.j p.k a b) (growth p.i p.j p.l a b)) := by
  have x := change_bounds p.i p.j p.k e
  have y := change_bounds p.i p.j p.l e
  simp only [EndOK,twoEnds,r_add,add_mul]
  exact ⟨add_le_add x.1 y.1,add_le_add x.2.1 y.2.1⟩

theorem limits_ok (w : Core) (s : Four) (e : Interval n a b h) :
    Correct (limits w n a b) h (w.patch s) :=
  ⟨radial_ok _ e,radial_ok _ e,(change_bounds w.j w.i w.k e).2.2,
    (change_bounds w.i w.j w.l e).2.2, budget_ok _ e⟩
end Disk123.Fan
