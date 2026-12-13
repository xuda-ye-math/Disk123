import Disk123.Edges.Slope
import Disk123.Words.Orbit

/-! Units and conversion of stored cap and rate bounds to real payments. -/
noncomputable section
namespace Disk123.Fan
open Real Set Disk123.Word Disk123.Fixed Disk123.Table

def cash (x : ℤ) : ℝ := x / 10000000000000000
def factor (first : Bool) (h : ℝ) := if first then h else 1
@[simp] lemma cash_zero : cash 0 = 0 := by norm_num [cash]
@[simp] lemma cash_le {x y : ℤ} : cash x ≤ cash y ↔ x ≤ y := by
  simp [cash,div_le_div_iff_of_pos_right]
@[simp] lemma cash_add (x y : ℤ) : cash (x+y) = cash x + cash y := by simp [cash,add_div]
@[simp] lemma cash_mul (x y : ℤ) : cash (x*y) = r x * r y := by simp [cash,r]; ring
lemma cash_min (x y : ℤ) : cash (min x y) = min (cash x) (cash y) := by
  rcases le_total x y with q|q
  · rw [min_eq_left q,min_eq_left (cash_le.mpr q)]
  · rw [min_eq_right q,min_eq_right (cash_le.mpr q)]

lemma factor_nn {h : ℝ} (a : 0 ≤ h) (i : Bool) : 0 ≤ factor i h := by
  cases i <;> simp [factor,a]
lemma scaled {a b : ℤ} (u : a ≤ b) {i : Bool} {h : ℝ} (p : 0 ≤ h) :
    cash a * factor i h ≤ cash b * factor i h :=
  mul_le_mul_of_nonneg_right (cash_le.mpr u) (factor_nn p _)
lemma scaled_nn {i : Bool} {h : ℝ} (p : 0 ≤ h) {a : ℤ} (q : 0 ≤ a) :
    0 ≤ cash a * factor i h := by
  simpa only [cash_zero,zero_mul] using scaled (i:=i) q p
lemma claim_nn (i : Bool) (g : ℤ) (l : List Bid) : 0 ≤ claim i g l := by
  induction l with
  | nil => exact le_rfl
  | cons b l ih => exact ih.trans (le_max_right _ _)

variable {i : Bool} {g : ℤ} {h a l t : ℝ}
lemma by_rate (x : ℤ) (u : 0 ≤ t) (e : 0 ≤ a) (b : a ≤ r g * factor i h)
    (q : t ≤ r x) : t*a ≤ cash (x*g)*factor i h := by
  rw [cash_mul,mul_assoc]
  exact mul_le_mul q b e (u.trans q)

lemma rate_le {c d : ℝ} (u : c < 0) (p : d ≠ 0) (_e : 0 ≤ a) :
    payment c d a ≤ -c/|d| * a := by
  rw [payment,ite_eq_right p,max_eq_right (neg_nonneg.mpr u.le)]
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (neg_nonneg.mpr u.le)).trans ?_
  rw [← mul_div_assoc,mul_div_right_comm]

lemma claim_le {c d : ℝ} {v : List Bid} (u : c < 0) (p : d ≠ 0) (e : 0 ≤ a)
    (q : 0 ≤ h) (b : a ≤ r g * factor i h)
    (cover : Holds v (-c) (-c/|d|)) :
    payment c d a ≤ cash (claim i g v) * factor i h := by
  obtain ⟨x,hx,k,j⟩ := cover
  have r₁ : payment c d a ≤ cash (x.rate*g)*factor i h :=
    (rate_le u p e).trans (by_rate _ (div_nonneg (neg_nonneg.mpr u.le) (abs_nonneg _)) e b j)
  have r₂ : payment c d a ≤ r x.cap := by
    rw [payment,ite_eq_right p,max_eq_right (neg_nonneg.mpr u.le)]
    exact (mul_le_of_le_one_right (neg_nonneg.mpr u.le) (min_le_left _ _)).trans k
  have w : payment c d a ≤ cash (due i g x) * factor i h := by
    cases i
    · simp only [due,Bool.false_eq_true,ite_false,cash_min,factor,mul_one] at r₁ ⊢
      rw [cash_mul x.cap S,show r S = 1 by norm_num [r,S],mul_one]
      exact le_min r₂ r₁
    · exact r₁
  apply w.trans
  apply scaled _ q
  clear w
  induction v with
  | nil => simp at hx
  | cons z v ih =>
    rw [claim]
    rcases List.mem_cons.mp hx with rfl|u
    · exact le_max_left _ _
    · exact (ih u).trans (le_max_right _ _)

lemma mark_paid {m : Mark} (ok : m.ok) (o : ordinary m) (u : m.c.balance < 0) :
    if m.c.defect < 0 then
      -m.c.balance/|m.c.defect| ≤ r (limit m.t.i) ∨
        generated.Both (downKey m.t) (row m.A m.B) (-m.c.balance) (-m.c.balance/|m.c.defect|)
    else generated.Both (upKey m.t) (row m.A m.B) (-m.c.balance) (-m.c.balance/|m.c.defect|) ∧
        generated.Both (opKey m.t) (row m.X m.Y) (-m.c.balance) (-m.c.balance/|m.c.defect|) := by
  have q := ordinary_paid ok o u
  simpa only [sourceSeed,Word.total,Seed.patch,Seed.t1,Seed.left,Seed.right,Seed.before,
    Seed.after,Mark.t,Mark.A,Mark.B,Mark.X,Mark.Y,Crown.patch,Four.patch,Four.next,stateAt,
    extAt,Equiv.apply_symm_apply,Crown.defect,sub_neg] using q

lemma row_bound {k s n : ℕ} {c d : ℝ} (v : generated.Both k s c d) (z : n=81 ∨ n=s) :
    Holds (generated.read k n) c d := by
  rcases z with rfl|rfl
  · exact v.1
  · exact v.2
end Disk123.Fan
