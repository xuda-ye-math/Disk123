import Engine.Matrix
import Disk123.Long.Orbits

/-!
Integer data for each transition of a word. Angles and costs are stored
in units 10^(-12). Turn, cutoff and the small-angle exception are separate
from the scale 10^(-8) used for the one-dimensional geometry calculation.
-/
namespace Disk123.Word
open Real Disk123.Table Disk123.Fixed
noncomputable def d (a : ℤ) : ℝ := a / 1000000000000

@[simp] lemma d_add (a b : ℤ) : d (a+b) = d a+d b := by simp [d,add_div]
@[simp] lemma d_zero : d 0 = 0 := by simp [d]
@[simp] lemma d_neg (a : ℤ) : d (-a) = -d a := by simp [d,neg_div]
@[simp] lemma d_sub (a b : ℤ) : d (a-b) = d a-d b := by simp [d,sub_div]
@[simp] lemma d_le {a b : ℤ} : d a ≤ d b ↔ a ≤ b := by simp [d,div_le_div_iff_of_pos_right]
@[simp] lemma d_nonneg {a : ℤ} : 0 ≤ d a ↔ 0 ≤ a := by rw [← d_zero,d_le]
@[simp] lemma d_pos {a : ℤ} : 0 < d a ↔ 0 < a := by simp [d,lt_div_iff₀]

lemma circle_lo : d circle ≤ 2*π := by norm_num [circle,d]; linarith only [pi_gt_d20]
lemma circle_hi : 2*π ≤ d (circle+1) := by norm_num [circle,d]; linarith only [pi_lt_d20]
lemma limit_ok (i : Letter) (h : i.val ≠ 0) :
    β i * (1 + 2*π/threshold i) ≤ r (limit i) := by
  fin_cases i <;> norm_num [limit,r,β,threshold] at * <;> linarith only [pi_lt_d20]
lemma limit_nn (i : Letter) : 0 ≤ limit i := by fin_cases i <;> decide
lemma cutoff_eq (i : Letter) : d (cutoff i) = threshold i := by
  fin_cases i <;> norm_num [d,cutoff,Q,threshold]

lemma base_bounds {x : ℝ} {l : ℤ} (h : 0 ≤ d l) (u : d (l+1) ≤ 2)
    (a : x ≤ Taylor.C 11 (d l)) (b : Taylor.C 10 (d (l+1)) ≤ x) :
    d l ≤ arccos x ∧ arccos x ≤ d (l+1) := by
  have y : d l ≤ d (l+1) := d_le.mpr (by omega)
  exact ⟨Taylor.lower 5 h (by linarith [pi_gt_d2]) a,
    Taylor.upper 5 (h.trans y) (by linarith [pi_gt_d2]) b⟩

set_option maxHeartbeats 10000000 in
theorem angle_bounds (i j k : Letter) :
    d (turn i j k) ≤ θ i j k ∧ θ i j k ≤ d (turn i j k+1) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    apply base_bounds <;> norm_num [d,turn,pairAt,pair,R,cosine,Taylor.C,Nat.factorial]

lemma floor_eq (i j k : Letter) : d (floorQ i j k) = angleFloor (R i) (R j) (R k) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [floorQ,d,pairAt,pair,R,angleFloor,pairRow]

lemma floor_nn (i j k : Letter) : 0 ≤ floorQ i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide
lemma turn_nn (i j k : Letter) : 0 ≤ turn i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

lemma tight_X : -0.037956445190 ≤ X₀ ∧ X₀ ≤ -0.037956445187 := by
  have t := angle_bounds 1 0 2
  have e : θ 1 0 2 = arccos (3/5) := by unfold θ ang; congr 1; norm_num [R,cosine]
  rw [e] at t
  norm_num [turn,pairAt,pair,d] at t
  rw [X₀_formula]
  constructor <;> linarith only [t.1,t.2,pi_gt_d20,pi_lt_d20]

set_option maxHeartbeats 800000 in
lemma share_le (i j k : Letter) : d (share i j k) ≤ allocation (R i) (R j) (R k) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [d,share,pairAt,pair,R,allocation,pairRow] <;> linarith only [tight_X.1,tight_X.2]

theorem toll_le (p : Patch) : d (toll p) ≤ allocation (R p.i) (R p.j) (R p.l) + W p := by
  unfold toll
  rw [d_add]
  apply add_le_add (share_le _ _ _)
  simp only [W,d,Int.cast_mul,Int.cast_sub,Int.cast_natCast,Int.cast_ofNat]
  exact le_of_eq (by ring)

end Disk123.Word
