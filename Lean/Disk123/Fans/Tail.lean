import Disk123.Fans.Crown

/-! Control of a large negative defect by a cycle potential. -/
noncomputable section
open Real Finset
namespace Disk123.Table

def β (i : Letter) : ℝ := if i.val = 1 then 56/1000 else 51/1000
def threshold (i : Letter) : ℝ := if i.val = 1 then 7 else 4

theorem X₀_formula : X₀ = 5/2*arccos (3/5) - 3*π/4 := by
  have t : Tri 5 4 3 := by constructor <;> norm_num
  have h1 : ang 4 5 3 = π/2 := by norm_num [ang,cosine]
  have h2 : ang 5 4 3 = arccos (3/5) := by unfold ang; congr 1; norm_num [cosine]
  have s := t.angle_sum
  rw [h1,h2] at s
  unfold X₀ energy optimum
  rw [area123,h1,h2]
  linarith only [s]

theorem X₀_bounds : -0.037958 ≤ X₀ ∧ X₀ ≤ -0.037954 := by
  have h := tight_bounds 1 0 2
  have e : θ 1 0 2 = arccos (3/5) := by unfold θ ang; congr 1; norm_num [R,cosine]
  rw [e] at h
  norm_num [Set.mem_Icc,microradians,pairRow,R] at h
  rw [X₀_formula]
  constructor <;> linarith only [h.1,h.2,pi_gt_d20,pi_lt_d20]

set_option maxHeartbeats 2000000 in
lemma tail_lower (i j k : Letter) (h : i.val ≠ 0) :
    (tcost i j k : ℝ) / 100000 ≤ allocation (R i) (R j) (R k) + β i * θ i j k := by
  have ht := (tight_bounds i j k).1
  obtain ⟨hx,hy⟩ := X₀_bounds
  fin_cases i
  · norm_num at h
  all_goals fin_cases j <;> fin_cases k <;>
    norm_num [tcost,pair,allocation,R,β,pairRow,microradians] at ht ⊢ <;>
    linarith only [hx,hy,ht]

namespace Crown
variable {Z : Type} [Fintype Z] (c : Crown Z)

theorem tail_cycle (hi : c.i.val ≠ 0) : 0 ≤ c.balance + β c.i * ∑ z, c.angle z := by
  let p := fun u => (tlabel c.i u : ℝ) / 100000
  have g (z : Z) : p (target (c.patch z)) ≤
      p (source (c.patch z)) + (c.cost z + β c.i * c.angle z) := by
    have q : (tlabel c.i (target (c.patch z)) : ℝ) + 10000 ≤
        tlabel c.i (source (c.patch z)) + (tcost c.i (c.w z) (c.w (c.next z)) : ℝ) +
        (raw (c.patch z) : ℝ) := by exact_mod_cast tarc (c.patch z) hi
    unfold p cost angle W
    linarith only [q,tail_lower c.i (c.w z) (c.w (c.next z)) hi]
  have hh := c.sum_of_steps p (fun z => c.cost z + β c.i * c.angle z) g
  rwa [sum_add_distrib,← Finset.mul_sum] at hh

theorem tail_ratio (hi : c.i.val ≠ 0) (hd : c.defect < -threshold c.i) :
    max 0 (-c.balance) / |c.defect| ≤ β c.i * (1 + 2*π/threshold c.i) := by
  have hb : 0 ≤ β c.i := by unfold β; split <;> norm_num
  have hn : 0 < threshold c.i := by unfold threshold; split <;> norm_num
  have h : c.defect < 0 := by linarith
  have q : 1 ≤ |c.defect| / threshold c.i := by
    rw [abs_of_neg h,le_div_iff₀ hn]
    linarith
  have g : max 0 (-c.balance) ≤ β c.i * (|c.defect|+2*π) := by
    apply max_le (by positivity)
    rw [abs_of_neg h]
    unfold defect
    linarith only [c.tail_cycle hi]
  rw [div_le_iff₀ (abs_pos.mpr h.ne)]
  refine g.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hb
  have r := mul_le_mul_of_nonneg_left q (show 0 ≤ 2*π by positivity)
  rw [← mul_div_assoc,mul_div_right_comm] at r
  linarith only [r]

theorem tail_demand (hi : c.i.val ≠ 0) (hd : c.defect < -threshold c.i)
    {g : ℝ} (hg : 0 ≤ g) :
    payment c.balance c.defect g ≤ β c.i * (1 + 2*π/threshold c.i) * g := by
  have hn : 0 < threshold c.i := by unfold threshold; split <;> norm_num
  have h : c.defect ≠ 0 := by linarith
  rw [payment,ite_eq_right h]
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (le_max_left _ _)).trans ?_
  rw [← mul_div_assoc,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (c.tail_ratio hi hd) hg

end Crown
end Disk123.Table
