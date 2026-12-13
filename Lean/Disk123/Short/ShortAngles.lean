import Disk123.Short.ShapeSigns
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The angle floors in the short cube need only the estimate cos(t) ≥ 1-t²/2. -/
noncomputable section
open Real Set
namespace Disk123.Short

def okAt (c x y z : ℝ) := 0 ≤ 2*x*z*(1-c^2/2) + y^2-x^2-z^2

lemma okAt.symm {x y z c : ℝ} (h : okAt c x y z) : okAt c z y x := by
  unfold okAt at *
  linarith only [h]

lemma extend {x y z c X t : ℝ} (ht : t ∈ Icc x X)
    (hx : okAt c x y z) (hX : okAt c X y z) : okAt c t y z := by
  unfold okAt at *
  have p (a : ℝ) : 2*a*z*(1-c^2/2)+y^2-a^2-z^2 =
      -(1:ℝ)*a^2+(2*z*(1-c^2/2))*a+(y^2-z^2) := by ring
  rw [p] at hx hX ⊢
  exact interval_nonnegative zero_le_one ht hx hX

set_option maxHeartbeats 3000000 in
lemma angle_corners {i j k : ℝ} (hi : radius i) (hj : radius j) (hk : radius k) :
    let c := angleFloor i j k
    let x := i+j
    let y := j+k
    let z := i+k
    0 ≤ c ∧ c ≤ 2 ∧ okAt c x y z ∧ okAt c (x+3/5) y z ∧
      okAt c x y (z+3/5) ∧ okAt c (x+3/5) y (z+3/5) := by
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    rcases hk with rfl|rfl|rfl <;> norm_num [okAt,angleFloor,pairRow]

theorem angle_bound {i j k a b c : ℝ} (hi : radius i) (hj : radius j) (hk : radius k)
    (ha : gap a) (hb : gap b) (hc : gap c) :
    angleFloor i j k ≤ ang (i+j+a) (j+k+b) (i+k+c) := by
  obtain ⟨lo,up,p,q,r,s⟩ := angle_corners hi hj hk
  have h₁ : i+j+a ∈ Icc (i+j) (i+j+3/5) :=
    ⟨le_add_of_nonneg_right ha.1,add_le_add le_rfl ha.2⟩
  have h₂ : i+k+c ∈ Icc (i+k) (i+k+3/5) :=
    ⟨le_add_of_nonneg_right hc.1,add_le_add le_rfl hc.2⟩
  have h := (extend h₂ (extend h₁ p q).symm (extend h₁ r s).symm).symm
  have ri := radius_ge hi
  have rj := radius_ge hj
  have rk := radius_ge hk
  have xx : 0 < i+j+a := by linarith [ha.1]
  have zz : 0 < i+k+c := by linarith [hc.1]
  have e : (j+k)^2 ≤ (j+k+b)^2 := pow_le_pow_left₀ (by linarith) (le_add_of_nonneg_right hb.1) 2
  apply (arccos_cos lo (up.trans (by linarith [pi_gt_d2]))).symm.trans_le
  apply arccos_le_arccos
  refine le_trans ?_ one_sub_sq_div_two_le_cos
  unfold cosine
  rw [div_le_iff₀ (by positivity)]
  unfold okAt at h
  linarith only [h,e]

end Disk123.Short
