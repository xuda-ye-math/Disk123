import Disk123.Foundations.Angle
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Heron's formula, the angle sum, and first derivatives used in Section 4. -/
noncomputable section
open Real
namespace Disk123
variable {x y z : ℝ}

def rad (x y z : ℝ) := (2*x*z)^2 - (x^2 + z^2 - y^2)^2
def area (x y z : ℝ) := √(rad x y z) / 4

lemma heron (x y z : ℝ) :
    rad x y z = (x+y+z)*(y+z-x)*(z+x-y)*(x+y-z) := by unfold rad; ring

lemma Tri.rad_pos (t : Tri x y z) : 0 < rad x y z := by
  rw [heron,add_comm z x]
  exact mul_pos (mul_pos (mul_pos (add_pos (add_pos t.xpos t.ypos) t.zpos)
    (sub_pos.mpr t.xlt)) (sub_pos.mpr t.ylt)) (sub_pos.mpr t.zlt)

lemma Tri.area_pos (t : Tri x y z) : 0 < area x y z :=
  div_pos (sqrt_pos.mpr t.rad_pos) (by norm_num)

lemma Tri.area_sq (t : Tri x y z) : 16*(area x y z)^2 = rad x y z := by
  unfold area
  rw [div_pow,sq_sqrt t.rad_pos.le]
  ring

lemma area_symm (x y z : ℝ) : area x y z = area y x z := by
  unfold area
  rw [show rad x y z = rad y x z from by unfold rad; ring]

lemma area_swap (x y z : ℝ) : area x y z = area x z y := by
  unfold area
  rw [show rad x y z = rad x z y from by unfold rad; ring]

lemma Tri.flip (t : Tri x y z) : Tri y x z :=
  ⟨t.ypos,t.xpos,t.zpos,t.ylt,t.xlt,by rw [add_comm]; exact t.zlt⟩

lemma Tri.sqrt_rule (t : Tri x y z) :
    √(1 - cosine x y z ^ 2) = 2 * area x y z / (x*z) := by
  have hx := t.xpos
  have hz := t.zpos
  have f : 1 - cosine x y z ^ 2 = rad x y z / (2*x*z)^2 := by
    unfold cosine rad
    field_simp
  rw [f,sqrt_div t.rad_pos.le,sqrt_sq (by positivity : 0 ≤ 2*x*z)]
  unfold area
  ring

lemma Tri.angle_sum (t : Tri x y z) : ang y x z + ang x y z + ang x z y = π := by
  have hx := t.xpos
  have hy := t.ypos
  have hz := t.zpos
  have hb : -cosine x z y ≤ cosine x y z := by
    unfold cosine
    rw [neg_div',div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hx.le)
      (mul_nonneg (add_pos hy hz).le (mul_nonneg (sub_nonneg.mpr t.ylt.le)
        (sub_nonneg.mpr t.zlt.le)))
    linarith only [h]
  have hlt : ang x y z + ang x z y ≤ π := by
    have h := arccos_le_arccos hb
    rw [arccos_neg] at h
    exact (le_sub_iff_add_le.mp h)
  have hc : -cosine y x z = cos (ang x y z + ang x z y) := by
    have c := t.cosine_mem
    have d := t.swap.cosine_mem
    unfold ang
    rw [cos_add,cos_arccos c.1.le c.2.le,cos_arccos d.1.le d.2.le,
        sin_arccos,sin_arccos,t.sqrt_rule,t.swap.sqrt_rule,←area_swap x y z]
    have hs := t.area_sq
    unfold cosine
    field_simp
    unfold rad at hs
    linarith only [hs]
  have h := arccos_eq_of_eq_cos (add_nonneg (arccos_nonneg _) (arccos_nonneg _)) hlt hc
  rw [arccos_neg] at h
  unfold ang at *
  linarith only [h]

lemma Tri.area_deriv (t : Tri x y z) :
    HasDerivAt (fun r => area r y z) (x*(y^2+z^2-x^2)/(8*area x y z)) x := by
  have h : HasDerivAt (fun r => rad r y z) (4*x*(y^2+z^2-x^2)) x := by
    have d := hasDerivAt_id' x
    have h₁ := ((d.const_mul 2).mul_const z).pow 2
    have h₂ := (((d.pow 2).add_const (z^2)).sub_const (y^2)).pow 2
    convert h₁.sub h₂ using 1
    · rfl
    · simp only [Pi.pow_apply]; push_cast; ring
  convert (h.sqrt t.rad_pos.ne').div_const 4 using 1
  · rfl
  unfold area
  ring

lemma Tri.adjacent_deriv (t : Tri x y z) :
    HasDerivAt (fun r => ang r y z) (-(x^2+y^2-z^2)/(4*x*area x y z)) x := by
  have hx := t.xpos
  have hy := t.ypos
  have ha := t.area_pos
  convert t.derivative using 1
  unfold slope
  rw [tan_arcsin,t.swap.sqrt_rule,←area_swap x y z]
  unfold cosine
  field_simp
  ring

lemma Tri.opposite_deriv (t : Tri x y z) :
    HasDerivAt (fun r => ang y r z) (x/(2*area x y z)) x := by
  have hy := t.ypos
  have hz := t.zpos
  have ha := t.area_pos
  have h : HasDerivAt (fun r => cosine y r z) (-(2*x)/(2*y*z)) x := by
    convert (((hasDerivAt_id' x).pow 2).const_sub (y^2+z^2)).div_const (2*y*z) using 1
    · rfl
    · simp
  have c := t.flip.cosine_mem
  convert (hasDerivAt_arccos (ne_of_gt c.1) (ne_of_lt c.2)).comp x h using 1
  · rfl
  · simp only [t.flip.sqrt_rule,←area_symm x y z]
    field_simp

end Disk123
