import Disk123.Foundations.Energy

/-!
Support disk constraints. The centers of the disks of radii i,j,k are
(0,0), (x,0), (q,m). The support center is (p,H), where m>0 in the article.
The polynomial identities below do not require a choice between two roots.
-/
noncomputable section
open Real
namespace Disk123

variable {x y z i j k s q m p H A : ℝ}

structure Support (i j k s x y z q m p H A : ℝ) : Prop where
  xpos : 0 < x
  areaeq : 2*A = x*m
  side₁ : q^2 + m^2 = z^2
  side₂ : (q-x)^2 + m^2 = y^2
  left : p^2 + H^2 = (i+s)^2
  right : (p-x)^2 + H^2 = (j+s)^2
  third : (p-q)^2+(H-m)^2 = (k+s)^2

lemma Support.p_eq (t : Support i j k s x y z q m p H A) :
    2*x*p = x^2 + (i-j)*(i+j+2*s) := by
  linarith only [t.left,t.right]

lemma Support.q_eq (t : Support i j k s x y z q m p H A) :
    2*x*q = x^2 + z^2 - y^2 := by
  linarith only [t.side₁,t.side₂]

theorem Support.constraints (t : Support i j k s x y z q m p H A) :
    p = (x^2 + (i-j)*(i+j+2*s))/(2*x) ∧
    H^2 = (((i+j+2*s)^2 - x^2)*(x^2-(i-j)^2))/(4*x^2) ∧
    8*A*H = x*(y^2+z^2-x^2+i^2+j^2-2*k^2+2*s*(i+j-2*k)-
      (i-j)*(i+j+2*s)*(z^2-y^2)/x^2) := by
  have hx := t.xpos
  refine ⟨(eq_div_iff (by positivity)).mpr (by linarith only [t.p_eq]), ?_, ?_⟩
  · rw [eq_div_iff (by positivity)]
    have sq := congrArg (fun w : ℝ => w^2) t.p_eq
    linear_combination 4*x^2*t.left - sq
  · have hk : 2*(p*q+H*m) = z^2+(i+s)^2-(k+s)^2 := by
      linarith only [t.left,t.third,t.side₁]
    have prod := congrArg₂ (fun u v : ℝ => u*v) t.p_eq t.q_eq
    field_simp
    linear_combination 4*x*H*t.areaeq + 2*x^2*hk - prod

theorem Support.tighten (t : Support i j k s x y z q m p H A)
    (hi : 0 < i) (hj : 0 < j) (hs : 0 ≤ s) (edge : i+j ≤ x) :
    2*s = x*√(1+4*H^2/(x^2-(i-j)^2))-i-j := by
  have hx := t.xpos
  have hD : 0 < x^2-(i-j)^2 := by
    have h : (i+j)^2 ≤ x^2 := by gcongr
    nlinarith only [h,mul_pos hi hj]
  have hu : 1+4*H^2/(x^2-(i-j)^2) = ((i+j+2*s)/x)^2 := by
    rw [t.constraints.2.1]
    field_simp
    ring
  rw [hu,Real.sqrt_sq (by positivity : 0 ≤ (i+j+2*s)/x)]
  field_simp
  ring

/-- Dot product bound for the alternative support-disk construction. D₂ is the squared center distance
and a is the projection of p_j-q onto the unit vector toward p_i. -/
theorem strict_supporting {D₂ a : ℝ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hs : 0 ≤ s) (hs' : s < 1) (sep : (i+j)^2 ≤ D₂)
    (proj : D₂ = (i+s)^2+(j+s)^2-2*(i+s)*a) :
    a ≤ s ∧ s < i+s := by
  have h : 0 < i+s := by linarith
  have h₁ : 0 < (i-s)*j := mul_pos (by linarith) (by linarith)
  constructor
  · by_contra! hh
    nlinarith only [h₁,proj,sep,mul_pos h (sub_pos.mpr hh)]
  · linarith

lemma area123 : area 5 4 3 = 6 := by
  unfold area
  rw [show rad 5 4 3 = (24:ℝ)^2 by norm_num [rad],Real.sqrt_sq (by norm_num)]
  norm_num

lemma area233 : area 6 5 5 = 12 := by
  unfold area
  rw [show rad 6 5 5 = (48:ℝ)^2 by norm_num [rad],Real.sqrt_sq (by norm_num)]
  norm_num

theorem tight_cancellation :
    energy (7*π/24) 2 3 3 6 5 5 = -2 * energy (7*π/24) 1 2 3 5 4 3 := by
  have t : Tri 5 4 3 := by constructor <;> norm_num
  have u : Tri 6 5 5 := by constructor <;> norm_num
  have h1 : ang 4 5 3 = π/2 := by norm_num [ang,cosine]
  have h2 : ang 6 5 5 = ang 5 4 3 := by unfold ang; congr 1; norm_num [cosine]
  unfold energy
  rw [area233,area123]
  linarith only [t.angle_sum,u.angle_sum,h1,h2]

end Disk123
