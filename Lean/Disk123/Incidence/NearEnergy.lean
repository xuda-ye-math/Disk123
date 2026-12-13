import Disk123.Incidence.NearAngles

/-!
A simple lower estimate for the first derivative of the excess on the
whole cube of gaps at most 1/10, more than needed for the angle test.
-/
noncomputable section
open Real Set
namespace Disk123.Near
variable {a b c x y z k i j : ℝ}

def boundSq (x : ℝ) := (x+1/10)^2

def Nmin (k i j : ℝ) :=
  let X := i+j
  let Y := k+j
  let Z := k+i
  let t := Y^2+Z^2-boundSq X
  let w := min (9/10*t) t + (i^2+j^2-2*k^2)
  min (w*X^2) (w*boundSq X) +
    min ((i^2-j^2)*(Y^2-boundSq Z)) ((i^2-j^2)*(boundSq Y-Z^2))

lemma nmin_bound (hk : radius k) (hi : radius i) (hj : radius j) : 12 ≤ Nmin k i j := by
  rcases hk with rfl|rfl|rfl <;> rcases hi with rfl|rfl|rfl <;>
    rcases hj with rfl|rfl|rfl <;> norm_num [Nmin,boundSq,min_def]

lemma min_prod {l h a b : ℝ} (ha : a ∈ Icc l h) : min (b*l) (b*h) ≤ b*a := by
  rcases le_total 0 b with hb|hb
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left ha.1 hb)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left ha.2 hb)

lemma min_prod' {l h A B a b : ℝ} (ha : a ∈ Icc l h) (h0 : 0 ≤ a) (hb : B ≤ b)
    (hint : A = min (B*l) (B*h)) : A ≤ b*a :=
  hint.trans_le ((min_prod ha).trans (mul_le_mul_of_nonneg_right hb h0))

lemma sq_range {x x' : ℝ} (hx : 0 ≤ x) (h : x' ∈ Icc x (x+1/10)) :
    x'^2 ∈ Icc (x^2) (boundSq x) :=
  ⟨pow_le_pow_left₀ hx h.1 _,pow_le_pow_left₀ (hx.trans h.1) h.2 _⟩

lemma n_lower (hk : radius k) (hi : radius i) (hj : radius j)
    (hx : x ∈ Icc (i+j) (i+j+1/10)) (hy : y ∈ Icc (k+j) (k+j+1/10))
    (hz : z ∈ Icc (k+i) (k+i+1/10)) : 12 ≤ num optimum k i j x y z := by
  have hn := radius_ge hk
  have ho := radius_ge hi
  have hp := radius_ge hj
  have X := sq_range (by linarith) hx
  have Y := sq_range (by linarith) hy
  have Z := sq_range (by linarith) hz
  have hd : optimum ∈ Icc (9/10:ℝ) 1 := by
    unfold optimum; constructor <;> linarith only [pi_gt_d2,pi_lt_d2]
  let t := (k+j)^2+(k+i)^2-boundSq (i+j)
  have hA : min (9/10*t) t ≤ optimum * (y^2+z^2-x^2) := by
    have h := min_prod (b:=t) hd
    rw [mul_comm t (9/10),mul_one,mul_comm t optimum] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by unfold optimum; positivity))
    unfold t
    linarith only [Y.1,Z.1,X.2]
  refine (nmin_bound hk hi hj).trans ?_
  unfold num
  rw [mul_right_comm optimum,← add_mul]
  exact add_le_add (min_prod' X (sq_nonneg x) (add_le_add_left hA _) rfl)
    (min_prod ⟨sub_le_sub Y.1 Z.2,sub_le_sub Y.2 Z.1⟩)

lemma side_bound (hi : radius i) (hj : radius j)
    (hx : x ∈ Icc (i+j) (i+j+1/10)) : x ≤ 7 := by
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> linarith [hx.2]

lemma grad_lower (hk : radius k) (hi : radius i) (hj : radius j)
    (hx : x ∈ Icc (i+j) (i+j+1/10)) (hy : y ∈ Icc (k+j) (k+j+1/10))
    (hz : z ∈ Icc (k+i) (k+i+1/10)) (t : Tri x y z) : 1/200 ≤ gradX optimum k i j x y z := by
  have h₁ := t.xpos
  have h₃ := t.zpos
  have hA := t.area_pos
  have ha : area x y z ≤ 25 := by
    have hs := t.area_sq
    have h : (2*x*z)^2 ≤ (2*7*7:ℝ)^2 := by
      gcongr
      · exact side_bound hi hj hx
      · exact side_bound hk hi hz
    unfold rad at hs
    nlinarith only [hs,h,sq_nonneg (x^2+z^2-y^2)]
  unfold gradX
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (n_lower hk hi hj hx hy hz)
  have h : 8*x*area x y z ≤ 8*7*25 := by gcongr; exact side_bound hi hj hx
  linarith only [h]

lemma one_side (hk : radius k) (hi : radius i) (hj : radius j)
    (hx : x ∈ Icc (i+j) (i+j+1/10)) (hy : y ∈ Icc (k+j) (k+j+1/10))
    (hz : z ∈ Icc (k+i) (k+i+1/10)) :
    energy optimum k i j (i+j) y z + (x-(i+j))/200 ≤ energy optimum k i j x y z := by
  have h := inc_on_Icc (f:=fun t => energy optimum k i j t y z - t/200) hx.1 (by
    intro u hu
    have hu' : u ∈ Icc (i+j) (i+j+1/10) := ⟨hu.1,hu.2.trans hx.2⟩
    have t : Tri u y z := by
      have h₁ := radius_ge hk
      have h₂ := radius_ge hi
      have h₃ := radius_ge hj
      constructor <;> linarith [hu'.1,hu'.2,hy.1,hy.2,hz.1,hz.2]
    exact ⟨_,(t.energy_deriv optimum k i j).sub ((hasDerivAt_id' u).div_const 200),
      sub_nonneg.mpr (grad_lower hk hi hj hu' hy hz t)⟩)
  linarith only [h]

lemma short.add (x : ℝ) (h : short a) : x+a ∈ Icc x (x+1/10) :=
  ⟨le_add_of_nonneg_right h.1,add_le_add le_rfl (h.2.trans (by norm_num [δ]))⟩

theorem area_gain (hk : radius k) (hi : radius i) (hj : radius j)
    (ha : short a) (hb : short b) (hc : short c) :
    base k i j + (a+b+c)/200 ≤ energy optimum k i j (i+j+a) (k+j+b) (k+i+c) := by
  have f (x : ℝ) : x ∈ Icc x (x+1/10) := ⟨le_rfl,by linarith⟩
  have A := one_side hk hi hj (ha.add (i+j)) (hb.add (k+j)) (hc.add (k+i))
  have B := one_side hi hj hk (hb.add (j+k)) (hc.add (i+k)) (f (i+j))
  have C := one_side hj hk hi (hc.add (k+i)) (f (j+i)) (f (j+k))
  rw [add_comm j k,add_comm i k] at B
  rw [add_comm j i,add_comm j k] at C
  simp only [← energy_cycle optimum i j k,← energy_cycle optimum k i j] at B C
  unfold base
  linarith only [A,B,C]

end Disk123.Near
