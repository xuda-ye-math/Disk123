import Disk123.Fans.Profile

/-!
A short algebraic replacement for the adaptive second-derivative checks
on the small cube. U,V,Z are squared side lengths. The mixed numerator
factors, and the pure numerator on an axis has just five coefficients.
-/
noncomputable section
open Real Set
namespace Disk123.Short

variable {x y z k i j a b c : ℝ}

def gap (a : ℝ) : Prop := a ∈ Icc (0:ℝ) (3/5)
lemma gap.range (h : gap a) : a ∈ Ico (0:ℝ) 2 := ⟨h.1,h.2.trans_lt (by norm_num)⟩

def mixed (k i j U V Z : ℝ) :=
  optimum*Z*(U+V-Z) + (k^2-i^2)*(U-V) + (i^2+k^2-2*j^2)*Z

lemma mixed_factor (t : Tri x y z) :
    mixedTest optimum k i j x y z = 2*x^2 * mixed k i j (x^2) (y^2) (z^2) := by
  unfold mixedTest
  rw [t.area_sq]
  unfold mixed num rad
  ring

lemma D_range : 9/10 ≤ optimum ∧ optimum ≤ 1 := by
  unfold optimum
  constructor <;> linarith only [pi_gt_d2,pi_lt_d2]

lemma corn (hk : radius k) (hi : radius i) (hj : radius j) :
    let U := (i+j)^2
    let V := (k+j)^2
    let a := (i+k)^2
    let b := (i+k+3/5)^2
    0 ≤ optimum*a + k^2-i^2 ∧ 0 ≤ optimum*a + i^2-k^2 ∧
    0 ≤ mixed k i j U V a ∧ 0 ≤ mixed k i j U V b := by
  have d₀ := D_range.1
  have d₁ := D_range.2
  rcases hk with rfl|rfl|rfl <;> rcases hi with rfl|rfl|rfl <;>
    rcases hj with rfl|rfl|rfl <;> unfold mixed <;> dsimp only <;>
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [d₀,d₁]

lemma interval_nonnegative {A B C a b t : ℝ} (ha : 0 ≤ A) (h : t ∈ Icc a b)
    (h₁ : 0 ≤ -A*a^2+B*a+C) (h₂ : 0 ≤ -A*b^2+B*b+C) :
    0 ≤ -A*t^2+B*t+C := by
  by_cases e : b = a
  · rw [le_antisymm (h.2.trans_eq e) h.1]
    exact h₁
  have hp := lt_of_le_of_ne (h.1.trans h.2) (Ne.symm e)
  apply nonneg_of_mul_nonneg_left _ (sub_pos.mpr hp)
  have f := mul_nonneg (sub_nonneg.mpr h.1) h₂
  have g := mul_nonneg (sub_nonneg.mpr h.2) h₁
  have q := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr h.1))
    (mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr hp.le))
  linarith only [f,g,q]

lemma mixed_low {U V Z : ℝ} (hk : radius k) (hi : radius i) (hj : radius j)
    (hz : Z ∈ Icc ((i+k)^2) ((i+k+3/5)^2))
    (hx : (i+j)^2 ≤ U) (hy : (k+j)^2 ≤ V) : 0 ≤ mixed k i j U V Z := by
  obtain ⟨a,b,h₁,h₂⟩ := corn hk hi hj
  have dp : 0 ≤ optimum := by linarith [D_range.1]
  have p : 0 ≤ mixed k i j ((i+j)^2) ((k+j)^2) Z := by
    let u := (i+j)^2
    let v := (k+j)^2
    have g (z : ℝ) : mixed k i j u v z = -optimum*z^2 +
        (optimum*(u+v)+(i^2+k^2-2*j^2))*z+(k^2-i^2)*(u-v) := by
      unfold mixed; ring
    rw [g] at h₁ h₂ ⊢
    exact interval_nonnegative dp hz h₁ h₂
  have h := mul_le_mul_of_nonneg_left hz.1 dp
  have u := mul_nonneg (show 0 ≤ optimum*Z+k^2-i^2 by linarith only [a,h]) (sub_nonneg.mpr hx)
  have v := mul_nonneg (show 0 ≤ optimum*Z+i^2-k^2 by linarith only [b,h]) (sub_nonneg.mpr hy)
  unfold mixed at p ⊢
  linarith only [p,u,v]

lemma mixed_bound (hk : radius k) (hi : radius i) (hj : radius j)
    (hx : i+j ≤ x) (hy : k+j ≤ y) (hz : z ∈ Icc (i+k) (i+k+3/5)) (t : Tri x y z) :
    0 ≤ mixedTest optimum k i j x y z := by
  have hk' := radius_ge hk
  have hi' := radius_ge hi
  have hj' := radius_ge hj
  rw [mixed_factor t]
  refine mul_nonneg (by positivity) (mixed_low hk hi hj ?_ ?_ ?_)
  · exact ⟨pow_le_pow_left₀ (by linarith) hz.1 _,pow_le_pow_left₀ t.zpos.le hz.2 _⟩
  · exact pow_le_pow_left₀ (by linarith) hx _
  · exact pow_le_pow_left₀ (by linarith) hy _


structure Polynomial4 where
  c₀ : ℝ
  c₁ : ℝ
  c₂ : ℝ
  c₃ : ℝ

def Polynomial4.value (p : Polynomial4) (t : ℝ) :=
  p.c₀+p.c₁*t+p.c₂*t^2+p.c₃*t^3+optimum*t^4

def Polynomial4.ok (p : Polynomial4) : Prop :=
  p.c₀ ≤ 0 ∧ p.c₁ ≤ 0 ∧ p.c₂+64 ≤ 0 ∧ p.c₂+64+8*p.c₃ ≤ 0

lemma Polynomial4.nonpos {p : Polynomial4} (hp : p.ok) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 8) :
    p.value t ≤ 0 := by
  have x := ht.1
  have a : p.c₂ + 64 + t*p.c₃ ≤ 0 := by
    rcases le_total 0 p.c₃ with h|h
    · linarith only [mul_le_mul_of_nonneg_right ht.2 h,hp.2.2.2]
    · linarith only [mul_nonpos_of_nonneg_of_nonpos x h,hp.2.2.1]
  have b : optimum*t^4 ≤ 64*t^2 := by
    have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ x ht.2 2) (sq_nonneg t)
    linarith only [h,mul_le_mul_of_nonneg_right D_range.2 (show 0 ≤ t^4 by positivity)]
  unfold value
  linarith only [hp.1,mul_nonpos_of_nonpos_of_nonneg hp.2.1 x,
    mul_nonpos_of_nonpos_of_nonneg a (sq_nonneg t),b]

/-- Twice the pure test as a polynomial in x²-U. -/
def poly (k i j U V Z : ℝ) : Polynomial4 :=
  let S := V+Z-U
  let H := 4*U*V-(U+V-Z)^2
  let N := optimum*U*S+(i^2+j^2-2*k^2)*U+(i^2-j^2)*(V-Z)
  let W := optimum*(S-U)+(i^2+j^2-2*k^2)
  let T := 2*U*W-N
  let R := W-4*optimum*U
  ⟨H*T-2*N*U*S,
   H*R+2*S*T-2*(W*U*S+N*(S-U)),
   -3*optimum*H+2*S*R-T+2*(optimum*U*S-W*(S-U)+N),
   W+2*optimum*U-4*optimum*S⟩

set_option maxHeartbeats 2000000 in
lemma pure_factor (t : Tri x y z) (U : ℝ) :
    2*pureTest optimum k i j x y z = (poly k i j U (y^2) (z^2)).value (x^2-U) := by
  unfold pureTest Polynomial4.value
  unfold poly num
  dsimp only
  have e := t.area_sq
  unfold rad at e
  rw [show (area x y z)^2 = ((2*x*z)^2-(x^2+z^2-y^2)^2)/16 by linarith only [e]]
  ring

set_option maxHeartbeats 4000000 in
lemma coefficients (hk : radius k) (hi : radius i) (hj : radius j) :
    (poly k i j ((i+j)^2) ((k+j)^2) ((k+i)^2)).ok := by
  have d₀ := D_range.1
  have d₁ := D_range.2
  rcases hk with rfl|rfl|rfl <;> rcases hi with rfl|rfl|rfl <;>
    rcases hj with rfl|rfl|rfl <;> norm_num [Polynomial4.ok,poly] <;>
    repeat' first | constructor | linarith only [d₀,d₁]

lemma pure_bound (hk : radius k) (hi : radius i) (hj : radius j)
    (hx : x ∈ Icc (i+j) (i+j+3/5)) (t : Tri x (k+j) (k+i)) :
    pureTest optimum k i j x (k+j) (k+i) ≤ 0 := by
  have h₁ := radius_ge hi
  have h₂ := radius_ge hj
  have h₃ : (i+j+3/5)^2 ≤ (i+j)^2 + 8 := by
    rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> norm_num
  have h4 : x^2 - (i+j)^2 ∈ Icc (0:ℝ) 8 :=
    ⟨sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) hx.1 _),
      by linarith only [h₃,pow_le_pow_left₀ t.xpos.le hx.2 2]⟩
  have h := Polynomial4.nonpos (coefficients hk hi hj) h4
  rw [← pure_factor t] at h
  linarith only [h]

end Disk123.Short
