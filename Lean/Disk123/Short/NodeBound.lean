import Disk123.Short.NodeTest

/-! Convert the integer witnesses to real surplus inequalities. -/
noncomputable section
open Real Set Disk123.Table
namespace Disk123.Short.Nodes

variable (k i j : Letter) (n : ℕ)

lemma rhoR (a : Letter) : (rho a : ℝ) = R a := by simp [R,rho]
lemma sideR (a b : Letter) : len (side a b) = R a + R b := by
  unfold len side
  push_cast
  rw [rhoR,rhoR]
  ring

lemma sideStep (a b : Letter) (n : ℕ) :
    len (side a b + n) = R a + R b + (n:ℝ)/20 := by
  rw [← sideR]
  unfold len
  push_cast
  ring

lemma weightR (a b c : ℕ) : micro (weight k i j a b c) =
    (R k)^2 * micro a + (R i)^2 * micro b + (R j)^2 * micro c := by
  unfold weight micro
  push_cast
  rw [rhoR,rhoR,rhoR]
  ring

lemma low_angle (i j k : Letter) :
    micro (low i j k) ≤ ang (R i+R k) (R j+R k) (R i+R j) := by
  unfold micro
  rw [low_eq,ang_rev]
  have h := (tight_bounds i j k).1
  unfold θ at h
  linarith only [h]

lemma dlow (a : ℕ) : 7*(3141592:ℝ)*a / 24000000000000 ≤ optimum * micro a := by
  unfold optimum micro
  linarith only [mul_le_mul_of_nonneg_right pi_gt_d6.le (Nat.cast_nonneg (α:=ℝ) a)]

lemma dhigh (a : ℕ) : optimum * micro a ≤ 7*(3141593:ℝ)*a / 24000000000000 := by
  unfold optimum micro
  linarith only [mul_le_mul_of_nonneg_right pi_lt_d6.le (Nat.cast_nonneg (α:=ℝ) a)]

lemma start_le {a : ℕ} (h : certUpper (side i j) (side k j) (side k i) a) :
    base (R k) (R i) (R j) ≤ 7*(3141593:ℝ)*a / 24000000000000 -
      micro (weight k i j (low k i j) (low i k j) (low j k i))/2 := by
  have t : Tri (len (side i j)) (len (side k j)) (len (side k i)) := by
    rw [sideR,sideR,sideR]
    have ri := radius_ge (size i)
    have rj := radius_ge (size j)
    have rk := radius_ge (size k)
    constructor <;> linarith
  have ha := area_upper t h
  rw [sideR,sideR,sideR] at ha
  have hd := (mul_le_mul_of_nonneg_left ha (show 0 ≤ optimum by unfold optimum; positivity)).trans
    (dhigh a)
  unfold base energy
  rw [weightR]
  refine sub_le_sub hd (div_le_div_of_nonneg_right ?_ (by norm_num))
  have h1 := low_angle k i j
  have h2 := low_angle i k j
  have h3 := low_angle j k i
  rw [add_comm (R i) (R k)] at h2
  rw [add_comm (R j) (R i),add_comm (R j) (R k)] at h3
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
    (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))) (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))

lemma finish_ge {a u v w : ℕ}
    (t : Tri (len (side i j+n)) (len (side k j)) (len (side k i)))
    (h : certLower (side i j+n) (side k j) (side k i) a)
    (hu : certAngle (side k j) (side i j+n) (side k i) u)
    (hv : certAngle (side i j+n) (side k j) (side k i) v)
    (hw : certAngle (side i j+n) (side k i) (side k j) w) :
    7*(3141592:ℝ)*a / 24000000000000 - micro (weight k i j u v w)/2 ≤
    energy optimum (R k) (R i) (R j) (len (side i j+n)) (len (side k j)) (len (side k i)) := by
  have h1 := angle_upper t.flip hu
  have h2 := angle_upper t hv
  have h3 := angle_upper t.swap hw
  have ha := (dlow a).trans (mul_le_mul_of_nonneg_left (area_lower t h)
    (by unfold optimum; positivity))
  unfold energy
  rw [weightR]
  refine sub_le_sub ha (div_le_div_of_nonneg_right ?_ (by norm_num))
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
    (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))) (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))

theorem knot_le (hn : n ≤ 12) :
    base (R k) (R i) (R j) + (amount k i j n:ℝ) / 100000 ≤
    energy optimum (R k) (R i) (R j) (R i+R j+(n:ℝ)/20) (R k+R j) (R k+R i) := by
  by_cases h : n = 0
  · simp only [h,first,Nat.cast_zero,zero_div,add_zero,base,le_refl]
  have H := test_ok k i j (show 1 ≤ n by omega) hn
  simp only [test,Bool.and_eq_true] at H
  obtain ⟨⟨⟨⟨⟨q,r⟩,u⟩,v⟩,w⟩,cost⟩ := H
  have ht : Tri (len (side i j+n)) (len (side k j)) (len (side k i)) := by
    rw [sideStep,sideR,sideR]
    have ri := radius_ge (size i)
    have rj := radius_ge (size j)
    have rk := radius_ge (size k)
    have l : 0 ≤ (n:ℝ) := by positivity
    have l' : (n:ℝ) ≤ 12 := by exact_mod_cast hn
    constructor <;> linarith
  have a := start_le k i j q
  have b := finish_ge k i j n ht r u v w
  rw [sideStep,sideR,sideR] at b
  have c := Nat.cast_le (α:=ℝ) |>.mpr (of_decide_eq_true cost)
  push_cast at c
  unfold micro at a b
  linarith only [a,b,c]

end Disk123.Short.Nodes
