import Disk123.Edges.Eval

/-! Rigorous upper bounds for the three angular payments at a positive
right endpoint. The one-dimensional angle is the extended arccosine
at a degenerate endpoint, so no division by the area is used here. -/
namespace Disk123.Fan
open Real Set Disk123.Word Disk123.Fixed Disk123.Table

lemma floor_has (i j k : Letter) : r (low i j k) = angleFloor (R i) (R j) (R k) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [r,low,floorQ,pairAt,pair,R,angleFloor,pairRow]

lemma tight_has (i j k : Letter) : (tightB i j k).Has (θ i j k) := by
  obtain ⟨p,q⟩ := angle_bounds i j k
  let a := turn i j k
  have u : ((a/10000:ℤ):ℝ)*10000 ≤ (a:ℝ) := by
    exact_mod_cast Int.ediv_mul_le a (by decide : (10000:ℤ) ≠ 0)
  have v : (a:ℝ)+1 ≤ (((a/10000:ℤ):ℝ)+1)*10000 := by
    exact_mod_cast (show a+1 ≤ (a/10000+1)*10000 from
      Int.lt_ediv_add_one_mul_self a (by decide))
  change r (a/10000) ≤ _ ∧ _ ≤ r (a/10000+1)
  constructor
  · refine le_trans ?_ p
    change _ ≤ d a
    unfold d r; linarith only [u]
  · refine le_trans q ?_
    change d (a+1) ≤ _
    simp only [d,r,Int.cast_add,Int.cast_one]; linarith only [v]

lemma guarded {x : ℝ} {a : B} (h : a.Has x) (p : 1 ≤ x) : (guard a).Has x :=
  ⟨by change r (max 1 a.l) ≤ _; rw [r_max]; exact max_le
       (le_trans (by norm_num [r] : r 1 ≤ 1) p) h.1,h.2⟩
lemma min_has {x y : ℝ} {a b : B} (h : a.Has x) (k : b.Has y) : (minB a b).Has (min x y) := by
  simpa only [minB,B.Has,r_min] using And.intro (min_le_min h.1 k.1) (min_le_min h.2 k.2)

lemma angle_has {x y z : ℝ} {a b c : B} (h : a.Has x) (k : b.Has y) (l : c.Has z)
    (hx : 1 ≤ x) (hz : 1 ≤ z) : (angle a b c).Has (ang x y z) := by
  have q : 1 ≤ 2*x*z := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hx) hz
  exact (((h.sq.add l.sq).sub k.sq).div (guarded ((two_has.mul h).mul l) q)
    (lt_of_lt_of_le (by decide : (0:ℤ)<1) (le_max_left _ _))).acos

lemma span_has (i j : Letter) : (span i j).Has (R i+R j) := (radius_has i).add (radius_has j)
lemma span_ge (i j : Letter) : 2 ≤ R i+R j := by linarith [radius_ge (size i),radius_ge (size j)]

lemma base_tri (i j k : Letter) : Tri (R i+R j) (R j+R k) (R i+R k) :=
  (disks_box (size i) (size j) (size k) (a:=0) (b:=0) (c:=0)
    (by norm_num) (by norm_num) (by norm_num)).tight

variable (i j k : Letter) {h : ℝ} {b : ℤ}
lemma pos_down (a : 0 ≤ h) (q : h ≤ r b) :
    rhoMinus i j k h ≤ r (positive i j k b).down := by
  have z := loss_mono (base_tri i j k) (le_add_of_nonneg_right a)
    (add_le_add le_rfl q) (angleFloor (R i) (R j) (R k))
  have v := (angle_has ((span_has i j).add (B.point_has b)) (span_has j k) (span_has i k)
    (by linarith [span_ge i j]) (by linarith [span_ge i k])).1
  refine z.trans ?_
  dsimp only [positive]
  rw [r_max,r_zero,r_sub,r_max,floor_has]
  exact max_le_max le_rfl (sub_le_sub (tight_has i j k).2 (max_le_max v le_rfl))

lemma pos_up (a : 0 ≤ h) (q : h ≤ r b) :
    rhoPlus i j k h ≤ r (positive i j k b).up := by
  have z := surplus_mono (base_tri i j k) (le_add_of_nonneg_right a) (add_le_add le_rfl q)
  refine z.trans ?_
  dsimp only [positive]
  simp only [r_max,r_zero,surplus,exception (size i) (size j) (size k)]
  split
  next p =>
    have e : i.val=2 ∧ j.val=0 ∧ k.val=2 := by
      obtain ⟨x,y,z⟩ := p
      unfold R at x y z
      exact ⟨by exact_mod_cast (show (i.val:ℝ)=2 by linarith),
        by exact_mod_cast (show (j.val:ℝ)=0 by linarith),
        by exact_mod_cast (show (k.val:ℝ)=2 by linarith)⟩
    rw [ite_eq_left e,r_sub,show (R i+R k)^2-(R j+R k)^2=20 by
      rw [p.1,p.2.1,p.2.2]; norm_num]
    have l : (B.num 20).sqrt.Has (√20) := by
      apply B.Has.sqrt _ (by norm_num)
      simpa using B.num_has 20
    have g := angle_has (min_has ((span_has i j).add (B.point_has b)) l)
      (span_has j k) (span_has i k) (le_min (by linarith [span_ge i j])
        (le_sqrt_of_sq_le (by norm_num))) (by linarith [span_ge i k])
    exact le_trans (sub_le_sub g.2 (tight_has i j k).1) (le_max_right _ _)
  next => exact le_max_left _ _

lemma pos_opp (a : 0 ≤ h) (q : h ≤ r b) :
    vartheta k i j h ≤ r (positive i j k b).opp := by
  have g := angle_has (span_has i k) ((span_has i j).add (B.point_has b))
    (span_has j k) (by linarith [span_ge i k]) (by linarith [span_ge j k])
  rw [add_comm (R i) (R k),add_comm (R j) (R k)] at g
  have z := opposite_mono (base_tri k i j) (le_add_of_nonneg_right a)
    (add_le_add le_rfl q) (π-angleFloor (R i) (R j) (R k)-angleFloor (R j) (R k) (R i))
  dsimp only [vartheta,positive]
  rw [r_max,r_zero,r_sub,r_min,r_sub,r_sub,floor_has,floor_has]
  exact max_le_max le_rfl (z.trans (sub_le_sub (min_le_min g.2
    (sub_le_sub (sub_le_sub B.pi_has.2 le_rfl) le_rfl)) (tight_has k i j).1))
end Disk123.Fan
