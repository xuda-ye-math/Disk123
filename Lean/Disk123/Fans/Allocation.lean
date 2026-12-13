import Disk123.Foundations.Support
import Disk123.Plane.Period
import Disk123.Foundations.Taylor

/-!
The ten corner-share inequalities, including both exact cancellations. No numerical
or floating-point oracle is used. The two neighboring radii are encoded
by their product (1,2,3,4,6,9).
-/
noncomputable section
open Real
namespace Disk123

def base (i j k : ℝ) :=
  energy optimum i j k (j+k) (i+k) (i+j)

def X₀ := energy optimum 1 2 3 5 4 3

def pairRow (p a b c d e f : ℝ) :=
  if p=1 then a else if p=2 then b else if p=3 then c else
  if p=4 then d else if p=6 then e else f

def allocation (i j k : ℝ) :=
  if i=1 then pairRow (j*k) 538 (-1232) (-1852) (-1530) (-4971) (-8942) / 100000
  else if i=2 then pairRow (j*k) 2589 949 4256 2166 298 (-5222) / 100000 +
    (if j*k=3 then X₀ else if j*k=9 then -2*X₀ else 0)
  else pairRow (j*k) (-653) 715 475 5114 2611 4627 / 100000

def angleFloor (i j k : ℝ) :=
  if i=1 then pairRow (j*k) 520 520 520 870 960 1130 / 1000
  else if i=2 then pairRow (j*k) 335 335 335 720 760 960 / 1000
  else pairRow (j*k) 250 250 250 580 630 840 / 1000

def other (i j k : ℝ) : ℝ :=
  if (i+j+k=6 ∧ i^2+j^2+k^2=14) ∨ (i+j+k=8 ∧ i^2+j^2+k^2=22) then 0 else 1

namespace Allocation

def Valid (i j k : ℝ) : Prop :=
  allocation i j k + allocation j k i + allocation k i j ≤
    base i j k - (1/10000)*other i j k

lemma symm (i j k : ℝ) : allocation i j k = allocation i k j := by
  unfold allocation; rw [mul_comm j k]

lemma Valid.swap {i j k : ℝ} (h : Valid i j k) : Valid i k j := by
  unfold Valid at h ⊢
  have hb : base i k j = base i j k := by
    unfold base; rw [energy_swap,add_comm k j]
  have ho : other i k j = other i j k := by
    unfold other
    rw [show i+k+j=i+j+k by ring,show i^2+k^2+j^2=i^2+j^2+k^2 by ring]
  rw [hb,ho,symm i k j,symm k j i,symm j i k]
  linarith only [h]

lemma Valid.flip {i j k : ℝ} (h : Valid i j k) : Valid j i k := by
  unfold Valid at h ⊢
  have hb : base j i k = base i j k := by
    unfold base; rw [energy_flip,add_comm j i]
  have ho : other j i k = other i j k := by
    unfold other; rw [add_comm j i,add_comm (j^2) (i^2)]
  rw [hb,ho,symm j i k,symm i k j,symm k j i]
  linarith only [h]

lemma Valid.rotate {i j k : ℝ} (h : Valid i j k) : Valid j k i := h.flip.swap

lemma iso {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    base a b b = optimum * area (b+b) (a+b) (a+b) -
      (a^2*π/2 + (b^2-a^2)*arccos (b/(a+b))) := by
  have t : Tri (b+b) (a+b) (a+b) := by constructor <;> linarith
  have h : ang (b+b) (a+b) (a+b) = arccos (b/(a+b)) := by
    unfold ang cosine
    congr 1
    field_simp
    ring
  have hsum := t.angle_sum
  rw [h] at hsum
  unfold base energy
  rw [h]
  linear_combination -a^2/2*hsum

lemma area_lower {a b c w : ℝ} (hh : (w*4)^2 ≤ rad a b c) :
    w ≤ area a b c := (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr (le_sqrt_of_sq_le hh)

lemma est {a b A : ℝ} (hh : (A*4)^2 ≤ rad (b+b) (a+b) (a+b)) :
    (7*π/24)*A ≤ optimum * area (b+b) (a+b) (a+b) :=
  mul_le_mul_of_nonneg_left (area_lower hh) (by positivity)

lemma bound211 : Valid 2 1 1 := by
  have ar := est (a:=2) (b:=1) (A:=2.8284271) (by norm_num [rad])
  have an : (1.2309594:ℝ) ≤ arccos (1/(2+1)) := by
    apply Taylor.lower 3 (by norm_num) (by linarith [pi_gt_d2])
    norm_num [Taylor.C,Nat.factorial]
  unfold Valid
  rw [iso (by norm_num) (by norm_num)]
  norm_num [allocation,pairRow,other]
  linarith only [ar,an,pi_gt_d6,pi_lt_d6]


lemma bound111 : Valid 1 1 1 := by
  have ar := est (a:=1) (b:=1) (A:=1.7320508) (by norm_num [rad])
  unfold Valid
  rw [iso (by norm_num) (by norm_num)]
  norm_num [allocation,pairRow,other]
  linarith only [ar,pi_gt_d6,pi_lt_d6]

lemma bound311 : Valid 3 1 1 := by
  have ar := est (a:=3) (b:=1) (A:=3.8729833) (by norm_num [rad])
  have an : (1.3181160:ℝ) ≤ arccos (1/(3+1)) := by
    apply Taylor.lower 3 (by norm_num) (by linarith [pi_gt_d2])
    norm_num [Taylor.C,Nat.factorial]
  unfold Valid
  rw [iso (by norm_num) (by norm_num)]
  norm_num [allocation,pairRow,other]
  linarith only [ar,an,pi_gt_d6,pi_lt_d6]

lemma bound122 : Valid 1 2 2 := by
  have ar := est (a:=1) (b:=2) (A:=4.4721359) (by norm_num [rad])
  have an : arccos (2/(1+2)) ≤ 0.8410688 := by
    apply Taylor.upper 3 (by norm_num) (by linarith [pi_gt_d2])
    norm_num [Taylor.C,Nat.factorial]
  unfold Valid
  rw [iso (by norm_num) (by norm_num)]
  norm_num [allocation,pairRow,other]
  linarith only [ar,an,pi_gt_d6,pi_lt_d6]

lemma bound133 : Valid 1 3 3 := by
  have ar := est (a:=1) (b:=3) (A:=7.9372539) (by norm_num [rad])
  have an : arccos (3/(1+3)) ≤ 0.7227344 := by
    apply Taylor.upper 3 (by norm_num) (by linarith [pi_gt_d2])
    norm_num [Taylor.C,Nat.factorial]
  unfold Valid
  rw [iso (by norm_num) (by norm_num)]
  norm_num [allocation,pairRow,other]
  linarith only [ar,an,pi_gt_d6,pi_lt_d6]

lemma bound222 : Valid 2 2 2 := by
  have ar := est (a:=2) (b:=2) (A:=6.9282032) (by norm_num [rad])
  unfold Valid
  rw [iso (by norm_num) (by norm_num)]
  norm_num [allocation,pairRow,other]
  linarith only [ar,pi_gt_d6,pi_lt_d6]

lemma bound322 : Valid 3 2 2 := by
  have ar := est (a:=3) (b:=2) (A:=9.1651513) (by norm_num [rad])
  have an : (1.1592794:ℝ) ≤ arccos (2/(3+2)) := by
    apply Taylor.lower 3 (by norm_num) (by linarith [pi_gt_d2])
    norm_num [Taylor.C,Nat.factorial]
  unfold Valid
  rw [iso (by norm_num) (by norm_num)]
  norm_num [allocation,pairRow,other]
  linarith only [ar,an,pi_gt_d6,pi_lt_d6]

lemma bound333 : Valid 3 3 3 := by
  have ar := est (a:=3) (b:=3) (A:=15.5884572) (by norm_num [rad])
  unfold Valid
  rw [iso (by norm_num) (by norm_num)]
  norm_num [allocation,pairRow,other]
  linarith only [ar,pi_gt_d6,pi_lt_d6]

lemma bound123 : Valid 1 2 3 := by norm_num [Valid,base,allocation,pairRow,other,X₀]; linarith

lemma bound233 : Valid 2 3 3 := by
  norm_num [Valid,base,allocation,pairRow,other,X₀,optimum]
  linarith only [tight_cancellation]

end Allocation
open Allocation

theorem check_allocation {i j k : ℝ} (hi : radius i) (hj : radius j) (hk : radius k) :
    allocation i j k + allocation j k i + allocation k i j ≤
    base i j k - (1/10000)*other i j k := by
  change Valid i j k
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl
  · exact bound111
  · exact bound211.rotate
  · exact bound311.rotate
  · exact bound211.flip
  · exact bound122
  · exact bound123
  · exact bound311.flip
  · exact bound123.swap
  · exact bound133
  · exact bound211
  · exact bound122.flip
  · exact bound123.flip
  · exact bound122.rotate
  · exact bound222
  · exact bound322.rotate
  · exact bound123.rotate
  · exact bound322.flip
  · exact bound233
  · exact bound311
  · exact bound123.rotate.rotate
  · exact bound133.flip
  · exact bound123.rotate.flip
  · exact bound322
  · exact bound233.flip
  · exact bound133.rotate
  · exact bound233.rotate
  · exact bound333

end Disk123
