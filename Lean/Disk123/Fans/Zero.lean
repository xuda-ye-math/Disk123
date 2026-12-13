import Disk123.Fans.Crown
import Disk123.Incidence.Near

/-!
A direct kernel check of B ≥ 0 whenever the tight angles total 2*pi.
A short graph inequality suffices after classifying angle multiplicities.
-/
noncomputable section
open Real Finset
open Disk123.Near
namespace Disk123.Table

private def spec1 (a b c d e f : ℕ) : Bool :=
  decide (6283185 < 1047197*a+1230959*b+1318116*c+1459455*d+1570796*e+1696124*f ∨
    1047198*a+1230960*b+1318117*c+1459456*d+1570797*e+1696125*f < 6283186 ∨
    b=0 ∧ c=0 ∧ d=0 ∧ f=0)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem check1 : six 6 spec1 = true := by decide +kernel

private lemma class1 (a b c d e f : ℕ)
    (l : 1047197*(a:ℝ)+1230959*b+1318116*c+1459455*d+1570796*e+1696124*f ≤ 2000000*π+1/10)
    (u : 2000000*π-1/10 ≤ 1047198*(a:ℝ)+1230960*b+1318117*c+1459456*d+1570797*e+1696125*f) :
    b=0 ∧ c=0 ∧ d=0 ∧ f=0 := by
  have hl : 1047197*a+1230959*b+1318116*c+1459455*d+1570796*e+1696124*f < 6283186 := by
    exact_mod_cast (show 1047197*(a:ℝ)+1230959*b+1318116*c+1459455*d+1570796*e+1696124*f < 6283186
      by linarith only [l,pi_lt_d20])
  have hu : 6283185 < 1047198*a+1230960*b+1318117*c+1459456*d+1570797*e+1696125*f := by
    exact_mod_cast (show 6283185 < 1047198*(a:ℝ)+1230960*b+1318117*c+1459456*d+1570797*e+1696125*f
      by linarith only [u,pi_gt_d20])
  have ht := six_sound check1 (show a+b+c+d+e+f ≤ 6 by omega)
  unfold spec1 at ht
  have he := of_decide_eq_true ht
  exact (he.resolve_left (by omega)).resolve_left (by omega)

private def spec2 (a b c d e f : ℕ) : Bool :=
  decide (6283185 < 679673*a+841068*b+927295*c+1047197*d+1159279*e+1287002*f ∨
    679674*a+841069*b+927296*c+1047198*d+1159280*e+1287003*f < 6283186 ∨
    a=0 ∧ b=0 ∧ e=0 ∧ c=2*f)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem check2 : six 9 spec2 = true := by decide +kernel

private lemma class2 (a b c d e f : ℕ)
    (l : 679673*(a:ℝ)+841068*b+927295*c+1047197*d+1159279*e+1287002*f ≤ 2000000*π+1/10)
    (u : 2000000*π-1/10 ≤ 679674*(a:ℝ)+841069*b+927296*c+1047198*d+1159280*e+1287003*f) :
    a=0 ∧ b=0 ∧ e=0 ∧ c=2*f := by
  have hl : 679673*a+841068*b+927295*c+1047197*d+1159279*e+1287002*f < 6283186 := by
    exact_mod_cast (show 679673*(a:ℝ)+841068*b+927295*c+1047197*d+1159279*e+1287002*f < 6283186
      by linarith only [l,pi_lt_d20])
  have hu : 6283185 < 679674*a+841069*b+927296*c+1047198*d+1159280*e+1287003*f := by
    exact_mod_cast (show 6283185 < 679674*(a:ℝ)+841069*b+927296*c+1047198*d+1159280*e+1287003*f
      by linarith only [u,pi_gt_d20])
  have ht := six_sound check2 (show a+b+c+d+e+f ≤ 9 by omega)
  unfold spec2 at ht
  have he := of_decide_eq_true ht
  exact (he.resolve_left (by omega)).resolve_left (by omega)

private def spec3 (a b c d e f : ℕ) : Bool :=
  decide (6283185 < 505360*a+643501*b+722734*c+823033*d+927295*e+1047197*f ∨
    505361*a+643502*b+722735*c+823034*d+927296*e+1047198*f < 6283186 ∨
    a=0 ∧ c=0 ∧ d=0 ∧ b=e)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem check3 : six 12 spec3 = true := by decide +kernel

private lemma class3 (a b c d e f : ℕ)
    (l : 505360*(a:ℝ)+643501*b+722734*c+823033*d+927295*e+1047197*f ≤ 2000000*π+1/10)
    (u : 2000000*π-1/10 ≤ 505361*(a:ℝ)+643502*b+722735*c+823034*d+927296*e+1047198*f) :
    a=0 ∧ c=0 ∧ d=0 ∧ b=e := by
  have hl : 505360*a+643501*b+722734*c+823033*d+927295*e+1047197*f < 6283186 := by
    exact_mod_cast (show 505360*(a:ℝ)+643501*b+722734*c+823033*d+927295*e+1047197*f < 6283186
      by linarith only [l,pi_lt_d20])
  have hu : 6283185 < 505361*a+643502*b+722735*c+823034*d+927296*e+1047198*f := by
    exact_mod_cast (show 6283185 < 505361*(a:ℝ)+643502*b+722735*c+823034*d+927296*e+1047198*f
      by linarith only [u,pi_gt_d20])
  have ht := six_sound check3 (show a+b+c+d+e+f ≤ 12 by omega)
  unfold spec3 at ht
  have he := of_decide_eq_true ht
  exact (he.resolve_left (by omega)).resolve_left (by omega)

def mask (i j k : Letter) :=
  if i.val = 0 then pairRow (R j*R k) 0 1 1 1 0 1
  else if i.val = 1 then pairRow (R j*R k) 1 1 0 0 1 0
  else pairRow (R j*R k) 1 0 1 1 0 0

def adjust (i j k : Letter) : ℝ :=
  if i.val = 0 then 0
  else if i.val = 1 then
    pairRow (R j*R k) 0 0 (X₀+2611/100000) 0 0 (-2*(X₀+2611/100000))
  else pairRow (R j*R k) 0 (-2611/100000) 0 0 (2611/100000) 0

lemma mask_nonneg (i j k : Letter) : 0 ≤ mask i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [mask,pairRow,R]

set_option maxHeartbeats 2000000 in
lemma allowed_correct (i j k : Letter) (h : mask i j k = 0) :
    allowed i j k = true ∧ allocation (R i) (R j) (R k) =
      ((zcost i j k:ℝ)-10000)/100000 + adjust i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [mask,R,pairRow] at h
  all_goals norm_num [allowed,allocation,adjust,zcost,pair,pairRow,R] <;> ring


lemma pair_succ (x a b c d e f : ℝ) : pairRow x a b c d e f + 1 =
    pairRow x (a+1) (b+1) (c+1) (d+1) (e+1) (f+1) := by
  unfold pairRow
  split_ifs <;> rfl

namespace Crown
variable {Z : Type} [Fintype Z] (c : Crown Z)

lemma identities (hd : |c.defect| ≤ 1/10000000) :
    (∑ z, mask c.i (c.w z) (c.w (c.next z))) = 0 ∧
    (∑ z, adjust c.i (c.w z) (c.w (c.next z))) = 0 := by
  have hl := sum_le_sum (s:=univ) (fun z _ => (tight_bounds c.i (c.w z) (c.w (c.next z))).1)
  have hu := sum_le_sum (s:=univ) (fun z _ => (tight_bounds c.i (c.w z) (c.w (c.next z))).2)
  unfold Crown.defect angle at hd
  obtain ⟨e₀,e₁⟩ := abs_le.mp hd
  rw [← Finset.mul_sum] at hl hu
  replace hl := hl.trans (show _ ≤ 2000000*π+1/10 by linarith only [e₀])
  replace hu := le_trans (show 2000000*π-1/10 ≤ _ by linarith only [e₁]) hu
  let f := fun z => R (c.w z)
  let g := fun z => R (c.w (c.next z))
  have w := weighted univ f g (fun _ _ => ⟨size _,size _⟩)
  let n := tally univ f g
  dsimp only [f,g] at w
  generalize c.i = i at hl hu ⊢
  fin_cases i
  · norm_num [microradians,pair_succ,w] at hl hu
    have q := class1 (n 1) (n 2) (n 3) (n 4) (n 6) (n 9)
      (by linarith only [hl]) (by linarith only [hu])
    dsimp only [n,f,g] at q
    norm_num [mask,adjust,w,q.1,q.2.1,q.2.2.1,q.2.2.2]
  · norm_num [microradians,pair_succ,w] at hl hu
    have q := class2 (n 1) (n 2) (n 3) (n 4) (n 6) (n 9)
      (by linarith only [hl]) (by linarith only [hu])
    dsimp only [n,f,g] at q
    norm_num [mask,adjust,w,q.1,q.2.1,q.2.2.1,q.2.2.2]
    ring
  · norm_num [microradians,pair_succ,w] at hl hu
    have q := class3 (n 1) (n 2) (n 3) (n 4) (n 6) (n 9)
      (by linarith only [hl]) (by linarith only [hu])
    dsimp only [n,f,g] at q
    norm_num [mask,adjust,w,q.1,q.2.1,q.2.2.1,q.2.2.2]


theorem near_balance (hd : |c.defect| ≤ 1/10000000) : 0 ≤ c.balance := by
  obtain ⟨hm,ha⟩ := c.identities hd
  have ok (z : Z) := allowed_correct c.i (c.w z) (c.w (c.next z))
    ((sum_eq_zero_iff_of_nonneg (fun _ _ => mask_nonneg _ _ _)).mp hm z (mem_univ _))
  have test (z : Z) : testZero (c.patch z) = true := by
    have a := (ok (c.next.symm (c.next.symm z))).1
    have b := (ok (c.next.symm z)).1
    simp only [Equiv.apply_symm_apply] at a b
    simp only [testZero,patch,a,b,(ok z).1,(ok (c.next z)).1,Bool.and_self]
  let p := fun u => (zlabel c.i u : ℝ) / 100000
  let v := fun z => c.cost z - adjust c.i (c.w z) (c.w (c.next z))
  have g (z : Z) : p (target (c.patch z)) ≤ p (source (c.patch z)) + v z := by
    have h : (zlabel c.i (target (c.patch z)) : ℝ) + 20000 ≤
        zlabel c.i (source (c.patch z)) + (zcost c.i (c.w z) (c.w (c.next z)) : ℝ) +
        (raw (c.patch z) : ℝ) := by exact_mod_cast zarc (c.patch z) (test z)
    unfold p v cost W
    linarith only [h,(ok z).2]
  have q := c.sum_of_steps p v g
  unfold v at q
  rwa [sum_sub_distrib,ha,sub_zero] at q

theorem zero_balance (hd : c.defect = 0) : 0 ≤ c.balance :=
  c.near_balance (by rw [hd]; norm_num)

end Crown
end Disk123.Table
