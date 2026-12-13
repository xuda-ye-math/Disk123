import Disk123.Angles.GramTest
import Disk123.Short.ShortLaw

/-!
The angle floors c_i(j, k) (Table 4, `tab:floor` / Lemma `lem:floor`) are unconditional for
every supported triangle. The only remaining geometry premise on long edges is
the area comparison.
-/
noncomputable section
open Real Set Disk123.Table
namespace Disk123.Gram

def C (i j k : Letter) : ℝ := C₀ i j k / (10000:ℝ)
def corner (c x z Y : ℝ) := x^2 + z^2 - 2*c*x*z ≤ Y

lemma corner.swap {c x z Y : ℝ} (h : corner c x z Y) : corner c z x Y := by
  unfold corner at *
  linarith only [h]

lemma extend {c x u z Y t : ℝ} (ht : t ∈ Icc x u)
    (hx : corner c x z Y) (hu : corner c u z Y) : corner c t z Y := by
  have p : 0 ≤ -(1:ℝ)*t^2+(2*c*z)*t+(Y-z^2) :=
    Short.interval_nonnegative zero_le_one ht
      (by unfold corner at hx; linarith only [hx]) (by unfold corner at hu; linarith only [hu])
  unfold corner
  linarith only [p]

def box (c x u z v Y : ℝ) := corner c x z Y ∧ corner c x v Y ∧
    corner c u z Y ∧ corner c u v Y

lemma box.proved {c x u z v Y t s : ℝ} (b : box c x u z v Y) (hx : t ∈ Icc x u)
    (hz : s ∈ Icc z v) : corner c t s Y :=
  (extend hz (extend hx b.1 b.2.2.1).swap (extend hx b.2.1 b.2.2.2).swap).swap

set_option maxHeartbeats 5000000 in
theorem thresholds (i j k : Letter) :
    let c := C i j k
    let a := angleFloor (R i) (R j) (R k)
    let x := R i+R j
    let z := R i+R k
    let Y := (R j+R k)^2
    0 ≤ a ∧ a ≤ 2 ∧ 0 < c ∧ c ≤ Taylor.C 5 a ∧
      box c x (x+2) z (z+2) (Y+7) ∧
      ((low i j k : ℝ) = x ∨ box c x (low i j k) z (z+2) Y) ∧
      ((low i k j : ℝ) = z ∨ box c z (low i k j) x (x+2) Y) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [angleFloor,pairRow,box,corner,C,C₀,low,r,R,row,pair,Taylor.C,Nat.factorial]

theorem from_nonneg (i j k : Letter) {x y z s : ℝ}
    (hx : x ∈ Icc (R i+R j) (R i+R j+2))
    (hy : (R j+R k)^2 ≤ y^2)
    (hz : z ∈ Icc (R i+R k) (R i+R k+2))
    (hs : s ∈ Icc (0:ℝ) 1)
    (h : 0 ≤ det ((R i+s)^2) ((R j+s)^2) ((R k+s)^2) (x^2) (y^2) (z^2)) :
    angleFloor (R i) (R j) (R k) ≤ ang x y z := by
  obtain ⟨ha,hb,hc,hd,p,q,r'⟩ := thresholds i j k
  have xp : 0 < x := by linarith [hx.1,radius_ge (size i),radius_ge (size j)]
  have zp : 0 < z := by linarith [hz.1,radius_ge (size i),radius_ge (size k)]
  apply Taylor.lower 2 ha (by linarith only [hb,pi_gt_d2])
  refine le_trans ?_ hd
  unfold cosine
  rw [div_le_iff₀ (by positivity)]
  by_cases Y : (R j+R k)^2+7 ≤ y^2
  · have b := p.proved hx hz
    unfold corner at b
    linarith only [Y,b]
  by_cases X : x < (low i j k : ℝ)
  · have b := (q.resolve_left (by linarith [hx.1])).proved ⟨hx.1,X.le⟩ hz
    unfold corner at b
    linarith only [hy,b]
  by_cases Z : z < (low i k j : ℝ)
  · have b := (r'.resolve_left (by linarith [hz.1])).proved ⟨hz.1,Z.le⟩ hx
    unfold corner at b
    linarith only [hy,b]
  have hx' : x^2 ∈ Icc ((low i j k:ℝ)^2) ((R i+R j+2)^2) := by
    have t : 0 ≤ (low i j k:ℝ) := by unfold low r; split <;> positivity
    exact ⟨pow_le_pow_left₀ t (le_of_not_gt X) 2,pow_le_pow_left₀ xp.le hx.2 2⟩
  have hz' : z^2 ∈ Icc ((low i k j:ℝ)^2) ((R i+R k+2)^2) := by
    have t : 0 ≤ (low i k j:ℝ) := by unfold low r; split <;> positivity
    exact ⟨pow_le_pow_left₀ t (le_of_not_gt Z) 2,pow_le_pow_left₀ zp.le hz.2 2⟩
  have u := nonneg i j k hx' ⟨hy,le_of_not_ge Y⟩ hz' hs
  rw [form_eq] at u
  have pos : (0:ℝ) ≤ L₀ i j k / (100:ℝ) := by
    apply div_nonneg _ (by norm_num)
    have v : (0:ℤ) ≤ L₀ i j k := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel
    exact_mod_cast v
  have bound := mul_nonneg pos h
  have d : (x^2+z^2-y^2)^2 ≤ (C i j k*(2*x*z))^2 := by
    unfold C
    linarith only [u,bound]
  exact le_of_sq_le_sq d (by positivity)

theorem floor_bound (t : Cell) (g : t.gaps) (s : t.supported) : t.lower ≤ t.angle := by
  obtain ⟨a,b,⟨q,m,p,_,u⟩,_,_⟩ := s
  have hx : t.side ∈ Icc (R t.i+R t.j) (R t.i+R t.j+2) :=
    ⟨le_add_of_nonneg_right g.1.1,add_le_add le_rfl g.1.2.le⟩
  have hy : (R t.j+R t.k)^2 ≤ t.turn.side^2 :=
    pow_le_pow_left₀ (by linarith [radius_ge (size t.j),radius_ge (size t.k)])
      (le_add_of_nonneg_right g.2.1.1) 2
  have hz : t.turn.turn.side ∈ Icc (R t.i+R t.k) (R t.i+R t.k+2) := by
    rw [add_comm (R t.i) (R t.k)]
    exact ⟨le_add_of_nonneg_right g.2.2.1,add_le_add le_rfl g.2.2.2.le⟩
  exact from_nonneg t.i t.j t.k hx hy hz ⟨b.1.le,b.2.le⟩ (zero u).ge

def LongArea : Prop :=
  ∀ t : Cell, t.gaps → t.supported → (3/5 < t.a ∨ 3/5 < t.b ∨ 3/5 < t.c) →
    t.start + t.total Cell.charge ≤ optimum*t.A - t.total Cell.sector

theorem maximum (geom : HasFM) (t : LongArea) (e : EdgeLaw) :
    IsGreatest {δ | ∃ P : Set Disk, IsPacking P ∧ density P = δ} (7 * π / 24) :=
  Short.maximum geom (fun x g s d => ⟨floor_bound x g s,t x g s d⟩) e

end Disk123.Gram
