import Disk123.Stability.RatioWindow
import Disk123.Round.Limit

/-!
Center counts in round observation windows. Closed squares may count a
point on a grid line twice. We only add their counts for an upper bound.
For the lower bound we use the total area of all disks with centers inside.
-/
noncomputable section
open Real Filter Topology MeasureTheory Metric
open scoped Classical
namespace Disk123

def roundCount (P : Set Disk) (c : ℂ) (R r : ℝ) :=
  {a : Disk | a ∈ P ∧ center a ∈ closedBall c R ∧ a.r = r}.ncard

namespace Round
variable {P : Set Disk} {s R r : ℝ}

private lemma union_count (f : Key → Set Disk) (F : Finset Key) :
    (⋃ k ∈ F, f k).ncard ≤ ∑ k ∈ F, (f k).ncard := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert k F hk ih =>
    rw [Finset.set_biUnion_insert,Finset.sum_insert hk]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

lemma count_cover (g : IsPacking P) (c : ℂ) (r : ℝ) {F : Finset Key}
    (h : closedBall c R ⊆ ⋃ k ∈ F, tile s k) :
    (roundCount P c R r : ℝ) ≤ ∑ k ∈ F, (centerCount P (base s k) s r : ℝ) := by
  let f (k : Key) := {a : Disk | a ∈ P ∧ center a ∈ square (base s k) s ∧ a.r = r}
  have fin : (⋃ k ∈ F, f k).Finite := by
    apply F.finite_toSet.biUnion
    intro k _
    apply (g.finite_near (base s k) s).subset
    rintro a ⟨ha,⟨x,y,z,w⟩,_⟩
    simp only [center] at x y z w
    exact ⟨ha,by linarith,by linarith,by linarith,by linarith⟩
  have n : roundCount P c R r ≤ ∑ k ∈ F, centerCount P (base s k) s r := by
    apply le_trans _ (union_count f F)
    apply Set.ncard_le_ncard _ fin
    rintro a ⟨ha,v,e⟩
    obtain ⟨k,hk,u⟩ := Set.mem_iUnion₂.mp (h v)
    exact Set.mem_iUnion₂.mpr ⟨k,hk,ha,outer u,e⟩
  exact_mod_cast n

/-- Upper bound on a single tile for a count plus a multiple of covered area. -/
lemma count_tile (l : Power.LongArea) (e : Power.EdgeLaw) (g : IsPacking P)
    (hr : radius r) (h : 40 < s) (k : Key) :
    (centerCount P (base s k) s r : ℝ) + 300000000*volume.real (tile s k ∩ covered P)
      ≤ (1/48+300000000*optimum)*(s+30)^2 := by
  have p := (le_abs_self _).trans (Ratio.window l e hr g (base s k) h)
  have q : volume.real (tile s k ∩ covered P) ≤
      volume.real (square (base s k) s ∩ covered P) :=
    measureReal_mono (fun _ x => ⟨outer x.1,x.2⟩)
      (measure_ne_top_of_subset (Set.inter_subset_left.trans (square_subset _ (by linarith)))
        measure_closedBall_lt_top.ne)
  have t : 7/8 ≤ optimum := by unfold optimum; linarith [pi_gt_three]
  have b := mul_nonneg (sub_nonneg.mpr t) (show 0 ≤ 48*s+864 by linarith)
  linarith only [p,q,b,h]

theorem count_area (l : Power.LongArea) (e : Power.EdgeLaw) (g : IsPacking P)
    (c : ℂ) (hr : radius r) (h : 40 < s) (p : 0 ≤ R) :
    ((roundCount P c R r : ℝ) + 300000000*volume.real (closedBall c R ∩ covered P))*s^2
      ≤ π*(R+4*s)^2*((1/48+300000000*optimum)*(s+30)^2) := by
  have hs : 0 < s := by linarith
  obtain ⟨F,a,b⟩ := sandwich c R hs
  have n := measureReal_mono (μ:=volume) b measure_closedBall_lt_top.ne
  rw [total hs,area c (by positivity)] at n
  have v : volume.real (closedBall c R ∩ covered P) ≤
      ∑ k ∈ F, volume.real (tile s k ∩ covered P) := by
    rw [← captured g hs F]
    exact measureReal_mono (fun z q => ⟨a q.1,q.2⟩)
      (measure_ne_top_of_subset (Set.inter_subset_left.trans b) measure_closedBall_lt_top.ne)
  have d := add_le_add (count_cover g c r a)
    (mul_le_mul_of_nonneg_left v (show (0:ℝ) ≤ 300000000 by norm_num))
  rw [Finset.mul_sum,← Finset.sum_add_distrib] at d
  have t := d.trans (Finset.sum_le_sum (fun k _ => count_tile l e g hr h k))
  rw [Finset.sum_const,nsmul_eq_mul] at t
  apply (mul_le_mul_of_nonneg_right t (sq_nonneg s)).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right n (by unfold optimum; positivity)

private lemma finite_centers (g : IsPacking P) (c : ℂ) (R : ℝ) :
    {a : Disk | a ∈ P ∧ center a ∈ closedBall c R}.Finite := by
  apply (g.finite_near (⟨c.re-R,c.im-R⟩ : ℂ) (2*R)).subset
  rintro a ⟨ha,h⟩
  have v : ‖center a - c‖ ≤ R := by simpa [mem_closedBall,dist_eq_norm] using h
  have x := abs_le.mp ((Complex.abs_re_le_norm (center a - c)).trans v)
  have y := abs_le.mp ((Complex.abs_im_le_norm (center a - c)).trans v)
  simp only [Complex.sub_re,Complex.sub_im,center] at x y
  exact ⟨ha,by dsimp; linarith,by dsimp; linarith,by dsimp; linarith,by dsimp; linarith⟩

private lemma mass_count (g : IsPacking P) (c : ℂ) (R : ℝ) :
    (∑ a ∈ (finite_centers g c R).toFinset, a.r^2) =
      (roundCount P c R 1 : ℝ) + 4*roundCount P c R 2 + 9*roundCount P c R 3 := by
  let t := (finite_centers g c R).toFinset
  have ct (x : ℝ) : (roundCount P c R x : ℝ) = ∑ a ∈ t, if a.r = x then (1:ℝ) else 0 := by
    rw [Finset.sum_boole,roundCount,← Set.ncard_coe_finset]
    have q : {a : Disk | a ∈ P ∧ center a ∈ closedBall c R ∧ a.r = x} =
        ↑(t.filter fun a => a.r = x) := by
      ext
      simp only [t,Finset.mem_coe,Finset.mem_filter,Set.Finite.mem_toFinset,
        Set.mem_ofPred_eq,and_assoc]
    rw [q]
  rw [ct,ct,ct,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rcases g.size a ((finite_centers g c R).mem_toFinset.mp ha).1 with h | h | h <;>
    norm_num [h]

/-- Every disk meeting the inner observation ball has its center in the full ball. -/
lemma inner_mass (g : IsPacking P) (c : ℂ) (R : ℝ) :
    volume.real (closedBall c (R-3) ∩ covered P) ≤
      π*((roundCount P c R 1 : ℝ) + 4*roundCount P c R 2 + 9*roundCount P c R 3) := by
  let t := (finite_centers g c R).toFinset
  have sub : closedBall c (R-3) ∩ covered P ⊆ ⋃ a ∈ t, diskSet a := by
    rintro z ⟨hz,h⟩
    obtain ⟨a,ha,za⟩ := Set.mem_iUnion₂.mp h
    refine Set.mem_iUnion₂.mpr ⟨a,(finite_centers g c R).mem_toFinset.mpr ⟨ha,?_⟩,za⟩
    rw [mem_closedBall] at hz ⊢
    rw [diskSet,mem_closedBall,dist_comm] at za
    linarith only [dist_triangle (center a) z c,radius_le (g.size a ha),za,hz]
  rw [← mass_count g c R,Finset.mul_sum]
  apply (measureReal_mono sub (measure_biUnion_ne_top (f := diskSet) t.finite_toSet
    (fun _ _ => measure_closedBall_lt_top.ne))).trans
  apply (measureReal_biUnion_finset_le t diskSet).trans_eq
  exact Finset.sum_congr rfl fun a ha =>
    disk_area a (g.size a ((finite_centers g c R).mem_toFinset.mp ha).1)

lemma mass_area (g : IsPacking P) (c : ℂ) (p : 3 ≤ R) :
    volume.real (closedBall c R ∩ covered P) ≤
      π*((roundCount P c R 1 : ℝ) + 4*roundCount P c R 2 + 9*roundCount P c R 3) + 6*π*R := by
  have sub : closedBall c (R-3) ⊆ closedBall c R := closedBall_subset_closedBall (by linarith)
  have a : closedBall c R ∩ covered P ⊆ (closedBall c (R-3) ∩ covered P) ∪
      (closedBall c R \ closedBall c (R-3)) := by
    rintro z ⟨x,y⟩
    by_cases h : z ∈ closedBall c (R-3)
    · exact Or.inl ⟨h,y⟩
    · exact Or.inr ⟨x,h⟩
  have t := (measureReal_mono (μ:=volume) a (measure_ne_top_of_subset
    (Set.union_subset (Set.inter_subset_left.trans sub) Set.sdiff_subset)
      measure_closedBall_lt_top.ne)).trans (measureReal_union_le _ _)
  rw [measureReal_sdiff sub measurableSet_closedBall measure_closedBall_lt_top.ne,
    area c (by linarith : 0 ≤ R),area c (by linarith : 0 ≤ R-3)] at t
  linarith only [t,inner_mass g c R,pi_pos]


def ceilingAt (P : Set Disk) (c : ℂ) (R : ℝ) :=
  (1/48+300000000*optimum)/optimum * adjust 4 30 R - 300000000*roundFraction P c R

lemma count_upper (l : Power.LongArea) (e : Power.EdgeLaw) (g : IsPacking P)
    (c : ℂ) (hr : radius r) (p : 0 < R) (h : 40 < √R) :
    (roundCount P c R r : ℝ)/(π*R^2) ≤ ceilingAt P c R := by
  have q : 0 < optimum := by unfold optimum; positivity
  have a := count_area l e g c hr h p.le
  have b := congrArg ((1/48+300000000*optimum)/optimum * ·) (rescale 4 30 p)
  change _ * _ = _ * _ at b
  rw [mul_left_comm _ (π*(R+4*√R)^2),← mul_assoc _ optimum,div_mul_cancel₀ _ q.ne'] at b
  unfold ceilingAt roundFraction
  rw [le_sub_iff_add_le,← mul_div_assoc,← add_div,div_le_iff₀ (by positivity : 0 < π*R^2)]
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (√R)^2)).mp
  linarith only [a,b]

lemma count_lower (l : Power.LongArea) (e : Power.EdgeLaw) (g : IsPacking P)
    (c : ℂ) (hr : radius r) (p : 3 ≤ R) (h : 40 < √R) :
    roundFraction P c R/π - (6/π)/R - 13*ceilingAt P c R ≤
      (roundCount P c R r : ℝ)/(π*R^2) := by
  have pos : 0 < R := by linarith
  have a : roundFraction P c R/π - (6/π)/R ≤
      (roundCount P c R 1 : ℝ)/(π*R^2) + 4*((roundCount P c R 2 : ℝ)/(π*R^2)) +
        9*((roundCount P c R 3 : ℝ)/(π*R^2)) := by
    unfold roundFraction
    have m := mass_area g c p
    field_simp
    linarith only [m]
  have a₁ := count_upper l e g c (r:=1) (by simp [radius]) pos h
  have a₂ := count_upper l e g c (r:=2) (by simp [radius]) pos h
  have a₃ := count_upper l e g c (r:=3) (by simp [radius]) pos h
  rcases hr with rfl|rfl|rfl <;> linarith only [a,a₁,a₂,a₃]

/-- Uniform transfer to moving round windows, with a possibly different packing
at each index. No hypothesis on a limiting proportion of any size is needed. -/
theorem frequencies (l : Power.LongArea) (e : Power.EdgeLaw)
    {ι : Type*} {F : Filter ι} (P : ι → Set Disk) (c : ι → ℂ) (R : ι → ℝ)
    (g : ∀ n, IsPacking (P n)) (large : Tendsto R F atTop)
    (dense : Tendsto (fun n => roundFraction (P n) (c n) (R n)) F (𝓝 optimum))
    (hr : radius r) :
    Tendsto (fun n => (roundCount (P n) (c n) (R n) r:ℝ)/(π*(R n)^2)) F (𝓝 (1/48)) := by
  have pos : 0 < optimum := by unfold optimum; positivity
  have u : Tendsto (fun n => ceilingAt (P n) (c n) (R n)) F (𝓝 (1/48)) := by
    have t := (((convergence 4 30).comp large).const_mul
      ((1/48+300000000*optimum)/optimum)).sub (dense.const_mul 300000000)
    rw [div_mul_cancel₀ _ pos.ne',add_sub_cancel_right] at t
    exact t
  have v := ((dense.div_const π).sub
    ((tendsto_const_nhds (x:=6/π)).div_atTop large)).sub (u.const_mul 13)
  rw [show optimum/π - 0 - 13*(1/48) = 1/48 by unfold optimum; field_simp; ring] at v
  have hs := (tendsto_sqrt_atTop.comp large).eventually (eventually_gt_atTop (40:ℝ))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' v u
  · filter_upwards [hs,large.eventually (eventually_ge_atTop (3:ℝ))] with n h p
    exact count_lower l e (g n) (c n) hr p h
  · filter_upwards [hs,large.eventually (eventually_gt_atTop (0:ℝ))] with n h p
    exact count_upper l e (g n) (c n) hr p h

end Disk123.Round
