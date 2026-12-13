import Disk123.Stability.Loss

/-! Equality for arbitrary packings. The criterion is valid for any
choices of saturation and of regular refinement at every scale. -/
noncomputable section
open Real Filter MeasureTheory Topology
open scoped Classical
namespace Disk123.Trim
variable {P : Set Disk} {g : IsPacking P}

abbrev Choices (g : IsPacking P) := ∀ L : ℝ, 40 < L → Record g L
theorem choices_exist (g : IsPacking P) : Nonempty (Choices g) :=
  ⟨fun _ h => Classical.choice (available g h)⟩

def score (c : Choices g) (L : ℝ) :=
  if h : 40 < L then (c L h).defect/L^2 else 0

variable (l : Power.LongArea) (e : Power.EdgeLaw) (c : Choices g)
include l e

theorem sides {L : ℝ} (h : 40 < L) :
    0 ≤ score c L ∧ score c L / 10000 - 24/L ≤ optimum - fraction P 0 L ∧
    optimum - fraction P 0 L ≤ 6000000 * score c L := by
  rw [score,dite_eq_left h]
  exact (c L h).normalized l e

theorem criterion : density P = 7*π/24 ↔ liminf (score c) atTop = 0 := by
  have u : Tendsto (fun L : ℝ => 24/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have a : ∀ᶠ L in atTop, 0 ≤ score c L := by
    filter_upwards [eventually_gt_atTop (40:ℝ)] with L h using (sides l e c h).1
  have b : ∀ᶠ L in atTop, score c L ≤ 10000 * (optimum+1) := by
    filter_upwards [eventually_gt_atTop (40:ℝ),u.eventually (gt_mem_nhds zero_lt_one)]
      with L h v
    have z : 0 ≤ fraction P 0 L := div_nonneg measureReal_nonneg (sq_nonneg _)
    linarith only [(sides l e c h).2.1,z,show 24/L < 1 from v]
  have k := isCoboundedUnder_ge_of_eventually_le _ b
  have z := le_liminf_of_le k a
  change density P = optimum ↔ _
  constructor
  · intro p
    apply le_antisymm _ z
    by_contra! q
    obtain ⟨x,hx,v⟩ := exists_between q
    have ev := eventually_lt_of_lt_liminf v (isBoundedUnder_of_eventually_ge a)
    have f : ∀ᶠ L in atTop, fraction P 0 L ≤ optimum-x/20000 := by
      filter_upwards [ev,eventually_gt_atTop (40:ℝ),
        u.eventually (gt_mem_nhds (by positivity : 0 < x/20000))] with L t h w
      linarith only [(sides l e c h).2.1,t,show 24/L < x/20000 from w]
    have r : density P ≤ optimum-x/20000 := limsup_le_of_le
      (isCoboundedUnder_le_of_eventually_le _ (x:=0) (Eventually.of_forall fun _ =>
        div_nonneg measureReal_nonneg (sq_nonneg _))) f
    linarith only [p,r,hx]
  · intro p
    apply le_antisymm ((Power.bound l e).plane g (fun _ => 0))
    by_contra! q
    obtain ⟨x,hx,v⟩ := exists_between q
    have ev := eventually_lt_of_limsup_lt hx (fraction_bdd P 0)
    have f : ∀ᶠ L in atTop, (optimum-x)/6000000 ≤ score c L := by
      filter_upwards [ev,eventually_gt_atTop (40:ℝ)] with L t h
      linarith only [(sides l e c h).2.2,t]
    linarith only [le_liminf_of_le k f,p,v]

theorem along {ι : Type*} {F : Filter ι} {L : ι → ℝ} (large : Tendsto L F atTop) :
    Tendsto (fun n => fraction P 0 (L n)) F (𝓝 (7*π/24)) ↔
    Tendsto (fun n => score c (L n)) F (𝓝 0) := by
  have u : Tendsto (fun n => 24/L n) F (𝓝 0) := tendsto_const_nhds.div_atTop large
  have b := large.eventually (eventually_gt_atTop (40:ℝ))
  change Tendsto _ F (𝓝 optimum) ↔ _
  constructor
  · intro h
    have t := (((tendsto_const_nhds (x:=optimum)).sub h).add u).const_mul 10000
    rw [sub_self,zero_add,mul_zero] at t
    apply squeeze_zero' _ _ t
    · filter_upwards [b] with n v using (sides l e c v).1
    · filter_upwards [b] with n v
      linarith only [(sides l e c v).2.1]
  · intro h
    have low := (tendsto_const_nhds (x:=optimum)).sub (h.const_mul 6000000)
    have high := (tendsto_const_nhds (x:=optimum)).add u
    rw [mul_zero,sub_zero] at low
    rw [add_zero] at high
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
    · filter_upwards [b] with n v
      linarith only [(sides l e c v).2.2]
    · filter_upwards [b] with n v
      linarith only [(sides l e c v).1,(sides l e c v).2.1]
end Disk123.Trim
