import Disk123.Stability.RatioWindow

/-!
Along *any* family of asymptotically optimal squares, even when
the packing itself changes, the centre intensities tend to 1/48.
-/
noncomputable section
open Real MeasureTheory Filter Topology
namespace Disk123.Ratio

theorem frequencies (l : Power.LongArea) (e : Power.EdgeLaw)
    {ι : Type*} {F : Filter ι} (P : ι → Set Disk) (c : ι → ℂ) (L : ι → ℝ)
    (g : ∀ n, IsPacking (P n)) (large : Tendsto L F atTop)
    (dense : Tendsto (fun n => fraction (P n) (c n) (L n)) F (𝓝 (7*π/24)))
    {r : ℝ} (hr : radius r) :
    Tendsto (fun n => (centerCount (P n) (c n) (L n) r:ℝ)/(L n)^2) F (𝓝 (1/48)) := by
  have u : Tendsto (fun n => 12/L n) F (𝓝 0) := tendsto_const_nhds.div_atTop large
  have v : Tendsto (fun n => 1/L n) F (𝓝 0) := tendsto_const_nhds.div_atTop large
  change Tendsto _ F (𝓝 optimum) at dense
  have t := (((((limit_shift 6).comp large).sub dense).add u).const_mul 300000000).add v
  rw [sub_self,zero_add,mul_zero,zero_add] at t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ t
  filter_upwards [large.eventually (eventually_gt_atTop (40:ℝ))] with n h
  have p : 0 < L n := by linarith
  have b := window l e hr (g n) (c n) h
  rw [Real.norm_eq_abs,show (centerCount (P n) (c n) (L n) r:ℝ)/(L n)^2-1/48 =
    ((centerCount (P n) (c n) (L n) r:ℝ)-(L n)^2/48)/(L n)^2 by field_simp]
  rw [abs_div,abs_of_pos (by positivity : 0 < L n ^ 2)]
  refine (div_le_div_of_nonneg_right b (sq_nonneg _)).trans_eq ?_
  dsimp only [Function.comp_apply,fraction]
  field_simp

end Disk123.Ratio
