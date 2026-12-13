import Disk123.Round.Grid

/-! Compare counts in a round window with the inner and outer grids.
No convergence is assumed for the original packing. -/
noncomputable section
open Real MeasureTheory Filter Metric Topology Set
namespace Disk123
def roundFraction (P : Set Disk) (c : ℂ) (r : ℝ) :=
  volume.real (closedBall c r ∩ covered P)/(π*r^2)

namespace Round
variable {s r : ℝ} {P : Set Disk}

lemma captured (g : IsPacking P) (h : 0 < s) (F : Finset Key) :
    volume.real ((⋃ k ∈ F, tile s k) ∩ covered P) =
      ∑ k ∈ F, volume.real (tile s k ∩ covered P) := by
  simp_rw [iUnion_inter]
  refine measureReal_biUnion_finset ?_ (fun _ _ => tile_meas.inter g.measurable)
    (fun k _ => measure_ne_top_of_subset inter_subset_left (tile_fin h k))
  intro i a j b e
  exact Disjoint.mono inter_subset_left inter_subset_left (distinct h F a b e)

lemma within (cert : SaturatedUpper) (g : IsPacking P) (h : 40 < s)
    (k : Key) : volume.real (tile s k ∩ covered P) ≤ optimum*(s+12)^2 := by
  have hp : 0 < s := by linarith
  apply le_trans _ (cert.window g (base s k) h)
  exact measureReal_mono (fun _ x => ⟨outer x.1,x.2⟩)
    (measure_ne_top_of_subset (inter_subset_left.trans (square_subset _ hp.le))
      measure_closedBall_lt_top.ne)

lemma fills (u : Rows) (h : 141 ≤ s) (k : Key) :
    optimum*(s-141)^2 ≤ volume.real (tile s k ∩ covered u.pattern) := by
  have hp : 0 < s := by linarith
  rw [show s-141 = s-1-140 by ring]
  apply (u.lower (base s k) (by linarith : 140 ≤ s-1)).trans
  exact measureReal_mono (fun _ x => ⟨inner x.1,x.2⟩)
    (measure_ne_top_of_subset inter_subset_left (tile_fin hp k))

theorem upper {d : ℝ} (g : IsPacking P)
    (bound : ∀ k : Key, volume.real (tile s k ∩ covered P) ≤ optimum*(s+d)^2)
    (c : ℂ) (h : 0 < s) (hr : 0 ≤ r) :
    volume.real (closedBall c r ∩ covered P)*s^2 ≤ π*(r+4*s)^2*(optimum*(s+d)^2) := by
  obtain ⟨F,a,b⟩ := sandwich c r h
  have n := measureReal_mono (μ:=volume) b measure_closedBall_lt_top.ne
  rw [total h,area c (by positivity)] at n
  have t : volume.real (closedBall c r ∩ covered P) ≤ (F.card:ℝ)*(optimum*(s+d)^2) := by
    calc
      _ ≤ volume.real ((⋃ k ∈ F, tile s k) ∩ covered P) :=
        measureReal_mono (fun z q => ⟨a q.1,q.2⟩)
          (measure_ne_top_of_subset (inter_subset_left.trans b) measure_closedBall_lt_top.ne)
      _ = _ := captured g h F
      _ ≤ ∑ _ ∈ F, optimum*(s+d)^2 := Finset.sum_le_sum fun k _ => bound k
      _ = _ := by simp
  calc
    _ ≤ (F.card:ℝ)*(optimum*(s+d)^2)*s^2 := mul_le_mul_of_nonneg_right t (sq_nonneg _)
    _ = (F.card:ℝ)*s^2*(optimum*(s+d)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right n (by unfold optimum; positivity)

/-- An inscribed union of grid squares transfers any uniform per-tile
lower bound to the round observation window. -/
theorem lower_of_tiles (g : IsPacking P) (c : ℂ) (p : 0 < s) (hr : 4*s ≤ r)
    {w : ℝ} (hw : 0 ≤ w) (bound : ∀ k : Key, w ≤ volume.real (tile s k ∩ covered P)) :
    π*(r-4*s)^2*w ≤ volume.real (closedBall c r ∩ covered P)*s^2 := by
  obtain ⟨F,a,b⟩ := sandwich c (r-4*s) p
  rw [sub_add_cancel] at b
  have n := measureReal_mono (μ:=volume) a
    (measure_ne_top_of_subset b measure_closedBall_lt_top.ne)
  rw [total p,area c (by linarith)] at n
  have t : (F.card:ℝ)*w ≤
      volume.real (closedBall c r ∩ covered P) := by
    calc
      _ = ∑ _ ∈ F, w := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ => bound k
      _ = volume.real ((⋃ k ∈ F, tile s k) ∩ covered P) := (captured g p F).symm
      _ ≤ volume.real (closedBall c r ∩ covered P) := by
        refine measureReal_mono ?_ ?_
        · exact fun z q => ⟨b q.1,q.2⟩
        · exact (measure_ne_top_of_subset inter_subset_left measure_closedBall_lt_top.ne)
  calc
    _ ≤ (F.card:ℝ)*s^2*w :=
      mul_le_mul_of_nonneg_right n hw
    _ = (F.card:ℝ)*w*s^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right t (sq_nonneg _)

theorem lower (u : Rows) (c : ℂ) (h : 141 ≤ s) (hr : 4*s ≤ r) :
    π*(r-4*s)^2*(optimum*(s-141)^2) ≤
      volume.real (closedBall c r ∩ covered u.pattern)*s^2 := by
  have p : 0 < s := by linarith
  exact lower_of_tiles u.packing c p hr (by unfold optimum; positivity) (fills u h)

end Round
end Disk123
