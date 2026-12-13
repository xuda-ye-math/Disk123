import Disk123.Round.Limit

/-!
Uniform upper bounds on translated squares transfer to observation balls.
Only an eventual estimate with an error tending to zero is required. A
two-sided estimate gives an ordinary limit in all moving balls.
-/
noncomputable section
open Real Set Filter Topology MeasureTheory Metric
namespace Disk123.Round
variable {P : Set Disk} {s R d : ℝ}

/-- Outer grid bound with an arbitrary common tile mass. -/
private lemma upper_of_tiles (g : IsPacking P) (c : ℂ) (p : 0 < s) (q : 0 ≤ R)
    {w : ℝ} (hw : 0 ≤ w) (h : ∀ k, volume.real (tile s k ∩ covered P) ≤ w) :
    volume.real (closedBall c R ∩ covered P)*s^2 ≤ π*(R+4*s)^2*w := by
  obtain ⟨F,a,b⟩ := sandwich c R p
  have n := measureReal_mono (μ:=volume) b measure_closedBall_lt_top.ne
  rw [total p,area c (by positivity)] at n
  have t : volume.real (closedBall c R ∩ covered P) ≤ (F.card:ℝ)*w := by
    calc
      _ ≤ volume.real ((⋃ k ∈ F, tile s k) ∩ covered P) :=
        measureReal_mono (fun z y => ⟨a y.1,y.2⟩)
          (measure_ne_top_of_subset (inter_subset_left.trans b) measure_closedBall_lt_top.ne)
      _ = _ := captured g p F
      _ ≤ ∑ _ ∈ F, w := Finset.sum_le_sum fun k _ => h k
      _ = _ := by simp
  apply (mul_le_mul_of_nonneg_right t (sq_nonneg s)).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right n hw

private def scale (a b x R : ℝ) := x / optimum * adjust a b R

private lemma scale_limit (a b : ℝ) {q : ℝ → ℝ} (h : Tendsto q atTop (𝓝 d)) :
    Tendsto (fun R => scale a b (q R) R) atTop (𝓝 d) := by
  have v := (h.div_const optimum).mul (convergence a b)
  rw [div_mul_cancel₀ _ (show optimum ≠ 0 by unfold optimum; positivity)] at v
  exact v

private lemma scale_eq (a b x : ℝ) (p : 0 < R) :
    scale a b x R * (π*R^2) * (√R)^2 = π*(R+a*√R)^2*(x*(√R+b)^2) := by
  unfold scale
  rw [mul_assoc, mul_assoc,← mul_assoc (adjust a b R),rescale a b p,
    mul_left_comm _ (π*(R+a*√R)^2),← mul_assoc _ optimum,
    div_mul_cancel₀ _ (show optimum ≠ 0 by unfold optimum; positivity)]

private lemma from_above (g : IsPacking P) (c : ℝ → ℂ) {u : ℝ → ℝ}
    (h : ∀ᶠ L in atTop, ∀ z, fraction P z L ≤ u L) :
    ∀ᶠ R in atTop, roundFraction P (c R) R ≤ scale 4 0 (u √R) R := by
  filter_upwards [tendsto_sqrt_atTop.eventually h,eventually_gt_atTop (0:ℝ)] with R t p
  have hs := sqrt_pos_of_pos p
  have q (z : ℂ) := (div_le_iff₀ (by positivity : 0 < (√R)^2)).mp (t z)
  have hw := (show 0 ≤ volume.real (square 0 √R ∩ covered P) from measureReal_nonneg).trans (q 0)
  apply (div_le_iff₀ (by positivity : 0 < π*R^2)).mpr
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (√R)^2)).mp
  rw [scale_eq _ _ _ p,add_zero]
  apply upper_of_tiles g _ hs p.le hw
  intro k
  apply le_trans _ (q (base √R k))
  exact measureReal_mono (fun _ x => ⟨outer x.1,x.2⟩)
    (measure_ne_top_of_subset (inter_subset_left.trans (square_subset _ hs.le))
      measure_closedBall_lt_top.ne)

/-- The upper half only needs one-sided control and no lower estimate. -/
theorem uniform_upper (g : IsPacking P) (c : ℝ → ℂ) {e : ℝ → ℝ}
    (t : Tendsto e atTop (𝓝 0)) (h : ∀ᶠ L in atTop, ∀ z, fraction P z L ≤ d + e L) :
    limsup (fun R => roundFraction P (c R) R) atTop ≤ d := by
  have v : Tendsto (fun R => d + e √R) atTop (𝓝 d) := by
    simpa using (t.comp tendsto_sqrt_atTop).const_add d
  have q := scale_limit 4 0 v
  have b : IsCoboundedUnder (· ≤ ·) atTop (fun R => roundFraction P (c R) R) :=
    isCoboundedUnder_le_of_eventually_le _ (x:=0) (Eventually.of_forall fun _ =>
      div_nonneg measureReal_nonneg (by positivity))
  exact (limsup_le_limsup (from_above g c h) b q.isBoundedUnder_le).trans_eq q.limsup_eq

/-- With a uniform two-sided square estimate every moving round window converges. -/
theorem uniform_limit (g : IsPacking P) (c : ℝ → ℂ) (p : 0 < d) {e : ℝ → ℝ}
    (t : Tendsto e atTop (𝓝 0)) (h : ∀ᶠ L in atTop, ∀ z, |fraction P z L - d| ≤ e L) :
    Tendsto (fun R => roundFraction P (c R) R) atTop (𝓝 d) := by
  have v : Tendsto (fun R => d + e √R) atTop (𝓝 d) := by
    simpa using (t.comp tendsto_sqrt_atTop).const_add d
  have l : Tendsto (fun R : ℝ => √R-1) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) tendsto_sqrt_atTop
  have u : Tendsto (fun R => d - e (√R-1)) atTop (𝓝 d) := by
    simpa using (t.comp l).const_sub d
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (scale_limit (-4) (-1) u) (scale_limit 4 0 v) ?_ (from_above g c (u:=fun L => d + e L) ?_)
  · filter_upwards [l.eventually h,u.eventually_const_lt p,eventually_gt_atTop (0:ℝ),
      tendsto_sqrt_atTop.eventually (eventually_ge_atTop (141:ℝ))] with R a b r k
    have ht : 141 ≤ √R := k
    have hs := sqrt_pos_of_pos r
    apply (le_div_iff₀ (by positivity : 0 < π*R^2)).mpr
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < (√R)^2)).mp
    rw [scale_eq _ _ _ r,neg_mul,← sub_eq_add_neg,← sub_eq_add_neg]
    apply lower_of_tiles g _ hs (enough ht r) (mul_nonneg b.le (sq_nonneg _))
    intro i
    have m : d - e (√R-1) ≤ fraction P (base √R i) (√R-1) := by
      linarith only [(abs_le.mp (a (base √R i))).1]
    have : 0 < √R-1 := by linarith
    apply ((le_div_iff₀ (by positivity : 0 < (√R-1)^2)).mp m).trans
    exact measureReal_mono (fun _ x => ⟨inner x.1,x.2⟩)
      (measure_ne_top_of_subset inter_subset_left (tile_fin hs i))
  · filter_upwards [h] with L a z
    linarith only [(abs_le.mp (a z)).2]

end Disk123.Round
