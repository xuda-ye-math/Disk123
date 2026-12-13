import Disk123.Round.Area

/-! Round observation disks with arbitrary centre depending on radius.
Use squares of side √r, so both relative boundary losses vanish. -/
noncomputable section
open Real MeasureTheory Filter Metric Topology Set
namespace Disk123
namespace Round

def adjust (a b r : ℝ) := optimum * (1+a/√r)^2 * (1+b/√r)^2

theorem convergence (a b : ℝ) : Tendsto (adjust a b) atTop (𝓝 optimum) := by
  have ad (x : ℝ) : Tendsto (fun r : ℝ => 1+x/√r) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := x)).div_atTop tendsto_sqrt_atTop)
  unfold adjust
  simpa using ((tendsto_const_nhds (x:=optimum)).mul ((ad a).pow 2)).mul ((ad b).pow 2)

lemma rescale (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    adjust a b r * (π*r^2) * (√r)^2 =
      π*(r+a*√r)^2*(optimum*(√r+b)^2) := by
  unfold adjust
  have hs := sqrt_pos_of_pos hr
  conv => arg 1; arg 1; arg 2; rw [← sq_sqrt hr.le]
  conv => arg 2; arg 1; arg 2; arg 1; arg 1; rw [← sq_sqrt hr.le]
  field_simp

lemma enough {r : ℝ} (h : 141 ≤ √r) (hr : 0 < r) : 4*√r ≤ r := by
  nlinarith only [sq_sqrt hr.le,mul_nonneg (show 0 ≤ √r-4 by linarith) (sqrt_nonneg r)]

lemma upper_limit {d : ℝ} (P : Set Disk) (g : IsPacking P) (loc : ℝ → ℂ)
    (h : ∀ s : ℝ, 141 ≤ s → ∀ k : Key,
      volume.real (tile s k ∩ covered P) ≤ optimum*(s+d)^2) :
    ∀ᶠ r : ℝ in atTop, roundFraction P (loc r) r ≤ adjust 4 d r := by
  filter_upwards [tendsto_sqrt_atTop.eventually (eventually_ge_atTop (141:ℝ)),
    eventually_gt_atTop (0:ℝ)] with r hr pos
  apply (div_le_iff₀ (show 0 < π*r^2 by positivity)).mpr
  apply (mul_le_mul_iff_left₀ (show 0 < (√r)^2 by positivity)).mp
  rw [rescale 4 d pos]
  exact upper g (h _ hr) (loc r) (sqrt_pos_of_pos pos) pos.le

lemma lower_limit (u : Rows) (loc : ℝ → ℂ) :
    ∀ᶠ r : ℝ in atTop, adjust (-4) (-141) r ≤ roundFraction u.pattern (loc r) r := by
  filter_upwards [tendsto_sqrt_atTop.eventually (eventually_ge_atTop (141:ℝ)),
    eventually_gt_atTop (0:ℝ)] with r hr pos
  apply (le_div_iff₀ (show 0 < π*r^2 by positivity)).mpr
  apply (mul_le_mul_iff_left₀ (show 0 < (√r)^2 by positivity)).mp
  rw [rescale _ _ pos,neg_mul,← sub_eq_add_neg,← sub_eq_add_neg]
  exact lower u (loc r) hr (enough hr pos)

end Round

theorem Rows.round_limit (u : Rows) (loc : ℝ → ℂ) :
    Tendsto (fun r => roundFraction u.pattern (loc r) r) atTop (𝓝 (7*π/24)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (Round.convergence (-4) (-141))
    (Round.convergence 4 144) (Round.lower_limit u loc) ?_
  apply Round.upper_limit _ u.packing loc
  intro s hs k
  have p : 0 ≤ s := by linarith
  apply le_trans _ (u.upper (Round.base s k) p)
  exact measureReal_mono (fun _ x => ⟨Round.outer x.1,x.2⟩)
    (measure_ne_top_of_subset (inter_subset_left.trans (square_subset _ p))
      measure_closedBall_lt_top.ne)

theorem SaturatedUpper.round (cert : SaturatedUpper) {P : Set Disk} (g : IsPacking P)
    (loc : ℝ → ℂ) :
    limsup (fun r => roundFraction P (loc r) r) atTop ≤ 7*π/24 := by
  have u := Round.upper_limit P g loc (fun _ h => Round.within cert g (by linarith))
  have cob : IsCoboundedUnder (· ≤ ·) atTop (fun r => roundFraction P (loc r) r) :=
    isCoboundedUnder_le_of_eventually_le _ (x := 0) (Eventually.of_forall fun r =>
      div_nonneg measureReal_nonneg (by positivity))
  exact (limsup_le_limsup u cob (Round.convergence 4 12).isBoundedUnder_le).trans_eq
    (Round.convergence 4 12).limsup_eq

theorem SaturatedUpper.round_maximum (cert : SaturatedUpper) (u : Rows) (loc : ℝ → ℂ) :
    IsGreatest {δ | ∃ P : Set Disk, IsPacking P ∧
      limsup (fun r => roundFraction P (loc r) r) atTop = δ} (7*π/24) := by
  refine ⟨⟨u.pattern,u.packing,(u.round_limit loc).limsup_eq⟩,?_⟩
  rintro _ ⟨P,g,rfl⟩
  exact cert.round g loc
end Disk123
