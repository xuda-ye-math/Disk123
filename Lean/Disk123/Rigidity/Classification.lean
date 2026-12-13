import Disk123.Rigidity.RotatedGrid

/-!
All motions of all strip packings have the stated coverage limit,
independently of the upper bound. Conversely, for an arbitrary packing
with two independent translations, equality forces this description.
-/
noncomputable section
open Real MeasureTheory Filter Metric Set Topology
namespace Disk123.Motion
variable (f : Motion) {s L : ℝ}

theorem upper (u : Rows) (c : ℂ) (p : 0 < s) (h : 0 ≤ L) :
    MeasureTheory.volume.real (square c L ∩ covered (f.on u.pattern))*s^2 ≤
      (L+8*s)^2*(optimum*(s+144)^2) := by
  let x : ℂ := ⟨c.re-4*s,c.im-4*s⟩
  obtain ⟨F,a,b⟩ := f.inner x p (by linarith : 8*s ≤ L+8*s)
  rw [show core x s = c by simp [core,x],add_sub_cancel_right] at a
  have fin : MeasureTheory.volume (f.act ⁻¹' square x (L+8*s)) ≠ ⊤ := by
    rw [f.volume.measure_preimage (Ratio.square_meas _ _).nullMeasurableSet]
    exact measure_ne_top_of_subset (square_subset _ (by linarith)) measure_closedBall_lt_top.ne
  have j := measureReal_mono (μ:=MeasureTheory.volume) b fin
  rw [Round.total p,area_preimage _ _ (by linarith)] at j
  rw [on_preimage f u.packing]
  have bound (k : Round.Key) :
      MeasureTheory.volume.real (Round.tile s k ∩ covered u.pattern) ≤ optimum*(s+144)^2 := by
    apply le_trans _ (u.upper (Round.base s k) p.le)
    exact measureReal_mono (fun _ w => ⟨Round.outer w.1,w.2⟩)
      (measure_ne_top_of_subset (inter_subset_left.trans (square_subset _ p.le))
        measure_closedBall_lt_top.ne)
  have t : MeasureTheory.volume.real ((f.act ⁻¹' square c L) ∩ covered u.pattern) ≤
      (F.card:ℝ)*(optimum*(s+144)^2) := by
    calc
      _ ≤ MeasureTheory.volume.real ((⋃ k ∈ F, Round.tile s k) ∩ covered u.pattern) :=
        measureReal_mono (fun z q => ⟨a q.1,q.2⟩)
          (measure_ne_top_of_subset (inter_subset_left.trans b) fin)
      _ = _ := Round.captured u.packing p F
      _ ≤ ∑ _ ∈ F, optimum*(s+144)^2 := Finset.sum_le_sum fun k _ => bound k
      _ = _ := by simp
  calc
    _ ≤ (F.card:ℝ)*(optimum*(s+144)^2)*s^2 := mul_le_mul_of_nonneg_right t (sq_nonneg _)
    _ = (F.card:ℝ)*s^2*(optimum*(s+144)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right j (by unfold optimum; positivity)

lemma scaled_adjust (a b : ℝ) (p : 0 < L) :
    Round.adjust a b L * L^2 * (√L)^2 =
      (L+a*√L)^2*(optimum*(√L+b)^2) := by
  apply mul_left_cancel₀ Real.pi_ne_zero
  linarith only [Round.rescale a b p]

theorem limit (u : Rows) (c : ℝ → ℂ) :
    Tendsto (fun L => fraction (f.on u.pattern) (c L) L) atTop (𝓝 (7*π/24)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (Round.convergence (-8) (-141)) (Round.convergence 8 144) ?_ ?_
  · filter_upwards [tendsto_sqrt_atTop.eventually (eventually_ge_atTop (141:ℝ)),
      eventually_gt_atTop (0:ℝ)] with L h p
    have z : 141 ≤ √L := h
    have g : 8*√L ≤ L := by
      nlinarith only [sq_sqrt p.le,mul_nonneg (show 0 ≤ √L-8 by linarith) (sqrt_nonneg L)]
    apply (le_div_iff₀ (by positivity : 0 < L^2)).mpr
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < (√L)^2)).mp
    rw [scaled_adjust _ _ p,neg_mul,← sub_eq_add_neg,← sub_eq_add_neg]
    exact f.lower u (c L) z g
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with L p
    apply (div_le_iff₀ (by positivity : 0 < L^2)).mpr
    apply (mul_le_mul_iff_left₀ (by positivity : 0 < (√L)^2)).mp
    rw [scaled_adjust _ _ p]
    exact f.upper u (c L) (sqrt_pos_of_pos p) p.le

theorem optimal (u : Rows) :
    IsPacking (f.on u.pattern) ∧ density (f.on u.pattern) = 7*π/24 :=
  ⟨f.packing u.packing,(f.limit u (fun _ => 0)).limsup_eq⟩

end Disk123.Motion
namespace Disk123.Rigidity

theorem periodic_iff (l : Power.LongArea) (e : Power.EdgeLaw)
    {P : Set Disk} (per : (areas P).Nonempty) :
    IsPacking P ∧ density P = 7*π/24 ↔ ∃ (f : Motion) (u : Rows), P = f.on u.pattern := by
  constructor
  · exact fun h => classification l e h.1 per h.2
  rintro ⟨f,u,rfl⟩
  exact f.optimal u

end Disk123.Rigidity
