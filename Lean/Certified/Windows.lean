import Disk123
import Certified.Long
import Certified.Edge

/-!
A square starts at its lower left corner. The window estimates hold
for arbitrary choices of completion and regular refinement.
-/
noncomputable section
open Real Filter Topology MeasureTheory Metric
open scoped Classical
namespace Disk123.Certified

def recenter (c : ℂ) : Motion := ⟨-c,1,by simp⟩

lemma area_recenter {P : Set Disk} (g : IsPacking P) (c : ℂ) (L : ℝ) :
    volume.real (square 0 L ∩ covered ((recenter c).on P)) =
      volume.real (square c L ∩ covered P) := by
  rw [Motion.on_preimage _ g]
  have h : (recenter c).act ⁻¹' square 0 L = square c L := by
    ext z
    simp only [Set.mem_preimage,Motion.act,recenter,one_mul,square,Set.mem_ofPred_eq,
      Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im]
    constructor <;> rintro ⟨a,b,d,e⟩ <;>
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  rw [h]

/-- The exact boundary term after retaining only disks contained in the square. -/
theorem trim_loss {P : Set Disk} (g : IsPacking P) (c : ℂ) {L : ℝ}
    (t : Trim.Record ((recenter c).packing g) L) :
    ∃ ρ ∈ Set.Icc (0:ℝ) (24*L), volume.real (square c L ∩ covered P) =
      π*((∑ a ∈ t.s, a.r^2) - t.b) + ρ := by
  rw [← area_recenter g c L]
  have hi := Trim.outer ((recenter c).packing g) t.large
  have lo := Trim.inner ((recenter c).packing g) t.large
  refine ⟨_ - weight (Trim.core ((recenter c).packing g) L),
    ⟨sub_nonneg.mpr lo,sub_le_iff_le_add.mpr (hi.trans_eq (add_comm _ _))⟩,?_⟩
  have b := t.more
  unfold weight at b ⊢
  linarith only [b]

/-- A record is made after shifting the observation square back to the origin. -/
theorem translated_bounds {P : Set Disk} (g : IsPacking P) (c : ℂ) {L : ℝ}
    (t : Trim.Record ((recenter c).packing g) L) :
    π*t.b + (t.M+t.Gamma)/10000 - 24*L ≤ optimum*L^2 - volume.real (square c L ∩ covered P) ∧
    optimum*L^2 - volume.real (square c L ∩ covered P) ≤ π*t.b + 6000000*(t.M+t.Gamma) := by
  rw [← area_recenter g c L]
  exact t.bounds long_area edge_law

theorem window_sharp {P : Set Disk} (g : IsPacking P) (c : ℂ) {L : ℝ} (h : 40 < L) :
    volume.real (square c L ∩ covered P) ≤ 7*π/24*L^2 + 24*L := by
  obtain ⟨t⟩ := Trim.available ((recenter c).packing g) h
  have a := (translated_bounds g c t).1
  obtain ⟨r,x,y⟩ := t.signs
  unfold optimum at a
  linarith only [a,x,y,mul_nonneg Real.pi_pos.le r]

theorem row_limits (f : Motion) (u : Rows) (loc : ℝ → ℂ) :
    Tendsto (fun L => fraction (f.on u.pattern) (loc L) L) atTop (𝓝 (7*π/24)) ∧
    Tendsto (fun R => roundFraction (f.on u.pattern) (loc R) R) atTop (𝓝 (7*π/24)) := by
  refine ⟨f.limit u loc,?_⟩
  choose k hk using fun R => f.onto (loc R)
  apply (u.round_limit k).congr
  intro R
  have b : f.act ⁻¹' closedBall (loc R) R = closedBall (k R) R := by
    ext z
    rw [Set.mem_preimage,mem_closedBall,mem_closedBall,← hk R,f.iso.dist_eq]
  unfold roundFraction
  conv_rhs =>
    rw [measureReal_def,← f.volume.measure_preimage
      (measurableSet_closedBall.inter (f.packing u.packing).measurable).nullMeasurableSet,
      Set.preimage_inter,b,f.preimage]
  rfl

/-- One bounded displacement removes every tangency while preserving square upper density. -/
theorem bounded_separation {P : Set Disk} (g : IsPacking P) :
    Separated (Spread.send '' P) ∧ Set.InjOn Spread.send P ∧
    (∀ a ∈ P, (Spread.send a).r = a.r) ∧
    (∀ c : ℂ, ∀ L : ℝ, 40 < L →
      |volume.real (square c L ∩ covered P) -
        volume.real (square c L ∩ covered (Spread.send '' P))| ≤ 36*L) ∧
    density (Spread.send '' P) = density P := by
  have q := Spread.separated g
  refine ⟨q,Spread.inject.injOn,fun _ _ => rfl,?_,Spread.density_eq g⟩
  intro c L h
  rw [abs_le]
  constructor
  · linarith only [Spread.change q.packing g (Spread.back _) c h]
  · linarith only [Spread.change g q.packing (Spread.there _) c h]

/-- One witness works simultaneously for both shapes and every motion of the window. -/
theorem strict_both :
    ∃ P : Set Disk, Separated P ∧ Disk.r '' P = ({1,2,3} : Set ℝ) ∧
      ∀ loc : ℝ → ℂ,
        Tendsto (fun L => fraction P (loc L) L) atTop (𝓝 (7*π/24)) ∧
        Tendsto (fun R => roundFraction P (loc R) R) atTop (𝓝 (7*π/24)) := by
  let u := Rows.seam
  refine ⟨Spread.send '' u.pattern,Spread.separated u.packing,?_,fun loc =>
    ⟨Spread.limit u loc,Spread.round_limit (Power.bound long_area edge_law) u loc⟩⟩
  rw [← Plain.all_sizes u]
  conv_lhs => rw [← Set.image_preimage_eq (Spread.send '' u.pattern) Plain.code.surjective,
    Set.image_image]
  rfl

theorem moving_maximum (loc : ℝ → ℂ) :
    IsGreatest {δ | ∃ P : Set Disk, IsPacking P ∧
      limsup (fun L => fraction P (loc L) L) atTop = δ} (7*π/24) := by
  refine ⟨⟨_,Rows.seam.packing,(Rows.seam.tendsto loc).limsup_eq⟩,?_⟩
  rintro _ ⟨P,g,rfl⟩
  exact (Power.bound long_area edge_law).plane g loc

theorem moving_limit (loc : ℝ → ℂ) :
    IsGreatest {δ | ∃ P : Set Disk, IsPacking P ∧
      Tendsto (fun L => fraction P (loc L) L) atTop (𝓝 δ)} (7*π/24) := by
  refine ⟨⟨_,Rows.seam.packing,Rows.seam.tendsto loc⟩,?_⟩
  rintro δ ⟨P,g,k⟩
  exact (moving_maximum loc).2 ⟨P,g,k.limsup_eq⟩

theorem round_limit_maximum (loc : ℝ → ℂ) :
    IsGreatest {δ | ∃ P : Set Disk, IsPacking P ∧
      Tendsto (fun R => roundFraction P (loc R) R) atTop (𝓝 δ)} (7*π/24) := by
  refine ⟨⟨_,Rows.seam.packing,Rows.seam.round_limit loc⟩,?_⟩
  rintro δ ⟨P,g,k⟩
  exact ((Power.bound long_area edge_law).round_maximum Rows.seam loc).2 ⟨P,g,k.limsup_eq⟩

theorem round_frequencies {ι : Type*} {F : Filter ι} (P : ι → Set Disk)
    (c : ι → ℂ) (R : ι → ℝ) (g : ∀ n, IsPacking (P n)) (large : Tendsto R F atTop)
    (dense : Tendsto (fun n => roundFraction (P n) (c n) (R n)) F (𝓝 (7*π/24)))
    {r : ℝ} (hr : radius r) :
    Tendsto (fun n => (roundCount (P n) (c n) (R n) r:ℝ)/(π*(R n)^2)) F (𝓝 (1/48)) :=
  Round.frequencies long_area edge_law P c R g large dense hr

theorem row_counts (f : Motion) (u : Rows) (loc : ℝ → ℂ) {r : ℝ} (hr : radius r) :
    Tendsto (fun L => (centerCount (f.on u.pattern) (loc L) L r:ℝ)/L^2) atTop (𝓝 (1/48)) ∧
    Tendsto (fun R => (roundCount (f.on u.pattern) (loc R) R r:ℝ)/(π*R^2)) atTop (𝓝 (1/48)) := by
  obtain ⟨a,b⟩ := row_limits f u loc
  exact ⟨Ratio.frequencies long_area edge_law (fun _ => f.on u.pattern) loc id
    (fun _ => f.packing u.packing) tendsto_id a hr,
    round_frequencies (fun _ => f.on u.pattern) loc id
      (fun _ => f.packing u.packing) tendsto_id b hr⟩

/-- A maximizer outside the row family, even with ordinary limits in all moving windows. -/
theorem missing_disk (f : Motion) (u : Rows) {a : Disk} (ha : a ∈ f.on u.pattern) :
    let Q := f.on u.pattern \ {a}
    IsPacking Q ∧
    (∀ c : ℝ → ℂ, Tendsto (fun L => fraction Q (c L) L) atTop (𝓝 (7*π/24)) ∧
      Tendsto (fun R => roundFraction Q (c R) R) atTop (𝓝 (7*π/24))) ∧
    (¬ ∃ (k : Motion) (v : Rows), Q = k.on v.pattern) ∧ areas Q = ∅ := by
  let Q := f.on u.pattern \ {a}
  have g := f.packing u.packing
  have t (c : ℝ → ℂ) :
      Tendsto (fun L => fraction Q (c L) L) atTop (𝓝 (7*π/24)) ∧
      Tendsto (fun R => roundFraction Q (c R) R) atTop (𝓝 (7*π/24)) := by
    have l : Tendsto (fun R : ℝ => R^2) atTop atTop := tendsto_pow_atTop (by decide)
    obtain ⟨b,d⟩ := row_limits f u c
    refine ⟨g.delete_limit ha (fun L => square (c L) L) _ ?_ l b,
      g.delete_limit ha (fun R => closedBall (c R) R) _
        (Eventually.of_forall fun _ => measure_closedBall_lt_top.ne) (l.const_mul_atTop pi_pos) d⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with L h
    exact measure_ne_top_of_subset (square_subset (c L) h) measure_closedBall_lt_top.ne
  refine ⟨g.delete a,t,g.delete_not_rows ha,Set.eq_empty_of_forall_notMem ?_⟩
  intro A h
  have d : density Q = 7*π/24 := (t (fun _ => 0)).1.limsup_eq
  exact g.delete_not_rows ha (Rigidity.classification long_area edge_law (g.delete a) ⟨A,h⟩ d)

end Disk123.Certified
