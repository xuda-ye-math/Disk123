import Disk123.Rigidity.Assembly
import Disk123.Round.Limit

/-! An inner grid for a square in arbitrary orientation.
The total lost band has thickness at most four tile sides. -/
noncomputable section
open Real Finset MeasureTheory Filter Topology Metric Set
open scoped Classical
namespace Disk123.Motion

def core (c : ℂ) (s : ℝ) : ℂ := ⟨c.re+4*s,c.im+4*s⟩
variable (f : Motion) {s L : ℝ}

lemma range {c z w : ℂ} (h : z ∈ square (core c s) (L-8*s)) (p : dist z w ≤ 4*s) :
    w ∈ square c L := by
  rw [dist_eq_norm] at p
  obtain ⟨a,b⟩ := abs_le.mp ((Complex.abs_re_le_norm _).trans p)
  obtain ⟨d,e⟩ := abs_le.mp ((Complex.abs_im_le_norm _).trans p)
  obtain ⟨x,X,y,Y⟩ := h
  simp only [Complex.sub_re,Complex.sub_im,core] at a b d e x X y Y
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma inner (c : ℂ) (p : 0 < s) (h : 8*s ≤ L) :
    ∃ F : Finset Round.Key, f.act ⁻¹' square (core c s) (L-8*s) ⊆ ⋃ i ∈ F, Round.tile s i ∧
      (⋃ i ∈ F, Round.tile s i) ⊆ f.act ⁻¹' square c L := by
  let u := f.act ⁻¹' square (core c s) (L-8*s)
  obtain ⟨z,hz⟩ := f.onto (core c s)
  have b : u ⊆ closedBall z (2*(L-8*s)) := by
    intro w hw
    rw [mem_closedBall,← f.iso.dist_eq,hz]
    exact square_subset _ (sub_nonneg.mpr h) hw
  have fin : (Round.index s '' u).Finite :=
    (Round.finite z _ p).subset (Set.image_mono b)
  refine ⟨fin.toFinset,?_,?_⟩
  · intro w hw
    exact mem_iUnion₂.mpr ⟨_,fin.mem_toFinset.mpr ⟨w,hw,rfl⟩,(Round.locate p).mpr rfl⟩
  · intro w hw
    obtain ⟨i,hi,e⟩ := mem_iUnion₂.mp hw
    obtain ⟨y,a,d⟩ := fin.mem_toFinset.mp hi
    have v := mem_closedBall.mp (square_subset _ p.le (Round.outer e))
    have t := mem_closedBall.mp (square_subset _ p.le (Round.outer ((Round.locate p).mpr d)))
    apply range (show f.act y ∈ square (core c s) (L-8*s) from a)
    rw [f.iso.dist_eq]
    linarith only [dist_triangle_right y w (Round.base s i),v,t]

lemma area_preimage (c : ℂ) (h : 0 ≤ L) :
    MeasureTheory.volume.real (f.act ⁻¹' square c L) = L^2 := by
  rw [← Ratio.square_area c h,measureReal_def,measureReal_def,
    f.volume.measure_preimage (Ratio.square_meas _ _).nullMeasurableSet]

lemma on_preimage {P : Set Disk} (g : IsPacking P) (c : ℂ) (L : ℝ) :
    MeasureTheory.volume.real (square c L ∩ covered (f.on P)) =
      MeasureTheory.volume.real ((f.act ⁻¹' square c L) ∩ covered P) := by
  rw [measureReal_def,← f.volume.measure_preimage
    ((Ratio.square_meas _ _).inter (f.packing g).measurable).nullMeasurableSet,
    Set.preimage_inter,f.preimage,measureReal_def]

theorem lower (u : Rows) (c : ℂ) (p : 141 ≤ s) (h : 8*s ≤ L) :
    (L-8*s)^2*(optimum*(s-141)^2) ≤
      MeasureTheory.volume.real (square c L ∩ covered (f.on u.pattern))*s^2 := by
  have q : 0 < s := by linarith
  obtain ⟨F,a,b⟩ := f.inner c q h
  have fin : MeasureTheory.volume (f.act ⁻¹' square c L) ≠ ⊤ := by
    rw [f.volume.measure_preimage (Ratio.square_meas _ _).nullMeasurableSet]
    exact measure_ne_top_of_subset (square_subset _ (by linarith)) measure_closedBall_lt_top.ne
  have j := measureReal_mono (μ:=MeasureTheory.volume) a (measure_ne_top_of_subset b fin)
  rw [Round.total q,area_preimage _ _ (by linarith)] at j
  rw [on_preimage f u.packing]
  have t : (F.card:ℝ)*(optimum*(s-141)^2) ≤
      MeasureTheory.volume.real ((f.act ⁻¹' square c L) ∩ covered u.pattern) := by
    calc
      _ = ∑ _ ∈ F, optimum*(s-141)^2 := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ => Round.fills u p k
      _ = MeasureTheory.volume.real ((⋃ i ∈ F, Round.tile s i) ∩ covered u.pattern) :=
        (Round.captured u.packing q F).symm
      _ ≤ MeasureTheory.volume.real ((f.act ⁻¹' square c L) ∩ covered u.pattern) := by
        refine measureReal_mono ?_ (measure_ne_top_of_subset inter_subset_left fin)
        exact fun z hz => ⟨b hz.1,hz.2⟩
  calc
    _ ≤ (F.card:ℝ)*s^2*(optimum*(s-141)^2) :=
      mul_le_mul_of_nonneg_right j (by unfold optimum; positivity)
    _ = (F.card:ℝ)*(optimum*(s-141)^2)*s^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right t (sq_nonneg _)
end Disk123.Motion
