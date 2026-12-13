import Disk123.Power.Coordinates
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.Basis.Fin

/-!
Area of the open triangle. Split the unit square by its null diagonal
then apply the linear change of variables with determinant cut a b.
-/
noncomputable section
open Real Set MeasureTheory
namespace Disk123.Power

instance prodHaar : Measure.IsAddHaarMeasure (volume : Measure Point) := by
  change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod (volume : Measure ℝ))
  infer_instance

def lin (u v : Point) : Point →ₗ[ℝ] Point where
  toFun t := t.1 • u + t.2 • v
  map_add' a b := by simp [add_smul]; abel
  map_smul' a b := by simp [smul_add,mul_smul]

lemma determinant (u v : Point) : LinearMap.det (lin u v) = cut u v := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,lin,cut,mul_comm]

def tile (L : ℝ) := (Ico (0:ℝ) L) ×ˢ (Ico (0:ℝ) L)
lemma tile_volume {L : ℝ} (p : 0 ≤ L) : volume (tile L) = ENNReal.ofReal (L^2) := by
  change (volume.prod volume) _ = _
  rw [tile,Measure.prod_prod,Real.volume_Ico,sub_zero,sq,ENNReal.ofReal_mul p]

def unitTri : Set Point := {t | 0 < t.2 ∧ t.2 < t.1 ∧ t.1 < 1}
lemma unit_meas : MeasurableSet unitTri :=
  (isOpen_lt continuous_const continuous_snd |>.inter
    ((isOpen_lt continuous_snd continuous_fst).inter (isOpen_lt continuous_fst continuous_const))).measurableSet

lemma unit_area : ENNReal.ofReal (1/2) ≤ volume unitTri := by
  let line := (lin (1,1) 0) '' (Set.univ : Set Point)
  have d : volume line = 0 := by
    unfold line
    rw [Measure.addHaar_image_linearMap,determinant,cut_zero]
    simp
  have s : volume (Prod.swap ⁻¹' unitTri) = volume unitTri :=
    Measure.measurePreserving_swap.measure_preimage unit_meas.nullMeasurableSet
  have sub : (Ioo (0:ℝ) 1) ×ˢ (Ioo (0:ℝ) 1) ⊆ (unitTri ∪ Prod.swap ⁻¹' unitTri) ∪ line := by
    rintro ⟨x,y⟩ ⟨⟨x₀,x₁⟩,⟨y₀,y₁⟩⟩
    rcases lt_trichotomy y x with h|h|h
    · exact Or.inl (Or.inl ⟨y₀,h,x₁⟩)
    · subst y
      exact Or.inr ⟨(x,0),Set.mem_univ _,by ext <;> simp [lin]⟩
    exact Or.inl (Or.inr ⟨x₀,h,y₁⟩)
  have t := (measure_mono (μ:=volume) sub).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) le_rfl))
  have e : volume (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) = 1 := by
    change (volume.prod volume) _ = _
    rw [Measure.prod_prod,Real.volume_Ioo]
    norm_num
  rw [d,s,e,add_zero,← mul_two] at t
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num
  rw [← one_div]
  exact (ENNReal.div_le_iff (by norm_num) (by norm_num)).mpr t

def triSet (p u v : Point) := (fun q => q+(-p)) ⁻¹' (lin u (v-u) '' unitTri)

theorem tri_meas (p : Point) {u v : Point} (pos : 0 < cut u v) :
    MeasurableSet (triSet p u v) := by
  have e : LinearMap.det (lin u (v-u)) = cut u v := by
    rw [determinant];simp [cut];ring
  have g := isUnit_iff_ne_zero.mpr (e.symm ▸ pos.ne' : LinearMap.det (lin u (v-u)) ≠ 0)
  have a := LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp
    ((LinearMap.isUnit_iff_isUnit_det _).mpr g))
  exact (unit_meas.image_of_continuousOn_injOn
    (lin u (v-u)).continuous_of_finiteDimensional.continuousOn a.injOn).preimage (by fun_prop)

theorem tri_area (p : Point) {u v : Point} (pos : 0 < cut u v) :
    ENNReal.ofReal (cut u v/2) ≤ volume (triSet p u v) := by
  rw [triSet,measure_preimage_add_right,Measure.addHaar_image_linearMap,determinant,
    show cut u (v-u) = cut u v by simp [cut]; ring,abs_of_pos pos,
    show cut u v/2 = cut u v*(1/2) by ring, ENNReal.ofReal_mul pos.le]
  exact mul_le_mul_right unit_area _

lemma tri_mem {p u v x : Point} (hx : x ∈ triSet p u v) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b < 1 ∧ x = p + a • u + b • v := by
  obtain ⟨t,⟨a,b,c⟩,d⟩ := hx
  change t.1 • u + t.2 • (v-u) = x+ -p at d
  exact ⟨t.1-t.2,t.2,sub_pos.mpr b,a,by linarith only [c],by
    rw [smul_sub] at d
    rw [sub_smul]
    exact sub_eq_zero.mp (by rw [show x = (t.1 • u + (t.2 • v - t.2 • u)) + p by
                                    rw [d]; abel];abel)⟩

end Disk123.Power
