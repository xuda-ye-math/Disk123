import Disk123.Power.Count

/-!
Unconditional existence of the power triangulation data needed by the
density argument. The area sum only needs an upper bound. No planar
graph theorem and no assumption on general position are used.
-/
noncomputable section
open Real Set Finset MeasureTheory Disk123.Table
open scoped Classical ENNReal
namespace Disk123.Power
namespace Chart
variable {L : ℝ} {V : Type} [Fintype V] (m : Chart L V) {w : V → ℝ}
variable (h : m.toFrame.Regular w)

lemma region_meas (d : Dart (m.n w)) : MeasurableSet (m.region h d) :=
  tri_meas _ (h.face d).1

lemma pieces_meas (d : Dart (m.n w) × Deck) : MeasurableSet (m.pieces h d) :=
  (measurableSet_Ico.prod measurableSet_Ico).inter
    ((m.region_meas h d.1).preimage (by fun_prop))

lemma sum_regions :
    (∑ d, volume (m.region h d)) ≤ 3 * volume (tile L) := by
  have main := measures_le (m.pieces h) (m.pieces_meas h)
    (fun _ _ y => y.1) (m.count h)
  let f (d : Dart (m.n w)) (n : Deck) := volume (piece L (m.region h d) n)
  change (∑' t : Dart (m.n w) × Deck, f t.1 t.2) ≤ 3 * volume (tile L) at main
  rw [ENNReal.tsum_prod,tsum_fintype] at main
  exact (sum_le_sum (fun i _ => periodic_area m.large (m.region h i))).trans main

theorem area_bound :
    (∑ d, (h.atlas.cell d).A) ≤ 3*L^2 := by
  have l : 0 ≤ L := by linarith [m.large]
  have p (d : Dart (m.n w)) : 0 ≤ (h.atlas.cell d).A := by
    rw [h.area_eq]
    exact div_nonneg (h.face d).1.le (by norm_num)
  have g (d : Dart (m.n w)) : ENNReal.ofReal (h.atlas.cell d).A ≤ volume (m.region h d) := by
    rw [h.area_eq]
    exact tri_area _ (h.face d).1
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun d _ => p d),ENNReal.ofReal_mul (by norm_num),
    ← tile_volume l]
  norm_num
  exact (sum_le_sum (fun d _ => g d)).trans (m.sum_regions h)

end Chart

structure Generated {V : Type} (m : Atlas V) : Prop where
  supported : ∀ d, valid (m.cell d)
  full : ∀ i, ∑ a, (m.cell ⟨i,a⟩).angle = 2*π

theorem triangulate {L : ℝ} (p : 40 < L) {s : Finset Disk} (ok : Periodic L s)
    (full : Saturated L s) :
    ∃ m : Atlas s, Generated m ∧ (∀ i, R (m.letter i) = i.val.r) ∧
      (∑ d, (m.cell d).A) ≤ 3*L^2 := by
  let q := chart p ok full
  obtain ⟨w,h⟩ := q.toFrame.regular_exists
  exact ⟨h.atlas,⟨h.valid_cell,h.angle_sum⟩,h.radii,q.area_bound h⟩

end Disk123.Power
