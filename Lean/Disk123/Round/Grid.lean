import Disk123.Patterns.StripLimit

/-!
Half-open squares give a finite inner and outer estimate on moving
round windows, including the area of the pieces cut by the boundary.
-/
noncomputable section
open Real MeasureTheory Filter Metric Topology Set
open scoped Classical
namespace Disk123

theorem IsPacking.countable {P : Set Disk} (g : IsPacking P) : P.Countable := by
  let c (n : ℕ) : ℂ := ⟨-n,-n⟩
  apply (Set.countable_iUnion (fun n : ℕ => (g.finite_near (c n) (2*n)).countable)).mono
  intro a ha
  obtain ⟨n,x⟩ := exists_nat_gt (|a.x|+|a.y|)
  refine mem_iUnion.mpr ⟨n,ha,?_⟩
  dsimp [c]
  have a₁ := le_abs_self a.x
  have a₂ := neg_le_abs a.x
  have b₁ := le_abs_self a.y
  have b₂ := neg_le_abs a.y
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma IsPacking.measurable {P : Set Disk} (g : IsPacking P) : MeasurableSet (covered P) :=
  MeasurableSet.biUnion g.countable (fun _ _ => measurableSet_closedBall)

namespace Round
abbrev Key := ℤ × ℤ
def index (s : ℝ) (z : ℂ) : Key := (⌊z.re/s⌋,⌊z.im/s⌋)
def base (s : ℝ) (k : Key) : ℂ := ⟨k.1*s,k.2*s⟩
def tile (s : ℝ) (k : Key) :=
  Complex.measurableEquivRealProd ⁻¹'
    (Ico (base s k).re ((base s k).re+s) ×ˢ Ico (base s k).im ((base s k).im+s))

variable {s r : ℝ} {c z : ℂ} {k : Key}

lemma tile_meas : MeasurableSet (tile s k) :=
  (measurableSet_Ico.prod measurableSet_Ico).preimage Complex.measurableEquivRealProd.measurable

lemma tile_vol (h : 0 < s) (k : Key) : volume.real (tile s k) = s^2 := by
  rw [tile,measureReal_def,Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet]
  change ((volume.prod volume) _).toReal = _
  rw [Measure.prod_prod,Real.volume_Ico,Real.volume_Ico,add_sub_cancel_left,add_sub_cancel_left,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal h.le,sq]

lemma outer (hz : z ∈ tile s k) : z ∈ square (base s k) s :=
  ⟨hz.1.1,hz.1.2.le,hz.2.1,hz.2.2.le⟩

lemma inner (hz : z ∈ square (base s k) (s-1)) : z ∈ tile s k := by
  rcases hz with ⟨a,b,d,e⟩
  change (_ ≤ z.re ∧ z.re < (base s k).re+s) ∧ _ ≤ z.im ∧ z.im < (base s k).im+s
  exact ⟨⟨a,by linarith⟩,d,by linarith⟩

lemma tile_fin (h : 0 < s) (k : Key) : volume (tile s k) ≠ ⊤ :=
  measure_ne_top_of_subset ((show tile s k ⊆ square (base s k) s from fun _ => outer).trans
    (square_subset _ h.le)) measure_closedBall_lt_top.ne

lemma floor_cell (h : 0 < s) (a : ℝ) (i : ℤ) :
    ⌊a/s⌋ = i ↔ (i:ℝ)*s ≤ a ∧ a < (i:ℝ)*s+s := by
  rw [Int.floor_eq_iff,le_div_iff₀ h,div_lt_iff₀ h,add_mul,one_mul]

lemma locate (h : 0 < s) : z ∈ tile s k ↔ index s z = k := by
  rw [index,Prod.ext_iff]
  simp only [floor_cell h]
  rfl

lemma distinct (h : 0 < s) (F : Finset Key) : (F : Set Key).PairwiseDisjoint (tile s) := by
  intro i _ j _ ne
  exact disjoint_left.mpr fun _ a b => ne (((locate h).mp a).symm.trans ((locate h).mp b))

lemma total (h : 0 < s) (F : Finset Key) :
    volume.real (⋃ k ∈ F, tile s k) = (F.card:ℝ)*s^2 := by
  rw [measureReal_biUnion_finset (distinct h F) (fun _ _ => tile_meas) (fun k _ => tile_fin h k)]
  simp [tile_vol h]

lemma finite (c : ℂ) (r : ℝ) (h : 0 < s) :
    (index s '' closedBall c r).Finite := by
  apply ((Set.finite_Icc ⌊(c.re-r)/s⌋ ⌊(c.re+r)/s⌋).prod
    (Set.finite_Icc ⌊(c.im-r)/s⌋ ⌊(c.im+r)/s⌋)).subset
  rintro _ ⟨z,hz,rfl⟩
  rw [mem_closedBall,dist_eq_norm] at hz
  obtain ⟨a,b⟩ := abs_le.mp ((Complex.abs_re_le_norm (z-c)).trans hz)
  obtain ⟨d,e⟩ := abs_le.mp ((Complex.abs_im_le_norm (z-c)).trans hz)
  simp only [Complex.sub_re,Complex.sub_im] at a b d e
  exact ⟨⟨Int.floor_mono (div_le_div_of_nonneg_right (by linarith) h.le),
    Int.floor_mono (div_le_div_of_nonneg_right (by linarith) h.le)⟩,
    ⟨Int.floor_mono (div_le_div_of_nonneg_right (by linarith) h.le),
    Int.floor_mono (div_le_div_of_nonneg_right (by linarith) h.le)⟩⟩

theorem sandwich (c : ℂ) (r : ℝ) (h : 0 < s) :
    ∃ F : Finset Key, closedBall c r ⊆ ⋃ k ∈ F, tile s k ∧
      (⋃ k ∈ F, tile s k) ⊆ closedBall c (r+4*s) := by
  refine ⟨(finite c r h).toFinset,?_,?_⟩
  · intro z hz
    exact mem_iUnion₂.mpr ⟨_,(finite c r h).mem_toFinset.mpr ⟨z,hz,rfl⟩,(locate h).mpr rfl⟩
  · intro z hz
    obtain ⟨k,hk,g⟩ := mem_iUnion₂.mp hz
    obtain ⟨y,b,e⟩ := (finite c r h).mem_toFinset.mp hk
    have x := mem_closedBall.mp (square_subset _ h.le (outer g))
    have t := mem_closedBall.mp (square_subset _ h.le (outer ((locate h).mpr e)))
    rw [dist_comm y] at t
    rw [mem_closedBall] at b ⊢
    linarith only [x,t,b,dist_triangle z (base s k) y,dist_triangle z y c]

theorem area (c : ℂ) (h : 0 ≤ r) : volume.real (closedBall c r) = π*r^2 := by
  rw [measureReal_def,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal h,ENNReal.coe_toReal,NNReal.coe_real_pi,mul_comm]
end Round
end Disk123
