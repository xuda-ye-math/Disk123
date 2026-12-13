import Disk123.Stability.RatioBound
import Disk123.Round.Grid

/-!
The boundary strip of width three is enough to pass from a lower
area estimate to a count of centres in the actual closed square.
-/
noncomputable section
open Real MeasureTheory Filter Metric Topology Finset
open scoped Classical
namespace Disk123

def centerCount (P : Set Disk) (c : ℂ) (L r : ℝ) :=
  {a : Disk | a ∈ P ∧ center a ∈ square c L ∧ a.r = r}.ncard

namespace Ratio
variable {r L : ℝ} {s t : Finset Disk} {P : Set Disk}

lemma augment (p : Periodic L t) (sub : s ⊆ t) (r : ℝ) :
    |(number s r:ℝ)-number t r| ≤ weight t-weight s := by
  let f (a : Disk) := if a.r=r then (1:ℝ) else 0
  have d := sum_sdiff (f:=f) sub
  have u : (∑ a ∈ t \ s, f a) + number s r = number t r := by
    simpa only [f,sum_boole,number] using d
  have w := sum_sdiff (f:=fun a => a.r^2) sub
  have pos : 0 ≤ ∑ a ∈ t \ s, f a := by
    apply sum_nonneg
    intro a _
    unfold f
    split <;> norm_num
  rw [abs_of_nonpos (by linarith only [u,pos] : (number s r:ℝ)-number t r ≤ 0)]
  rw [weight,weight,← mul_sub,← w,add_sub_cancel_right]
  have le : (∑ a ∈ t \ s, f a) ≤ π* ∑ a ∈ t \ s, a.r^2 := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro a ha
    have h := radius_ge (p.inside a (mem_sdiff.mp ha).1).1
    have g := one_le_mul_of_one_le_of_one_le (by linarith [pi_gt_d2] : 1 ≤ π)
      (show 1 ≤ a.r^2 from one_le_pow₀ h)
    unfold f
    split <;> linarith only [g]
  linarith only [u,le]

theorem periodic (l : Power.LongArea) (e : Power.EdgeLaw) (hr : radius r)
    (hL : 40 < L) (p : Periodic L s) :
    |(number s r:ℝ)-L^2/48| ≤ 300000000*(optimum*L^2-weight s) := by
  obtain ⟨t,sub,per,full⟩ := p.extend (by linarith)
  have b := saturated l e hr hL per full
  have a := augment per sub r
  have c := abs_nonneg ((number s r:ℝ)-number t r)
  apply (abs_sub_le _ (number t r:ℝ) _).trans
  linarith only [a,b,c]

lemma square_meas (c : ℂ) (L : ℝ) : MeasurableSet (square c L) := by
  have f := (measurableSet_Icc (a:=c.re) (b:=c.re+L)).prod
    (measurableSet_Icc (a:=c.im) (b:=c.im+L))
  exact (show square c L =
      Complex.measurableEquivRealProd ⁻¹' (Set.Icc c.re (c.re+L) ×ˢ Set.Icc c.im (c.im+L))
      by ext; simp [square,and_assoc,and_left_comm]) ▸ f.preimage Complex.measurableEquivRealProd.measurable

lemma square_area (c : ℂ) (h : 0 ≤ L) : volume.real (square c L) = L^2 := by
  have e : square c L =
      Complex.measurableEquivRealProd ⁻¹' (Set.Icc c.re (c.re+L) ×ˢ Set.Icc c.im (c.im+L)) := by
    ext; simp [square,and_assoc,and_left_comm]
  rw [e,measureReal_def,Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
  change ((volume.prod volume) _).toReal = _
  rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,add_sub_cancel_left,add_sub_cancel_left,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal h,sq]

def inset (c : ℂ) : ℂ := ⟨c.re+3,c.im+3⟩

lemma boundary (P : Set Disk) (c : ℂ) (h : 6 ≤ L) :
    volume.real (square c L ∩ covered P) ≤
      volume.real (square (inset c) (L-6) ∩ covered P) + 12*L := by
  have sub : square (inset c) (L-6) ⊆ square c L := by
    rintro z ⟨a,b,d,e⟩
    dsimp only [inset] at *
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have fin : volume (square c L) ≠ ⊤ :=
    measure_ne_top_of_subset (square_subset _ (by linarith)) measure_closedBall_lt_top.ne
  have u : square c L ∩ covered P ⊆ (square (inset c) (L-6) ∩ covered P) ∪
      (square c L \ square (inset c) (L-6)) := by
    rintro z ⟨x,y⟩
    by_cases a : z ∈ square (inset c) (L-6)
    · exact Or.inl ⟨a,y⟩
    · exact Or.inr ⟨x,a⟩
  have t := (measureReal_mono (μ:=volume) u (measure_ne_top_of_subset
    (Set.union_subset (Set.inter_subset_left.trans sub) Set.sdiff_subset) fin)).trans
      (measureReal_union_le _ _)
  rw [measureReal_sdiff sub (square_meas _ _) fin,square_area _ (by linarith : 0 ≤ L),
    square_area _ (by linarith : 0 ≤ L-6)] at t
  linarith only [t]

def block (g : IsPacking P) (c : ℂ) (L : ℝ) :=
  (g.finite_near c L).toFinset.image (move c)

lemma capture (g : IsPacking P) (c : ℂ) (L : ℝ) :
    volume.real (square c L ∩ covered P) ≤ weight (block g c L) := by
  let s := (g.finite_near c L).toFinset
  rw [block,weight,sum_image (move_injective c).injOn]
  calc
    _ ≤ volume.real (⋃ a ∈ s, diskSet a) :=
      measureReal_mono (g.near_covers c L) (measure_biUnion_ne_top (f := diskSet) s.finite_toSet
        (fun _ _ => measure_closedBall_lt_top.ne))
    _ ≤ ∑ a ∈ s, volume.real (diskSet a) := measureReal_biUnion_finset_le s diskSet
    _ = _ := by
      rw [Finset.mul_sum]
      exact sum_congr rfl (fun a ha => disk_area a (g.size a
        ((g.finite_near c L).mem_toFinset.mp ha).1))

lemma number_eq (g : IsPacking P) (c : ℂ) (L r : ℝ) :
    number (block g (inset c) (L-6)) r = centerCount P c L r := by
  rw [number,block,filter_image,card_image_of_injective _ (move_injective _),← Set.ncard_coe_finset]
  apply congrArg Set.ncard
  apply Set.ext
  intro a
  rw [Finset.mem_coe,Finset.mem_filter,Set.Finite.mem_toFinset]
  simp only [near,Set.mem_ofPred_eq,
    center,move,inset,square]
  constructor
  · rintro ⟨⟨p,u,v,x,y⟩,e⟩
    exact ⟨p,⟨by linarith,by linarith,by linarith,by linarith⟩,e⟩
  · rintro ⟨p,⟨u,v,x,y⟩,e⟩
    exact ⟨⟨p,by linarith,by linarith,by linarith,by linarith⟩,e⟩

theorem window (l : Power.LongArea) (e : Power.EdgeLaw) (hr : radius r)
    (g : IsPacking P) (c : ℂ) (h : 40 < L) :
    |(centerCount P c L r:ℝ)-L^2/48| ≤
      300000000*(optimum*(L+6)^2-volume.real (square c L ∩ covered P)+12*L)+L := by
  have f := g.near_fits (inset c) (L-6)
  change Fits (L-6+12) (block g (inset c) (L-6)) at f
  rw [show L-6+12=L+6 by ring] at f
  have d := periodic l e hr (by linarith) (f.periodic (by linarith))
  rw [number_eq g c L r] at d
  have b := boundary P c (by linarith : 6 ≤ L)
  have a := capture g (inset c) (L-6)
  apply (abs_sub_le _ ((L+6)^2/48) _).trans
  rw [abs_of_nonneg (show 0 ≤ (L+6)^2/48-L^2/48 by linarith)]
  linarith only [a,b,d,h]
end Disk123.Ratio
