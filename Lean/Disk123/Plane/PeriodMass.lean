import Disk123.Stability.Boundary

/-!
An actual periodic packing associated with a finite period. Each orbit of
disks contributes exactly one disk area to the half-open fundamental square.
-/
noncomputable section
open Real MeasureTheory Metric Set Disk123.Round
namespace Disk123.Periodic
variable {s : Finset Disk} {L : ℝ}

def liftDisk (L : ℝ) (a : Disk) (k : Key) : Disk :=
  ⟨a.x - (Round.base L k).re, a.y - (Round.base L k).im, a.r⟩

def copies (L : ℝ) (s : Finset Disk) :=
  Set.range fun x : s × Key => liftDisk L x.1 x.2

private lemma gap (p : Periodic L s) {x y : s × Key} (e : x ≠ y) :
    (x.1.val.r + y.1.val.r)^2 ≤ distSq (liftDisk L x.1 x.2) (liftDisk L y.1 y.2) 0 0 := by
  have h := p.apart _ x.1.property _ y.1.property (y.2.1-x.2.1) (y.2.2-x.2.2)
    (by
      by_contra! q
      exact e (Prod.ext (Subtype.ext q.1) (Prod.ext (by omega) (by omega))))
  apply h.trans_eq
  simp only [distSq,liftDisk,Round.base,Int.cast_sub]
  ring

private lemma different (p : Periodic L s) {x y : s × Key} (e : x ≠ y) :
    liftDisk L x.1 x.2 ≠ liftDisk L y.1 y.2 := by
  intro t
  have h := gap p e
  rw [t] at h
  simp only [distSq,sub_self,add_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow] at h
  nlinarith only [h,radius_ge (p.inside _ x.1.property).1,radius_ge (p.inside _ y.1.property).1]

theorem packing (p : Periodic L s) : IsPacking (copies L s) := by
  constructor
  · rintro _ ⟨x,rfl⟩
    exact (p.inside _ x.1.property).1
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
  exact gap p (x:=x) (y:=y) (fun t => h (by rw [t]))

private lemma translate (a : Disk) (k : Key) :
    tile L 0 ∩ diskSet (liftDisk L a k) =
      (fun z => z + Round.base L k) ⁻¹' (tile L k ∩ diskSet a) := by
  have u : center (liftDisk L a k) = center a - Round.base L k := rfl
  have v (z : ℂ) : z ∈ tile L 0 ↔ z + Round.base L k ∈ tile L k := by
    change ((Round.base L 0).re ≤ z.re ∧ z.re < (Round.base L 0).re+L) ∧
      ((Round.base L 0).im ≤ z.im ∧ z.im < (Round.base L 0).im+L) ↔
      ((Round.base L k).re ≤ (z+Round.base L k).re ∧ (z+Round.base L k).re < (Round.base L k).re+L) ∧
      ((Round.base L k).im ≤ (z+Round.base L k).im ∧ (z+Round.base L k).im < (Round.base L k).im+L)
    simp only [Round.base,Prod.fst_zero,Prod.snd_zero,Int.cast_zero,zero_mul,
      Complex.add_re,Complex.add_im]
    constructor <;> rintro ⟨⟨a,b⟩,c,d⟩ <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  ext z
  simp only [mem_inter_iff,mem_preimage,v,diskSet,mem_closedBall,u,dist_sub_eq_dist_add_right]
  rfl

lemma orbit_area (a : Disk) (h : 0 < L) :
    (∑' k : Key, volume (tile L 0 ∩ diskSet (liftDisk L a k))) = volume (diskSet a) := by
  have d : Pairwise (Function.onFun Disjoint (fun k => tile L k ∩ diskSet a)) := by
    intro i j n
    exact disjoint_left.mpr fun _ x y => n (((locate h).mp x.1).symm.trans ((locate h).mp y.1))
  have e : (⋃ k : Key, tile L k ∩ diskSet a) = diskSet a := by
    ext z
    exact ⟨fun q => by obtain ⟨_,_,v⟩ := mem_iUnion.mp q; exact v,
      fun q => mem_iUnion.mpr ⟨index L z,(locate h).mpr rfl,q⟩⟩
  simp_rw [translate,measure_preimage_add_right]
  rw [← measure_iUnion d (fun _ => tile_meas.inter measurableSet_closedBall),e]

theorem fundamental_area (p : Periodic L s) (h : 0 < L) :
    volume.real (tile L 0 ∩ covered (copies L s)) = weight s := by
  have d : Pairwise (Function.onFun (AEDisjoint volume)
      (fun x : s × Key => tile L 0 ∩ diskSet (liftDisk L x.1 x.2))) := by
    intro x y n
    exact (p.packing.ae_disjoint ⟨x,rfl⟩ ⟨y,rfl⟩ (different p n)).mono
      inter_subset_right inter_subset_right
  rw [measureReal_def,covered,copies,Set.biUnion_range,inter_iUnion,measure_iUnion₀ d
    (fun _ => (tile_meas.inter measurableSet_closedBall).nullMeasurableSet),
    ENNReal.tsum_prod (f:=fun (a:s) (k:Key) => volume (tile L 0 ∩ diskSet (liftDisk L a k))),tsum_fintype]
  simp_rw [orbit_area _ h]
  rw [ENNReal.toReal_sum (f:=fun a : s => volume (diskSet a))
    (fun _ _ => measure_closedBall_lt_top.ne),weight,Finset.mul_sum,
    ← Finset.sum_coe_sort s (fun a => π*a.r^2)]
  exact Finset.sum_congr rfl fun a _ => disk_area a (p.inside _ a.property).1

end Disk123.Periodic
