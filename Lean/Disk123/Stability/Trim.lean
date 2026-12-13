import Disk123.Stability.RatioWindow

/-! The finite subpacking of disks contained entirely in the window.
Only a boundary layer of width six can be lost on restriction. -/
noncomputable section
open Real Finset MeasureTheory Metric
open scoped Classical
namespace Disk123.Trim

variable {P : Set Disk} {L : ℝ} (g : IsPacking P)

def contained (a : Disk) (L : ℝ) :=
  a.r ≤ a.x ∧ a.x+a.r ≤ L ∧ a.r ≤ a.y ∧ a.y+a.r ≤ L

def core (L : ℝ) := (g.finite_near 0 L).toFinset.filter (fun a => contained a L)

lemma mem {a : Disk} : a ∈ core g L ↔ a ∈ P ∧ contained a L := by
  simp only [core,mem_filter,Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨ha,t⟩
    exact ⟨ha.1,t⟩
  · rintro ⟨ha,x,X,y,Y⟩
    have s := radius_ge (g.size a ha)
    refine ⟨⟨ha,?_⟩,x,X,y,Y⟩
    simp only [Complex.zero_re,Complex.zero_im]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem fits (L : ℝ) : Fits L (core g L) where
  inside a ha := ⟨g.size a ((mem g).mp ha).1,((mem g).mp ha).2⟩
  apart a ha b hb := g.apart a ((mem g).mp ha).1 b ((mem g).mp hb).1

theorem inner (h : 40 < L) :
    weight (core g L) ≤ volume.real (square 0 L ∩ covered P) := by
  let f := fun a => ball (center a) a.r
  have sub : (⋃ a ∈ core g L, f a) ⊆ square 0 L ∩ covered P := by
    intro z hz
    obtain ⟨a,ha,hz⟩ := Set.mem_iUnion₂.mp hz
    have x : z ∈ diskSet a := ball_subset_closedBall hz
    obtain ⟨aP,u,v,w,t⟩ := (mem g).mp ha
    refine ⟨?_,Set.mem_iUnion₂.mpr ⟨a,aP,x⟩⟩
    obtain ⟨p,q,r,s⟩ := point_bounds x
    simp only [square,Set.mem_ofPred_eq,Complex.zero_re,Complex.zero_im]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have d : Set.PairwiseDisjoint (↑(core g L)) f := fun _ ha _ hb ne =>
    g.disjoint ((mem g).mp ha).1 ((mem g).mp hb).1 ne
  have e := measureReal_biUnion_finset (μ:=volume) d
    (fun _ _ => measurableSet_ball) (fun _ _ => measure_ball_lt_top.ne)
  have fin := measure_ne_top_of_subset (μ:=volume)
    ((Set.inter_subset_left (t:=covered P)).trans
      (square_subset (0:ℂ) (by linarith : 0 ≤ L))) measure_closedBall_lt_top.ne
  refine le_trans (le_of_eq ?_) (measureReal_mono sub fin)
  rw [e,weight,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a ha => (ball_area a (g.size a ((mem g).mp ha).1)).symm)

theorem outer (h : 40 < L) :
    volume.real (square 0 L ∩ covered P) ≤ weight (core g L) + 24*L := by
  let c := Ratio.inset (Ratio.inset 0)
  have id (a : Disk) : move c a = a := by
    simp [move,c,Ratio.inset]
    ring_nf
  have ss : Ratio.block g c (L-6-6) ⊆ core g L := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    rw [id,mem]
    obtain ⟨p,u,v,w,t⟩ := (g.finite_near c (L-6-6)).mem_toFinset.mp hb
    have r := radius_le (g.size b p)
    simp only [c,Ratio.inset,Complex.zero_re,Complex.zero_im] at *
    exact ⟨p,by linarith,by linarith,by linarith,by linarith⟩
  have u : weight (Ratio.block g c (L-6-6)) ≤ weight (core g L) :=
    mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg ss (fun _ _ _ => sq_nonneg _)) pi_pos.le
  have a := Ratio.boundary P 0 (by linarith : 6 ≤ L)
  have b := Ratio.boundary P (Ratio.inset 0) (by linarith : 6 ≤ L-6)
  have e := (Ratio.capture g c (L-6-6)).trans u
  unfold c at e
  linarith only [a,b,e]

end Disk123.Trim
