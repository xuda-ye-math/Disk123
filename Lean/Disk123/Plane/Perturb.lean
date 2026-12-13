import Disk123.Plane.Separated
import Disk123.Stability.RatioWindow

/-! Bounded changes to the centres alter any large window by a
quantity of order its perimeter. The displacement bound below is
coordinatewise, and intentionally fixed at two units. -/
noncomputable section
open Real MeasureTheory Metric Finset Filter Topology
open scoped Classical
namespace Disk123.Spread
variable {P Q : Set Disk} {L : ℝ}

def Moves (P Q : Set Disk) := ∃ f : Disk → Disk, Set.InjOn f P ∧
  ∀ a ∈ P, f a ∈ Q ∧ (f a).r=a.r ∧ |(f a).x-a.x| ≤ 2 ∧ |(f a).y-a.y| ≤ 2

lemma there (P : Set Disk) : Moves P (send '' P) :=
  ⟨send,inject.injOn,fun a h => ⟨⟨a,h,rfl⟩,rfl,displacement _,displacement _⟩⟩

lemma back (P : Set Disk) : Moves (send '' P) P := by
  have : Nonempty Disk := ⟨⟨0,0,1⟩⟩
  let f := Function.invFun send
  have k (a : Disk) : f (send a) = a := Function.leftInverse_invFun inject a
  refine ⟨f,?_,?_⟩
  · rintro _ ⟨a,_,rfl⟩ _ ⟨b,_,rfl⟩ h
    rw [k,k] at h
    rw [h]
  · rintro _ ⟨a,ha,rfl⟩
    rw [k,abs_sub_comm,abs_sub_comm a.y]
    exact ⟨ha,rfl,displacement _,displacement _⟩

theorem change (p : IsPacking P) (q : IsPacking Q) (m : Moves P Q)
    (c : ℂ) (h : 40 < L) : volume.real (square c L ∩ covered P) ≤
      volume.real (square c L ∩ covered Q) + 36*L := by
  obtain ⟨f,j,v⟩ := m
  let k := Ratio.inset (Ratio.inset (Ratio.inset c))
  let s := (p.finite_near k (L-6-6-6)).toFinset
  have inside {a : Disk} (ha : a ∈ s) := (p.finite_near k (L-6-6-6)).mem_toFinset.mp ha
  let B (a : Disk) := ball (center (f a)) (f a).r
  have ss : (⋃ a ∈ s, B a) ⊆ square c L ∩ covered Q := by
    intro z hz
    obtain ⟨a,ha,w⟩ := Set.mem_iUnion₂.mp hz
    have d : z ∈ diskSet (f a) := ball_subset_closedBall w
    obtain ⟨aP,x,X,y,Y⟩ := inside ha
    obtain ⟨aQ,_,u,t⟩ := v a aP
    refine ⟨?_,Set.mem_iUnion₂.mpr ⟨f a,aQ,d⟩⟩
    obtain ⟨p₁,p₂,p₃,p₄⟩ := point_bounds d
    have r := radius_le (q.size _ aQ)
    simp only [k,Ratio.inset] at x X y Y
    rw [abs_le] at u t
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have ds : Set.PairwiseDisjoint (↑s) B := fun _ ha _ hb ne =>
    q.disjoint (v _ (inside ha).1).1 (v _ (inside hb).1).1
      (fun e => ne (j (inside ha).1 (inside hb).1 e))
  have e := measureReal_biUnion_finset (μ:=volume) ds
    (fun _ _ => measurableSet_ball) (fun _ _ => measure_ball_lt_top.ne)
  have fin := measure_ne_top_of_subset (μ:=volume)
    ((Set.inter_subset_left (t:=covered Q)).trans
      (square_subset c (by linarith : 0 ≤ L))) measure_closedBall_lt_top.ne
  have le : weight (Ratio.block p k (L-6-6-6)) ≤ volume.real (square c L ∩ covered Q) := by
    apply le_trans (le_of_eq _) (measureReal_mono ss fin)
    rw [Ratio.block,weight,sum_image (move_injective k).injOn,Finset.mul_sum,e]
    apply sum_congr rfl
    intro a ha
    obtain ⟨x,r,_⟩ := v a (inside ha).1
    unfold B
    rw [ball_area _ (q.size _ x),r]
    rfl
  have d := (Ratio.capture p k (L-6-6-6)).trans le
  have e₁ := Ratio.boundary P c (by linarith : 6 ≤ L)
  have e₂ := Ratio.boundary P (Ratio.inset c) (by linarith : 6 ≤ L-6)
  have e₃ := Ratio.boundary P (Ratio.inset (Ratio.inset c)) (by linarith : 6 ≤ L-6-6)
  unfold k at d
  linarith only [d,e₁,e₂,e₃]

theorem compare (p : IsPacking P) (q : IsPacking Q) (m : Moves P Q)
    (c : ℂ) (h : 40 < L) : fraction P c L ≤ fraction Q c L + 36/L := by
  have z : 0 < L := by linarith
  unfold fraction
  field_simp
  linarith only [change p q m c h]

lemma monotone (p : IsPacking P) (q : IsPacking Q) (m : Moves P Q) :
    density P ≤ density Q := by
  by_contra! b
  obtain ⟨x,r,t⟩ := exists_between b
  obtain ⟨y,u,a⟩ := exists_between t
  have ev := eventually_lt_of_limsup_lt r (fraction_bdd Q 0)
  have v : Tendsto (fun L : ℝ => 36/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have f : ∀ᶠ L in atTop, fraction P 0 L ≤ y := by
    filter_upwards [eventually_gt_atTop (40:ℝ),ev,
      v.eventually (gt_mem_nhds (sub_pos.mpr u))] with L h e z
    linarith only [compare p q m 0 h,e,show 36/L < y-x from z]
  exact a.not_ge (limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le _ (x:=0) (Eventually.of_forall fun _ =>
      div_nonneg measureReal_nonneg (sq_nonneg _))) f)

theorem density_eq (p : IsPacking P) : density (send '' P) = density P :=
  le_antisymm (monotone (separated p).packing p (back P))
    (monotone p (separated p).packing (there P))

end Disk123.Spread
