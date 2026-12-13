import Disk123.Stability.Trim

/-!
Window area as a sum, and a bound on the number of centers discarded
by trimming. Contacts are allowed throughout.
-/
noncomputable section
open Real MeasureTheory Filter Metric Set
open scoped Classical
namespace Disk123
variable {P : Set Disk} {W : Set ℂ} {L : ℝ}

/-- Even when two disks touch, their intersection has zero area. -/
lemma IsPacking.ae_disjoint (g : IsPacking P) {a b : Disk} (ha : a ∈ P) (hb : b ∈ P)
    (h : a ≠ b) : AEDisjoint volume (diskSet a) (diskSet b) := by
  have sub : diskSet a ∩ diskSet b ⊆ sphere (center a) a.r ∪ sphere (center b) b.r := by
    rintro z ⟨za,zb⟩
    rw [diskSet,mem_closedBall] at za zb
    rcases za.eq_or_lt with t|t
    · exact Or.inl (mem_sphere.mpr t)
    rcases zb.eq_or_lt with u|u
    · exact Or.inr (mem_sphere.mpr u)
    exact (Set.disjoint_left.mp (g.disjoint ha hb h) (mem_ball.mpr t) (mem_ball.mpr u)).elim
  exact measure_mono_null sub
    (measure_union_null (volume.addHaar_sphere _ _) (volume.addHaar_sphere _ _))

def meeting (P : Set Disk) (W : Set ℂ) := {a ∈ P | (W ∩ diskSet a).Nonempty}

lemma IsPacking.finite_meeting (g : IsPacking P) (b : Bornology.IsBounded W) :
    (meeting P W).Finite := by
  obtain ⟨R,h⟩ := b.subset_closedBall 0
  apply (g.finite_near (⟨-R,-R⟩ : ℂ) (2*R)).subset
  rintro a ⟨ha,z,hz,za⟩
  have t : ‖z‖ ≤ R := by simpa [mem_closedBall] using h hz
  have x := abs_le.mp ((Complex.abs_re_le_norm z).trans t)
  have y := abs_le.mp ((Complex.abs_im_le_norm z).trans t)
  obtain ⟨u,v,w,d⟩ := point_bounds za
  have r := radius_le (g.size a ha)
  exact ⟨ha,by dsimp; linarith,by dsimp; linarith,by dsimp; linarith,by dsimp; linarith⟩

theorem IsPacking.window_area (g : IsPacking P) (b : Bornology.IsBounded W)
    (w : MeasurableSet W) :
    volume.real (W ∩ covered P) =
      ∑ a ∈ (g.finite_meeting b).toFinset, volume.real (W ∩ diskSet a) := by
  let s := (g.finite_meeting b).toFinset
  have e : W ∩ covered P = ⋃ a ∈ s, W ∩ diskSet a := by
    ext z
    constructor
    · rintro ⟨hz,h⟩
      obtain ⟨a,ha,t⟩ := mem_iUnion₂.mp h
      exact mem_iUnion₂.mpr ⟨a,(g.finite_meeting b).mem_toFinset.mpr
        ⟨ha,z,hz,t⟩,hz,t⟩
    · intro h
      obtain ⟨a,ha,hz,t⟩ := mem_iUnion₂.mp h
      exact ⟨hz,mem_iUnion₂.mpr ⟨a,((g.finite_meeting b).mem_toFinset.mp ha).1,t⟩⟩
  rw [e]
  refine measureReal_biUnion_finset₀ ?_
    (fun _ _ => (w.inter measurableSet_closedBall).nullMeasurableSet)
    (fun _ _ => measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne)
  intro a ha b hb ne
  exact (g.ae_disjoint ((g.finite_meeting ‹Bornology.IsBounded W›).mem_toFinset.mp ha).1
    ((g.finite_meeting ‹Bornology.IsBounded W›).mem_toFinset.mp hb).1 ne).mono
      inter_subset_right inter_subset_right

namespace Trim

def discarded (P : Set Disk) (L : ℝ) :=
  {a : Disk | a ∈ P ∧ center a ∈ square 0 L ∧ ¬ contained a L}

/-- The open unit balls of all discarded centers in the window fit in a
square frame of area (L+2)² - (L-8)². -/
theorem discarded_bound (g : IsPacking P) (h : 40 < L) :
    ((discarded P L).ncard:ℝ) ≤ 24*L/π := by
  have f : (discarded P L).Finite := by
    apply (g.finite_near 0 L).subset
    rintro a ⟨ha,⟨x,X,y,Y⟩,_⟩
    simp only [center] at x X y Y
    exact ⟨ha,by linarith,by linarith,by linarith,by linarith⟩
  let F (a : Disk) := ball (center a) 1
  let U := square (⟨-1,-1⟩ : ℂ) (L+2)
  let V := square (⟨4,4⟩ : ℂ) (L-8)
  have sub : V ⊆ U := by
    rintro z ⟨x,X,y,Y⟩
    dsimp at x X y Y
    exact ⟨by dsimp; linarith,by dsimp; linarith,by dsimp; linarith,by dsimp; linarith⟩
  have frame : (⋃ a ∈ f.toFinset, F a) ⊆ U \ V := by
    intro z hz
    obtain ⟨a,ha,t⟩ := mem_iUnion₂.mp hz
    obtain ⟨p,⟨x,X,y,Y⟩,d⟩ := f.mem_toFinset.mp ha
    obtain ⟨i,j,k,l⟩ := point_bounds (a:=⟨a.x,a.y,1⟩) (z:=z) (ball_subset_closedBall t)
    have r := radius_le (g.size a p)
    simp only [Complex.zero_re,Complex.zero_im,center] at x X y Y
    dsimp at i j k l
    refine ⟨⟨by dsimp; linarith,by dsimp; linarith,by dsimp; linarith,by dsimp; linarith⟩,?_⟩
    rintro ⟨u,v,w,q⟩
    dsimp at u v w q
    exact d ⟨by linarith,by linarith,by linarith,by linarith⟩
  have d : Set.PairwiseDisjoint (↑f.toFinset) F := by
    intro a ha b hb ne
    have aa := (f.mem_toFinset.mp ha).1
    have bb := (f.mem_toFinset.mp hb).1
    exact (g.disjoint aa bb ne).mono (ball_subset_ball (radius_ge (g.size a aa)))
      (ball_subset_ball (radius_ge (g.size b bb)))
  have ar (a : Disk) : volume.real (F a) = π := by
    simpa [F,center] using ball_area ⟨a.x,a.y,1⟩ (by simp [radius])
  have fin : volume U ≠ ⊤ := measure_ne_top_of_subset
    (square_subset _ (by linarith : 0 ≤ L+2)) measure_closedBall_lt_top.ne
  have q := measureReal_mono (μ:=volume) frame (measure_ne_top_of_subset sdiff_subset fin)
  rw [measureReal_biUnion_finset d (fun _ _ => measurableSet_ball)
    (fun _ _ => measure_ball_lt_top.ne),measureReal_sdiff sub (Ratio.square_meas _ _) fin] at q
  simp only [ar,Finset.sum_const,nsmul_eq_mul,U,V,Ratio.square_area _ (by linarith : 0 ≤ L+2),
    Ratio.square_area _ (by linarith : 0 ≤ L-8)] at q
  rw [Set.ncard_eq_toFinset_card _ f,le_div_iff₀ pi_pos]
  linarith only [q,h]

end Disk123.Trim
