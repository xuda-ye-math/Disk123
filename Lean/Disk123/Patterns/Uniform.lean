import Disk123.Rigidity.RotatedGrid
import Disk123.Rigidity.Copies
import Disk123.Round.Transfer

/-!
Two independent periods give one density for all moving squares and balls.

Any square of side s can be moved by a period into any given square
of side s + B. Averaging over inner and outer grids then gives explicit
uniform bounds in terms of the upper density at the origin. The lattice
need not be rectangular, and the packing need not be saturated.
-/
noncomputable section
open Real Set Filter Metric Topology MeasureTheory
open scoped Classical
namespace Disk123.PeriodLimit

variable {P : Set Disk} {s L R W : ℝ}

private abbrev mass (P : Set Disk) (c : ℂ) (L : ℝ) :=
  volume.real (square c L ∩ covered P)

private lemma translate (v : Vector2) (h : Translation P v) :
    (Motion.mk ⟨v.1,v.2⟩ 1 (by simp)).on P = P := by
  let f : Motion := ⟨⟨v.1,v.2⟩,1,by simp⟩
  have e : f.disk = slide v := by
    funext a
    simp [f,Motion.disk,Motion.act,slide,center,add_comm]
  change f.disk '' P = P
  rw [e]
  ext a
  constructor
  · rintro ⟨d,t,rfl⟩
    exact h.1 d t
  · intro t
    exact ⟨_,h.2 _ t,by rw [← slide_add,neg_add_cancel,slide_zero]⟩

private lemma padding (g : IsPacking P) (per : (areas P).Nonempty) :
    ∃ B : ℝ, 0 < B ∧ ∀ c z L, 0 ≤ L → mass P c L ≤ mass P z (L+B) := by
  obtain ⟨b,hb,w⟩ := Copies.close ⟨0,0,1⟩ per
  refine ⟨2*b,by linarith,?_⟩
  intro c z L p
  obtain ⟨v,h,x,y⟩ := w (z.re+b-c.re) (z.im+b-c.im)
  simp only [slide,zero_add] at x y
  obtain ⟨a,a'⟩ := abs_le.mp x
  obtain ⟨d,d'⟩ := abs_le.mp y
  let f : Motion := ⟨⟨v.1,v.2⟩,1,by simp⟩
  have eq := f.on_preimage g z (L+2*b)
  rw [show f.on P = P from translate v h] at eq
  unfold mass
  rw [eq]
  have fin : volume (f.act ⁻¹' square z (L+2*b)) ≠ ⊤ := by
    rw [f.volume.measure_preimage (Ratio.square_meas _ _).nullMeasurableSet]
    exact measure_ne_top_of_subset (square_subset _ (by linarith)) measure_closedBall_lt_top.ne
  refine measureReal_mono ?_ (measure_ne_top_of_subset inter_subset_left fin)
  rintro q ⟨⟨i,j,k,l⟩,t⟩
  refine ⟨?_,t⟩
  simp only [Set.mem_preimage,Motion.act,f,one_mul,square,mem_ofPred_eq,Complex.add_re,Complex.add_im]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

private lemma grid (c : ℂ) (p : 0 < s) (h : 8*s ≤ R) :
    ∃ F : Finset Round.Key, square (Motion.core c s) (R-8*s) ⊆ ⋃ i ∈ F, Round.tile s i ∧
      (⋃ i ∈ F, Round.tile s i) ⊆ square c R := by
  let f : Motion := ⟨0,1,by simp⟩
  have e : f.act = id := by funext x; simp [f,Motion.act]
  simpa only [e,preimage_id] using f.inner c p h

private def scale (d b R : ℝ) := d * (1+b/R)^2

private lemma scale_limit (d b : ℝ) : Tendsto (scale d b) atTop (𝓝 d) := by
  have f : Tendsto (fun R : ℝ => 1+b/R) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := b)).div_atTop tendsto_id)
  unfold scale
  simpa using (f.pow 2).const_mul d

private lemma scale_eq (d b : ℝ) (p : 0 < R) :
    scale d b R * R^2 = d*(R+b)^2 := by
  unfold scale
  field_simp

private lemma square_fin (c : ℂ) (h : 0 ≤ R) : volume (square c R) ≠ ⊤ :=
  measure_ne_top_of_subset (square_subset _ h) measure_closedBall_lt_top.ne

private lemma from_above (g : IsPacking P) (p : 0 < s) (w : 0 ≤ W)
    (h : ∀ k, volume.real (Round.tile s k ∩ covered P) ≤ W) :
    density P ≤ W/s^2 := by
  have t := scale_limit (W/s^2) (8*s)
  have d : IsCoboundedUnder (· ≤ ·) atTop (fraction P 0) :=
    isCoboundedUnder_le_of_eventually_le _ (x := 0) (Eventually.of_forall fun _ =>
      div_nonneg measureReal_nonneg (sq_nonneg _))
  refine le_trans (limsup_le_limsup ?_ d t.isBoundedUnder_le) t.limsup_eq.le
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R r
  let c : ℂ := ⟨-4*s,-4*s⟩
  obtain ⟨F,a,b⟩ := grid c p (show 8*s ≤ R+8*s by linarith)
  rw [add_sub_cancel_right,show Motion.core c s = 0 by apply Complex.ext <;> simp [Motion.core,c]] at a
  have fin := square_fin c (show 0 ≤ R+8*s by positivity)
  have n := measureReal_mono (μ:=volume) b fin
  rw [Round.total p,Ratio.square_area c (by positivity)] at n
  apply (div_le_iff₀ (by positivity : 0 < R^2)).mpr
  rw [scale_eq _ _ r]
  calc
    _ ≤ volume.real ((⋃ k ∈ F, Round.tile s k) ∩ covered P) :=
      measureReal_mono (fun _ x => ⟨a x.1,x.2⟩)
        (measure_ne_top_of_subset (inter_subset_left.trans b) fin)
    _ = _ := Round.captured g p F
    _ ≤ ∑ _ ∈ F, W := Finset.sum_le_sum fun k _ => h k
    _ = W/s^2 * ((F.card:ℝ)*s^2) := by simp; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left n (by positivity)

private lemma from_below (g : IsPacking P) (p : 0 < s) (w : 0 ≤ W)
    (h : ∀ k, W ≤ volume.real (Round.tile s k ∩ covered P)) :
    W/s^2 ≤ density P := by
  have t := scale_limit (W/s^2) (-(8*s))
  refine le_trans t.limsup_eq.ge (limsup_le_limsup ?_ t.isCoboundedUnder_le (fraction_bdd P 0))
  filter_upwards [eventually_ge_atTop (8*s)] with R r
  have z : 0 < R := by linarith
  obtain ⟨F,a,b⟩ := grid 0 p r
  have fin := square_fin 0 z.le
  have n := measureReal_mono (μ:=volume) a (measure_ne_top_of_subset b fin)
  rw [Round.total p,Ratio.square_area _ (by linarith : 0 ≤ R-8*s)] at n
  apply (le_div_iff₀ (by positivity : 0 < R^2)).mpr
  rw [scale_eq _ _ z,← sub_eq_add_neg]
  calc
    _ ≤ W/s^2 * ((F.card:ℝ)*s^2) := mul_le_mul_of_nonneg_left n (by positivity)
    _ = ∑ _ ∈ F, W := by simp; field_simp
    _ ≤ ∑ k ∈ F, volume.real (Round.tile s k ∩ covered P) :=
      Finset.sum_le_sum fun k _ => h k
    _ = _ := (Round.captured g p F).symm
    _ ≤ volume.real (square 0 R ∩ covered P) :=
      measureReal_mono (fun _ x => ⟨b x.1,x.2⟩)
        (measure_ne_top_of_subset inter_subset_left fin)

lemma nonneg (P : Set Disk) : 0 ≤ density P := by
  have t : Tendsto (fun _ : ℝ => (0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  refine le_trans t.limsup_eq.ge (limsup_le_limsup ?_ t.isCoboundedUnder_le (fraction_bdd P 0))
  exact Eventually.of_forall fun _ => div_nonneg measureReal_nonneg (sq_nonneg _)

/-- Uniform finite window bounds without a choice of fundamental domain. -/
theorem bounds (g : IsPacking P) (per : (areas P).Nonempty) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, B < L → ∀ c : ℂ,
      density P * (L-B)^2 ≤ volume.real (square c L ∩ covered P) ∧
      volume.real (square c L ∩ covered P) ≤ density P * (L+B)^2 := by
  obtain ⟨b,hb,h⟩ := padding g per
  refine ⟨b+1,by positivity,?_⟩
  intro L hl c
  have p : 0 < L-b := by linarith
  have q : 0 < L+(b+1) := by linarith
  have r : 0 < L := by linarith
  have w : 0 ≤ mass P c L := measureReal_nonneg
  constructor
  · have u : ∀ k, volume.real (Round.tile (L-b) k ∩ covered P) ≤ mass P c L := by
      intro k
      have t := h (Round.base (L-b) k) c _ p.le
      rw [sub_add_cancel] at t
      apply le_trans _ t
      exact measureReal_mono (fun _ z => ⟨Round.outer z.1,z.2⟩)
        (measure_ne_top_of_subset inter_subset_left (square_fin _ p.le))
    apply le_trans _ ((le_div_iff₀ (by positivity : 0 < (L-b)^2)).mp (from_above g p w u))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) (nonneg P)
  · apply (div_le_iff₀ (by positivity : 0 < (L+(b+1))^2)).mp
    apply from_below g q w
    intro k
    have t := h c (Round.base (L+(b+1)) k) L r.le
    rw [show L+b = L+(b+1)-1 by ring] at t
    exact t.trans (measureReal_mono (fun _ z => ⟨Round.inner z.1,z.2⟩)
      (measure_ne_top_of_subset inter_subset_left (Round.tile_fin q k)))

/-- The side length tends to infinity with an arbitrary lower left corner. -/
theorem squares (g : IsPacking P) (per : (areas P).Nonempty) (c : ℝ → ℂ) :
    Tendsto (fun L => fraction P (c L) L) atTop (𝓝 (density P)) := by
  obtain ⟨B,b,h⟩ := bounds g per
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (scale_limit (density P) (-B)) (scale_limit (density P) B) ?_ ?_
  · filter_upwards [eventually_gt_atTop B] with L l
    apply (le_div_iff₀ (by have := b.trans l; positivity : 0 < L^2)).mpr
    rw [scale_eq _ _ (b.trans l),← sub_eq_add_neg]
    exact (h L l (c L)).1
  · filter_upwards [eventually_gt_atTop B] with L l
    apply (div_le_iff₀ (by have := b.trans l; positivity : 0 < L^2)).mpr
    rw [scale_eq _ _ (b.trans l)]
    exact (h L l (c L)).2

/-- Round windows converge to the same value, even if the packing is empty. -/
theorem balls (g : IsPacking P) (per : (areas P).Nonempty) (c : ℝ → ℂ) :
    Tendsto (fun R => roundFraction P (c R) R) atTop (𝓝 (density P)) := by
  obtain ⟨B,b,h⟩ := bounds g per
  rcases (nonneg P).eq_or_lt with z|pos
  · -- Zero density forces every sufficiently large square to have zero mass.
    rw [← z]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop B] with R r
    let a : ℂ := ⟨(c R).re-R,(c R).im-R⟩
    have ss : closedBall (c R) R ⊆ square a (2*R) := by
      intro q v
      rw [mem_closedBall,dist_eq_norm] at v
      obtain ⟨x,X⟩ := abs_le.mp ((Complex.abs_re_le_norm _).trans v)
      obtain ⟨y,Y⟩ := abs_le.mp ((Complex.abs_im_le_norm _).trans v)
      simp only [Complex.sub_re,Complex.sub_im] at x X y Y
      simp only [a,square,mem_ofPred_eq]
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    have u := (h (2*R) (by linarith) a).2
    rw [← z,zero_mul] at u
    have v : volume.real (closedBall (c R) R ∩ covered P) ≤ 0 :=
      le_trans (measureReal_mono (inter_subset_inter_left _ ss)
        (measure_ne_top_of_subset inter_subset_left (square_fin _ (by linarith)))) u
    simp [roundFraction,le_antisymm v measureReal_nonneg]
  · have t := (scale_limit (density P) B).sub (scale_limit (density P) (-B))
    rw [sub_self] at t
    apply Round.uniform_limit g c pos t
    filter_upwards [eventually_gt_atTop B] with L l u
    have m := b.trans l
    have q : 0 < L^2 := by positivity
    have hi : fraction P u L ≤ scale (density P) B L := by
      apply (div_le_iff₀ q).mpr
      rw [scale_eq _ _ m]
      exact (h L l u).2
    have lo : scale (density P) (-B) L ≤ fraction P u L := by
      apply (le_div_iff₀ q).mpr
      rw [scale_eq _ _ m,← sub_eq_add_neg]
      exact (h L l u).1
    have p₁ : scale (density P) (-B) L ≤ density P := by
      apply (mul_le_mul_iff_left₀ q).mp
      rw [scale_eq _ _ m,← sub_eq_add_neg]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) pos.le
    have p₂ : density P ≤ scale (density P) B L := by
      apply (mul_le_mul_iff_left₀ q).mp
      rw [scale_eq _ _ m]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ m.le (by linarith) 2) pos.le
    exact abs_le.mpr ⟨by linarith only [hi,lo,p₁,p₂],by linarith only [hi,lo,p₁,p₂]⟩

end Disk123.PeriodLimit
