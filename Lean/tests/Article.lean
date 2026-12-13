import Certified

/-!
Checks of explicit statements in the article. The main library proves
uniform density limits for doubly periodic packings without choosing a cell.
Here we also identify the limit with the fraction in any half-open fundamental
parallelogram and give the padding from the proof in the article. We also
check the separate face, angle, payment and counting estimates.
-/
noncomputable section
open Disk123 Real Set MeasureTheory Filter Metric Topology
open scoped Classical
namespace Article

def vec (w : ℂ) : Vector2 := (w.re,w.im)

/-- A base point and an ordered pair of independent period vectors. -/
structure Lattice (P : Set Disk) where
  o : ℂ
  u : ℂ
  v : ℂ
  hu : Translation P (vec u)
  hv : Translation P (vec v)
  indep : det2 (vec u) (vec v) ≠ 0

namespace Lattice
variable {P : Set Disk} (f : Lattice P)
abbrev Key := ℤ × ℤ

def x (z : ℂ) := det2 (vec (z-f.o)) (vec f.v) / det2 (vec f.u) (vec f.v)
def y (z : ℂ) := det2 (vec f.u) (vec (z-f.o)) / det2 (vec f.u) (vec f.v)
def index (z : ℂ) : Key := (⌊f.x z⌋,⌊f.y z⌋)
def cell (k : Key) :=
  {z | f.x z ∈ Ico (k.1:ℝ) (k.1+1) ∧ f.y z ∈ Ico (k.2:ℝ) (k.2+1)}
/-- Half-open fundamental parallelogram Ω = {o + s u + t v : s, t ∈ [0, 1)}. -/
abbrev Omega := f.cell 0
def pad := ‖f.u‖ + ‖f.v‖
def rate := volume.real (f.cell 0 ∩ covered P) / volume.real (f.cell 0)

lemma locate (z : ℂ) (k : Key) : z ∈ f.cell k ↔ f.index z = k := by
  rw [index,Prod.ext_iff,Int.floor_eq_iff,Int.floor_eq_iff]
  rfl

lemma continuous_x : Continuous f.x := by
  unfold x
  simp only [det2,vec]
  fun_prop (disch := exact f.indep)

lemma continuous_y : Continuous f.y := by
  unfold y
  simp only [det2,vec]
  fun_prop (disch := exact f.indep)

lemma meas (k : Key) : MeasurableSet (f.cell k) :=
  (measurableSet_Ico.preimage f.continuous_x.measurable).inter
    (measurableSet_Ico.preimage f.continuous_y.measurable)

lemma decompose (z : ℂ) : z = f.o + (f.x z : ℂ)*f.u + (f.y z : ℂ)*f.v := by
  have h := f.indep
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, x, y] <;>
    field_simp <;> simp only [det2,vec,Complex.sub_re,Complex.sub_im] <;> ring

lemma close {z w : ℂ} {k : Key} (a : z ∈ f.cell k) (b : w ∈ f.cell k) :
    dist z w ≤ f.pad := by
  have term (s t i : ℝ) (r : ℂ) (hs : s ∈ Ico i (i+1)) (ht : t ∈ Ico i (i+1)) :
      ‖((s:ℂ)-t)*r‖ ≤ ‖r‖ := by
    rw [norm_mul,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact abs_le.mpr ⟨by linarith [hs.1,ht.2],by linarith [hs.2,ht.1]⟩
  have q : z-w = ((f.x z:ℂ)-f.x w)*f.u + ((f.y z:ℂ)-f.y w)*f.v := by
    calc
      _ = _ := congrArg₂ (· - ·) (f.decompose z) (f.decompose w)
      _ = _ := by ring
  rw [dist_eq_norm,q]
  exact (norm_add_le _ _).trans
    (add_le_add (term _ _ _ _ a.1 b.1) (term _ _ _ _ a.2 b.2))

lemma finite_cell (k : Key) : volume (f.cell k) ≠ ⊤ := by
  rcases (f.cell k).eq_empty_or_nonempty with h|⟨z,h⟩
  · simp [h]
  exact measure_ne_top_of_subset
    (show f.cell k ⊆ closedBall z f.pad from fun _ hw => mem_closedBall.mpr (f.close hw h))
    measure_closedBall_lt_top.ne

lemma finite_keys (c : ℂ) {L : ℝ} (p : 0 ≤ L) : (f.index '' square c L).Finite := by
  have K := isCompact_closedBall c (2*L)
  obtain ⟨a,A⟩ := K.bddBelow_image f.continuous_x.continuousOn
  obtain ⟨b,B⟩ := K.bddAbove_image f.continuous_x.continuousOn
  obtain ⟨d,D⟩ := K.bddBelow_image f.continuous_y.continuousOn
  obtain ⟨e,E⟩ := K.bddAbove_image f.continuous_y.continuousOn
  apply ((Set.finite_Icc ⌊a⌋ ⌊b⌋).prod (Set.finite_Icc ⌊d⌋ ⌊e⌋)).subset
  rintro _ ⟨z,hz,rfl⟩
  have t := square_subset c p hz
  exact ⟨⟨Int.floor_mono (A ⟨z,t,rfl⟩),Int.floor_mono (B ⟨z,t,rfl⟩)⟩,
    ⟨Int.floor_mono (D ⟨z,t,rfl⟩),Int.floor_mono (E ⟨z,t,rfl⟩)⟩⟩

def shift (k : Key) := k.1 • vec f.u + k.2 • vec f.v
def step (k : Key) : ℂ := ⟨(f.shift k).1,(f.shift k).2⟩

lemma move (z : ℂ) (k : Key) : z ∈ f.cell 0 ↔ z + f.step k ∈ f.cell k := by
  have h := f.indep
  have a : f.x (z + f.step k) = f.x z + k.1 := by
    unfold x
    field_simp
    simp only [det2,vec,step,shift,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
    simp only [zsmul_eq_mul]
    ring
  have b : f.y (z + f.step k) = f.y z + k.2 := by
    unfold y
    field_simp
    simp only [det2,vec,step,shift,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
    simp only [zsmul_eq_mul]
    ring
  rw [f.locate,f.locate,index,index,a,b,Int.floor_add_intCast,Int.floor_add_intCast]
  simp [Prod.ext_iff]

lemma invariant (z : ℂ) (k : Key) : z ∈ covered P ↔ z + f.step k ∈ covered P := by
  have t : Translation P (f.shift k) := (f.hu.scale _).add (f.hv.scale _)
  simp only [covered,mem_iUnion,diskSet,mem_closedBall]
  constructor
  · rintro ⟨a,ha,h⟩
    refine ⟨slide (f.shift k) a,t.1 a ha,?_⟩
    change dist (z + f.step k) (center a + f.step k) ≤ a.r
    rwa [dist_add_right]
  · rintro ⟨a,ha,h⟩
    refine ⟨slide (-f.shift k) a,t.2 a ha,?_⟩
    change dist z (center a - f.step k) ≤ a.r
    rwa [dist_sub_eq_dist_add_right]

lemma translate (k : Key) :
    volume.real (f.cell k) = volume.real (f.cell 0) ∧
    volume.real (f.cell k ∩ covered P) = volume.real (f.cell 0 ∩ covered P) := by
  have a : f.cell 0 = (fun z => z + f.step k) ⁻¹' f.cell k := Set.ext fun z => f.move z k
  have b : f.cell 0 ∩ covered P = (fun z => z + f.step k) ⁻¹' (f.cell k ∩ covered P) :=
    Set.ext fun z => and_congr (f.move z k) (f.invariant z k)
  constructor
  · rw [a,measureReal_def,measureReal_def,measure_preimage_add_right]
  · rw [b,measureReal_def,measureReal_def,measure_preimage_add_right]

lemma distinct (F : Finset Key) : (F : Set Key).PairwiseDisjoint f.cell := by
  intro i _ j _ ne
  exact disjoint_left.mpr fun z a b => ne (((f.locate z i).mp a).symm.trans ((f.locate z j).mp b))

lemma total (F : Finset Key) :
    volume.real (⋃ k ∈ F, f.cell k) = (F.card:ℝ)*volume.real (f.cell 0) := by
  rw [measureReal_biUnion_finset (f.distinct F) (fun k _ => f.meas k)
    (fun k _ => f.finite_cell k)]
  simp [fun k => (f.translate k).1]

lemma sandwich (c : ℂ) {L : ℝ} (p : 0 ≤ L) :
    ∃ F : Finset Key, square c L ⊆ ⋃ k ∈ F, f.cell k ∧
      (⋃ k ∈ F, f.cell k) ⊆ square (c-⟨f.pad,f.pad⟩) (L+2*f.pad) := by
  have h := f.finite_keys c p
  refine ⟨h.toFinset,?_,?_⟩
  · intro z hz
    exact mem_iUnion₂.mpr ⟨_,h.mem_toFinset.mpr ⟨z,hz,rfl⟩,(f.locate _ _).mpr rfl⟩
  · intro z hz
    obtain ⟨k,hk,a⟩ := mem_iUnion₂.mp hz
    obtain ⟨w,⟨l,r,b,t⟩,e⟩ := h.mem_toFinset.mp hk
    have g := f.close a ((f.locate _ _).mpr e)
    rw [dist_eq_norm] at g
    obtain ⟨x,X⟩ := abs_le.mp ((Complex.abs_re_le_norm _).trans g)
    obtain ⟨y,Y⟩ := abs_le.mp ((Complex.abs_im_le_norm _).trans g)
    simp only [square,mem_ofPred_eq,Complex.sub_re,Complex.sub_im] at x X y Y ⊢
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma pos : 0 < volume.real (f.cell 0) := by
  obtain ⟨F,a,b⟩ := f.sandwich 0 (show (0:ℝ) ≤ 1 by norm_num)
  have p : 0 ≤ 1 + 2*f.pad := by unfold pad; positivity
  have m := measureReal_mono (μ := volume) a
    (measure_ne_top_of_subset (b.trans (square_subset _ p)) measure_closedBall_lt_top.ne)
  rw [f.total,Ratio.square_area _ zero_le_one] at m
  by_contra! n
  have h := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg F.card) n
  linarith

lemma capture (g : IsPacking P) (F : Finset Key) :
    volume.real ((⋃ k ∈ F, f.cell k) ∩ covered P) =
      f.rate * volume.real (⋃ k ∈ F, f.cell k) := by
  have d : (F : Set Key).PairwiseDisjoint (fun k => f.cell k ∩ covered P) := by
    intro i a j b ne
    exact (f.distinct F a b ne).mono inter_subset_left inter_subset_left
  simp only [iUnion_inter]
  rw [f.total,measureReal_biUnion_finset d
    (fun k _ => (f.meas k).inter g.measurable)
    (fun k _ => measure_ne_top_of_subset inter_subset_left (f.finite_cell k))]
  simp only [fun k => (f.translate k).2,Finset.sum_const,nsmul_eq_mul,rate]
  field_simp [f.pos.ne']

/-- The finite-window estimate with the exact fundamental cell and padding
specified in the article. The lower left corner of the square is arbitrary. -/
theorem bounds (g : IsPacking P) (c : ℂ) {L : ℝ} (l : 2*f.pad < L) :
    f.rate * (L-2*f.pad)^2 ≤ volume.real (square c L ∩ covered P) ∧
    volume.real (square c L ∩ covered P) ≤ f.rate * (L+2*f.pad)^2 := by
  have p : 0 ≤ f.pad := by unfold pad; positivity
  have r : 0 ≤ f.rate := div_nonneg measureReal_nonneg measureReal_nonneg
  have q : 0 ≤ L := by linarith
  have h : 0 ≤ L-2*f.pad := by linarith
  constructor
  · let b : ℂ := ⟨f.pad,f.pad⟩
    obtain ⟨F,i,j⟩ := f.sandwich (c+b) h
    rw [show c+b-⟨f.pad,f.pad⟩ = c from add_sub_cancel_right _ _,sub_add_cancel] at j
    have w := measure_ne_top_of_subset (square_subset c q) (μ := volume)
      measure_closedBall_lt_top.ne
    have a := measureReal_mono (μ := volume) i (measure_ne_top_of_subset j w)
    rw [Ratio.square_area _ h] at a
    apply (mul_le_mul_of_nonneg_left a r).trans
    rw [← f.capture g]
    exact measureReal_mono (inter_subset_inter_left _ j) (measure_ne_top_of_subset inter_subset_left w)
  · obtain ⟨F,i,j⟩ := f.sandwich c q
    have hl : 0 ≤ L+2*f.pad := by linarith
    have w := measure_ne_top_of_subset (square_subset (c-⟨f.pad,f.pad⟩) hl) (μ := volume)
      measure_closedBall_lt_top.ne
    have a := measureReal_mono (μ := volume) j w
    rw [Ratio.square_area _ hl] at a
    apply le_trans _ (mul_le_mul_of_nonneg_left a r)
    rw [← f.capture g]
    exact measureReal_mono (inter_subset_inter_left _ i)
      (measure_ne_top_of_subset (inter_subset_left.trans j) w)

private lemma limit (b : ℝ) :
    Tendsto (fun L : ℝ => f.rate * (L+b)^2 / L^2) atTop (𝓝 f.rate) := by
  have t : Tendsto (fun L : ℝ => 1+b/L) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := b)).div_atTop tendsto_id)
  have d := (t.pow 2).const_mul f.rate
  rw [one_pow,mul_one] at d
  refine d.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L l
  field_simp

/-- The particular choice of basis and the origin of the cell do not affect
the density. No other period of the packing has to belong to this lattice. -/
theorem rate_eq (g : IsPacking P) : f.rate = density P := by
  have t : Tendsto (fraction P 0) atTop (𝓝 f.rate) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (f.limit (-(2*f.pad))) (f.limit (2*f.pad)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (2*f.pad)] with L l
      rw [← sub_eq_add_neg]
      exact div_le_div_of_nonneg_right (f.bounds g 0 l).1 (sq_nonneg _)
    · filter_upwards [eventually_gt_atTop (2*f.pad)] with L l
      exact div_le_div_of_nonneg_right (f.bounds g 0 l).2 (sq_nonneg _)
  exact t.limsup_eq.symm

theorem limits (g : IsPacking P) (c : ℝ → ℂ) :
    Tendsto (fun L => fraction P (c L) L) atTop (𝓝 f.rate) ∧
    Tendsto (fun R => roundFraction P (c R) R) atTop (𝓝 f.rate) := by
  rw [f.rate_eq g]
  exact Certified.periodic_windows g ⟨_,abs_pos.mpr f.indep,_,_,f.hu,f.hv,rfl⟩ c

end Lattice

/-- Along any growing sequence of squares, choices of packing, completion and
refinement can all vary. The score counts added disks, exceptional faces and
the total gap, using one copy of each unoriented edge. -/
theorem defects {ι : Type*} {F : Filter ι} (P : ι → Set Disk) (g : ∀ n, IsPacking (P n))
    (c : ι → ℂ) (L : ι → ℝ) (large : Tendsto L F atTop)
    (t : ∀ n, Trim.Record ((Certified.recenter (c n)).packing (g n)) (L n)) :
    Tendsto (fun n => fraction (P n) (c n) (L n)) F (𝓝 optimum) ↔
    Tendsto (fun n => ((t n).b + (t n).M + (t n).Gamma)/(L n)^2) F (𝓝 0) := by
  let s n := (t n).defect/(L n)^2
  have a (n) : 0 ≤ s n ∧ s n / 10000 - 24/L n ≤ optimum - fraction (P n) (c n) (L n) ∧
      optimum - fraction (P n) (c n) (L n) ≤ 6000000*s n := by
    have e := (t n).normalized Certified.long_area Certified.edge_law
    rw [fraction,Certified.area_recenter (g n)] at e
    exact e
  have u : Tendsto (fun n => 24/L n) F (𝓝 0) := tendsto_const_nhds.div_atTop large
  change _ ↔ Tendsto s _ _
  constructor
  · intro h
    have b := (((tendsto_const_nhds (x:=optimum)).sub h).add u).const_mul 10000
    rw [sub_self,zero_add,mul_zero] at b
    apply squeeze_zero' (Eventually.of_forall fun n => (a n).1) _ b
    exact Eventually.of_forall fun n => by linarith only [(a n).2.1]
  · intro h
    have lo := (tendsto_const_nhds (x:=optimum)).sub (h.const_mul 6000000)
    have hi := (tendsto_const_nhds (x:=optimum)).add u
    rw [mul_zero,sub_zero] at lo
    rw [add_zero] at hi
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    · exact Eventually.of_forall fun n => by linarith only [(a n).2.2]
    · exact Eventually.of_forall fun n => by linarith only [(a n).1,(a n).2.1]


/-- This formulation permits both shapes to occur in one sequence.
The growth hypothesis is on area. It implies growth of the side or radius. -/
theorem mixed {ι : Type*} {F : Filter ι} (P : ι → Set Disk) (W : ι → Set ℂ)
    (g : ∀ n, IsPacking (P n))
    (shape : ∀ n, ∃ c : ℂ, ∃ L : ℝ, 0 < L ∧
      (W n = square c L ∨ W n = closedBall c L))
    (large : Tendsto (fun n => volume.real (W n)) F atTop)
    (dense : Tendsto (fun n => volume.real (W n ∩ covered (P n))/volume.real (W n))
      F (𝓝 (7*π/24))) {r : ℝ} (hr : radius r) :
    Tendsto (fun n => ({d : Disk | d ∈ P n ∧ Disk123.center d ∈ W n ∧ d.r = r}.ncard:ℝ) /
      volume.real (W n)) F (𝓝 (1/48)) := by
  choose c L pos cases using shape
  have grow : Tendsto L F atTop := by
    refine tendsto_atTop.2 fun B => ?_
    filter_upwards [large.eventually (eventually_gt_atTop (4*B^2))] with n h
    by_contra! b
    have t := pow_le_pow_left₀ (pos n).le b.le 2
    rcases cases n with a|a
    · rw [a,Ratio.square_area _ (pos n).le] at h
      linarith [sq_nonneg B]
    · rw [a,Round.area _ (pos n).le] at h
      linarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le (sq_nonneg (L n))]
  let S (n : ι) := W n = square (c n) (L n)
  have s : Tendsto (fun n => fraction (P n) (c n) (L n))
      (F ⊓ 𝓟 {n | S n}) (𝓝 (7*π/24)) := by
    refine (tendsto_inf_left dense).congr' ?_
    rw [EventuallyEq, eventually_inf_principal]
    exact Eventually.of_forall fun n a => by
      rw [show W n = square (c n) (L n) from a,Ratio.square_area _ (pos n).le]
      rfl
  have b : Tendsto (fun n => roundFraction (P n) (c n) (L n))
      (F ⊓ 𝓟 {n | ¬S n}) (𝓝 (7*π/24)) := by
    refine (tendsto_inf_left dense).congr' ?_
    rw [EventuallyEq, eventually_inf_principal]
    exact Eventually.of_forall fun n a => by
      rw [(cases n).resolve_left a,Round.area _ (pos n).le]
      rfl
  have u := Certified.frequencies P c L g (tendsto_inf_left grow) s hr
  have v := Certified.round_frequencies P c L g (tendsto_inf_left grow) b hr
  refine (Tendsto.if (p := S) u v).congr ?_
  intro n
  split_ifs with h
  · rw [show W n = square (c n) (L n) from h,Ratio.square_area _ (pos n).le]
    rfl
  · rw [(cases n).resolve_left h,Round.area _ (pos n).le]
    rfl

section Triangles

open Disk123.Table Finset

/-- The power diagram version of the article's estimate on one face. -/
theorem face (t : Cell) (g : t.gaps) (v : Power.valid t) :
    t.total Power.pricing.cost ≤ optimum*t.A - t.total Cell.sector - t.start :=
  le_sub_iff_add_le'.mpr (Power.cost Certified.long_area t g v)

/-- The sum of the tight excesses and the supports of the unoriented edges
is bounded by the sum of the actual excesses. Each face occurs three times
and each edge twice in the sums over darts. No fan estimate is used here. -/
theorem geometry {V : Type} [Fintype V] {m : Atlas V} (h : Power.Generated m) :
    (∑ d, (m.cell d).start)/3 +
      (∑ d, (m.supply Power.pricing d + m.supply Power.pricing (m.A d)))/2 ≤
      (∑ d, (optimum * (m.cell d).A - (m.cell d).total Cell.sector))/3 := by
  have a := sum_le_sum (s:=univ) (fun d _ => face (m.cell d) (m.gaps d) (h.supported d))
  rw [m.sum_face_total, sum_sub_distrib] at a
  have b := sum_le_sum (s:=univ) (fun d _ =>
    Atlas.two_heights (m:=m) Power.pricing d)
  rw [sum_add_distrib (f := m.chargeAt Power.pricing),
      Equiv.sum_comp m.A (m.chargeAt Power.pricing)] at b
  unfold Atlas.chargeAt at b
  linarith only [a,b]

end Triangles

section Vertices

open Disk123.Table Finset

/-- Monotonicity including both endpoints of the closed gap interval.
For the opposite response the central radius is the first argument. -/
theorem responses (i j k : Letter) :
    ∀ q ∈ ({rhoMinus i j k, rhoPlus i j k, vartheta i j k} : Set (ℝ → ℝ)),
      q 0 = 0 ∧ MonotoneOn q (Set.Icc 0 2) ∧ ∀ h ∈ Set.Icc (0:ℝ) 2, 0 ≤ q h := by
  have t := Disk123.Fan.base_tri i j k
  intro q h
  suffices s : q 0 = 0 ∧ MonotoneOn q (Set.Icc 0 2) by
    exact ⟨s.1,s.2,fun _ a => s.1.ge.trans (s.2 (by norm_num) a a.1)⟩
  rcases h with rfl|rfl|h
  · refine ⟨?_,fun _ p _ _ l =>
      loss_mono t (le_add_of_nonneg_right p.1) (add_le_add le_rfl l) _⟩
    unfold rhoMinus loss
    rw [add_zero,max_eq_left (sub_nonpos.mpr (le_max_left _ _))]
  · refine ⟨?_,fun _ p _ _ l =>
      surplus_mono t (le_add_of_nonneg_right p.1) (add_le_add le_rfl l)⟩
    unfold rhoPlus surplus
    rw [add_zero]
    split
    next p =>
      have l := (Real.lt_sqrt t.xpos.le).mpr
        (show (R i+R j)^2 < (R i+R k)^2 - (R j+R k)^2 by linarith)
      rw [min_eq_left l.le,sub_self]
    next => rfl
  · rw [Set.mem_singleton_iff] at h
    subst q
    refine ⟨?_,fun _ p _ _ l =>
      max_le_max le_rfl (opposite_mono t (le_add_of_nonneg_right p.1) (add_le_add le_rfl l) _)⟩
    unfold vartheta opposite
    rw [add_zero,max_eq_left (sub_nonpos.mpr (min_le_left _ _))]

/-- The two sums in the article use the capped payment itself, including
the large negative defect range in which the verifier uses a larger bound. -/
theorem demand_sum {V : Type} {m : Atlas V} (a : m.AngleData) (v : V) :
    let c := m.crown v
    let radial := fun z => if c.defect = 0 then 0 else m.radial ⟨v,z⟩
    let opposite := fun z => if c.defect = 0 then 0 else m.diagonal ⟨v,z⟩
    |c.defect| ≤ (∑ z, radial z) + ∑ z, opposite z ∧
    0 ≤ c.balance + ∑ z, (payment c.balance c.defect (radial z) + payment c.balance c.defect (opposite z)) := by
  by_cases hd : (m.crown v).defect = 0
  · simpa [hd,payment] using (m.crown v).zero_balance hd
  simp only [hd,ite_false]
  let g : Fin (m.n v) ⊕ Fin (m.n v) → ℝ :=
    Sum.elim (fun z => m.radial ⟨v,z⟩) (fun z => m.diagonal ⟨v,z⟩)
  have ok (s) : 0 ≤ g s := by
    cases s with
    | inl z => exact (m.crown v).radial_nonneg z (m.lengths ⟨v,z⟩).1
    | inr z => exact (m.crown v).diagonal_nonneg z _
  have h := Atlas.vertex_gap a v
  have le : |(m.crown v).defect| ≤ ∑ s, g s := by
    rw [Fintype.sum_sum_type]
    exact h
  have e := cover _ _ g ok le (m.crown v).zero_balance
  rw [Fintype.sum_sum_type] at e
  refine ⟨h,?_⟩
  rw [sum_add_distrib]
  exact e

/-- The coefficients 273 and 205 with the actual finite counts and radii. -/
theorem proportions {L : ℝ} (h : 40 < L) {s : Finset Disk}
    (p : Periodic L s) (f : Saturated L s) {w : s → ℝ}
    (a : (Power.chart h p f).Regular w) {r : ℝ} (hr : radius r) :
    let S := ∑ x ∈ s, x.r^2
    let Q := ∑ v, Ratio.vertexDefect a.atlas v
    4 * |14*(Ratio.number s r:ℝ)-S| ≤ 273*Q ∧ 14*(s.card:ℝ)-3*S ≤ 205*Q := by
  have g : a.atlas.AngleData :=
    ⟨fun d => Power.angle_lower _ (a.atlas.gaps d) (a.valid_cell d).1,a.angle_sum⟩
  have u := Ratio.control a.atlas hr g
  have v := Ratio.radius_control a.atlas g
  have sizes (i : s) : R (a.atlas.letter i) = i.val.r := a.radii i
  simp only [sizes,Ratio.test,Finset.sum_coe_sort s (fun d : Disk =>
    14 * (if d.r = r then (1:ℝ) else 0) - d.r^2),sum_sub_distrib,← Finset.mul_sum,
    sum_boole,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at u
  simp only [sizes,Finset.sum_coe_sort s (fun d : Disk => d.r^2),Fintype.card_coe] at v
  exact ⟨u,v⟩

end Vertices

#print axioms Lattice.pos
#print axioms Lattice.bounds
#print axioms Lattice.rate_eq
#print axioms Lattice.limits
#print axioms defects
#print axioms mixed
#print axioms face
#print axioms geometry
#print axioms responses
#print axioms demand_sum
#print axioms proportions

end Article
