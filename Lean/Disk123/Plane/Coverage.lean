import Disk123.Plane.Lattice
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.LiminfLimsup

/-! Upper density of unions of closed disks. The plane is identified with ℂ
with its usual Euclidean distance and Lebesgue measure. -/
noncomputable section
open Real MeasureTheory Filter Metric Topology
open scoped Classical
namespace Disk123

def center (a : Disk) : ℂ := ⟨a.x,a.y⟩
def diskSet (a : Disk) := closedBall (center a) a.r
def covered (P : Set Disk) := ⋃ a ∈ P, diskSet a
def square (c : ℂ) (L : ℝ) :=
  {z : ℂ | c.re ≤ z.re ∧ z.re ≤ c.re+L ∧ c.im ≤ z.im ∧ z.im ≤ c.im+L}

structure IsPacking (P : Set Disk) : Prop where
  size : ∀ a ∈ P, radius a.r
  apart : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → (a.r+b.r)^2 ≤ distSq a b 0 0

def fraction (P : Set Disk) (c : ℂ) (L : ℝ) :=
  volume.real (square c L ∩ covered P) / L^2

def density (P : Set Disk) := limsup (fraction P 0) atTop

variable {P : Set Disk} {L : ℝ} {a b : Disk}

lemma dist_sq (a b : Disk) : dist (center a) (center b) ^ 2 = distSq a b 0 0 := by
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply]
  simp [center,distSq,pow_two]

lemma IsPacking.disjoint (hp : IsPacking P) (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b) :
    Disjoint (ball (center a) a.r) (ball (center b) b.r) := by
  have hd := hp.apart a ha b hb ne
  rw [←dist_sq] at hd
  apply ball_disjoint_ball
  nlinarith only [hd,dist_nonneg (x := center a) (y := center b)]

lemma ball_area (a : Disk) (ha : radius a.r) :
    volume.real (ball (center a) a.r) = π*a.r^2 := by
  have hr : 0 ≤ a.r := by linarith [radius_ge ha]
  rw [measureReal_def,Complex.volume_ball]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr,
    ENNReal.coe_toReal,NNReal.coe_real_pi,mul_comm]

lemma disk_area (a : Disk) (ha : radius a.r) :
    volume.real (diskSet a) = π*a.r^2 := by
  unfold diskSet
  rw [measureReal_def,Complex.volume_closedBall, ← Complex.volume_ball]
  exact ball_area a ha

lemma square_subset (c : ℂ) (hL : 0 ≤ L) : square c L ⊆ closedBall c (2*L) := by
  rintro z ⟨a,b,d,e⟩
  rw [mem_closedBall,dist_eq_norm]
  have h : ‖z-c‖^2 ≤ (2*L)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    have hr := pow_le_pow_left₀ (sub_nonneg.mpr a) (show z.re-c.re ≤ L by linarith) 2
    have hi := pow_le_pow_left₀ (sub_nonneg.mpr d) (show z.im-c.im ≤ L by linarith) 2
    nlinarith only [hr,hi,sq_nonneg L]
  nlinarith only [h,hL]

lemma fraction_bdd (P : Set Disk) (c : ℂ) :
    IsBoundedUnder (· ≤ ·) atTop (fraction P c) := by
  apply isBoundedUnder_of_eventually_le (a := 4*π)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
  have ss : square c l ∩ covered P ⊆ closedBall c (2*l) :=
    Set.inter_subset_left.trans (square_subset c hl.le)
  have hh := measureReal_mono (μ := volume) ss measure_closedBall_lt_top.ne
  conv_rhs at hh =>
    rw [measureReal_def,Complex.volume_closedBall]
    simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (show 0 ≤ 2*l by positivity),
      ENNReal.coe_toReal,NNReal.coe_real_pi]
  apply (div_le_iff₀ (by positivity : 0 < l^2)).mpr
  linarith only [hh]

def near (P : Set Disk) (c : ℂ) (L : ℝ) : Set Disk :=
  {a | a ∈ P ∧ c.re-3 ≤ a.x ∧ a.x ≤ c.re+L+3 ∧ c.im-3 ≤ a.y ∧ a.y ≤ c.im+L+3}

lemma IsPacking.finite_near (hp : IsPacking P) (c : ℂ) (L : ℝ) : (near P c L).Finite := by
  let grid := Finset.Icc ⌊c.re-3⌋ ⌊c.re+L+3⌋ ×ˢ Finset.Icc ⌊c.im-3⌋ ⌊c.im+L+3⌋
  refine Set.Finite.of_injOn (f := fun a : Disk => (⌊a.x⌋,⌊a.y⌋)) ?_ ?_ grid.finite_toSet
  · rintro a ⟨_,x,X,y,Y⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Int.floor_mono x,Int.floor_mono X⟩,
      Finset.mem_Icc.mpr ⟨Int.floor_mono y,Int.floor_mono Y⟩⟩
  · intro a ha b hb h
    by_contra ne
    have x := common_cell (show ⌊a.x⌋ = ⌊b.x⌋ from congrArg Prod.fst h)
    have y := common_cell (show ⌊a.y⌋ = ⌊b.y⌋ from congrArg Prod.snd h)
    have d := hp.apart a ha.1 b hb.1 ne
    simp only [distSq,add_zero] at d
    have h' : 2 ≤ a.r+b.r :=
      by linarith [radius_ge (hp.size a ha.1),radius_ge (hp.size b hb.1)]
    nlinarith only [x,y,d,pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)) h' 2]

def move (c : ℂ) (a : Disk) : Disk := ⟨a.x-c.re+6,a.y-c.im+6,a.r⟩

lemma move_injective (c : ℂ) : Function.Injective (move c) := by
  rintro ⟨x,y,r⟩ ⟨u,v,t⟩ h
  simpa [move] using h

lemma radius_le {r : ℝ} (h : radius r) : r ≤ 3 := by
  rcases h with rfl|rfl|rfl <;> norm_num

lemma IsPacking.near_fits (hp : IsPacking P) (c : ℂ) (L : ℝ) :
    Fits (L+12) ((hp.finite_near c L).toFinset.image (move c)) := by
  constructor
  · intro a ha
    obtain ⟨v,mem,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨h,x,X,y,Y⟩ := (hp.finite_near c L).mem_toFinset.mp mem
    have rs := hp.size v h
    have r := radius_le rs
    exact ⟨rs,by simp only [move]; linarith,by simp only [move]; linarith,
       by simp only [move]; linarith,by simp only [move]; linarith⟩
  · intro a ha b hb h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hb
    have h' := hp.apart v ((hp.finite_near c L).mem_toFinset.mp hv).1
      w ((hp.finite_near c L).mem_toFinset.mp hw).1 (fun he => h (congrArg (move c) he))
    simp only [distSq,move] at h' ⊢
    linarith only [h']

lemma point_bounds {a : Disk} {z : ℂ} (h : z ∈ diskSet a) :
    -(a.r) ≤ z.re-a.x ∧ z.re-a.x ≤ a.r ∧ -(a.r) ≤ z.im-a.y ∧ z.im-a.y ≤ a.r := by
  have h' : ‖z - center a‖ ≤ a.r := by simpa [diskSet,mem_closedBall,dist_eq_norm] using h
  have hx := abs_le.mp ((Complex.abs_re_le_norm (z-center a)).trans h')
  have hy := abs_le.mp ((Complex.abs_im_le_norm (z-center a)).trans h')
  exact ⟨hx.1,hx.2,hy.1,hy.2⟩

lemma IsPacking.near_covers (hp : IsPacking P) (c : ℂ) (L : ℝ) :
    square c L ∩ covered P ⊆ ⋃ a ∈ (hp.finite_near c L).toFinset, diskSet a := by
  rintro z ⟨⟨x,X,y,Y⟩,h⟩
  obtain ⟨a,ha,hz⟩ := Set.mem_iUnion₂.mp h
  have r := radius_le (hp.size a ha)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := point_bounds hz
  exact Set.mem_iUnion₂.mpr ⟨a,(hp.finite_near c L).mem_toFinset.mpr
    ⟨ha,by linarith,by linarith,by linarith,by linarith⟩,hz⟩

theorem SaturatedUpper.window (cert : SaturatedUpper) (hp : IsPacking P) (c : ℂ) (hL : 40 < L) :
    volume.real (square c L ∩ covered P) ≤ optimum*(L+12)^2 := by
  let s := (hp.finite_near c L).toFinset
  have h := cert.finite (by linarith) (hp.near_fits c L)
  unfold weight at h
  rw [Finset.sum_image (move_injective c).injOn] at h
  calc
    _ ≤ volume.real (⋃ a ∈ s, diskSet a) := by
      refine measureReal_mono (hp.near_covers c L) ?_
      exact measure_biUnion_ne_top (f := diskSet) s.finite_toSet
        (fun _ _ => measure_closedBall_lt_top.ne)
    _ ≤ ∑ a ∈ s, volume.real (diskSet a) := measureReal_biUnion_finset_le s diskSet
    _ = π * ∑ a ∈ s, a.r^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a ha => disk_area a (hp.size a
        ((hp.finite_near c L).mem_toFinset.mp ha).1))
    _ ≤ _ := h

/-- The estimate is uniform even if the observation squares drift. -/
theorem SaturatedUpper.plane (cert : SaturatedUpper) (hp : IsPacking P) (c : ℝ → ℂ) :
    limsup (fun L => fraction P (c L) L) atTop ≤ optimum := by
  have h : Tendsto (fun L : ℝ => 12/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have lim := (tendsto_const_nhds (x := optimum)).mul
    ((tendsto_const_nhds (x := (1:ℝ))).add h |>.pow 2)
  have u : ∀ᶠ L : ℝ in atTop, fraction P (c L) L ≤ optimum * (1+12/L)^2 := by
    filter_upwards [eventually_gt_atTop (40:ℝ)] with x hx
    have hx' : 0 < x := by linarith
    apply (div_le_iff₀ (by positivity : 0 < x^2)).mpr
    apply (cert.window hp (c x) hx).trans
    exact le_of_eq (by field_simp)
  have cob : IsCoboundedUnder (· ≤ ·) atTop (fun L => fraction P (c L) L) :=
    isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall fun L =>
      div_nonneg measureReal_nonneg (sq_nonneg L))
  have hlim := limsup_le_limsup u cob lim.isBoundedUnder_le
  rw [lim.limsup_eq] at hlim
  simpa using hlim

theorem window_upper (cert : HasLocalData) (hp : IsPacking P) (c : ℂ) (hL : 40 < L) :
    volume.real (square c L ∩ covered P) ≤ optimum*(L+12)^2 :=
  cert.toUpper.window hp c hL

theorem plane_upper (cert : HasLocalData) (hp : IsPacking P) (c : ℝ → ℂ) :
    limsup (fun L => fraction P (c L) L) atTop ≤ optimum :=
  cert.toUpper.plane hp c

/-- Explicit infinite rectangular packing. -/
def rectangles : Set Disk := {a | ∃ m n : ℤ, ∃ k : Fin 3, lattice m n k = a}

theorem rectangular_packing : IsPacking rectangles := by
  constructor
  · rintro _ ⟨m,n,k,rfl⟩
    exact (size_bounds k).2.2.2.2.2.2
  · rintro _ ⟨m,n,k,rfl⟩ _ ⟨p,q,l,rfl⟩ ne
    apply lattice_separation
    by_contra! h
    exact ne (by rw [h.1,h.2.1,h.2.2])

lemma patch_subset (n : ℕ) (a : Disk) (ha : a ∈ patch n) : a ∈ rectangles := by
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ha
  exact ⟨v.1.1,v.1.2,v.2,rfl⟩

lemma patch_coverage (n : ℕ) :
    weight (patch n) ≤ volume.real (square 0 (24*n+6) ∩ covered rectangles) := by
  let f := fun a => ball (center a) a.r
  have hsub : (⋃ a ∈ patch n, f a) ⊆ square 0 (24*n+6) ∩ covered rectangles := by
    intro z hz
    obtain ⟨a,ha,hz⟩ := Set.mem_iUnion₂.mp hz
    have h : z ∈ diskSet a := ball_subset_closedBall hz
    refine ⟨?_, Set.mem_iUnion₂.mpr ⟨a,patch_subset n a ha,h⟩⟩
    obtain ⟨_,x,X,y,Y⟩ := (patch_fits n).inside a ha
    obtain ⟨p,q,r,t⟩ := point_bounds h
    simp only [square,Set.mem_ofPred_eq,Complex.zero_re,Complex.zero_im]
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have d : Set.PairwiseDisjoint (↑(patch n)) f := fun _ ha _ hb ne =>
    rectangular_packing.disjoint (patch_subset n _ ha) (patch_subset n _ hb) ne
  have he := measureReal_biUnion_finset (μ := volume) d
    (fun _ _ => measurableSet_ball) (fun _ _ => measure_ball_lt_top.ne)
  have hfinite := measure_ne_top_of_subset (μ := volume)
    ((Set.inter_subset_left (t := covered rectangles)).trans
      (square_subset (0:ℂ) (by positivity : (0:ℝ) ≤ 24*n+6))) measure_closedBall_lt_top.ne
  refine le_trans (le_of_eq ?_) (measureReal_mono hsub hfinite)
  rw [he,weight,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a ha =>
    (ball_area a (rectangular_packing.size a (patch_subset n a ha))).symm)

theorem plane_lower : optimum ≤ density rectangles := by
  let w : ℕ → ℝ := fun n => 24*n+6
  have hw : Tendsto w atTop atTop := tendsto_atTop_mono
    (fun n => (by dsimp only [w]; linarith [Nat.cast_nonneg (α := ℝ) n] : (n:ℝ) ≤ w n))
      tendsto_natCast_atTop_atTop
  have hcomp : limsup (fraction rectangles 0 ∘ w) atTop ≤ density rectangles :=
    hw.limsup_comp_le_limsup (isCoboundedUnder_le_of_eventually_le _ (x := 0)
      (Eventually.of_forall fun L => div_nonneg measureReal_nonneg (sq_nonneg L)))
      (fraction_bdd rectangles 0)
  apply le_trans _ hcomp
  rw [← patch_limit.limsup_eq]
  exact limsup_le_limsup
    (Eventually.of_forall fun n =>
      div_le_div_of_nonneg_right (patch_coverage n) (sq_nonneg (w n)))
    patch_limit.isCoboundedUnder_le (by
      obtain ⟨b,hb⟩ := fraction_bdd rectangles 0
      exact ⟨b, hw.eventually (show ∀ᶠ l in atTop, fraction rectangles 0 l ≤ b from hb)⟩)

/-- An actual lower bound in the Euclidean plane, and an upper bound conditional
on HasLocalData. No assumptions of periodicity on the tested packing. -/
theorem plane_maximum (cert : HasLocalData) :
    IsGreatest {δ | ∃ P : Set Disk, IsPacking P ∧ density P = δ} (7 * π / 24) := by
  have he : density rectangles = optimum :=
    le_antisymm (plane_upper cert rectangular_packing (fun _ => 0)) plane_lower
  refine ⟨⟨rectangles,rectangular_packing,he⟩,?_⟩
  rintro δ ⟨P,hp,rfl⟩
  exact plane_upper cert hp (fun _ => 0)

/-- An enlarged finite set of lattice indices covers the square, so no
upper bound conjecture is needed to get the density of the example. -/
def enlarged (v : Index) := lattice ((v.1.1:ℤ)-1) ((v.1.2:ℤ)-1) v.2

lemma rectangular_cover {n : ℕ} (h : L+24 ≤ 24*n) :
    square 0 L ∩ covered rectangles ⊆ ⋃ v ∈ indices n, diskSet (enlarged v) := by
  rintro z ⟨⟨x,X,y,Y⟩,hz⟩
  obtain ⟨d,⟨u,v,k,rfl⟩,hd⟩ := Set.mem_iUnion₂.mp hz
  obtain ⟨a,b,c,e⟩ := point_bounds hd
  simp only [lattice] at a b c e
  simp only [Complex.zero_re,Complex.zero_im,zero_add] at x X y Y
  obtain ⟨t₁,t₂,t₃,t₄,_,t₆,_⟩ := size_bounds k
  have hc₁ : (0:ℝ) ≤ offX k := by exact_mod_cast t₁
  have hc₂ : (offX k:ℝ) ≤ 3 := by exact_mod_cast t₂
  have hc₃ : (0:ℝ) ≤ offY k := by exact_mod_cast t₃
  have hc₄ : (offY k:ℝ) ≤ 4 := by exact_mod_cast t₄
  have hc₆ : (kindR k:ℝ) ≤ 3 := by exact_mod_cast t₆
  push_cast at a b c e
  have hl₁ : -2 < u := by exact_mod_cast (show (-2:ℝ) < u by linarith)
  have hl₂ : -2 < v := by exact_mod_cast (show (-2:ℝ) < v by linarith)
  have hu₁ : u+1 < 4*(n:ℤ) := by exact_mod_cast (show (u:ℝ)+1 < 4*n by linarith)
  have hu₂ : v+1 < 3*(n:ℤ) := by exact_mod_cast (show (v:ℝ)+1 < 3*n by linarith)
  refine Set.mem_iUnion₂.mpr ⟨(((u+1).toNat,(v+1).toNat),k),?_,?_⟩
  · simp only [indices,Finset.mem_product,Finset.mem_range,Finset.mem_univ,and_true]
    omega
  · simp only [enlarged]
    rw [show (↑(u+1).toNat : ℤ)-1 = u by omega,show (↑(v+1).toNat : ℤ)-1 = v by omega]
    exact hd

lemma rectangular_window_upper (hL : 0 ≤ L) :
    volume.real (square 0 L ∩ covered rectangles) ≤ optimum*(L+48)^2 := by
  let n := ⌊L / 24⌋₊ + 2
  have low : L + 24 ≤ 24*n := by
    unfold n; push_cast; linarith [Nat.lt_floor_add_one (L/24)]
  have high : 24*(n:ℝ) ≤ L+48 := by
    unfold n; push_cast; linarith [Nat.floor_le (show 0 ≤ L/24 by positivity)]
  have hx : 0 ≤ optimum := by unfold optimum; positivity
  calc
    _ ≤ volume.real (⋃ v ∈ indices n, diskSet (enlarged v)) := by
      refine measureReal_mono (rectangular_cover low) ?_
      exact measure_biUnion_ne_top (f := fun v => diskSet (enlarged v)) (indices n).finite_toSet
        (fun _ _ => measure_closedBall_lt_top.ne)
    _ ≤ ∑ v ∈ indices n, volume.real (diskSet (enlarged v)) :=
      measureReal_biUnion_finset_le (indices n) _
    _ = weight (patch n) := by
      rw [weight,patch,Finset.sum_image site_injective.injOn,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun v _ => disk_area (enlarged v) (size_bounds v.2).2.2.2.2.2.2)
    _ = optimum*(24*n)^2 := by rw [patch_weight]; unfold optimum; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) high 2) hx

lemma rectangular_window_lower (hL : 30 ≤ L) :
    optimum*(L-30)^2 ≤ volume.real (square 0 L ∩ covered rectangles) := by
  let n := ⌊(L-6)/24⌋₊
  have low : L - 30 ≤ 24*n := by
    unfold n; linarith [Nat.lt_floor_add_one ((L-6)/24)]
  have high : 24*(n:ℝ)+6 ≤ L := by
    unfold n; linarith [Nat.floor_le (show 0 ≤ (L-6)/24 by linarith)]
  have hx : 0 ≤ optimum := by unfold optimum; positivity
  calc
    _ ≤ optimum*(24*n)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hL) low 2) hx
    _ = weight (patch n) := by rw [patch_weight]; unfold optimum; ring
    _ ≤ _ := patch_coverage n
    _ ≤ _ := by
      apply measureReal_mono _ (measure_ne_top_of_subset
        (Set.inter_subset_left.trans (square_subset 0 (by linarith : 0 ≤ L)))
        measure_closedBall_lt_top.ne)
      rintro z ⟨⟨x,X,y,Y⟩,hz⟩
      exact ⟨⟨x,by linarith,y,by linarith⟩,hz⟩

lemma limit_shift (s : ℝ) :
    Tendsto (fun l : ℝ => optimum*(l+s)^2/l^2) atTop (𝓝 optimum) := by
  have h : Tendsto (fun L : ℝ => s/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have lim := (tendsto_const_nhds (x := optimum)).mul
    ((tendsto_const_nhds (x := (1:ℝ))).add h |>.pow 2)
  simp only [add_zero,one_pow,mul_one] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with l hl
  field_simp

theorem rectangular_limit : Tendsto (fraction rectangles 0) atTop (𝓝 (7*π/24)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (limit_shift (-30)) (limit_shift 48) ?_ ?_
  · filter_upwards [eventually_ge_atTop (30:ℝ)] with l hl
    simpa only [fraction,sub_eq_add_neg] using
      div_le_div_of_nonneg_right (rectangular_window_lower hl) (sq_nonneg l)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with l hl
    exact div_le_div_of_nonneg_right (rectangular_window_upper hl) (sq_nonneg l)

theorem rectangular_density : density rectangles = 7*π/24 := rectangular_limit.limsup_eq

theorem SaturatedUpper.maximum (cert : SaturatedUpper) :
    IsGreatest {δ | ∃ P : Set Disk, IsPacking P ∧ density P = δ} (7 * π / 24) := by
  refine ⟨⟨rectangles,rectangular_packing,rectangular_density⟩,?_⟩
  rintro _ ⟨P,hp,rfl⟩
  exact cert.plane hp (fun _ => 0)

end Disk123
