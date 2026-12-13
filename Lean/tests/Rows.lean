import Disk123.Rigidity.RotatedGrid
import Disk123.Stability.Boundary
import Disk123.Round.Counts

/-!
The rectangle argument for arbitrary row patterns. The independent
asymptotic proof in Certified.Windows also gives limits. Here the
error bounds are explicit for every motion and every sign sequence.
-/
noncomputable section
namespace RowWindows
open Disk123 Real MeasureTheory Metric
open Set hiding center
open scoped Classical
abbrev Key := ℤ × ℤ

def key (z : ℂ) : Key := (⌊z.re/10⌋, ⌊z.im/(24/5)⌋)
def rect (s : Key) :=
  Complex.measurableEquivRealProd ⁻¹'
    (Ico ((s.1:ℝ)*10) (s.1*10+10) ×ˢ Ico ((s.2:ℝ)*(24/5)) (s.2*(24/5)+24/5))

lemma locate {s : Key} {z : ℂ} : z ∈ rect s ↔ key z = s := by
  rw [key, Prod.ext_iff, Round.floor_cell (by norm_num : (0:ℝ) < 10),
    Round.floor_cell (by norm_num : (0:ℝ) < 24/5)]
  rfl

lemma close {s : Key} {z w : ℂ} (a : z ∈ rect s) (b : w ∈ rect s) : dist z w ≤ 12 := by
  change (_ ≤ z.re ∧ z.re < (s.1:ℝ)*10+10) ∧ _ ≤ z.im ∧ z.im < (s.2:ℝ)*(24/5)+24/5 at a
  change (_ ≤ w.re ∧ w.re < (s.1:ℝ)*10+10) ∧ _ ≤ w.im ∧ w.im < (s.2:ℝ)*(24/5)+24/5 at b
  rcases a with ⟨⟨a,b'⟩,c,d⟩
  rcases b with ⟨⟨e,f⟩,g,h⟩
  have x : |z.re-w.re| ≤ 10 := abs_le.mpr ⟨by linarith,by linarith⟩
  have y : |z.im-w.im| ≤ 24/5 := abs_le.mpr ⟨by linarith,by linarith⟩
  rw [dist_eq_norm]
  have t : ‖z-w‖^2 ≤ (12:ℝ)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
    have p := pow_le_pow_left₀ (abs_nonneg _) x 2
    have q := pow_le_pow_left₀ (abs_nonneg _) y 2
    rw [sq_abs] at p q
    linarith
  nlinarith only [t]

lemma area (s : Key) : volume.real (rect s) = 48 := by
  rw [rect,measureReal_def,Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet]
  change ((volume.prod volume) _).toReal = _
  rw [Measure.prod_prod,Real.volume_Ico,Real.volume_Ico,add_sub_cancel_left,add_sub_cancel_left,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 10),
    ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 24/5)]
  norm_num

lemma total (F : Finset Key) : volume.real (⋃ s ∈ F, rect s) = (F.card:ℝ)*48 := by
  have dis : (F : Set Key).PairwiseDisjoint rect := by
    intro s _ t _ ne
    exact disjoint_left.mpr fun _ a b => ne ((locate.mp a).symm.trans (locate.mp b))
  have fin (s : Key) : volume (rect s) ≠ ⊤ := by
    intro h
    have v := area s
    rw [measureReal_def,h,ENNReal.toReal_top] at v
    norm_num at v
  rw [measureReal_biUnion_finset dis (fun _ _ =>
    (measurableSet_Ico.prod measurableSet_Ico).preimage Complex.measurableEquivRealProd.measurable)
    (fun s _ => fin s)]
  simp [area]

variable (u : Rows) (f : Motion) (k : Fin 3)

def col (n : ℤ) := ⌊((u.origin n:ℝ)+u.offset n k)/50⌋
def pick (s : Key) := u.disk (s.1-col u k s.2) s.2 k
def imageDisk (s : Key) := f.disk (pick u k s)

lemma placement (m n : ℤ) : key (center (u.disk m n k)) = (m+col u k n,n) := by
  have h : ⌊(Rows.height k : ℝ)/24⌋ = 0 := by
    fin_cases k <;> norm_num [Rows.height, Int.floor_eq_iff]
  unfold key center Rows.disk Rows.X Rows.Y col
  dsimp
  push_cast
  rw [show (50*(m:ℝ)+u.origin n+u.offset n k)/5/10 =
      (m:ℝ) + ((u.origin n:ℝ)+u.offset n k)/50 by ring,
    show (24*(n:ℝ)+Rows.height k)/5/(24/5) = (n:ℝ)+(Rows.height k:ℝ)/24 by ring,
    Int.floor_intCast_add,Int.floor_intCast_add,h,add_zero]

lemma inside (s : Key) : center (pick u k s) ∈ rect s := by
  rw [locate,pick,placement,sub_add_cancel]

lemma injective : Function.Injective (imageDisk u f k) := by
  intro a b h
  have d := congrArg center h
  simp only [imageDisk,Motion.center_disk] at d
  have eq := f.iso.injective d
  exact (locate.mp (inside u k a)).symm.trans ((congrArg key eq).trans (locate.mp (inside u k b)))

lemma has (s : Key) : imageDisk u f k s ∈ f.on u.pattern :=
  ⟨_,⟨_,_,_,rfl⟩,rfl⟩

lemma all_disks {a : Disk} (h : a ∈ f.on u.pattern) (r : a.r = kindR k) :
    ∃ s, imageDisk u f k s = a := by
  obtain ⟨_,⟨m,n,j,rfl⟩,rfl⟩ := h
  change (kindR j:ℝ) = kindR k at r
  have v : j = k := by
    have v' : kindR j = kindR k := by exact_mod_cast r
    unfold kindR at v'
    omega
  subst j
  exact ⟨(m+col u k n,n),by simp [imageDisk,pick]⟩


def count (P : Set Disk) (W : Set ℂ) (r : ℝ) :=
  {a : Disk | a ∈ P ∧ center a ∈ W ∧ a.r = r}.ncard

def S (W : Set ℂ) := {s | center (imageDisk u f k s) ∈ W}

lemma card (W : Set ℂ) : count (f.on u.pattern) W (kindR k) = (S u f k W).ncard := by
  have eq : {a : Disk | a ∈ f.on u.pattern ∧ center a ∈ W ∧ a.r = kindR k} =
      imageDisk u f k '' S u f k W := by
    ext a
    constructor
    · rintro ⟨ha,hv,r⟩
      obtain ⟨s,rfl⟩ := all_disks u f k ha r
      exact ⟨s,hv,rfl⟩
    · rintro ⟨s,h,rfl⟩
      exact ⟨has u f k s,h,rfl⟩
  rw [count,eq,ncard_image_of_injective _ (injective u f k)]

lemma finite {W : Set ℂ} (b : Bornology.IsBounded W) : (S u f k W).Finite := by
  have g := f.packing u.packing
  refine Set.Finite.of_injOn (f := imageDisk u f k) ?_ (injective u f k).injOn (g.finite_meeting b)
  intro s h
  refine ⟨has u f k s,_,h,mem_closedBall.mpr ?_⟩
  rw [dist_self]
  exact le_trans zero_le_one (radius_ge (g.size _ (has u f k s)))

/-- If the entire distance-t neighborhood of A lies in B, write Within t A B. -/
def Within (t : ℝ) (A B : Set ℂ) :=
  ∀ ⦃z w : ℂ⦄, z ∈ A → dist z w ≤ t → w ∈ B

variable {A B W : Set ℂ}

lemma bound (hr : radius r) (b : Bornology.IsBounded W) (a : MeasurableSet A)
    (d : MeasurableSet B) (bb : Bornology.IsBounded B)
    (low : Within 12 A W) (high : Within 12 W B) :
    volume.real A ≤ count (f.on u.pattern) W r * (48:ℝ) ∧
    count (f.on u.pattern) W r * (48:ℝ) ≤ volume.real B := by
  obtain ⟨k,rfl⟩ : ∃ j : Fin 3, (kindR j:ℝ) = r := by
    rcases hr with h|h|h
    · exact ⟨0,by norm_num [kindR,h]⟩
    · exact ⟨1,by norm_num [kindR,h]⟩
    · exact ⟨2,by norm_num [kindR,h]⟩
  let t := finite u f k b
  let F := t.toFinset
  have i : f.act ⁻¹' A ⊆ ⋃ s ∈ F, rect s := by
    intro z hz
    have v : z ∈ rect (key z) := locate.mpr rfl
    refine mem_iUnion₂.mpr ⟨key z,t.mem_toFinset.mpr ?_,v⟩
    change f.act (center (pick u k (key z))) ∈ W
    apply low (show f.act z ∈ A from hz)
    rw [f.iso.dist_eq]
    exact close v (inside u k (key z))
  have o : (⋃ s ∈ F, rect s) ⊆ f.act ⁻¹' B := by
    intro z hz
    obtain ⟨s,hs,vs⟩ := mem_iUnion₂.mp hz
    apply high (show f.act (center (pick u k s)) ∈ W from t.mem_toFinset.mp hs)
    rw [f.iso.dist_eq]
    exact close (inside u k s) vs
  have p : volume (f.act ⁻¹' B) ≠ ⊤ := by
    rw [f.volume.measure_preimage d.nullMeasurableSet]
    exact bb.measure_lt_top.ne
  rw [card, ncard_eq_toFinset_card _ t, ← total F]
  constructor
  · have h := measureReal_mono i (measure_ne_top_of_subset o p)
    rwa [measureReal_def, f.volume.measure_preimage a.nullMeasurableSet] at h
  · have h := measureReal_mono o p
    rwa [measureReal_def, measureReal_def, f.volume.measure_preimage d.nullMeasurableSet] at h


/-- Mass assigns the full area of each disk to its center. -/
def mass (P : Set Disk) (W : Set ℂ) :=
  π * ((count P W 1:ℝ) + 4*count P W 2 + 9*count P W 3)

def region (P : Set Disk) (W : Set ℂ) :=
  ⋃ a ∈ {a | a ∈ P ∧ center a ∈ W}, diskSet a

variable {P : Set Disk}

lemma mass_formula (g : IsPacking P) (b : Bornology.IsBounded W) :
    volume.real (region P W) = mass P W := by
  have v : {a | a ∈ P ∧ center a ∈ W}.Finite := by
    apply (g.finite_meeting b).subset
    rintro a ⟨ha,h⟩
    exact ⟨ha,_,h,mem_closedBall.mpr (by rw [dist_self]; linarith [radius_ge (g.size a ha)])⟩
  let F := v.toFinset
  have ct (x : ℝ) : (count P W x : ℝ) = ∑ a ∈ F, if a.r = x then (1:ℝ) else 0 := by
    rw [Finset.sum_boole,count,← Set.ncard_coe_finset]
    have q : {a : Disk | a ∈ P ∧ center a ∈ W ∧ a.r = x} =
        ↑(F.filter fun a => a.r = x) := by
      ext
      simp only [F,Finset.mem_coe,Finset.mem_filter,Set.Finite.mem_toFinset,Set.mem_ofPred_eq,
        and_assoc]
    rw [q]
  have e : region P W = ⋃ a ∈ F, diskSet a := by
    simp only [region,F,Set.Finite.mem_toFinset]
  have eq : volume.real (region P W) = ∑ a ∈ F, volume.real (diskSet a) := by
    rw [e]
    refine measureReal_biUnion_finset₀ ?_
      (fun _ _ => measurableSet_closedBall.nullMeasurableSet)
      (fun _ _ => measure_closedBall_lt_top.ne)
    intro a ha d hd ne
    exact g.ae_disjoint (v.mem_toFinset.mp ha).1 (v.mem_toFinset.mp hd).1 ne
  rw [eq,mass,ct,ct,ct,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have t := g.size a (v.mem_toFinset.mp ha).1
  rw [disk_area _ t]
  rcases t with h|h|h <;> norm_num [h]

lemma in_region (g : IsPacking P) {z : ℂ} (h : z ∈ region P W) :
    ∃ a ∈ P, center a ∈ W ∧ z ∈ diskSet a ∧ dist (center a) z ≤ 3 := by
  obtain ⟨a,⟨ha,hw⟩,hz⟩ := mem_iUnion₂.mp h
  exact ⟨a,ha,hw,hz,by rw [dist_comm]; exact (mem_closedBall.mp hz).trans (radius_le (g.size _ ha))⟩

lemma area_mass (g : IsPacking P) (b : Bornology.IsBounded W) (a : Bornology.IsBounded A)
    (d : Bornology.IsBounded B) (low : Within 3 A W) (high : Within 3 W B) :
    mass P A ≤ volume.real (W ∩ covered P) ∧ volume.real (W ∩ covered P) ≤ mass P B := by
  rw [← mass_formula g a,← mass_formula g d]
  constructor
  · refine measureReal_mono ?_ (measure_ne_top_of_subset inter_subset_left (b.measure_lt_top (μ:=volume)).ne)
    intro z hz
    obtain ⟨x,hx,hw,h,t⟩ := in_region g hz
    exact ⟨low hw t,mem_iUnion₂.mpr ⟨x,hx,h⟩⟩
  · have fin : volume (region P B) ≠ ⊤ := by
      obtain ⟨R,hR⟩ := d.subset_closedBall 0
      refine measure_ne_top_of_subset (μ := volume) (s := closedBall (0:ℂ) (R+3)) ?_ measure_closedBall_lt_top.ne
      intro z hz
      obtain ⟨x,_,hw,_,t⟩ := in_region g hz
      apply mem_closedBall.mpr
      linarith only [dist_triangle_right z 0 (center x),t,mem_closedBall.mp (hR hw),
        dist_comm z (center x),dist_comm 0 (center x)]
    refine measureReal_mono ?_ fin
    rintro z ⟨hw,h⟩
    obtain ⟨x,hx,hz⟩ := mem_iUnion₂.mp h
    exact mem_iUnion₂.mpr ⟨x,⟨hx,high hw ((mem_closedBall.mp hz).trans (radius_le (g.size _ hx)))⟩,hz⟩

/-- Increasing a window parameter by t absorbs the t-neighborhood. -/
structure Windows (T : ℝ → Set ℂ) : Prop where
  measurable : ∀ a, MeasurableSet (T a)
  bounded : ∀ a, Bornology.IsBounded (T a)
  expand : ∀ a b t, a + t ≤ b → Within t (T a) (T b)

variable {T : ℝ → Set ℂ}

theorem counts (w : Windows T) (s : ℝ) (hr : radius r) :
    volume.real (T (s-12)) ≤ count (f.on u.pattern) (T s) r * (48:ℝ) ∧
    count (f.on u.pattern) (T s) r * (48:ℝ) ≤ volume.real (T (s+12)) :=
  bound u f hr (w.bounded _) (w.measurable _) (w.measurable _) (w.bounded _)
    (w.expand _ _ _ (by linarith)) (w.expand _ _ _ le_rfl)

lemma masses (w : Windows T) (s : ℝ) :
    optimum * volume.real (T (s-12)) ≤ mass (f.on u.pattern) (T s) ∧
    mass (f.on u.pattern) (T s) ≤ optimum * volume.real (T (s+12)) := by
  obtain ⟨a,b⟩ := counts u f w s (r:=1) (by norm_num [radius])
  obtain ⟨c,d⟩ := counts u f w s (r:=2) (by norm_num [radius])
  obtain ⟨e,g⟩ := counts u f w s (r:=3) (by norm_num [radius])
  unfold mass optimum
  constructor
  · linarith only [mul_le_mul_of_nonneg_left a pi_pos.le,
      mul_le_mul_of_nonneg_left c pi_pos.le,mul_le_mul_of_nonneg_left e pi_pos.le]
  · linarith only [mul_le_mul_of_nonneg_left b pi_pos.le,
      mul_le_mul_of_nonneg_left d pi_pos.le,mul_le_mul_of_nonneg_left g pi_pos.le]

theorem areas (w : Windows T) (s : ℝ) :
    optimum * volume.real (T (s-15)) ≤ volume.real (T s ∩ covered (f.on u.pattern)) ∧
    volume.real (T s ∩ covered (f.on u.pattern)) ≤ optimum * volume.real (T (s+15)) := by
  obtain ⟨a,b⟩ := area_mass (f.packing u.packing) (w.bounded s) (w.bounded (s-3))
    (w.bounded (s+3)) (w.expand _ _ _ (by linarith)) (w.expand _ _ _ le_rfl)
  rw [show s-15=s-3-12 by ring, show s+15=s+3+12 by ring]
  exact ⟨(masses u f w (s-3)).1.trans a,b.trans (masses u f w (s+3)).2⟩


lemma balls (c : ℂ) : Windows (closedBall c) where
  measurable _ := measurableSet_closedBall
  bounded _ := isBounded_closedBall
  expand := by
    intro a b t e z w h p
    apply mem_closedBall.mpr
    linarith only [mem_closedBall.mp h,dist_triangle w z c,dist_comm w z,p,e]

def sqWindow (c : ℂ) (L s : ℝ) := square (⟨c.re-s,c.im-s⟩ : ℂ) (L+2*s)

lemma squares (c : ℂ) (L : ℝ) : Windows (sqWindow c L) where
  measurable _ := Ratio.square_meas _ _
  bounded := by
    intro a
    by_cases h : 0 ≤ L+2*a
    · exact isBounded_closedBall.subset (square_subset _ h)
    · have e : sqWindow c L a = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro z ⟨p,q,_⟩
        linarith
      rw [e]
      exact Bornology.isBounded_empty
  expand := by
    rintro a b t e z w ⟨p,q,i,j⟩ h
    rw [dist_eq_norm] at h
    have x := abs_le.mp ((Complex.abs_re_le_norm (z-w)).trans h)
    have y := abs_le.mp ((Complex.abs_im_le_norm (z-w)).trans h)
    simp only [Complex.sub_re, Complex.sub_im] at x y
    simp only [sqWindow,square,mem_ofPred_eq]
    dsimp at p q i j
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem square_bounds (c : ℂ) (h : 30 ≤ L) (hr : radius r) :
    (L-24)^2 ≤ centerCount (f.on u.pattern) c L r * (48:ℝ) ∧
    centerCount (f.on u.pattern) c L r * (48:ℝ) ≤ (L+24)^2 ∧
    optimum * (L-30)^2 ≤ volume.real (square c L ∩ covered (f.on u.pattern)) ∧
    volume.real (square c L ∩ covered (f.on u.pattern)) ≤ optimum * (L+30)^2 := by
  have p := counts u f (squares c L) 0 hr
  have q := areas u f (squares c L) 0
  have z : sqWindow c L 0 = square c L := by simp [sqWindow]
  rw [z] at p q
  unfold sqWindow at p q
  rw [Ratio.square_area _ (by linarith),Ratio.square_area _ (by linarith),
    show L+2*(0-12) = L-24 by ring,show L+2*(0+12) = L+24 by ring] at p
  rw [Ratio.square_area _ (by linarith),Ratio.square_area _ (by linarith),
    show L+2*(0-15) = L-30 by ring,show L+2*(0+15) = L+30 by ring] at q
  exact ⟨p.1,p.2,q⟩

theorem round_bounds (c : ℂ) (h : 15 ≤ R) (hr : radius r) :
    π * (R-12)^2 ≤ roundCount (f.on u.pattern) c R r * (48:ℝ) ∧
    roundCount (f.on u.pattern) c R r * (48:ℝ) ≤ π * (R+12)^2 ∧
    optimum * (π * (R-15)^2) ≤ volume.real (closedBall c R ∩ covered (f.on u.pattern)) ∧
    volume.real (closedBall c R ∩ covered (f.on u.pattern)) ≤ optimum * (π * (R+15)^2) := by
  have p := counts u f (balls c) R hr
  have q := areas u f (balls c) R
  rw [Round.area _ (by linarith),Round.area _ (by linarith)] at p q
  exact ⟨p.1,p.2,q⟩

#print axioms square_bounds
#print axioms round_bounds
end RowWindows
