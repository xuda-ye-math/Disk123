import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
Angle changes with respect to the three side lengths. The first and third arguments are adjacent sides.
We only use the first derivative in one variable.  Comparing that derivative
at different values of the other two sides proves the requisite monotonicity.
-/
noncomputable section
open Real Set
namespace Disk123

def cosine (x y z : ℝ) := (x^2 + z^2 - y^2)/(2*x*z)
def ang (x y z : ℝ) := arccos (cosine x y z)

structure Tri (x y z : ℝ) : Prop where
  xpos : 0 < x
  ypos : 0 < y
  zpos : 0 < z
  xlt : x < y+z
  ylt : y < x+z
  zlt : z < x+y

variable {x y z u v w X Y Z : ℝ}

lemma Tri.swap (t : Tri x y z) : Tri x z y :=
  ⟨t.xpos, t.zpos, t.ypos, by rw [add_comm]; exact t.xlt, t.zlt, t.ylt⟩

lemma Tri.rev (t : Tri x y z) : Tri z y x :=
  ⟨t.zpos, t.ypos, t.xpos, by rw [add_comm]; exact t.zlt,
   by rw [add_comm]; exact t.ylt, by rw [add_comm]; exact t.xlt⟩

lemma ang_rev (x y z : ℝ) : ang x y z = ang z y x := by
  unfold ang cosine
  rw [show 2*x*z = 2*z*x by ring, add_comm (x^2) (z^2)]

lemma Tri.cosine_mem (t : Tri x y z) : cosine x y z ∈ Ioo (-1) 1 := by
  have h := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) t.xpos) t.zpos
  unfold cosine
  constructor
  · rw [lt_div_iff₀ h]
    nlinarith only [mul_pos (sub_pos.mpr t.ylt) (add_pos (add_pos t.xpos t.zpos) t.ypos)]
  · rw [div_lt_iff₀ h]
    nlinarith only [mul_pos (sub_pos.mpr t.xlt) (sub_pos.mpr t.zlt)]

lemma Tri.cosine_deriv (t : Tri x y z) :
    HasDerivAt (fun r : ℝ => cosine r y z)
      ((x^2 + y^2 - z^2)/(2*x^2*z)) x := by
  have hx := t.xpos
  have hz := t.zpos
  have h := ((((hasDerivAt_id' x).pow 2).add_const (z^2)).sub_const (y^2)).div
      (((hasDerivAt_id' x).const_mul (2:ℝ)).mul_const z) (by dsimp; positivity)
  convert h using 1
  · rfl
  · simp only [Pi.pow_apply]
    push_cast
    field_simp
    ring

def slope (x y z : ℝ) := -tan (arcsin (cosine x z y)) / x

lemma Tri.derivative (t : Tri x y z) :
    HasDerivAt (fun r => ang r y z) (slope x y z) x := by
  have hx := t.xpos
  have hy := t.ypos
  have hz := t.zpos
  have hr : 1 - cosine x y z ^ 2 = (y/z)^2 * (1 - cosine x z y ^ 2) := by
    unfold cosine
    field_simp
    ring
  have hc := t.cosine_mem
  have h := (hasDerivAt_arccos (ne_of_gt hc.1) (ne_of_lt hc.2)).comp x t.cosine_deriv
  convert h using 1
  · rfl
  · simp only [slope, tan_arcsin, hr, Real.sqrt_mul (sq_nonneg (y/z)),
      Real.sqrt_sq (by positivity : 0 ≤ y/z)]
    have hcz := t.swap.cosine_mem
    have hs : 0 < √(1 - cosine x z y ^ 2) := by
      rw [sqrt_pos]
      nlinarith only [mul_pos (sub_pos.mpr hcz.2) (sub_pos.mpr hcz.1)]
    generalize √(1 - cosine x z y ^ 2) = q at *
    unfold cosine
    field_simp

lemma slope_compare (t : Tri x y z) (t' : Tri x v w)
    (hc : cosine x z y ≤ cosine x w v) : slope x v w ≤ slope x y z := by
  have h : ∀ a ∈ Ioo (-1 : ℝ) 1, arcsin a ∈ Ioo (-(π/2)) (π/2) := fun _ ha =>
    ⟨neg_pi_div_two_lt_arcsin.mpr ha.1, arcsin_lt_pi_div_two.mpr ha.2⟩
  have htan := strictMonoOn_tan.monotoneOn (h _ t.swap.cosine_mem) (h _ t'.swap.cosine_mem)
    (arcsin_le_arcsin hc)
  exact div_le_div_of_nonneg_right (neg_le_neg htan) t.xpos.le

/-- Compare increments on a side when the other two sides change. -/
lemma compare_increments (hx : x ≤ X)
    (t : ∀ r ∈ Icc x X, Tri r y z) (t' : ∀ r ∈ Icc x X, Tri r v w)
    (hc : ∀ r ∈ Icc x X, cosine r z y ≤ cosine r w v) :
    ang X v w - ang x v w ≤ ang X y z - ang x y z := by
  let f := fun r => ang r y z - ang r v w
  let f' := fun r => slope r y z - slope r v w
  have hd : ∀ r ∈ Icc x X, HasDerivAt f (f' r) r :=
    fun r hr => (t r hr).derivative.sub (t' r hr).derivative
  have hm : MonotoneOn f (Icc x X) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc x X) ?_ ?_ ?_
    · exact fun r hr => (hd r hr).continuousAt.continuousWithinAt
    · exact fun r hr => (hd r (interior_subset hr)).hasDerivWithinAt
    · intro r hr
      have h := interior_subset hr
      exact sub_nonneg.mpr (slope_compare (t r h) (t' r h) (hc r h))
  have hh := hm (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  dsimp only [f] at hh
  linarith only [hh]

lemma cos_dec (hx : 0 < x) (hz : 0 < z) (hy : 0 < y) (h : y ≤ Y) :
    cosine x Y z ≤ cosine x y z := by
  have hy2 : y^2 ≤ Y^2 := by gcongr
  unfold cosine
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma cos_inc (hx : 0 < x) (hz : 0 < z) (h : x ≤ X)
    (hcond : z^2 ≤ x*X + y^2) : cosine x y z ≤ cosine X y z := by
  have hX := hx.trans_le h
  unfold cosine
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hm := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hz.le)
    (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hcond))
  linarith only [hm]

lemma cos_sym (x y z : ℝ) : cosine x y z = cosine z y x := by
  unfold cosine
  rw [show 2*x*z = 2*z*x by ring, add_comm (x^2) (z^2)]

structure Box (x y z X Y Z : ℝ) : Prop where
  hx : x ≤ X
  hy : y ≤ Y
  hz : z ≤ Z
  tri : ∀ u ∈ Icc x X, ∀ v ∈ Icc y Y, ∀ w ∈ Icc z Z, Tri u v w

lemma Box.tight (b : Box x y z X Y Z) : Tri x y z :=
  b.tri x ⟨le_rfl,b.hx⟩ y ⟨le_rfl,b.hy⟩ z ⟨le_rfl,b.hz⟩

lemma Box.rev (b : Box x y z X Y Z) : Box z y x Z Y X :=
  ⟨b.hz, b.hy, b.hx, fun r hr s hs t ht => (b.tri t ht s hs r hr).rev⟩

lemma Box.decrease (b : Box x y z X Y Z) :
    ang x y z - ang X Y Z ≤ (ang x y z - ang X y z) + (ang x y z - ang x y Z) := by
  have h := compare_increments b.hx
    (y := y) (z := Z) (v := y) (w := z)
    (fun r hr => b.tri r hr y ⟨le_rfl,b.hy⟩ Z ⟨b.hz,le_rfl⟩)
    (fun r hr => b.tri r hr y ⟨le_rfl,b.hy⟩ z ⟨le_rfl,b.hz⟩)
    (fun _ hr => cos_dec (b.tight.xpos.trans_le hr.1) b.tight.ypos b.tight.zpos b.hz)
  have h' : ang X y Z ≤ ang X Y Z := arccos_le_arccos
    (cos_dec (b.tight.xpos.trans_le b.hx) (b.tight.zpos.trans_le b.hz) b.tight.ypos b.hy)
  linarith only [h,h']

/-- One-endpoint contribution to an angular increase. The square root
is the position of the maximum in the exceptional obtuse case. -/
def surplus (x y z X : ℝ) : ℝ :=
  if x^2+y^2 < z^2 then
    ang (min X (√(z^2-y^2))) y z - ang x y z
  else 0

lemma Box.one_side (b : Box x y z X Y Z) :
    ang X Y z - ang x Y z ≤ surplus x y z X := by
  have hx := b.tight.xpos
  have hy := b.tight.ypos
  have hz := b.tight.zpos
  have hy2 : y^2 ≤ Y^2 := by have := b.hy; gcongr
  unfold surplus
  split
  next h =>
    let p := min X (√(z^2-y^2))
    have hpos : 0 ≤ z^2-y^2 := by nlinarith only [h,sq_nonneg x]
    have hs : √(z^2-y^2) ^ 2 = z^2-y^2 := sq_sqrt hpos
    have hx' : x ≤ p := le_min b.hx ((Real.lt_sqrt hx.le).mpr (by linarith)).le
    have hp : 0 < p := hx.trans_le hx'
    have hp' : p ≤ X := min_le_left _ _
    have pz : p ≤ √(z^2-y^2) := min_le_right _ _
    have pc : ∀ r ∈ Icc x p, cosine r z y ≤ cosine r z Y := by
      intro r hr
      have hrp : 0 < r := hx.trans_le hr.1
      rw [cos_sym r z y, cos_sym r z Y]
      apply cos_inc hy hrp b.hy
      have hrz : r ≤ √(z^2-y^2) := hr.2.trans pz
      have hr2 : r^2 ≤ √(z^2-y^2) ^ 2 := by gcongr
      nlinarith only [hs,hr2,mul_pos hy (hy.trans_le b.hy),sq_nonneg y]
    have hdiff := compare_increments hx'
      (fun r hr => b.tri r ⟨hr.1,hr.2.trans hp'⟩ y ⟨le_rfl,b.hy⟩ z ⟨le_rfl,b.hz⟩)
      (fun r hr => b.tri r ⟨hr.1,hr.2.trans hp'⟩ Y ⟨b.hy,le_rfl⟩ z ⟨le_rfl,b.hz⟩) pc
    have hk : ang X Y z ≤ ang p Y z := by
      by_cases small : X ≤ √(z^2-y^2)
      · simp [p, min_eq_left small]
      apply arccos_le_arccos
      apply cos_inc hp hz hp'
      have pe : p = √(z^2-y^2) := min_eq_right (le_of_not_ge small)
      have le := mul_le_mul_of_nonneg_left hp' hp.le
      rw [← pe] at hs
      nlinarith only [le,hs,hy2]
    exact le_trans (sub_le_sub hk le_rfl) hdiff
  next h =>
    rw [sub_nonpos]
    apply arccos_le_arccos
    apply cos_inc hx hz b.hx
    nlinarith only [le_of_not_gt h,hy2,mul_le_mul_of_nonneg_left b.hx hx.le]

lemma before_peak (hx : 0 < x) (hz : 0 < z) (h : x ≤ X)
    (hcond : X^2 + y^2 ≤ z^2) : ang x y z ≤ ang X y z := by
  have hX := hx.trans_le h
  apply arccos_le_arccos
  unfold cosine
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h' : x*X + y^2 ≤ z^2 := by
    nlinarith only [hcond,mul_le_mul_of_nonneg_right h hX.le]
  have hm := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hz.le)
    (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h'))
  linarith only [hm]

lemma to_peak (hx : 0 < x) (hz : 0 < z) (h : x^2+y^2 < z^2)
    (hxu : x ≤ u) (hu : u ≤ X) :
    ang (min u (√(z^2-y^2))) y z ≤ ang (min X (√(z^2-y^2))) y z := by
  have hx' : x < √(z^2-y^2) := (Real.lt_sqrt hx.le).mpr (by linarith)
  apply before_peak (lt_min (hx.trans_le hxu) (hx.trans hx')) hz (min_le_min hu le_rfl)
  have hs : √(z^2-y^2) ^ 2 = z^2-y^2 :=
    sq_sqrt (by nlinarith only [h,sq_nonneg x])
  have hm : min X (√(z^2-y^2)) ^ 2 ≤ √(z^2-y^2) ^ 2 := by
    have := hx.trans_le (hxu.trans hu)
    exact pow_le_pow_left₀ (by positivity) (min_le_right _ _) 2
  linarith only [hm,hs]

lemma surplus_mono (t : Tri x y z) (hxu : x ≤ u) (hu : u ≤ X) :
    surplus x y z u ≤ surplus x y z X := by
  unfold surplus
  split
  next h => exact sub_le_sub (to_peak t.xpos t.zpos h hxu hu) le_rfl
  next => exact le_rfl

lemma surplus_nonneg (t : Tri x y z) (h : x ≤ X) : 0 ≤ surplus x y z X := by
  have a := surplus_mono t le_rfl h
  have b : surplus x y z x = 0 := by
    unfold surplus
    split
    next p =>
      have l : x < √(z^2-y^2) := (Real.lt_sqrt t.xpos.le).mpr (by linarith)
      rw [min_eq_left l.le,sub_self]
    next => rfl
  exact b ▸ a

/-- Shrink both adjacent sides until the third argument is at its minimum. -/
lemma Box.increase_left (b : Box x y z X Y Z) (h : x*Z ≤ X*z) :
    ang X Y Z - ang x Y z ≤ surplus x y z X := by
  have hx := b.tight.xpos.trans_le b.hx
  have hy := b.tight.ypos.trans_le b.hy
  have hz := b.tight.zpos
  have hZ := hz.trans_le b.hz
  let u := X*z/Z
  have hu : x ≤ u := (le_div_iff₀ hZ).mpr h
  have hv : u ≤ X := (div_le_iff₀ hZ).mpr (mul_le_mul_of_nonneg_left b.hz hx.le)
  have hm : Y ≤ Y*Z/z := (le_div_iff₀ hz).mpr (mul_le_mul_of_nonneg_left b.hz hy.le)
  have hc : cosine u Y z = cosine X (Y*Z/z) Z := by
    unfold cosine u
    field_simp
  have ha : ang X Y Z ≤ ang u Y z := arccos_le_arccos (hc.trans_le (cos_dec hx hZ hy hm))
  have b' : Box x y z u Y Z := ⟨hu,b.hy,b.hz,fun r hr => b.tri r ⟨hr.1,hr.2.trans hv⟩⟩
  exact (sub_le_sub ha le_rfl).trans (b'.one_side.trans (surplus_mono b.tight hu hv))

lemma Box.increase (b : Box x y z X Y Z) :
    ang X Y Z - ang x Y z ≤ surplus x y z X + surplus z y x Z := by
  rcases le_total (x*Z) (X*z) with a|a
  · exact le_trans (b.increase_left a)
      (le_add_of_nonneg_right (surplus_nonneg b.tight.rev b.hz))
  · rw [ang_rev X Y Z,ang_rev x Y z]
    exact le_trans (b.rev.increase_left (by linarith only [a]))
      (le_add_of_nonneg_left (surplus_nonneg b.tight b.hx))

def loss (x y z X c : ℝ) := max 0 (ang x y z - max (ang X y z) c)
def opposite (x y z Y C : ℝ) := min (ang x Y z) C - ang x y z

lemma Box.loss_bound (b : Box x y z X Y Z) {c : ℝ} (low : c ≤ ang X Y Z) :
    ang x y z - ang X Y Z ≤ loss x y z X c + loss z y x Z c := by
  have h := b.decrease
  unfold loss
  rw [ang_rev z y x,ang_rev Z y x]
  rcases le_total c (ang X y z) with a|a
  · rw [max_eq_left a]
    rcases le_total c (ang x y Z) with d|d
    · rw [max_eq_left d]
      exact le_trans h (add_le_add (le_max_right _ _) (le_max_right _ _))
    · rw [max_eq_right d]
      exact (sub_le_sub le_rfl low).trans
        ((le_max_right _ _).trans (le_add_of_nonneg_left (le_max_left _ _)))
  · rw [max_eq_right a]
    exact (sub_le_sub le_rfl low).trans
      ((le_max_right _ _).trans (le_add_of_nonneg_right (le_max_left _ _)))

lemma Box.gain_bound (b : Box x y z X Y Z) {C : ℝ} (high : ang X Y Z ≤ C) :
    ang X Y Z - ang x y z ≤
      opposite x y z Y C + surplus x y z X + surplus z y x Z := by
  unfold opposite
  rcases le_total (ang x Y z) C with h|h
  · rw [min_eq_left h]
    linarith only [b.increase]
  · rw [min_eq_right h]
    linarith only [high,surplus_nonneg b.tight b.hx,surplus_nonneg b.tight.rev b.hz]

lemma loss_mono (t : Tri x y z) (hx : x ≤ X) (hu : X ≤ u) (c : ℝ) :
    loss x y z X c ≤ loss x y z u c := by
  unfold loss
  rcases le_total (X^2+y^2) (z^2) with a|a
  · have h := (before_peak t.xpos t.zpos hx a).trans (le_max_left (ang X y z) c)
    rw [max_eq_left (sub_nonpos.mpr h)]
    exact le_max_left _ _
  · have hx' := t.xpos.trans_le hx
    have hz : z^2 ≤ X*u+y^2 := by
      nlinarith only [a,mul_le_mul_of_nonneg_left hu hx'.le]
    have h : ang u y z ≤ ang X y z := arccos_le_arccos (cos_inc hx' t.zpos hu hz)
    exact max_le_max le_rfl (sub_le_sub le_rfl (max_le_max h le_rfl))

lemma opposite_mono (t : Tri x y z) (hy : y ≤ Y) (hv : Y ≤ v) (C : ℝ) :
    opposite x y z Y C ≤ opposite x y z v C := by
  have h : ang x Y z ≤ ang x v z :=
    arccos_le_arccos (cos_dec t.xpos t.zpos (t.ypos.trans_le hy) hv)
  exact sub_le_sub (min_le_min h le_rfl) le_rfl

def radius (i : ℝ) : Prop := i = 1 ∨ i = 2 ∨ i = 3

lemma radius_ge {i : ℝ} (hi : radius i) : 1 ≤ i := by
  rcases hi with h|h|h <;> linarith

lemma disks_box {i j k a b c : ℝ} (hi : radius i) (hj : radius j) (hk : radius k)
    (ha : a ∈ Ico (0:ℝ) 2) (hb : b ∈ Ico (0:ℝ) 2) (hc : c ∈ Ico (0:ℝ) 2) :
    Box (i+j) (j+k) (i+k) (i+j+a) (j+k+b) (i+k+c) := by
  refine ⟨by linarith [ha.1], by linarith [hb.1], by linarith [hc.1], ?_⟩
  intro r hr s hs t ht
  obtain ⟨hr₁,hr₂⟩ := hr
  obtain ⟨hs₁,hs₂⟩ := hs
  obtain ⟨ht₁,ht₂⟩ := ht
  have := radius_ge hi
  have := radius_ge hj
  have := radius_ge hk
  constructor <;> linarith [ha.2,hb.2,hc.2]

lemma exception {i j k : ℝ} (hi : radius i) (hj : radius j) (hk : radius k) :
    (i+j)^2+(j+k)^2 < (i+k)^2 ↔ i=3 ∧ j=1 ∧ k=3 := by
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    rcases hk with rfl|rfl|rfl <;> norm_num

lemma surplus_formula {i j k : ℝ} (hi : radius i) (hj : radius j) (hk : radius k) (a : ℝ) :
    surplus (i+j) (j+k) (i+k) (i+j+a) =
    if i=3 ∧ j=1 ∧ k=3 then ang (4+min a (√20-4)) 4 6 - ang 4 4 6 else 0 := by
  unfold surplus
  simp only [exception hi hj hk]
  split
  next h =>
    obtain ⟨rfl,rfl,rfl⟩ := h
    norm_num
    congr 2
    rw [min_def,min_def]
    split <;> split <;> linarith
  next => rfl

/-- Separate the angle changes due to the three side gaps. The constants lo and hi bound the actual angle.
In the article hi equals pi minus the two other angle lower bounds. -/
theorem angular_bounds {i j k a b c lo hi : ℝ} (ri : radius i) (rj : radius j) (rk : radius k)
    (ha : a ∈ Ico (0:ℝ) 2) (hb : b ∈ Ico (0:ℝ) 2) (hc : c ∈ Ico (0:ℝ) 2)
    (h : ang (i+j+a) (j+k+b) (i+k+c) ∈ Icc lo hi) :
    ang (i+j) (j+k) (i+k) - ang (i+j+a) (j+k+b) (i+k+c) ≤
      loss (i+j) (j+k) (i+k) (i+j+a) lo + loss (i+k) (j+k) (i+j) (i+k+c) lo ∧
    ang (i+j+a) (j+k+b) (i+k+c) - ang (i+j) (j+k) (i+k) ≤
      opposite (i+j) (j+k) (i+k) (j+k+b) hi +
      surplus (i+j) (j+k) (i+k) (i+j+a) + surplus (i+k) (j+k) (i+j) (i+k+c) := by
  have bx := disks_box ri rj rk ha hb hc
  exact ⟨bx.loss_bound h.1,bx.gain_bound h.2⟩

end Disk123
