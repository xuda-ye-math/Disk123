import Engine.Fixed
import Disk123.Foundations.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Outward-rounded interval arithmetic. The operation definitions are
computable on arbitrary-precision integers. All correctness lemmas relate
their results to real inequalities, without overflow assumptions. -/
namespace Disk123.Fixed
open Real

noncomputable def r (n : ℤ) : ℝ := n / 100000000

@[simp] lemma r_zero : r 0 = 0 := by norm_num [r]
@[simp] lemma r_add (a b : ℤ) : r (a+b) = r a + r b := by simp [r,add_div]
@[simp] lemma r_sub (a b : ℤ) : r (a-b) = r a - r b := by simp [r,sub_div]
@[simp] lemma r_neg (a : ℤ) : r (-a) = - r a := by simp [r,neg_div]
@[simp] lemma r_le {a b : ℤ} : r a ≤ r b ↔ a ≤ b := by
  simp [r,div_le_div_iff_of_pos_right]
@[simp] lemma r_pos {a : ℤ} : 0 < r a ↔ 0 < a := by
  simp [r,lt_div_iff₀]
@[simp] lemma r_nonneg {a : ℤ} : 0 ≤ r a ↔ 0 ≤ a := by
  rw [← r_zero,r_le]
@[simp] lemma r_min (a b : ℤ) : r (min a b) = min (r a) (r b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left (r_le.mpr h)]
  · rw [min_eq_right h,min_eq_right (r_le.mpr h)]
@[simp] lemma r_max (a b : ℤ) : r (max a b) = max (r a) (r b) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,max_eq_right (r_le.mpr h)]
  · rw [max_eq_left h,max_eq_left (r_le.mpr h)]

lemma scale_mul (a b : ℤ) : r (a*b/S) ≤ r a * r b := by
  have h : ((a*b/S:ℤ):ℝ)*100000000 ≤ (a:ℝ)*b := by
    exact_mod_cast Int.ediv_mul_le (a*b) (by decide : S ≠ 0)
  unfold r
  linarith
lemma scale_div (a : ℤ) {b : ℤ} (h : 0 < b) : r (a*S/b) ≤ r a / r b := by
  have e : ((a*S/b:ℤ):ℝ)*b ≤ (a:ℝ)*100000000 := by
    exact_mod_cast Int.ediv_mul_le (a*S) h.ne'
  apply (le_div_iff₀ (r_pos.mpr h)).mpr
  unfold r
  linarith

lemma root_lo {a : ℤ} (ha : 0 ≤ a) : r (root a)^2 ≤ r a := by
  have v := Nat.sqrt_le (a*S).toNat
  have w : root a * root a ≤ ((a*S).toNat:ℤ) := by unfold root; exact_mod_cast v
  rw [Int.toNat_of_nonneg (mul_nonneg ha (by decide : 0 ≤ S))] at w
  have z : (root a:ℝ)*root a ≤ (a:ℝ)*100000000 := by exact_mod_cast w
  unfold r
  linarith

lemma root_hi (a : ℤ) : r a ≤ r (root a + 1)^2 := by
  have v := Nat.lt_succ_sqrt (a*S).toNat
  have w : ((a*S).toNat:ℤ) ≤ (root a + 1) * (root a + 1) := by
    unfold root; exact_mod_cast v.le
  have u : a*S ≤ ((a*S).toNat:ℤ) := Int.self_le_toNat _
  have z : (a:ℝ)*100000000 ≤ ((root a:ℝ)+1)*(root a+1) := by exact_mod_cast u.trans w
  simp only [r,Int.cast_add,Int.cast_one]
  linarith

namespace B
def Has (b : B) (x : ℝ) := r b.l ≤ x ∧ x ≤ r b.u

variable {a b : B} {x y : ℝ}

lemma Has.ord (h : a.Has x) : a.l ≤ a.u := r_le.mp (h.1.trans h.2)
lemma Has.low (h : a.Has x) (q : 0 < a.l) : 0 < x := (r_pos.mpr q).trans_le h.1
lemma Has.mono (h : a.Has x) (l : b.l ≤ a.l) (u : a.u ≤ b.u) : b.Has x :=
  ⟨(r_le.mpr l).trans h.1, h.2.trans (r_le.mpr u)⟩

lemma point_has (n : ℤ) : (point n).Has (r n) := ⟨le_rfl,le_rfl⟩
lemma num_has (n : ℕ) : (num n).Has n := by
  have h : r (n*S) = n := by simp [r,S]
  rw [← h] -- change only the real argument
  exact point_has _
lemma pi_has : pi.Has π := by
  constructor <;> norm_num [r,pi] <;> linarith [pi_lt_d20,pi_gt_d20]

lemma Has.joinLeft (h : a.Has x) (b : B) : (join a b).Has x :=
  h.mono (min_le_left _ _) (le_max_left _ _)
lemma Has.joinRight (h : b.Has x) (a : B) : (join a b).Has x :=
  h.mono (min_le_right _ _) (le_max_right _ _)
lemma Has.meet (h : a.Has x) (k : b.Has x) : (B.meet a b).Has x := by
  simpa only [B.meet,Has,r_min,r_max] using And.intro (max_le h.1 k.1) (le_min h.2 k.2)
lemma Has.add (h : a.Has x) (k : b.Has y) : (a+b).Has (x+y) := by
  change r (a.l+b.l) ≤ _ ∧ _ ≤ r (a.u+b.u)
  rw [r_add,r_add]
  exact ⟨add_le_add h.1 k.1,add_le_add h.2 k.2⟩
lemma Has.sub (h : a.Has x) (k : b.Has y) : (a-b).Has (x-y) := by
  change r (a.l-b.u) ≤ _ ∧ _ ≤ r (a.u-b.l)
  rw [r_sub,r_sub]
  exact ⟨sub_le_sub h.1 k.2,sub_le_sub h.2 k.1⟩
lemma Has.neg (h : a.Has x) : (-a).Has (-x) := by
  change r (-a.u) ≤ _ ∧ _ ≤ r (-a.l)
  rw [r_neg,r_neg]
  exact ⟨neg_le_neg h.2,neg_le_neg h.1⟩

lemma lower_prod (t : ℤ) {a b : ℤ} (q : t ≤ a*b) : r (t/S) ≤ r a * r b :=
  (r_le.mpr (Int.ediv_le_ediv (by decide : 0 < S) q)).trans (scale_mul a b)
lemma upper_prod (t : ℤ) {a b : ℤ} (q : a*b ≤ t) : r a * r b ≤ r (-(-t/S)) := by
  have h := lower_prod (-t) (a:=-a) (b:=b) (by simpa using neg_le_neg q)
  rw [r_neg] at h
  rw [r_neg]
  linarith
lemma Has.mul (h : a.Has x) (k : b.Has y) : (a*b).Has (x*y) := by
  let d := min (min (a.l*b.l) (a.l*b.u)) (min (a.u*b.l) (a.u*b.u))
  let e := max (max (a.l*b.l) (a.l*b.u)) (max (a.u*b.l) (a.u*b.u))
  change r (d/S) ≤ _ ∧ _ ≤ r (-(-e/S))
  have lo (p : ℤ) (q : d ≤ min (p*b.l) (p*b.u)) : r (d/S) ≤ r p * y := by
    rcases le_total 0 (r p) with s|s
    · exact (lower_prod d (q.trans (min_le_left _ _))).trans (mul_le_mul_of_nonneg_left k.1 s)
    · exact (lower_prod d (q.trans (min_le_right _ _))).trans (mul_le_mul_of_nonpos_left k.2 s)
  have hi (p : ℤ) (q : max (p*b.l) (p*b.u) ≤ e) : r p * y ≤ r (-(-e/S)) := by
    rcases le_total 0 (r p) with s|s
    · exact (mul_le_mul_of_nonneg_left k.2 s).trans (upper_prod e ((le_max_right _ _).trans q))
    · exact (mul_le_mul_of_nonpos_left k.1 s).trans (upper_prod e ((le_max_left _ _).trans q))
  rcases le_total 0 y with s|s
  · exact ⟨(lo a.l (min_le_left _ _)).trans (mul_le_mul_of_nonneg_right h.1 s),
      (mul_le_mul_of_nonneg_right h.2 s).trans (hi a.u (le_max_right _ _))⟩
  · exact ⟨(lo a.u (min_le_right _ _)).trans (mul_le_mul_of_nonpos_right h.2 s),
      (mul_le_mul_of_nonpos_right h.1 s).trans (hi a.l (le_max_left _ _))⟩
lemma Has.sq (h : a.Has x) : (a*a).Has (x^2) := by rw [pow_two]; exact h.mul h

lemma lo_div (k : b.Has y) (s : 0 < b.l) (p : ℤ) :
    r (min (p*S/b.l) (p*S/b.u)) ≤ r p / y := by
  rw [r_min]
  rcases le_total 0 (r p) with q|q
  · exact (min_le_right _ _).trans ((scale_div _ (s.trans_le k.ord)).trans
      (div_le_div_of_nonneg_left q (k.low s) k.2))
  · exact (min_le_left _ _).trans ((scale_div _ s).trans
      (by rw [div_le_div_iff₀ (r_pos.mpr s) (k.low s)]; exact mul_le_mul_of_nonpos_left k.1 q))
lemma Has.div (h : a.Has x) (k : b.Has y) (s : 0 < b.l) : (a/b).Has (x/y) := by
  have w := lo_div k s (-a.u)
  rw [r_neg,neg_div] at w
  exact ⟨(lo_div k s a.l).trans (div_le_div_of_nonneg_right h.1 (k.low s).le),
    (div_le_div_of_nonneg_right h.2 (k.low s).le).trans
      (by change _ ≤ r (- min _ _); rw [r_neg]; linarith only [w])⟩

lemma Has.sqrt (h : a.Has x) (hp : 0 ≤ x) : a.sqrt.Has (√x) := by
  have rt (u : ℤ) : 0 ≤ root u := Int.natCast_nonneg _
  constructor
  · apply le_sqrt_of_sq_le
    by_cases p : 0 ≤ a.l
    · exact (root_lo p).trans h.1
    · have v : (a.l*S).toNat = 0 := Int.toNat_eq_zero.mpr
        (mul_nonpos_of_nonpos_of_nonneg (not_le.mp p).le (by decide : 0 ≤ S))
      simpa [B.sqrt,root,v] using hp
  · exact Real.sqrt_le_iff.mpr ⟨r_nonneg.mpr (add_nonneg (rt _) (by decide)),
      h.2.trans (root_hi a.u)⟩
end B
end Disk123.Fixed
