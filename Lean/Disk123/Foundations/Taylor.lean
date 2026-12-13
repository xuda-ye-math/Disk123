import Disk123.Foundations.Heron
import Mathlib.Analysis.Real.Pi.Bounds

/-!
One-sided bounds for arccos at rational arguments.  The proofs reduce
all final comparisons to inequalities between explicit rational numbers.
-/
noncomputable section
open Real Set
namespace Disk123.Taylor

def C : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, x => C n x + (-1:ℝ)^(n+1) * x^(2*n+2) / (2*n+2).factorial

def S : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x => S n x + (-1:ℝ)^(n+1) * x^(2*n+3) / (2*n+3).factorial

@[simp] theorem c_zero (n : ℕ) : C n 0 = 1 := by induction n <;> simp_all [C]
@[simp] theorem s_zero (n : ℕ) : S n 0 = 0 := by induction n <;> simp_all [S]

lemma term (n : ℕ) (w x : ℝ) :
    HasDerivAt (fun t : ℝ => w*t^(n+1) / (n+1).factorial)
      (w*x^n / n.factorial) x := by
  convert (((hasDerivAt_id' x).pow (n+1)).const_mul w).div_const
    (↑(n+1).factorial : ℝ) using 1
  · simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_one]
    have h : (0:ℝ) < ↑(n+1) := by positivity
    field_simp

lemma derivs (n : ℕ) (x : ℝ) :
    HasDerivAt (S n) (C n x) x ∧ HasDerivAt (C (n+1)) (-S n x) x := by
  induction n with
  | zero =>
    constructor
    · exact hasDerivAt_id' x
    · change HasDerivAt (fun t : ℝ => 1 + (-1:ℝ)^1 * t^(1+1) / (1+1).factorial) (-x) x
      convert (term 1 ((-1:ℝ)^1) x).const_add 1 using 1
      norm_num
  | succ n ih =>
    constructor
    · exact ih.1.add (term (2*n+2) ((-1:ℝ)^(n+1)) x)
    · convert ih.2.add (term (2*n+3) ((-1:ℝ)^(n+1+1)) x) using 1
      · rfl
      · rw [S,pow_succ (-1:ℝ) (n+1)]
        ring

lemma integrate {f g : ℝ → ℝ} (h0 : f 0 = 0) (hd : ∀ x, HasDerivAt f (g x) x)
    (h : ∀ x, 0 ≤ x → 0 ≤ g x) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Ici (0:ℝ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Ici 0) ?_ ?_ ?_
    · exact fun t _ => (hd t).continuousAt.continuousWithinAt
    · exact fun t _ => (hd t).hasDerivWithinAt
    · exact fun t ht => h t (interior_subset ht)
  simpa only [h0] using hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx

theorem bound (n : ℕ) : ∀ x : ℝ, 0 ≤ x → 0 ≤ (-1:ℝ)^n * (C n x - cos x) := by
  induction n with
  | zero =>
    intro x _
    simpa [C] using sub_nonneg.mpr (cos_le_one x)
  | succ n ih =>
    have hs : ∀ x : ℝ, 0 ≤ x → 0 ≤ (-1:ℝ)^n * (S n x - sin x) :=
      integrate (by simp) (fun t => ((derivs n t).1.sub (hasDerivAt_sin t)).const_mul _) ih
    apply integrate (g := fun x => (-1:ℝ)^n * (S n x - sin x)) (by simp) _ hs
    intro t
    convert ((derivs n t).2.sub (hasDerivAt_cos t)).const_mul ((-1:ℝ)^(n+1)) using 1
    rw [pow_succ]; ring

theorem upper (n : ℕ) {q b : ℝ} (h₀ : 0 ≤ b) (h₁ : b ≤ π)
    (h : C (2*n) b ≤ q) : arccos q ≤ b := by
  have hb := bound (2*n) b h₀
  rw [pow_mul,show (-1:ℝ)^2 = 1 by norm_num,one_pow,one_mul] at hb
  exact (arccos_le_arccos ((sub_nonneg.mp hb).trans h)).trans_eq (arccos_cos h₀ h₁)

theorem lower (n : ℕ) {q b : ℝ} (h₀ : 0 ≤ b) (h₁ : b ≤ π)
    (h : q ≤ C (2*n+1) b) : b ≤ arccos q := by
  have hb := bound (2*n+1) b h₀
  rw [pow_succ,pow_mul,show (-1:ℝ)^2 = 1 by norm_num,one_pow,one_mul,neg_one_mul,neg_sub] at hb
  exact (arccos_cos h₀ h₁).symm.trans_le (arccos_le_arccos (h.trans (sub_nonneg.mp hb)))

end Disk123.Taylor
