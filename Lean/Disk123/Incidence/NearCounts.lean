import Disk123.Incidence.NearAngles

/-!
For a short-gap vertex only the six multiplicities matter.  The enumeration
is reduced by the Lean kernel. No circular-order or parity condition is used.
-/
noncomputable section
open Real Set Finset
open scoped Classical
namespace Disk123.Near

private def test : ℕ → (ℕ → Bool) → Bool
  | 0, p => p 0
  | n+1, p => p (n+1) && test n p

private theorem sound {p : ℕ → Bool} {m n : ℕ}
    (h : test n p = true) (hm : m ≤ n) : p m = true := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := by omega
    exact h
  | succ n ih =>
    rw [test,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hm with rfl|h'
    · exact h.1
    · exact ih h.2 (by omega)

def six (n : ℕ) (p : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :=
  test n fun a => test (n-a) fun b => test (n-a-b) fun c =>
  test (n-a-b-c) fun d => test (n-a-b-c-d) fun e =>
  test (n-a-b-c-d-e) fun f => p a b c d e f

theorem six_sound {p : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {n a b c d e f : ℕ}
    (h : six n p = true) (hh : a+b+c+d+e+f ≤ n) : p a b c d e f = true := by
  unfold six at h
  have h₁ := sound h (m:=a) (by omega)
  have h₂ := sound h₁ (m:=b) (by omega)
  have h₃ := sound h₂ (m:=c) (by omega)
  have h₄ := sound h₃ (m:=d) (by omega)
  have h₅ := sound h₄ (m:=e) (by omega)
  exact sound h₅ (m:=f) (by omega)

private def first (a b c d e f : ℕ) : Bool :=
  decide (125663 < 20932*a+24607*b+26350*c+29177*d+31404*e+33911*f ∨
    20956*a+24630*b+26373*c+29199*d+31425*e+33931*f < 125664 ∨ c=0 ∧ f=0)

private def second (a b c d e f : ℕ) : Bool :=
  decide (125663 < 13588*a+16816*b+18540*c+20938*d+23179*e+25734*f ∨
    13601*a+16829*b+18553*c+20950*d+23192*e+25746*f < 125664 ∨ c=2*f)

set_option maxRecDepth 4000 in
private theorem verify₁ : six 6 first = true := by decide +kernel

set_option maxRecDepth 4000 in
private theorem verify₂ : six 9 second = true := by decide +kernel

theorem counts₁ (a b c d e f : ℕ)
    (l : 20932*(a:ℝ)+24607*b+26350*c+29177*d+31404*e+33911*f ≤ 40000*π)
    (u : 40000*π ≤ 20956*(a:ℝ)+24630*b+26373*c+29199*d+31425*e+33931*f) :
    c = 0 ∧ f = 0 := by
  have hl : 20932*a+24607*b+26350*c+29177*d+31404*e+33911*f < 125664 := by
    exact_mod_cast (show 20932*(a:ℝ)+24607*b+26350*c+29177*d+31404*e+33911*f < 125664
      by linarith only [l,pi_lt_d6])
  have hu : 125663 < 20956*a+24630*b+26373*c+29199*d+31425*e+33931*f := by
    exact_mod_cast (show 125663 < 20956*(a:ℝ)+24630*b+26373*c+29199*d+31425*e+33931*f
      by linarith only [u,pi_gt_d6])
  have ht := six_sound verify₁ (show a+b+c+d+e+f ≤ 6 by omega)
  unfold first at ht
  have hc := of_decide_eq_true ht
  exact (hc.resolve_left (by omega)).resolve_left (by omega)

theorem counts₂ (a b c d e f : ℕ)
    (l : 13588*(a:ℝ)+16816*b+18540*c+20938*d+23179*e+25734*f ≤ 40000*π)
    (u : 40000*π ≤ 13601*(a:ℝ)+16829*b+18553*c+20950*d+23192*e+25746*f) :
    c = 2*f := by
  have hl : 13588*a+16816*b+18540*c+20938*d+23179*e+25734*f < 125664 := by
    exact_mod_cast (show 13588*(a:ℝ)+16816*b+18540*c+20938*d+23179*e+25734*f < 125664
      by linarith only [l,pi_lt_d6])
  have hu : 125663 < 13601*a+16829*b+18553*c+20950*d+23192*e+25746*f := by
    exact_mod_cast (show 125663 < 13601*(a:ℝ)+16829*b+18553*c+20950*d+23192*e+25746*f
      by linarith only [u,pi_gt_d6])
  have ht := six_sound verify₂ (show a+b+c+d+e+f ≤ 9 by omega)
  unfold second at ht
  have hc := of_decide_eq_true ht
  exact (hc.resolve_left (by omega)).resolve_left (by omega)

end Disk123.Near
