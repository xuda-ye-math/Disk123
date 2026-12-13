import Disk123.Patterns.PeriodSet

/-! The two-sided sign sequence and the equivalent integer description of Rows. -/
namespace Disk123.Rows

def sign (u : Rows) (n : ℤ) : ℤ :=
  if u.origin (n+1) = u.origin n + 32 then 1 else -1

lemma sign_value (u : Rows) (n : ℤ) : u.sign n = -1 ∨ u.sign n = 1 := by
  unfold sign
  split <;> simp

lemma step_sign (u : Rows) (n : ℤ) :
    u.origin (n+1) - u.origin n = 25 + 7*u.sign n := by
  have := u.step n
  unfold sign
  split <;> omega

lemma unit_offset (u : Rows) (n : ℤ) : u.offset n 0 = 16*u.sign n := by
  simp only [offset,sign,↓reduceIte]
  split <;> norm_num

lemma period_sign (u : Rows) (p : ℤ) :
    u.IsPeriod p ↔ ∀ n, u.sign (n+p) = u.sign n := by
  unfold IsPeriod
  simp_rw [step_sign]
  exact forall_congr' fun n => by omega

private def position (σ : ℤ → ℤ) (z n : ℤ) :=
  z + (∑ i ∈ Finset.range n.toNat, (25 + 7*σ (i:ℤ))) -
      (∑ i ∈ Finset.range (-n).toNat, (25 + 7*σ (-(i:ℤ)-1)))

private lemma position_add (σ : ℤ → ℤ) (z n : ℤ) :
    position σ z (n+1) = position σ z n + (25 + 7*σ n) := by
  unfold position
  by_cases h : 0 ≤ n
  · rw [show (n+1).toNat = n.toNat + 1 by omega,Finset.sum_range_succ,
      show (-(n+1)).toNat = (-n).toNat by omega,Int.toNat_of_nonneg h]
    ring
  · rw [show (n+1).toNat = n.toNat by omega,
      show (-n).toNat = (-(n+1)).toNat + 1 by omega,Finset.sum_range_succ,
      show -((-(n+1)).toNat:ℤ)-1 = n by omega]
    ring

/-- Every choice of signs, with any specified first row, gives a strip system. -/
theorem realize (σ : ℤ → ℤ) (ok : ∀ n, σ n = -1 ∨ σ n = 1) (z : ℤ) :
    ∃ u : Rows, u.origin 0 = z ∧ u.sign = σ := by
  let u : Rows := ⟨position σ z,fun n => by
    rw [position_add]
    rcases ok n with e|e <;> omega⟩
  refine ⟨u,by simp [u,position],?_⟩
  funext n
  have h := u.step_sign n
  have k : u.origin (n+1) = u.origin n + (25 + 7*σ n) := position_add σ z n
  omega

end Disk123.Rows
