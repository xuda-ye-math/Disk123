import Certified.Equality
import Disk123.Patterns.Uniform

/-! Limits and the equality case for moving windows of any doubly periodic packing. -/
noncomputable section
open Real Filter Topology
namespace Disk123.Certified

variable {P : Set Disk}

/-- The lower left corner and the ball center may vary arbitrarily with the scale. -/
theorem periodic_windows (g : IsPacking P) (per : (areas P).Nonempty) (c : ℝ → ℂ) :
    Tendsto (fun L => fraction P (c L) L) atTop (𝓝 (density P)) ∧
    Tendsto (fun R => roundFraction P (c R) R) atTop (𝓝 (density P)) :=
  ⟨PeriodLimit.squares g per c,PeriodLimit.balls g per c⟩

/-- In either shape, equality of the upper density forces a positive sign period. -/
theorem periodic_upper_iff (g : IsPacking P) (per : (areas P).Nonempty) (c : ℝ → ℂ) :
    let rows := ∃ (f : Motion) (u : Rows) (p : ℤ), P = f.on u.pattern ∧
      0 < p ∧ ∀ n, u.sign (n+p) = u.sign n
    (limsup (fun L => fraction P (c L) L) atTop = 7*π/24 ↔ rows) ∧
    (limsup (fun R => roundFraction P (c R) R) atTop = 7*π/24 ↔ rows) := by
  dsimp only
  rw [(PeriodLimit.squares g per c).limsup_eq,(PeriodLimit.balls g per c).limsup_eq]
  have h := periodic_signs P
  simp only [g,per,true_and,and_true] at h
  exact ⟨h,h⟩

end Disk123.Certified
