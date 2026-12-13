import Certified

/-!
Check the hypotheses on an arbitrary refinement of the power diagram.
No condition is imposed on an equal-power point outside the cells.
-/
open Disk123.Power
open scoped Classical
variable {V : Type} [Fintype V] (m : Frame V)

/-- Allowing any positive increment below one gives the stated sufficient conditions. -/
example (w : V → ℝ)
    (inc : ∀ i, 0 < w i - m.weight i ∧ w i - m.weight i < 1)
    (ties : ∀ i j k l p, i ≠ j → i ≠ k → j ≠ k → l ≠ i → l ≠ j → l ≠ k →
      m.powerCell w i p → m.Tie w i j p → m.Tie w i k p → ¬ m.Tie w i l p)
    (stable : ∀ i j k, m.Face w i j k → m.Face m.weight i j k) :
    m.Regular w := by
  refine Frame.regular_iff.mpr ⟨⟨?_,?_⟩,ties,stable⟩
  · exact fun i => (sub_pos.mp (inc i).1).le
  · intro i
    linarith only [(inc i).2]

example : ∃ w, (∀ i, 0 < w i - m.weight i ∧ w i - m.weight i < 1) ∧
    (∀ i j k l p, i ≠ j → i ≠ k → j ≠ k → l ≠ i → l ≠ j → l ≠ k →
      m.powerCell w i p → m.Tie w i j p → m.Tie w i k p → ¬ m.Tie w i l p) ∧
    (∀ i j k, m.Face w i j k → m.Face m.weight i j k) := by
  obtain ⟨w,a,h⟩ := m.regular_exists_strict
  exact ⟨w,h,(Frame.regular_iff.mp a).2⟩

#print Disk123.Power.Frame.NoFour
#print Disk123.Power.Frame.Simple
#print axioms Disk123.Power.Frame.regular_iff
#print axioms Disk123.Power.Frame.regular_exists_strict
