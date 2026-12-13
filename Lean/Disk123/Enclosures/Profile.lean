import Engine.Shape
import Disk123.Power.Budget
import Disk123.Enclosures.Arithmetic

/-!
Maximize the piecewise affine side charge, after subtracting a lower
supporting slope of the triangle energy. The signed height is bounded
above by H, and the abscissa for the linear correction is the left
endpoint of the current box. Values at knots have an extra factor 10^5.
-/
open Real Disk123.Table Disk123.Power
namespace Disk123.Fixed

lemma segment_bounds {a : B} {x : ℝ} (h : a.Has x) (hx : 0 ≤ x) :
    segment a.l ≤ ⌊20*x⌋₊ ∧ ⌊20*x⌋₊ ≤ segment a.u := by
  have hl := h.1
  have hu := h.2
  unfold r at hl hu
  constructor
  · have l := Int.ediv_mul_le a.l (by decide : (5000000:ℤ) ≠ 0)
    have q : ((a.l/5000000:ℤ):ℝ) * 5000000 ≤ (a.l:ℝ) := by exact_mod_cast l
    by_cases hs : 0 ≤ a.l / 5000000
    · apply Nat.le_floor
      have e : (segment a.l:ℝ) = ((a.l / 5000000:ℤ):ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hs
      linarith
    · exact le_of_eq_of_le (Int.toNat_eq_zero.mpr (not_le.mp hs).le) (Nat.zero_le _)
  · have l := Nat.floor_le (show 0 ≤ 20*x by positivity)
    have e : (⌊20*x⌋₊:ℤ) * 5000000 ≤ a.u := by
      have v : (⌊20*x⌋₊:ℝ) * 5000000 ≤ (a.u:ℝ) := by linarith
      exact_mod_cast v
    have w := (Int.le_ediv_iff_mul_le (by decide : (0:ℤ)<5000000)).mpr e
    exact_mod_cast w.trans (Int.self_le_toNat _)

lemma topRange_ge (f : ℕ → ℤ) {i j n : ℕ} (l : i ≤ j) (u : j ≤ i+n) :
    f j ≤ topRange f i n := by
  induction n with
  | zero => rw [show j=i by omega,topRange]
  | succ n ih =>
    rw [topRange]
    by_cases h : j = i+n+1
    · rw [h]; exact le_max_left _ _
    · exact le_trans (ih (by omega)) (le_max_right _ _)

namespace Line
variable (s : Line)

noncomputable def affine (n : ℕ) (t : ℝ) :=
  (s.atNode n:ℝ)*100000000 + 100000000*t*((s.atNode (n+1):ℝ) - s.atNode n)

set_option maxHeartbeats 600000 in
lemma aff_identity (x : ℝ) :
    s.affine ⌊20*x⌋₊ (20*x-⌊20*x⌋₊) =
    100000 * (100000000:ℝ)^3 *
      (curve s.f x + curve s.y x * r s.H - r s.g * (x - r s.a.l)) := by
  unfold affine atNode curve r S
  push_cast
  ring

lemma peak_ge {n : ℕ} {x : ℝ} (h : s.a.Has x)
    (l : (n:ℝ) ≤ 20*x) (u : 20*x ≤ (n:ℝ)+1) :
    s.affine n (20*x-n) ≤ (s.peak n:ℝ) := by
  let d := s.atNode (n+1) - s.atNode n
  let a := max 0 (20*s.a.l - n*S)
  let b := min S (20*s.a.u - n*S)
  have hl := h.1
  have hu := h.2
  unfold r at hl hu
  have ha : (a:ℝ) ≤ 100000000*(20*x-n) := by
    dsimp [a,S]; push_cast; exact max_le (by linarith) (by linarith)
  have hb : 100000000*(20*x-n) ≤ (b:ℝ) := by
    dsimp [b,S]; push_cast; exact le_min (by linarith) (by linarith)
  have w : 100000000*(20*x-n)*(d:ℝ) ≤ (max (a*d) (b*d):ℤ) := by
    push_cast
    rcases le_total 0 (d:ℝ) with h'|h'
    · exact (mul_le_mul_of_nonneg_right hb h').trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right ha h').trans (le_max_left _ _)
  change _ ≤ ((s.atNode n * S + max (a*d) (b*d):ℤ):ℝ)
  rw [Int.cast_add,Int.cast_mul,show (S:ℝ) = 100000000 by norm_num [S]]
  unfold affine
  apply add_le_add le_rfl
  simpa only [d,Int.cast_sub] using w

lemma upper {x : ℝ} (h : s.a.Has x) (hx : 0 ≤ x) :
    curve s.f x + curve s.y x * r s.H - r s.g * (x-r s.a.l) ≤ r s.bill := by
  obtain ⟨a,b⟩ := segment_bounds h hx
  have hh := s.peak_ge h (Nat.floor_le (show 0 ≤ 20*x by positivity)) (Nat.lt_floor_add_one _).le
  rw [s.aff_identity] at hh
  have p : s.peak ⌊20*x⌋₊ ≤ s.total := topRange_ge _ a (by omega)
  have e : s.total ≤ s.bill * denom := by
    have w := Int.ediv_mul_le (-s.total) (by decide : denom ≠ 0)
    unfold bill
    rw [neg_mul]
    omega
  have c : (s.peak ⌊20*x⌋₊ : ℝ) ≤ (s.bill:ℝ) * 100000 * 100000000 * 100000000 := by
    rw [mul_assoc,mul_assoc]
    exact_mod_cast p.trans e
  unfold r at hh ⊢
  linarith only [hh,c]
end Line
end Disk123.Fixed
