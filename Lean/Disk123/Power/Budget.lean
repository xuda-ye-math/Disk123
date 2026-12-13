import Disk123.Power.Data
import Disk123.Short.ShortLaw

/-! The 41 by 24 power-diagram profile. Its short part agrees exactly
with the FM profile including the knot at h = 3/5. -/
noncomputable section
open Real Set Disk123.Table
namespace Disk123.Power

def curve (c : ℕ) (h : ℝ) :=
  let n := ⌊20*h⌋₊
  let t := 20*h - n
  ((1-t)*entry c n+t*entry c (n+1))/100000

lemma nonneg (c : ℕ) {h : ℝ} (hh : 0 ≤ h) : 0 ≤ curve c h := by
  have hl := Nat.floor_le (show 0 ≤ 20*h by positivity)
  have hu := Nat.lt_floor_add_one (20*h)
  have hn : 0 ≤ 20*h - (⌊20*h⌋₊:ℝ) := by linarith
  have hp : 0 ≤ 1 - (20*h - (⌊20*h⌋₊:ℝ)) := by linarith
  dsimp [curve]
  positivity

def pricing : Pricing where
  f i j k := curve (3*rowIndex i j+k.val)
  y i j := curve (18+rowIndex i j)
  f_symm i j k a := by rw [row_symm]
  y_symm i j a := by rw [row_symm]
  ypos _ _ _ h := nonneg _ h

set_option maxHeartbeats 1500000 in
lemma same_entry {c n : ℕ} (hc : c < 24) (hn : n ≤ 12) : entry c n = knot c n := by
  interval_cases c <;> interval_cases n <;> decide +kernel

lemma same_curve {c : ℕ} {h : ℝ} (hc : c < 24) (hh : Short.gap h) :
    curve c h = interpolate c h := by
  have e := Nat.floor_le (show 0 ≤ 20*h by linarith [hh.1])
  have a : (⌊20*h⌋₊:ℝ) ≤ 12 := by linarith [hh.2]
  have b : ⌊20*h⌋₊ ≤ 12 := by exact_mod_cast a
  dsimp only [curve,interpolate]
  rw [same_entry hc b]
  by_cases v : ⌊20*h⌋₊ = 12
  · have t : 20*h - (⌊20*h⌋₊:ℝ) = 0 := by
      have r : (⌊20*h⌋₊:ℝ) = 12 := by exact_mod_cast v
      linarith [hh.2]
    rw [t]
    simp
  rw [same_entry hc (show ⌊20*h⌋₊+1 ≤ 12 by omega)]

lemma low_cost (t : Cell) (hh : Short.gap t.a) : pricing.cost t = t.charge := by
  have b : rowIndex t.i t.j < 6 := by dsimp only [rowIndex]; split_ifs <;> decide
  have a : t.k.val < 3 := t.k.isLt
  dsimp only [Pricing.cost,pricing,Cell.charge,fee,eta]
  rw [same_curve (by omega : 3*rowIndex t.i t.j+t.k.val < 24) hh,
    same_curve (by omega : 18+rowIndex t.i t.j < 24) hh]

theorem short_cost (t : Cell) (ha : Short.gap t.a) (hb : Short.gap t.b) (hc : Short.gap t.c) :
    t.start + t.total pricing.cost ≤ optimum*t.A - t.total Cell.sector := by
  have v := (Short.short_law t ha hb hc).2
  unfold Cell.total
  rw [low_cost t ha,low_cost t.turn hb,low_cost t.turn.turn hc]
  exact v

end Disk123.Power
