import Disk123.Fans.Crown

/-!
The auxiliary support-circle test uses the 41 rows of tools/data/geometry-fm.txt.
Disk123.Power.Budget proves agreement with the power profiles up to gap 3/5.
-/
noncomputable section
open Real Set
namespace Disk123.Table

lemma row_symm (i j : Letter) : rowIndex i j = rowIndex j i := by
  unfold rowIndex pair; rw [mul_comm]

def knot (column n : ℕ) : ℕ := (knots >>> (20 * (24*n+column))) % 1048576
def interpolate (column : ℕ) (h : ℝ) : ℝ :=
  let n := ⌊20*h⌋₊
  let t := 20*h - n
  ((1-t) * knot column n + t * knot column (n+1))/100000

def fee (i j k : Letter) := interpolate (3 * rowIndex i j + k.val)
def eta (i j : Letter) := interpolate (18 + rowIndex i j)

lemma fee_symm (i j k : Letter) : fee i j k = fee j i k := by
  unfold fee; rw [row_symm]

lemma eta_symm (i j : Letter) : eta i j = eta j i := by
  unfold eta; rw [row_symm]

theorem interpolate_nonneg (column : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ interpolate column h := by
  have hl := Nat.floor_le (show 0 ≤ 20*h by positivity)
  have hu := Nat.lt_floor_add_one (20*h)
  have hn : 0 ≤ 20*h - (⌊20*h⌋₊:ℝ) := by linarith
  have hp : 0 ≤ 1 - (20*h - (⌊20*h⌋₊:ℝ)) := by linarith
  unfold interpolate
  dsimp only
  positivity

def edgeLen (i j : Letter) (h : ℝ) := R i + R j + h
lemma edgeLen_swap (i j : Letter) (h : ℝ) : edgeLen i j h = edgeLen j i h := by
  unfold edgeLen; rw [add_comm (R i)]

/-- The marked edge carries the first gap and the first signed height. -/
structure Cell where
  i : Letter
  j : Letter
  k : Letter
  a : ℝ
  b : ℝ
  c : ℝ
  H : ℝ
  K : ℝ
  L : ℝ

namespace Cell
variable (t : Cell)

def turn : Cell := ⟨t.j,t.k,t.i,t.b,t.c,t.a,t.K,t.L,t.H⟩
@[simp] lemma turn_three : t.turn.turn.turn = t := rfl

def side := edgeLen t.i t.j t.a
def A := area t.side t.turn.side t.turn.turn.side
def angle := ang t.side t.turn.side t.turn.turn.side
def sector := (R t.i)^2 * t.angle / 2
def charge := fee t.i t.j t.k t.a + eta t.i t.j t.a * t.H
def start := base (R t.i) (R t.j) (R t.k)
def split := allocation (R t.i) (R t.j) (R t.k)
def irregular := other (R t.i) (R t.j) (R t.k)
def lower := angleFloor (R t.i) (R t.j) (R t.k)
def total (p : Cell → ℝ) := p t + p t.turn + p t.turn.turn

def touches (s : ℝ) : Prop := ∃ q m p : ℝ, 0 < m ∧
  Support (R t.i) (R t.j) (R t.k) s t.side t.turn.side t.turn.turn.side q m p t.H t.A

def supported : Prop := ∃ s ∈ Ioo (0:ℝ) 1, t.touches s ∧ t.turn.touches s ∧ t.turn.turn.touches s

def gaps : Prop := t.a ∈ Ico (0:ℝ) 2 ∧ t.b ∈ Ico (0:ℝ) 2 ∧ t.c ∈ Ico (0:ℝ) 2

lemma supported_turn (g : t.supported) : t.turn.supported := by
  obtain ⟨s,h,a,b,c⟩ := g
  exact ⟨s,h,b,c,a⟩

lemma gaps_turn (g : t.gaps) : t.turn.gaps := ⟨g.2.1,g.2.2,g.1⟩

lemma parts : t.total split + (1/10000)*t.irregular ≤ t.start :=
  le_sub_iff_add_le.mp (check_allocation (size t.i) (size t.j) (size t.k))

lemma as_energy : optimum*t.A - t.total sector =
    energy optimum (R t.k) (R t.i) (R t.j) t.side t.turn.side t.turn.turn.side := by
  unfold total sector angle A energy
  simp only [turn_three]
  rw [ang_rev t.turn.turn.side t.side t.turn.side,ang_rev t.turn.side t.turn.turn.side t.side]
  rw [show t.turn.i = t.j by rfl,show t.turn.turn.i = t.k by rfl]
  ring

end Cell

/-- The face inequality and angle floors for a triangle with a support circle. -/
def TriangleLaw : Prop :=
  ∀ t : Cell, t.gaps → t.supported →
    t.lower ≤ t.angle ∧ t.start + t.total Cell.charge ≤ optimum*t.A - t.total Cell.sector

end Disk123.Table
