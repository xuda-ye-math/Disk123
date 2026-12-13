import Disk123.Incidence.NearAngles
import Disk123.Fans.Profile

/-!
A regular face has type 123 or 233. At all three centre radii,
the integer number of incident 123 faces must be four if the
incident faces are regular and all their gaps are at most 1/1000.
Rational angles here are in units of one twenty-thousandth radian.
-/
noncomputable section
open Real Set Disk123.Table Disk123.Near
namespace Disk123.Ratio

def band (i j k lo hi : ℝ) : Prop :=
  ∀ u v w : ℝ, short u → short v → short w →
    20000 * ang (i+j+u) (j+k+v) (i+k+w) ∈ Icc lo hi

lemma band.rev {i j k l h : ℝ} (p : band i j k l h) : band i k j l h := by
  intro u v w a b c
  rw [ang_rev,add_comm k j]
  exact p w v u c b a

lemma intro_band {i j k l h : ℝ}
    (hgeom : let x := i+j; let y := j+k; let z := i+k
      0 < x ∧ 0 < y ∧ 0 < z ∧ 0 ≤ x-cosineLo x y z*z ∧ 0 ≤ z-cosineLo x y z*x ∧
      cosineLo x y z ≤ 1 ∧ 0 ≤ x-cosine x y z*z ∧ 0 ≤ z-cosine x y z*x ∧
      -1 ≤ cosine x y z ∧ cosine x y z ≤ 1)
    (hl : l / 20000 ≤ arccos (cosineHi (i+j) (j+k) (i+k)))
    (hu : arccos (cosineLo (i+j) (j+k) (i+k)) ≤ h / 20000) :
    band i j k l h := by
  intro u v w a b c
  obtain ⟨hx,hy,hz,r,s,t,e,f,g,h'⟩ := hgeom
  have A := hl.trans (arccos_le_arccos (upper_cos hx hy hz e f g h' a b c))
  have B := (arccos_le_arccos (lower_cos hx hy hz r s t a b c)).trans hu
  unfold ang
  constructor <;> linarith only [A,B]

local macro "bound_three" : tactic => `(tactic| (
  apply intro_band
  · norm_num [cosineLo,cosine,δ]
  · apply Taylor.lower 3 <;> norm_num [Taylor.C,Nat.factorial,cosineHi,cosine,δ]
    linarith [pi_gt_d2]
  · apply Taylor.upper 3 <;> norm_num [Taylor.C,Nat.factorial,cosineLo,δ]
    linarith [pi_gt_d2] ))

lemma b312 : band 3 1 2 12845 12895 := by bound_three
lemma b323 : band 3 2 3 18525 18570 := by bound_three
lemma b123 : band 1 2 3 31404 31425 := by
  have e := band123
  norm_num [Band, band, low, high, pairRow] at e ⊢
  exact e
lemma b213 : band 2 1 3 18540 18553 := by
  have e := band213
  norm_num [Band, band, low, high, pairRow] at e ⊢
  exact e
lemma b233 : band 2 3 3 25734 25746 := by
  have e := band233
  norm_num [Band, band, low, high, pairRow] at e ⊢
  exact e

def loA (i : ℝ) := if i=1 then (31404:ℝ) else if i=2 then 18540 else 12845
def hiA (i : ℝ) := if i=1 then (31425:ℝ) else if i=2 then 18553 else 12895
def loB (i : ℝ) := if i=1 then (0:ℝ) else if i=2 then 25734 else 18525
def hiB (i : ℝ) := if i=1 then (0:ℝ) else if i=2 then 25746 else 18570

lemma regular {i j k : ℝ} (hi : radius i) (hj : radius j) (hk : radius k)
    (g : other i j k = 0) :
    band i j k (if i*j*k=6 then loA i else loB i) (if i*j*k=6 then hiA i else hiB i) := by
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    rcases hk with rfl|rfl|rfl <;> norm_num [other] at g <;> norm_num [loA,loB,hiA,hiB]
  · exact b123
  · exact b123.rev
  · exact b213
  · exact b213.rev
  · exact b233
  · exact b312
  · exact b312.rev
  · exact b323
  · exact b323.rev

def first (t : Cell) : Prop := R t.i * R t.j * R t.k = 6

open scoped Classical in
lemma at_corner {t : Cell} (g : t.irregular = 0)
    (x : short t.a) (y : short t.b) (z : short t.c) :
    20000*t.angle ∈ Icc (if first t then loA (R t.i) else loB (R t.i))
      (if first t then hiA (R t.i) else hiB (R t.i)) := by
  have e := regular (size t.i) (size t.j) (size t.k) g t.a t.b t.c x y z
  rw [add_comm (R t.i) (R t.k)] at e
  convert e using 1 <;> rfl

theorem four {i : ℝ} (hi : radius i) (a b : ℕ)
    (l : loA i*a + loB i*b ≤ 40000*π)
    (u : 40000*π ≤ hiA i*a + hiB i*b) : a = 4 := by
  have x : loA i*a + loB i*b < 125664 := by linarith only [l,pi_lt_d6]
  have y : 125663 < hiA i*a + hiB i*b := by linarith only [u,pi_gt_d6]
  rcases hi with rfl|rfl|rfl <;>
    norm_num [loA,loB,hiA,hiB] at x y <;> norm_cast at x y
  all_goals
    have hu : a ≤ 10 := by omega
    interval_cases a <;> omega
end Disk123.Ratio
