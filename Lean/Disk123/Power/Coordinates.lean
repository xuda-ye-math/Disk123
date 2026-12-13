import Disk123.Plane.Period

/-! Elementary geometry for a second proof by power cells.
All displacements are vectors in real coordinates. The plane is locally
Euclidean because the shortest nonzero period has length more than 40. -/
noncomputable section
open Real Set
namespace Disk123.Power

abbrev Point := ℝ × ℝ
def dot (x y : Point) := x.1*y.1+x.2*y.2
def Q (x : Point) := dot x x
def cut (x y : Point) := x.1*y.2-x.2*y.1
def turn (x : Point) : Point := (-x.2,x.1)

variable (x y z : Point) (a : ℝ)

lemma point_eq {x y : Point} (h : x.1 = y.1) (g : x.2 = y.2) : x = y := Prod.ext h g

lemma dot_swap : dot x y = dot y x := by unfold dot; ring
@[simp] lemma dot_zero : dot x 0 = 0 := by simp [dot]
@[simp] lemma zero_dot : dot 0 x = 0 := by simp [dot]
@[simp] lemma dot_add : dot (x+y) z = dot x z + dot y z := by simp [dot]; ring
@[simp] lemma dot_sub : dot (x-y) z = dot x z - dot y z := by simp [dot]; ring
@[simp] lemma dot_smul : dot (a • x) y = a * dot x y := by simp [dot]; ring
@[simp] lemma turn_dot : dot (turn x) y = cut x y := by simp [dot,turn,cut]; ring
@[simp] lemma cut_self : cut x x = 0 := by simp [cut,mul_comm]
@[simp] lemma cut_zero : cut x 0 = 0 := by simp [cut]
@[simp] lemma zero_cut : cut 0 x = 0 := by simp [cut]
lemma cut_swap : cut x y = -cut y x := by unfold cut; ring
lemma cut_cycle : cut (y-x) (-x) = cut x y := by simp [cut]; ring

lemma Q_eq : Q x = x.1^2+x.2^2 := by unfold Q dot; ring
lemma Q_pos : 0 ≤ Q x := by rw [Q_eq]; positivity
lemma Q_nonzero {x : Point} (h : x ≠ 0) : 0 < Q x := by
  by_contra! hn
  apply h
  rw [Q_eq] at hn
  ext <;> simp <;> nlinarith [sq_nonneg x.1,sq_nonneg x.2]
@[simp] lemma Q_zero : Q 0 = 0 := zero_dot _
@[simp] lemma Q_neg : Q (-x) = Q x := by simp [Q_eq]
@[simp] lemma Q_scale : Q (a • x) = a^2 * Q x := by simp [Q_eq]; ring
lemma Q_sub : Q (x-y) = Q x - 2*dot x y + Q y := by simp [Q_eq,dot]; ring
lemma Q_flip : Q (x-y) = Q (y-x) := by rw [← Q_neg (x-y),neg_sub]
lemma Q_add : Q (x+y) ≤ 2*Q x+2*Q y := by
  simp only [Q_eq,Prod.fst_add,Prod.snd_add]
  nlinarith only [sq_nonneg (x.1-y.1),sq_nonneg (x.2-y.2)]

lemma Q_close {x y : Point} (h : Q x < 25) (g : Q (x-y) < 25) : Q y < 100 := by
  have t := Q_add x (y-x)
  rw [add_sub_cancel, Q_flip y x] at t
  linarith

lemma coord {x : Point} {a : ℝ} (h : Q x < a^2) (ha : 0 ≤ a) :
    (-a < x.1 ∧ x.1 < a) ∧ (-a < x.2 ∧ x.2 < a) := by
  rw [Q_eq] at h
  constructor <;> constructor <;> nlinarith [sq_nonneg x.1, sq_nonneg x.2]

lemma cross_dot_identity : cut x y ^ 2 + dot x y ^ 2 = Q x * Q y := by
  unfold Q cut dot
  ring

lemma relation (p : Point) :
    cut x y * dot p z = cut z y * dot p x + cut x z * dot p y := by
  unfold cut dot; ring

/-- Intersection of two independent power bisectors. -/
def joint (x y : Point) (a b : ℝ) : Point :=
  ((a*y.2-b*x.2)/(2*cut x y),(b*x.1-a*y.1)/(2*cut x y))

lemma solve {x y p : Point} {a b : ℝ} (h : 0 < cut x y)
    (u : 2*dot p x = a) (v : 2*dot p y = b) : p = joint x y a b := by
  rw [← u,← v]
  ext <;> simp only [joint,dot] <;> field_simp <;> unfold cut <;> ring

/-- Local coordinate assumptions verified for the periodic square below. -/
structure Frame (V : Type) where
  r : V → ℝ
  allowed : ∀ i, radius (r i)
  d : V → V → Point
  self : ∀ i, d i i = 0
  rev : ∀ i j, Q (d i j) < 100 → d j i = -d i j
  path : ∀ i j k, Q (d i j) < 100 → Q (d j k) < 100 → d i k = d i j + d j k
  apart : ∀ i j, i ≠ j → (r i+r j)^2 ≤ Q (d i j)
  cover : ∀ i x, Q x ≤ 25 → ∃ j, Q (x - d i j) < (r j+1)^2

end Disk123.Power
