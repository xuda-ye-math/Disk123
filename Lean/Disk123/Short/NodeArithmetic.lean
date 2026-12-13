import Disk123.Fans.Profile

/-!
Natural-number checks for one rational sample of a one-sided stretch.
Lengths are in twentieths. Angles and areas are in millionths.
-/
noncomputable section
open Real Set
namespace Disk123.Short.Nodes

def len (x : ℕ) : ℝ := x/20
def micro (x : ℕ) : ℝ := x/1000000

def positiveA (x y z : ℕ) := 781250*(x^2*y^2+y^2*z^2+z^2*x^2)
def negativeA (x y z : ℕ) := 390625*(x^4+y^4+z^4)

def certLower (x y z a : ℕ) := decide (a^2 + negativeA x y z ≤ positiveA x y z)
def certUpper (x y z a : ℕ) := decide (positiveA x y z ≤ a^2 + negativeA x y z)

variable {x y z a b : ℕ}

lemma area_identity (t : Tri (len x) (len y) (len z)) :
    (1000000*area (len x) (len y) (len z))^2 + (negativeA x y z : ℝ) =
      (positiveA x y z : ℝ) := by
  have h := t.area_sq
  unfold negativeA positiveA
  push_cast
  unfold rad at h
  unfold len at h ⊢
  linear_combination 62500000000*h

theorem area_lower (t : Tri (len x) (len y) (len z)) (h : certLower x y z a) :
    micro a ≤ area (len x) (len y) (len z) := by
  have hn : (a:ℝ)^2 + (negativeA x y z:ℝ) ≤ (positiveA x y z:ℝ) := by
    unfold certLower at h
    exact_mod_cast of_decide_eq_true h
  rw [← area_identity t] at hn
  unfold micro
  nlinarith only [hn,t.area_pos]

theorem area_upper (t : Tri (len x) (len y) (len z)) (h : certUpper x y z a) :
    area (len x) (len y) (len z) ≤ micro a := by
  have hn : (positiveA x y z:ℝ) ≤ (a:ℝ)^2 + (negativeA x y z:ℝ) := by
    unfold certUpper at h
    exact_mod_cast of_decide_eq_true h
  rw [← area_identity t] at hn
  unfold micro
  nlinarith only [hn,Nat.cast_nonneg (α:=ℝ) a]

/-- Separate the positive and negative terms after clearing 12! * (10^6)^12. -/
def den : ℕ := 479001600*1000000^12
def pos (b : ℕ) := den + 19958400*1000000^8*b^4 + 11880*1000000^4*b^8 + b^12
def neg (b : ℕ) := 239500800*1000000^10*b^2 + 665280*1000000^6*b^6 + 132*1000000^2*b^10

def certAngle (x y z b : ℕ) := decide (b ≤ 2000000 ∧
  (2*x*z)*pos b + y^2*den ≤ (2*x*z)*neg b + (x^2+z^2)*den)

lemma taylor (b : ℕ) : Taylor.C 6 (micro b) = ((pos b:ℝ)-neg b)/den := by
  norm_num [Taylor.C,micro,Nat.factorial,pos,neg,den]
  ring

theorem angle_upper (t : Tri (len x) (len y) (len z)) (h : certAngle x y z b) :
    ang (len x) (len y) (len z) ≤ micro b := by
  unfold certAngle at h
  obtain ⟨hb,hc⟩ := of_decide_eq_true h
  have hn : (2*(x:ℝ)*z)*pos b + (y:ℝ)^2*den ≤ (2*(x:ℝ)*z)*neg b+
      ((x:ℝ)^2+(z:ℝ)^2)*den := by exact_mod_cast hc
  have h' : (b:ℝ) ≤ 2000000 := by exact_mod_cast hb
  have hx := t.xpos
  have hz := t.zpos
  have hd : (0:ℝ) < den := by norm_num [den]
  apply Taylor.upper 3 (by unfold micro; positivity) (by unfold micro; linarith [pi_gt_d2])
  rw [show (2:ℕ)*3 = 6 by decide,taylor]
  unfold cosine
  rw [div_le_div_iff₀ hd (by positivity)]
  unfold len
  linarith only [hn]

end Disk123.Short.Nodes
