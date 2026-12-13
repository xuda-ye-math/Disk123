import Disk123.Angles.Polar
import Disk123.Fans.Profile

/-! A fixed polynomial and a rectangular box per ordered triple.
Each box calls the kernel to check 3^4 integer coefficients. -/
noncomputable section
open Real Set Disk123.Table
namespace Disk123.Gram

def liftI (t : Twin ℤ) : Twin ℝ := (t.1,t.2)

lemma cast_form (i j k C L : ℤ) (X Y Z S : Twin ℤ) :
    ((form i j k C L X Y Z S : ℤ) : ℝ) =
      form (i:ℝ) j k C L (liftI X) (liftI Y) (liftI Z) (liftI S) := by
  dsimp only [form,gram8,mixWeight,w,liftI]
  push_cast
  rfl

def pass (a b : ℤ) (g : Twin ℤ → Bool) :=
  g (diag a) && g (tw a b) && g (diag b)

theorem reduce {a b : ℤ} {t : ℝ} {f : Twin ℝ → ℝ} {g : Twin ℤ → Bool}
    (ht : t ∈ Icc (a:ℝ) b) (e : Aff f) (ok : pass a b g = true)
    (k : ∀ x : Twin ℤ, g x = true → 0 ≤ f (liftI x)) : 0 ≤ f (diag t) := by
  simp only [pass,Bool.and_eq_true] at ok
  apply bernstein ht f e
  simpa only [liftI,diag,tw,Int.cast_add,Int.cast_mul] using
    And.intro (k _ ok.1.1) (And.intro (k _ ok.1.2) (k _ ok.2))

def r (a : Letter) : ℤ := a.val+1
def row (p : ℕ) (a b c d : ℤ) :=
  if p ≤ 3 then a else if p = 4 then b else if p = 6 then c else d
def C₀ (i j k : Letter) :=
  if i.val = 0 then row (pair j k) 8678 6448 5735 4266
  else if i.val = 1 then row (pair j k) 9444 7518 7248 5735
  else row (pair j k) 9689 8364 8080 6674
def L₀ (i j k : Letter) :=
  if i.val = 0 then row (pair j k) 25 12 7 7
  else if i.val = 1 then row (pair j k) 25 10 0 6
  else row (pair j k) 25 5 0 6
def low (i j k : Letter) :=
  if i.val = 0 ∧ pair j k = 9 then (5:ℤ) else r i+r j

def check (i j k : Letter) :=
  pass ((low i j k)^2) ((r i+r j+2)^2) fun X =>
    pass ((r j+r k)^2) ((r j+r k)^2+7) fun Y =>
      pass ((low i k j)^2) ((r i+r k+2)^2) fun Z =>
        pass 0 1 fun S => decide (0 ≤ form (r i) (r j) (r k) (C₀ i j k) (L₀ i j k) X Y Z S)

set_option maxHeartbeats 4000000 in
theorem checked (i j k : Letter) : check i j k = true := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide +kernel

theorem r_cast (a : Letter) : (r a : ℝ) = R a := by simp [r,R]

theorem nonneg (i j k : Letter) {x y z s : ℝ}
    (hx : x ∈ Icc ((low i j k : ℝ)^2) ((R i+R j+2)^2))
    (hy : y ∈ Icc ((R j+R k)^2) ((R j+R k)^2+7))
    (hz : z ∈ Icc ((low i k j : ℝ)^2) ((R i+R k+2)^2))
    (hs : s ∈ Icc (0:ℝ) 1) :
    0 ≤ form (R i) (R j) (R k) (C₀ i j k) (L₀ i j k) (diag x) (diag y) (diag z) (diag s) := by
  have ok := checked i j k
  unfold check at ok
  have xx : x ∈ Icc (((low i j k)^2:ℤ):ℝ) (((r i+r j+2)^2:ℤ):ℝ) := by
    push_cast
    simpa only [r_cast] using hx
  have yy : y ∈ Icc (((r j+r k)^2:ℤ):ℝ) (((r j+r k)^2+7:ℤ):ℝ) := by
    push_cast
    simpa only [r_cast] using hy
  have zz : z ∈ Icc (((low i k j)^2:ℤ):ℝ) (((r i+r k+2)^2:ℤ):ℝ) := by
    push_cast
    simpa only [r_cast] using hz
  have ss : s ∈ Icc ((0:ℤ):ℝ) ((1:ℤ):ℝ) := by simpa
  refine reduce (f:=fun u => form (R i) (R j) (R k) (C₀ i j k) (L₀ i j k) u (diag y) (diag z) (diag s)) xx (affX _ _ _ _ _ _ _ _) ok ?_
  intro X Xh
  refine reduce (f:=fun u => form (R i) (R j) (R k) (C₀ i j k) (L₀ i j k) (liftI X) u (diag z) (diag s)) yy (affY _ _ _ _ _ _ _ _) Xh ?_
  intro Y Yh
  refine reduce (f:=fun u => form (R i) (R j) (R k) (C₀ i j k) (L₀ i j k) (liftI X) (liftI Y) u (diag s)) zz (affZ _ _ _ _ _ _ _ _) Yh ?_
  intro Z Zh
  refine reduce ss (affS _ _ _ _ _ _ _ _) Zh ?_
  intro S Sh
  have h : (0:ℝ) ≤ ((form (r i) (r j) (r k) (C₀ i j k) (L₀ i j k) X Y Z S : ℤ) : ℝ) := by
    exact_mod_cast of_decide_eq_true Sh
  rw [cast_form,r_cast,r_cast,r_cast] at h
  exact h

end Disk123.Gram
