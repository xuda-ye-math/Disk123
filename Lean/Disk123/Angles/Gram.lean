import Disk123.Foundations.Support

/-!
Cayley--Menger-type polynomial 𝒢 (four times the Gram determinant of the three
vectors from the support center to the three disk centers; Lemma `lem:floor`).
X, Y, Z denote squared lengths ij, jk, ki.
-/
noncomputable section
open Real Set
namespace Disk123.Gram

def det (a b c X Y Z : ℝ) :=
  let p := a+b-X
  let q := a+c-Z
  let r := b+c-Y
  4*a*b*c+p*q*r-a*r^2-b*q^2-c*p^2

theorem planar (x q m p h : ℝ) :
    det (p^2+h^2) ((p-x)^2+h^2) ((p-q)^2+(h-m)^2) (x^2)
      ((q-x)^2+m^2) (q^2+m^2) = 0 := by
  unfold det
  ring

theorem zero {i j k s x y z q m p h A : ℝ} (u : Support i j k s x y z q m p h A) :
    det ((i+s)^2) ((j+s)^2) ((k+s)^2) (x^2) (y^2) (z^2) = 0 := by
  rw [← u.left,← u.right,← u.third,← u.side₂,← u.side₁]
  exact planar x q m p h

abbrev Twin (R : Type) := R × R

def tw {R : Type} [CommRing R] (x y : R) : Twin R := (x+y,x*y)
def diag {R : Type} [CommRing R] (x : R) : Twin R := tw x x
def mix (t : ℝ) (x y : Twin ℝ) : Twin ℝ :=
  ((1-t)*x.1+t*y.1, (1-t)*x.2+t*y.2)
def Aff (f : Twin ℝ → ℝ) := ∀ (t : ℝ) (p q : Twin ℝ),
    f (mix t p q) = (1-t)*f p + t*f q

lemma seg {a b t : ℝ} (ht : t ∈ Icc a b) (g : Twin ℝ → ℝ)
    (e : Aff g) (d : ℝ) (h : 0 ≤ g (tw d a)) (j : 0 ≤ g (tw d b)) :
    0 ≤ g (tw d t) := by
  by_cases hba : a = b
  · rw [show t = a by linarith [ht.1,ht.2]]
    exact h
  have hb : 0 < b-a := sub_pos.mpr (lt_of_le_of_ne (ht.1.trans ht.2) hba)
  let v := (t-a)/(b-a)
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr ht.1) hb.le
  have h1 : 0 ≤ 1-v := sub_nonneg.mpr ((div_le_one hb).mpr (by linarith [ht.2]))
  have he : mix v (tw d a) (tw d b) = tw d t := by
    ext <;> dsimp [mix,tw,v] <;> field_simp <;> ring
  rw [← he,e]
  exact add_nonneg (mul_nonneg h1 h) (mul_nonneg hv j)

lemma tsymm (x y : ℝ) : tw x y = tw y x := by simp only [tw,add_comm x,mul_comm x]

theorem bernstein {a b t : ℝ} (ht : t ∈ Icc a b)
    (g : Twin ℝ → ℝ) (e : Aff g) (h : 0 ≤ g (diag a) ∧
      0 ≤ g (tw a b) ∧ 0 ≤ g (diag b)) : 0 ≤ g (diag t) := by
  apply seg ht g e t
  · rw [tsymm]
    exact seg ht g e a h.1 h.2.1
  · rw [tsymm]
    exact seg ht g e b (by rw [tsymm]; exact h.2.1) h.2.2

end Disk123.Gram
