import Disk123.Angles.Gram

/-!
Polarization of the four-variable polynomial. Twin coordinates are
the sum and product of two arguments. Multiplication by 8 clears the
denominators introduced by polarization. The two tabulated numbers
are a cosine lower bound times 10^4 and a multiplier times 100.
-/
noncomputable section
open Real Set
namespace Disk123.Gram

section Polynomial
variable {R : Type} [CommRing R]

def w (i : R) (s : Twin R) := i^2+i*s.1+s.2
def mixWeight (i j k : R) (s : Twin R) :=
  (i-k)*(j-k)*(2*(i+k)*(j+k)+2*(i+j+2*k)*s.1+8*s.2)

def gram8 (i j k : R) (X Y Z S : Twin R) :=
  let a := w i S
  let b := w j S
  let c := w k S
  (-8)*(a*Y.2+b*Z.2+c*X.2) - X.1*Y.1*Z.1 +
  2*((a+c)*X.1*Y.1+(b+c)*X.1*Z.1+(a+b)*Y.1*Z.1) -
  2*(mixWeight i j k S*X.1 + mixWeight j k i S*Y.1 + mixWeight i k j S*Z.1)

def form (i j k C L : R) (X Y Z S : Twin R) : R :=
  8*C^2*X.1*Z.1 - 100000000*(8*(X.2+Y.2+Z.2)+4*(X.1*Z.1-X.1*Y.1-Y.1*Z.1)) -
    1000000*L*gram8 i j k X Y Z S

end Polynomial

variable (i j k C L : ℝ) (P Q T U : Twin ℝ)
set_option maxHeartbeats 3000000

theorem gram8_eq (x y z s : ℝ) :
    gram8 i j k (diag x) (diag y) (diag z) (diag s) =
    8*det ((i+s)^2) ((j+s)^2) ((k+s)^2) x y z := by
  dsimp only [gram8,w,mixWeight,diag,tw,det]
  ring

theorem form_eq (x y z s : ℝ) :
    form i j k C L (diag x) (diag y) (diag z) (diag s) =
    800000000*(4*(C/10000)^2*x*z - (x+z-y)^2 -
      (L/100)*det ((i+s)^2) ((j+s)^2) ((k+s)^2) x y z) := by
  unfold form
  rw [gram8_eq]
  dsimp only [diag,tw]
  ring

theorem affX : Aff (fun x => form i j k C L x Q T U) := by
  intro t p q
  dsimp only [form,gram8,mix]
  ring

theorem affY : Aff (fun y => form i j k C L P y T U) := by
  intro t p q
  dsimp only [form,gram8,mix]
  ring

theorem affZ : Aff (fun z => form i j k C L P Q z U) := by
  intro t p q
  dsimp only [form,gram8,mix]
  ring

theorem affS : Aff (fun s => form i j k C L P Q T s) := by
  intro t p q
  dsimp only [form,gram8,mix,w,mixWeight]
  ring

end Disk123.Gram
