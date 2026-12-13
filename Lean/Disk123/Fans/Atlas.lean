import Disk123.Fans.Roles

/-!
A dart is a vertex and a marked outgoing edge. In the paper's dart notation
(Section 3.2, `sec:diagram`), `N` (`rotateAt`) is the counterclockwise vertex permutation ν,
`P` is ν⁻¹, `A` is dart reversal J, and `F = P ∘ A` (`leftFace`) is the
left-face boundary permutation φ = ν⁻¹ J. No opaque mesh library is used.
See `matched` for the consistency of all 16 labels.
-/
noncomputable section
open Real Set Finset
namespace Disk123.Table

abbrev Dart {V : Type} (n : V → ℕ) := (v : V) × Fin (n v)
def rotateAt {V : Type} (n : V → ℕ) : Equiv.Perm (Dart n) :=
  Equiv.sigmaCongrRight (fun v => finRotate (n v))

def leftFace {V : Type} {n : V → ℕ} (A : Equiv.Perm (Dart n)) :=
  A.trans (rotateAt n).symm

structure Atlas (V : Type) where
  n : V → ℕ
  enough : ∀ v, 3 ≤ n v
  letter : V → Letter
  A : Equiv.Perm (Dart n)
  opposite : ∀ d, A (A d) = d
  triangle : ∀ d, leftFace A (leftFace A (leftFace A d)) = d
  gap : Dart n → ℝ
  lengths : ∀ d, gap d ∈ Ico (0:ℝ) 2
  same : ∀ d, gap (A d) = gap d
  height : Dart n → ℝ
  signed : ∀ d, 0 ≤ height d + height (A d)

namespace Atlas
variable {V : Type} (m : Atlas V)

abbrev N := rotateAt m.n
abbrev P := (rotateAt m.n).symm
abbrev F := leftFace m.A
def i (d : Dart m.n) := m.letter d.1
def w (d : Dart m.n) := m.i (m.A d)
def u (d : Dart m.n) := m.w (m.P (m.P (m.A d)))

def crown (v : V) : Crown (Fin (m.n v)) :=
  ⟨m.letter v,fun z => m.w ⟨v,z⟩,fun z => m.u ⟨v,z⟩,finRotate (m.n v)⟩

def mark (d : Dart m.n) : Mark := ⟨m.n d.1,m.crown d.1,d.2⟩

variable (d : Dart m.n)

lemma NP : m.N (m.P d) = d := Equiv.apply_symm_apply _ _
lemma PN : m.P (m.N d) = d := Equiv.symm_apply_apply _ _
lemma iN : m.i (m.N d) = m.i d := rfl
lemma iP : m.i (m.P d) = m.i d := rfl
lemma iA : m.i (m.A d) = m.w d := rfl
lemma wA : m.w (m.A d) = m.i d := by unfold w; rw [opposite]
lemma uA : m.u (m.A d) = m.w (m.P (m.P d)) := by unfold u; rw [opposite]

lemma F_eq : m.F d = m.P (m.A d) := rfl
lemma F3 : m.F (m.F (m.F d)) = d := m.triangle d
lemma F2 : m.F (m.F d) = m.A (m.N d) := by
  apply m.F.injective
  rw [m.F3,m.F_eq,opposite,m.PN]

lemma PAP : m.P (m.A (m.P d)) = m.A (m.N (m.A d)) := by
  have h := m.F2 (m.A d)
  simp only [F_eq,opposite] at h
  exact h

lemma NAN : m.N (m.A (m.N d)) = m.A (m.P (m.A d)) := by
  have e := congrArg m.N (m.F2 d)
  rw [F_eq,F_eq,NP] at e
  exact e.symm

lemma wPA : m.w (m.P (m.A d)) = m.w (m.N d) := by
  unfold w
  rw [← NAN,iN]

lemma wNA : m.w (m.N (m.A d)) = m.w (m.P d) := by
  unfold w
  rw [← PAP,iP]

lemma uP : m.u (m.P d) = m.w (m.N (m.N (m.A d))) := by
  unfold u
  rw [PAP,wPA]

lemma wNNA : m.w (m.N (m.N (m.A d))) = m.u (m.P d) := (m.uP d).symm

lemma uPA : m.u (m.P (m.A d)) = m.w (m.N (m.N d)) := by rw [uP,opposite]

lemma marked : (m.mark d).t = Patch.mk (m.i d) (m.w d) (m.w (m.P d)) (m.w (m.N d))
    (m.w (m.P (m.P d))) (m.w (m.N (m.N d))) (m.u (m.P d)) (m.u d) := rfl

theorem reverse_patch : (m.mark (m.A d)).t = (m.mark d).t.rev.side := by
  rw [marked,marked,iA,wA,wPA,wNA,wNNA,uPA,uA]
  rfl

theorem matched : Matched (m.mark d) (m.mark (m.A d)) (m.mark (m.F (m.F d))) := by
  rw [F2]
  constructor
  · exact m.reverse_patch d
  · rfl
  · exact (m.wA (m.N d)).trans (m.iN d)
  · change m.w (m.N (m.A (m.N d))) = m.w d
    rw [wNA,PN]
  · exact m.wPA (m.N d)
  · change m.w (m.N (m.N (m.A (m.N d)))) = m.u d
    rw [wNNA,PN]
  · change m.u (m.A (m.N d)) = m.w (m.P d)
    rw [uA,PN]
  · change (m.u (m.P (m.A (m.N d))),m.w (m.P (m.P (m.A (m.N d))))) =
      (m.w (m.N (m.N (m.N d))),m.u (m.N d))
    rw [uPA]
    rfl
  · change (m.u (m.N (m.A (m.N d))),m.w (m.N (m.N (m.N (m.A (m.N d)))))) =
      (m.w (m.P (m.P (m.P (m.A d)))),m.u (m.P (m.P (m.A d))))
    rw [NAN,uA,wNNA]

lemma transfer_zero [Fintype V] : (∑ d, W (m.mark d).t) = 0 := by
  have h := Equiv.sum_comp m.A (fun d => W (m.mark d).t)
  have e (d : Dart m.n) : W (m.mark (m.A d)).t = -W (m.mark d).t := by
    rw [reverse_patch,← (transfer_symmetry _).1,(transfer_symmetry _).2]
    simp; rfl
  simp only [e,sum_neg_distrib] at h
  linarith only [h]

end Atlas
end Disk123.Table
