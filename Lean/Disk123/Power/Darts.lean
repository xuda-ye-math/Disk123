import Disk123.Power.Order
import Disk123.Fans.Atlas

/-!
Turn the finite list of neighbors into mutually reversed directed edges.
The next face map has period three. The angular sum is computed by
telescoping polar arguments, with a single turn through the branch cut.
-/
noncomputable section
open Real Set Finset Disk123.Table
open scoped Classical
namespace Disk123.Power

theorem sum_arc {n : ℕ} (hn : 0 < n) {f : Fin n → Point}
    (hf : StrictMono (fun i => dir (f i))) :
    ∑ i, arc (f i) (f (finRotate n i)) = 2*π := by
  cases n with
  | zero => omega
  | succ n =>
    have g (i : Fin (n+1)) :
        arc (f i) (f (finRotate (n+1) i)) = dir (f (finRotate (n+1) i)) - dir (f i) +
          (if i = Fin.last n then 2*π else 0) := by
      by_cases e : i = Fin.last n
      · subst i
        rw [arc,finRotate_last,ite_eq_right (not_lt_of_ge (hf.monotone (Fin.zero_le _))),ite_eq_left rfl]
      have h : i.val < n := by
        have := lt_of_le_of_ne (Fin.le_last i) e
        exact this
      have hi : i < finRotate (n+1) i := by
        rw [show finRotate (n+1) i = ⟨i.val+1,by omega⟩ by exact finRotate_of_lt h]
        exact Nat.lt_succ_self _
      rw [arc,ite_eq_left (hf hi),ite_eq_right e]
    have a := Equiv.sum_comp (finRotate (n+1)) (fun i => dir (f i))
    simp only [g,sum_add_distrib,sum_sub_distrib]
    rw [a]
    simp

namespace Frame.Regular

variable {V : Type} [Fintype V] {m : Frame V} {w : V → ℝ} (h : m.Regular w)

def vector (i : V) (a : Fin (m.n w i)) := m.d i (h.sort i a)
def ray (d : Dart (m.n w)) := (h.sort d.1 d.2).val
def flip (d : Dart (m.n w)) : Dart (m.n w) :=
  ⟨h.ray d,(h.sort (h.ray d)).symm ⟨d.1,(h.sort d.1 d.2).property.rev h.toAdmissible⟩⟩

lemma flip_ray (d : Dart (m.n w)) : h.ray (h.flip d) = d.1 := by
  exact congrArg Subtype.val ((h.sort (h.ray d)).apply_symm_apply
    ⟨d.1,(h.sort d.1 d.2).property.rev h.toAdmissible⟩)

lemma eq_dart {d e : Dart (m.n w)} (a : d.1 = e.1) (b : h.ray d = h.ray e) :
    d = e := by
  obtain ⟨i,x⟩ := d
  obtain ⟨j,y⟩ := e
  dsimp at a
  subst j
  exact congrArg (Sigma.mk i) ((h.sort i).injective (Subtype.ext b))

lemma flip_flip (d : Dart (m.n w)) : h.flip (h.flip d) = d :=
  h.eq_dart (h.flip_ray d) (h.flip_ray (h.flip d))

/-- Dart reversal permutation J. -/
def J : Equiv.Perm (Dart (m.n w)) := ⟨h.flip,h.flip,h.flip_flip,h.flip_flip⟩

/-- Counterclockwise next outward dart permutation ν around the initial vertex. -/
abbrev nu : Equiv.Perm (Dart (m.n w)) := rotateAt (m.n w)

def third (d : Dart (m.n w)) := h.ray (rotateAt (m.n w) d)
/-- Left-face boundary permutation φ = ν⁻¹ ∘ J. -/
def phi := leftFace h.J

theorem face (d : Dart (m.n w)) : m.Face w d.1 (h.ray d) (h.third d) :=
  h.adjacent d.1 d.2

lemma triple (d : Dart (m.n w)) :
    (h.phi d).1 = h.ray d ∧ h.ray (h.phi d) = h.third d ∧ h.third (h.phi d) = d.1 := by
  have f := (h.face d).next h.toAdmissible
  have t : h.third (h.phi d) = d.1 := by
    unfold third phi leftFace
    rw [Equiv.trans_apply,Equiv.apply_symm_apply]
    exact h.flip_ray d
  have g := h.face (h.phi d)
  rw [t] at g
  have u := g.next h.toAdmissible
  have v := (f.next h.toAdmissible).next h.toAdmissible
  have r := u.next h.toAdmissible
  have q : (h.phi d).1 = h.ray d := rfl
  rw [q] at r
  exact ⟨q,Face.unique h.simple r v,t⟩

theorem phi3 (d : Dart (m.n w)) : h.phi (h.phi (h.phi d)) = d := by
  apply h.eq_dart
  · rw [(h.triple _).1,(h.triple _).2.1,(h.triple _).2.2]
  rw [(h.triple _).2.1,(h.triple _).2.2,(h.triple _).1]

theorem full (i : V) :
    ∑ a, arc (h.vector i a) (h.vector i (finRotate (m.n w i) a)) = 2*π :=
  sum_arc (h.positive i) (h.sorted i)

include h in
theorem enough (i : V) : 3 ≤ m.n w i := by
  have p := h.positive i
  have g : ∑ a, arc (h.vector i a) (h.vector i (finRotate (m.n w i) a)) <
      ∑ _ : Fin (m.n w i), π := by
    let _ : Nonempty (Fin (m.n w i)) := ⟨⟨0,p⟩⟩
    exact sum_lt_sum_of_nonempty univ_nonempty
      (fun a _ => (h.adjacent i a).arc_lt h.toAdmissible)
  rw [h.full,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at g
  exact Nat.succ_le_of_lt (by exact_mod_cast (lt_of_mul_lt_mul_right g Real.pi_pos.le))

end Frame.Regular
end Disk123.Power
