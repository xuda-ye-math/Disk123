import Disk123.Rigidity.Around

/-!
The two steps in the indexed grid commute. A horizontal displacement
is invariant under a vertical step, and conversely. Two different
horizontal displacements determine a unique vertical displacement.
-/
noncomputable section
open Real Disk123.Power
namespace Disk123.Rigidity

lemma advance {X : Type} (s : Equiv.Perm X) (n : ℤ) (a : X) :
    (s ^ (n+1)) a = s ((s ^ n) a) := by
  rw [add_comm n,zpow_add,zpow_one,Equiv.Perm.mul_apply]

lemma along {X Y : Type} (s : Equiv.Perm X) (f : X → Y) (u : ∀ a, f (s a)=f a)
    (n : ℤ) (a : X) : f ((s ^ n) a) = f a := by
  induction n using Int.induction_on with
  | zero => rw [zpow_zero,Equiv.Perm.one_apply]
  | succ n ih => rw [advance,u,ih]
  | pred n ih =>
    have q := advance s (-(n:ℤ)-1) a
    rw [sub_add_cancel] at q
    rw [← u,← q,ih]

lemma pair_sum {x u v : Point} (a : Step x u) (b : Step x v) (d : u ≠ v) :
    u+v = spin x 0 (48/25) := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl
  · exact False.elim (d rfl)
  · ext <;> simp [up,back,spin] <;> ring
  · ext <;> simp [up,back,spin] <;> ring
  · exact False.elim (d rfl)

lemma fixed_other {x y u v : Point} (a : Step x u) (b : Step y u)
    (c : Step x v) (s : Step y v) (d : x ≠ y) : u = v := by
  have w := (pair_sum a.turn b.turn d).symm.trans (pair_sum c.turn s.turn d)
  have h := congrArg Prod.fst w
  have t := congrArg Prod.snd w
  simp only [spin,Prod.fst_neg,Prod.snd_neg] at h t
  exact point_eq (by linarith) (by linarith)

namespace Net
variable {P : Set Disk} (g : Net P)

def rot : Equiv.Perm (Bond P) :=
  ⟨g.turnR,fun e => g.turnR (g.turnR (g.turnR e)),g.R4,g.R4⟩
def flip (P : Set Disk) : Equiv.Perm (Bond P) :=
  ⟨Bond.revJ,Bond.revJ,Bond.revJ_revJ,Bond.revJ_revJ⟩

/-- Horizontal bond-shift permutation ℋ = ℛ² J (Section 7.2, `lem:commute`). -/
def shiftH := g.rot * g.rot * flip P
/-- Transverse bond-shift permutation 𝒯 = ℛ J ℛ (Section 7.2, `lem:commute`). -/
def shiftT := g.rot * flip P * g.rot
def D := g.shiftH * g.shiftT

lemma h_eq (e : Bond P) : g.shiftH e = g.turnR (g.turnR e.revJ) := rfl
lemma t_eq (e : Bond P) : g.shiftT e = g.top e := rfl
lemma d_eq (e : Bond P) : g.D e = g.shiftH (g.shiftT e) := rfl
lemma slide_rot (e : Bond P) : g.turnR (g.shiftT e) = g.shiftH (g.turnR e) := rfl

lemma commute : Commute g.shiftH g.shiftT := by
  apply Equiv.Perm.ext
  intro e
  have k := g.left_return e
  have q := congrArg (fun d => g.turnR (g.turnR (g.turnR d))) k
  rw [g.R4] at q
  have w := congrArg Bond.revJ q
  rw [Bond.revJ_revJ] at w
  exact congrArg g.turnR w

lemma move_H (e : Bond P) : (g.shiftH e).a = e.b := by simp [h_eq]
lemma move_T (e : Bond P) : (g.shiftT e).a = (g.turnR e).b := g.top_a _
lemma same_T (e : Bond P) : (g.shiftT e).x = e.x := g.top_x e
lemma same_H (e : Bond P) : (g.turnR (g.shiftH e)).x = (g.turnR e).x := by
  have k : g.shiftT (g.shiftH e) = g.shiftH (g.shiftT e) := congrArg (fun s : Equiv.Perm _ => s e) g.commute.eq.symm
  change vec (g.turnR (g.shiftH e)).a (g.turnR (g.shiftH e)).b = _
  rw [g.same,← g.move_T,k,g.move_H,g.move_H,g.t_eq]
  exact g.top_b e

lemma H_invariant (m : ℤ) (e : Bond P) : (g.turnR ((g.shiftH^m) e)).x = (g.turnR e).x :=
  along g.shiftH (fun e => (g.turnR e).x) g.same_H m e
lemma T_invariant (m : ℤ) (e : Bond P) : ((g.shiftT^m) e).x = e.x :=
  along g.shiftT Bond.x g.same_T m e

lemma cross (m n : ℤ) (e : Bond P) :
    Step ((g.shiftH^m) e).x (g.turnR ((g.shiftT^n) e)).x := by
  have b := g.step ((g.shiftH^m) ((g.shiftT^n) e))
  rw [g.H_invariant] at b
  have q : (g.shiftH^m) ((g.shiftT^n) e) = (g.shiftT^n) ((g.shiftH^m) e) :=
    congrArg (fun s : Equiv.Perm _ => s e) (g.commute.zpow_zpow m n).eq
  rw [q,g.T_invariant] at b
  exact b

lemma rotate_pow (n : ℤ) (e : Bond P) : (g.shiftH^n) (g.turnR e) = g.turnR ((g.shiftT^n) e) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [advance,advance,ih,g.slide_rot]
  | pred n ih =>
    apply g.shiftH.injective
    rw [← advance,sub_add_cancel,← g.slide_rot,← advance,sub_add_cancel,ih]

def Straight (e : Bond P) := ∀ m : ℤ, ((g.shiftH^m) e).x=e.x

theorem select_axis (e : Bond P) : g.Straight e ∨ g.Straight (g.turnR e) := by
  by_cases b : g.Straight e
  · exact Or.inl b
  unfold Straight at b
  push Not at b
  obtain ⟨m,h⟩ := b
  right
  intro n
  rw [rotate_pow]
  have a := g.cross 0 n e
  have c := g.cross m 0 e
  simp only [zpow_zero,Equiv.Perm.one_apply] at a c
  exact fixed_other (g.cross m n e) a c (g.step e) h

end Net
end Disk123.Rigidity
