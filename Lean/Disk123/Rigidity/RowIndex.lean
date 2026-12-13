import Disk123.Rigidity.GridSteps

/-! Read the sequence of integer offsets directly from a marked
oriented edge on one of the straight axes. -/
noncomputable section
open Disk123.Power
namespace Disk123.Rigidity.Net
variable {P : Set Disk} {g : Net P} {e : Bond P}

def anchor (g : Net P) (e : Bond P) (n : ℤ) := (g.D^n) e

lemma Straight.position (a : g.Straight e) (n : ℤ) :
    ∃ u : ℤ, vec e.a (g.anchor e n).a = scaled e.x u (24*n) := by
  have advance_one (m : ℤ) : ∃ k : ℤ,
      vec (g.anchor e m).a (g.anchor e (m+1)).a = scaled e.x k 24 := by
    rcases a.jump m with h|h
    · exact ⟨18,by push_cast;exact h.1⟩
    · exact ⟨32,by push_cast;exact h.1⟩
  induction n using Int.induction_on with
  | zero => exact ⟨0, by simp [anchor,vec,scaled,spin,Prod.mk_zero_zero]⟩
  | succ n ih =>
    obtain ⟨u,h⟩ := ih
    obtain ⟨k,b⟩ := advance_one n
    refine ⟨u+k,?_⟩
    rw [vec_chain _ (g.anchor e n).a,h,b,scaled_add]
    push_cast
    rw [mul_add,mul_one]
  | pred n ih =>
    obtain ⟨u,h⟩ := ih
    obtain ⟨k,b⟩ := advance_one (-(n:ℤ)-1)
    rw [sub_add_cancel,vec_next e.a (g.anchor e (-(n:ℤ)-1)).a,h] at b
    refine ⟨u-k,?_⟩
    have j := congrArg (fun y => scaled e.x u (24*((-(n:ℤ)):ℝ)) - y) b
    simp only [Int.cast_neg] at j
    rw [sub_sub_cancel,scaled_sub] at j
    rw [j]
    push_cast
    rw [mul_sub,mul_one]

lemma Straight.read (a : g.Straight e) :
    ∃ u : Rows, ∀ n : ℤ,
      vec e.a (g.anchor e n).a = scaled e.x (u.origin n) (24*n) ∧
      ((u.origin (n+1)=u.origin n+18 ∧ (g.turnR (g.anchor e n)).x=back e.x) ∨
       (u.origin (n+1)=u.origin n+32 ∧ (g.turnR (g.anchor e n)).x=up e.x)) := by
  choose f pos using a.position
  have h (n : ℤ) : vec (g.anchor e n).a (g.anchor e (n+1)).a =
      scaled e.x ((f (n+1):ℝ)-f n) 24 := by
    rw [vec_next e.a,pos,pos,scaled_sub]
    push_cast
    ring_nf
  have k (n : ℤ) :
      (f (n+1)=f n+18 ∧ (g.turnR (g.anchor e n)).x=back e.x) ∨
      (f (n+1)=f n+32 ∧ (g.turnR (g.anchor e n)).x=up e.x) := by
    have d := congrArg (dot e.x) (h n)
    rw [scaled_dot e.length] at d
    rcases a.jump n with b|b
    · left
      refine ⟨?_,b.2⟩
      have y := congrArg (dot e.x) b.1
      rw [scaled_dot e.length] at y
      unfold anchor at d
      exact_mod_cast (show (f (n+1):ℝ)=f n+18 by linarith)
    · right
      refine ⟨?_,b.2⟩
      have y := congrArg (dot e.x) b.1
      rw [scaled_dot e.length] at y
      unfold anchor at d
      exact_mod_cast (show (f (n+1):ℝ)=f n+32 by linarith)
  exact ⟨⟨f,fun n => (k n).imp And.left And.left⟩,fun n => ⟨pos n,k n⟩⟩

end Disk123.Rigidity.Net
