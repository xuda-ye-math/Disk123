import Disk123.Rigidity.Grid

/-! A simultaneous shift by one row and one column goes from a
radius-three vertex to the next radius-three vertex. -/
noncomputable section
open Disk123.Power
namespace Disk123.Rigidity

def scaled (x : Point) (a b : ℝ) := spin x (a/25) (b/25)
lemma scaled_add (x : Point) (a b c d : ℝ) :
    scaled x a b + scaled x c d = scaled x (a+c) (b+d) := by
  ext <;> simp [scaled,spin] <;> ring
lemma scaled_sub (x : Point) (a b c d : ℝ) :
    scaled x a b - scaled x c d = scaled x (a-c) (b-d) := by
  ext <;> simp [scaled,spin] <;> ring
lemma along_x (x : Point) : scaled x 25 0 = x := by norm_num [scaled,spin_one]
lemma scaled_dot {x : Point} (h : Q x=25) (a b : ℝ) : dot x (scaled x a b)=a := by
  rw [scaled,dot_spin,h];ring

namespace Net
variable {P : Set Disk} (g : Net P)

lemma T_color (e : Bond P) : (g.shiftT e).b.r = e.a.r := g.top_color _
lemma diagonal (e : Bond P) : vec e.a (g.D e).a = e.x + (g.turnR e).x := by
  rw [d_eq,move_H,t_eq,vec_chain e.a e.b,g.top_b]
  rfl
lemma D_color (e : Bond P) : (g.D e).a.r=e.a.r := by rw [d_eq,move_H,T_color]
lemma orbit_color (n : ℤ) (e : Bond P) : ((g.D^n) e).a.r = e.a.r :=
  along g.D (fun d => d.a.r) g.D_color n e

lemma two_color (e : Bond P) : ((g.shiftH^(2:ℤ)) e).a.r=e.a.r := by
  rw [zpow_two,Equiv.Perm.mul_apply,move_H]
  have u := (g.shiftH e).colors.add
  rw [g.move_H] at u
  linarith only [u,e.colors.add]
lemma even_color (m : ℤ) (e : Bond P) : ((g.shiftH^(2*m)) e).a.r=e.a.r := by
  rw [zpow_mul]
  exact along (g.shiftH^(2:ℤ)) (fun d => d.a.r) g.two_color m e

variable {g} {e : Bond P}

lemma Straight.travel (a : g.Straight e) (m n : ℤ) :
    ((g.shiftH^m) ((g.D^n) e)).x=e.x := by
  rw [D,g.commute.mul_zpow,Equiv.Perm.mul_apply,← Equiv.Perm.mul_apply,← zpow_add]
  have q : (g.shiftH^(m+n)) ((g.shiftT^n) e) = (g.shiftT^n) ((g.shiftH^(m+n)) e) :=
    congrArg (fun s : Equiv.Perm _ => s e) (g.commute.zpow_zpow (m+n) n).eq
  rw [q,g.T_invariant,a _]

lemma Straight.dir (a : g.Straight e) (n : ℤ) : ((g.D^n) e).x = e.x := by
  simpa only [zpow_zero,Equiv.Perm.one_apply] using a.travel 0 n

lemma Straight.row (a : g.Straight e) (n : ℤ) : g.Straight ((g.D^n) e) := by
  intro m
  rw [a.travel,a.dir]

lemma Straight.horizontal (a : g.Straight e) (m : ℤ) :
    vec e.a ((g.shiftH^m) e).a = scaled e.x (25*m) 0 := by
  have f (n : ℤ) : vec e.a ((g.shiftH^(n+1)) e).a = vec e.a ((g.shiftH^n) e).a + e.x := by
    rw [advance,g.move_H,vec_chain e.a ((g.shiftH^n) e).a]
    exact congrArg (_ + ·) (a n)
  induction m using Int.induction_on with
  | zero => simp [vec,scaled,spin,Prod.mk_zero_zero]
  | succ n ih =>
    rw [f,ih]
    push_cast
    exact (congrArg (scaled e.x (25*n) 0 + ·) (along_x _).symm).trans
      (by rw [scaled_add,mul_add,mul_one,add_zero])
  | pred n ih =>
    have b := f (-(n:ℤ)-1)
    rw [sub_add_cancel,ih] at b
    apply add_right_cancel (b:=e.x)
    rw [← b]
    conv_rhs => arg 2; rw [← along_x e.x]
    rw [scaled_add];push_cast;ring_nf

lemma Straight.jump (a : g.Straight e) (n : ℤ) :
    let d := (g.D^n) e
    (vec d.a ((g.D^(n+1)) e).a = scaled e.x 18 24 ∧ (g.turnR d).x = back e.x) ∨
    (vec d.a ((g.D^(n+1)) e).a = scaled e.x 32 24 ∧ (g.turnR d).x = up e.x) := by
  dsimp only
  rw [advance,g.diagonal,a.dir]
  have f := g.step ((g.D^n) e)
  rw [a.dir] at f
  rcases f with h|h
  · right
    refine ⟨?_,h⟩
    rw [h]; ext <;> simp [up,scaled,spin] <;> ring
  · left
    refine ⟨?_,h⟩
    rw [h]; ext <;> simp [back,scaled,spin] <;> ring

end Net
end Disk123.Rigidity
