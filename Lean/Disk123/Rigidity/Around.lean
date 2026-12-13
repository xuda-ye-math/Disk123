import Disk123.Rigidity.Bonds

/-!
R is order four. If four consecutive turns do not return to the
initial direction, a repetition after three, four or five steps
would place two distinct centres less than four units apart.
-/
noncomputable section
open Real Disk123.Power
namespace Disk123.Rigidity

lemma step_both {x y : Point} (h : Step x y) : Step (-x) (-y) := by
  rcases h with rfl|rfl
  · exact Or.inl (spin_neg _ _ _).symm
  · exact Or.inr (spin_neg _ _ _).symm

def clash (x y : Point) := 0 < Q (y-x) ∧ Q (y-x) < 16

set_option maxHeartbeats 2000000 in
lemma short_return {x a b c d e : Point} (p : Q x = 25)
    (s : Step x a) (t : Step a b) (u : Step b c) (v : Step c d) (w : Step d e) :
    Q (d-x) < 16 ∨ clash x c ∨ clash x e := by
  rcases s with rfl|rfl <;> rcases t with rfl|rfl <;> rcases u with rfl|rfl <;>
    rcases v with rfl|rfl <;> rcases w with rfl|rfl <;>
    norm_num [up,back,spin_spin,clash,Q_spin_sub,p]

namespace Net
variable {P : Set Disk} (g : Net P)

include g in
lemma no_clash {e f : Bond P} (h : e.a=f.a) (c : clash f.x e.x) : False := by
  have q := c.1
  rw [Bond.unique g h c.2,sub_self,Q_zero] at q
  exact lt_irrefl _ q

theorem R4 (e : Bond P) : g.turnR (g.turnR (g.turnR (g.turnR e))) = e := by
  have a := g.step e
  have b := g.step (g.turnR e)
  have c := g.step (g.turnR (g.turnR e))
  have d := g.step (g.turnR (g.turnR (g.turnR e)))
  have f := g.step (g.turnR (g.turnR (g.turnR (g.turnR e))))
  rcases short_return e.length a b c d f with h|h|h
  · exact Bond.unique g (by simp) h
  · exact False.elim (g.no_clash (e:=g.turnR (g.turnR (g.turnR e))) (f:=e) (by simp) h)
  · exact False.elim (g.no_clash (e:=g.turnR (g.turnR (g.turnR (g.turnR (g.turnR e))))) (f:=e) (by simp) h)

lemma inj : Function.Injective g.turnR :=
  Function.LeftInverse.injective (f:=g.turnR) (g:=fun e => g.turnR (g.turnR (g.turnR e))) g.R4

def top (e : Bond P) := g.turnR (g.turnR e).revJ
lemma top_a (e : Bond P) : (g.top e).a = (g.turnR e).b := g.same _

lemma top_x (e : Bond P) : (g.top e).x = e.x := by
  obtain ⟨d,hd,r,y⟩ := g.fourth e
  have l : vec (g.turnR e).b d = e.x := by
    rw [vec_next e.a,vec_chain e.a e.b d,y]
    change e.x+(g.turnR e).x-vec e.a (g.turnR e).b = _
    simp [Bond.x]
  have m : mixed (g.turnR e).b d := by
    unfold mixed;rw [r,g.next_r];exact e.colors.symm
  have t : touch (g.turnR e).b d := by
    change Q (vec (g.turnR e).b d) = _
    rw [l,e.length,m.add];norm_num
  let a : Bond P := ⟨_,_,(g.turnR e).hb,hd,m,t⟩
  have k : a.x=e.x := l
  have u : g.top e = a := g.resolve rfl (by rw [k,Bond.revJ_x];exact (g.step e).turn)
  rw [u,k]

lemma top_b (e : Bond P) : vec e.b (g.top e).b = (g.turnR e).x := by
  rw [vec_next e.a,vec_chain e.a (g.top e).a]
  change vec e.a (g.top e).a + (g.top e).x - e.x = _
  rw [top_x,add_sub_cancel_right,top_a]
  simp [Bond.x]

lemma top_color (e : Bond P) : (g.top e).b.r = e.a.r := by
  unfold top
  rw [next_r,Bond.revJ_b,same]

theorem left_return (e : Bond P) : g.turnR (g.turnR (g.top e).revJ).revJ = e.revJ := by
  let a := g.top e
  have m : mixed a.b e.b := by
    unfold mixed;dsimp only [a];rw [g.top_color];exact e.colors
  have u : vec a.b e.b = -(g.turnR e).x := by rw [vec_flip];exact congrArg Neg.neg (g.top_b e)
  have t : touch a.b e.b := by
    change Q (vec a.b e.b) = _
    rw [u,Q_neg,(g.turnR e).length,m.add];norm_num
  let b : Bond P := ⟨_,_,a.hb,e.hb,m,t⟩
  have v : b.x = -(g.turnR e).x := u
  have y : g.turnR a.revJ = b := by
    refine g.resolve rfl ?_
    rw [v,Bond.revJ_x,show a.x=e.x from g.top_x e]
    exact step_both (g.step _)
  change g.turnR (g.turnR a.revJ).revJ = _
  rw [y]
  refine g.resolve rfl ?_
  rw [Bond.revJ_x,Bond.revJ_x,v,neg_neg]
  exact (g.step _).next

end Net
end Disk123.Rigidity
