import Disk123.Rigidity.Tiles

/-! Oriented edges between the two larger radii. The next such
edge in a prescribed sense is unique by non-overlap. -/
noncomputable section
open Real Disk123.Power
namespace Disk123.Rigidity

structure Bond (P : Set Disk) where
  a : Disk
  b : Disk
  ha : a ∈ P
  hb : b ∈ P
  colors : mixed a b
  tangent : touch a b

structure Net (P : Set Disk) : Prop where
  pack : IsPacking P
  faces : Perfect P

variable {P : Set Disk}

lemma new_bond {a b : Disk} (ha : a ∈ P) (hb : b ∈ P)
    (x : a.r=3) (y : b.r=2) (t : touch a b) : ∃ e : Bond P, e.a.r = 3 :=
  ⟨⟨a,b,ha,hb,Or.inl ⟨x,y⟩,t⟩,x⟩

lemma initial (g : Net P) (h : P.Nonempty) : ∃ e : Bond P, e.a.r = 3 := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb,c,hc,x⟩ := (g.faces a ha).1
  have t := x.kind
  rcases g.pack.size a ha with i|i|i <;> rcases g.pack.size b hb with j|j|j <;>
    rcases g.pack.size c hc with k|k|k <;> norm_num [other,i,j,k] at t
  · exact new_bond hc hb k j x.bc.symm
  · exact new_bond hb hc j k x.bc
  · exact new_bond hc ha k i x.ac.symm
  · exact new_bond hb ha j i x.ab.symm
  · exact new_bond hb ha j i x.ab.symm
  · exact new_bond ha hc i k x.ac
  · exact new_bond ha hb i j x.ab
  · exact new_bond ha hb i j x.ab
  · exact new_bond ha hc i k x.ac

namespace Bond
def x (e : Bond P) := vec e.a e.b
lemma length (e : Bond P) : Q e.x = 25 := by
  change Q (basePoint e.b-basePoint e.a) = _
  rw [e.tangent,e.colors.add];norm_num

lemma rb (e : Bond P) : 2 ≤ e.b.r := by
  rcases e.colors with h|h <;> linarith only [h.2]

lemma ext {e f : Bond P} (a : e.a=f.a) (b : e.b=f.b) : e = f := by
  cases e;cases f;cases a;cases b;rfl

/-- Bond reversal J, swapping initial and terminal disks. -/
def revJ (e : Bond P) : Bond P := ⟨e.b,e.a,e.hb,e.ha,e.colors.symm,e.tangent.symm⟩
@[simp] lemma revJ_a (e : Bond P) : e.revJ.a = e.b := rfl
@[simp] lemma revJ_b (e : Bond P) : e.revJ.b = e.a := rfl
@[simp] lemma revJ_x (e : Bond P) : e.revJ.x = -e.x := vec_flip _ _
@[simp] lemma revJ_revJ (e : Bond P) : e.revJ.revJ = e := rfl

lemma unique (g : Net P) {e f : Bond P} (o : e.a = f.a) (near : Q (e.x-f.x) < 16) :
    e = f := by
  apply ext o
  by_contra ne
  have t := g.pack.apart _ e.hb _ f.hb ne
  have u : e.x-f.x = vec f.b e.b := by simp [x,vec,o]
  rw [u,Q_eq] at near
  simp only [vec,Prod.fst_sub,Prod.snd_sub,basePoint] at near
  simp only [distSq,add_zero] at t
  linarith only [near,t,pow_le_pow_left₀ (by norm_num : 0 ≤ (4:ℝ))
    (show 4 ≤ e.b.r+f.b.r by linarith only [e.rb,f.rb]) 2]

end Bond

lemma Q_spin_sub (x : Point) (u v : ℝ) :
    Q (spin x u v-x) = ((u-1)^2+v^2)*Q x := by
  simp [spin,Q_eq];ring

lemma different {x : Point} (h : Q x = 25) : up x ≠ back x := by
  intro e
  have f : dot x (up x) = dot x (back x) := congrArg (dot x) e
  norm_num [up,back,dot_spin,h] at f

lemma alternatives {x y z : Point} (p : Q x = 25) (a : Step x y) (b : Step x z) :
    Q (y-z) < 16 := by
  have e : Q (up x-back x) = (14/25:ℝ)^2*Q x := by
    simp [Q_eq,up,back,spin];ring
  rw [p] at e
  rcases a with rfl|rfl <;> rcases b with rfl|rfl
  · simp
  · rw [e];norm_num
  · rw [Q_flip,e];norm_num
  · simp

namespace Net
variable (g : Net P)

include g in
lemma exists_next (e : Bond P) :
    ∃ s : Bond P, s.a=e.a ∧ Step e.x s.x ∧
      (∃ d ∈ P, d.r=e.a.r ∧ vec e.b d = s.x) ∧
      (Filled P e.a e.b s.x ∨ (e.a.r=3 ∧ s.x=back e.x) ∨ (e.a.r=2 ∧ s.x=up e.x)) := by
  obtain ⟨c,hc,d,hd,u,v,y,z,k⟩ := tile g.pack g.faces e.ha e.hb e.colors e.tangent
  have m : mixed e.a c := by unfold mixed;rw [u];exact e.colors
  have t : touch e.a c := by
    change Q (vec e.a c) = _
    rw [y.norm,show Q (vec e.a e.b) = 25 from e.length,m.add]
    norm_num
  exact ⟨⟨_,_,e.ha,hc,m,t⟩,rfl,y,⟨d,hd,v,z⟩,k⟩

/-- Left-turn bond permutation ℛ keeping the initial center fixed (Lemma `lem:rhombus`). -/
def turnR (e : Bond P) : Bond P := (g.exists_next e).choose
@[simp] lemma same (e : Bond P) : (g.turnR e).a = e.a := (g.exists_next e).choose_spec.1
lemma step (e : Bond P) : Step e.x (g.turnR e).x := (g.exists_next e).choose_spec.2.1
lemma fourth (e : Bond P) : ∃ d ∈ P, d.r=e.a.r ∧ vec e.b d = (g.turnR e).x :=
  (g.exists_next e).choose_spec.2.2.1
lemma filled (e : Bond P) : Filled P e.a e.b (g.turnR e).x ∨
    (e.a.r=3 ∧ (g.turnR e).x=back e.x) ∨ (e.a.r=2 ∧ (g.turnR e).x=up e.x) :=
  (g.exists_next e).choose_spec.2.2.2

lemma resolve {e f : Bond P} (o : e.a = f.a) (q : Step e.x f.x) : g.turnR e = f :=
  Bond.unique g ((g.same e).trans o) (alternatives e.length (g.step e) q)

lemma next_r (e : Bond P) : (g.turnR e).b.r = e.b.r := by
  have h := (g.turnR e).colors.add
  rw [g.same] at h
  linarith only [h,e.colors.add]
end Net
end Disk123.Rigidity
