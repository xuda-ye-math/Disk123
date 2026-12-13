import Disk123.Rigidity.RowIndex

/-!
On a straight axis the centre of the small disk lies alternately
on the left or right of the radius-three vertex, as prescribed by
the step to the next row. -/
noncomputable section
open Disk123.Power
namespace Disk123.Rigidity.Net
variable {P : Set Disk} {g : Net P} {e : Bond P}

lemma small_right (u : e.a.r=3) (s : (g.turnR e).x = up e.x) :
    ∃ k ∈ P, k.r=1 ∧ vec e.a k = scaled e.x 16 12 := by
  have h : Filled P e.a e.b (g.turnR e).x := by
    rcases g.filled e with h|h|h
    · exact h
    · exact False.elim (different e.length (s.symm.trans h.2))
    · linarith only [u,h.1]
  obtain ⟨k,p,r,c⟩ := h
  refine ⟨k,p,r,?_⟩
  rw [c,s]
  change (1/2:ℝ) • (e.x + up e.x) = _
  ext <;> simp [up,spin,scaled] <;> ring

lemma small_left (a : g.Straight e) (u : e.a.r=3) (s : (g.turnR e).x = back e.x) :
    ∃ k ∈ P, k.r=1 ∧ vec e.a k = scaled e.x (-16) 12 := by
  let f := (g.shiftH^(-1:ℤ)) e
  have t : f.b=e.a := by
    rw [← g.move_H]
    simp [f]
  have r : f.a.r=2 := by
    have b := f.colors.add
    rw [t,u] at b
    linarith
  have x : f.x=e.x := a _
  have y : (g.turnR f).x=back e.x := (g.H_invariant (-1) e).trans s
  have h : Filled P f.a f.b (g.turnR f).x := by
    rcases g.filled f with h|h|h
    · exact h
    · linarith only [r,h.1]
    · rw [← x] at y
      exact False.elim (different f.length (h.2.symm.trans y))
  obtain ⟨k,p,b,c⟩ := h
  refine ⟨k,p,b,?_⟩
  rw [← t,vec_next f.a f.b k,c,y]
  change (1/2:ℝ) • (f.x + back e.x) - f.x = _
  rw [x]
  ext <;> simp [back,spin,scaled] <;> ring

lemma Straight.shift (h : g.Straight e) (m : ℤ) : g.Straight ((g.shiftH^m) e) := by
  intro n
  rw [← Equiv.Perm.mul_apply,← zpow_add,h _,h _]

lemma triples {u : Rows} (a : g.Straight e) (r : e.a.r=3) {n : ℤ}
    (step : (u.origin (n+1)=u.origin n+18 ∧ (g.turnR e).x=back e.x) ∨
      (u.origin (n+1)=u.origin n+32 ∧ (g.turnR e).x=up e.x)) (j : Fin 3) :
    ∃ k ∈ P, k.r=(kindR j:ℝ) ∧
      vec e.a k = scaled e.x (u.offset n j) (Rows.height j) := by
  fin_cases j
  · rcases step with ⟨d,x⟩|⟨d,x⟩
    · have neg : u.origin (n+1) ≠ u.origin n+32 := by omega
      simpa [Rows.offset,Rows.height,kindR,neg] using small_left a r x
    · simpa [Rows.offset,Rows.height,kindR,d] using small_right r x
  · refine ⟨e.b,e.hb,?_,?_⟩
    · norm_num [kindR];linarith only [e.colors.add,r]
    · norm_num [Rows.offset,Rows.height,along_x]
      rfl
  · refine ⟨e.a,e.ha,?_,?_⟩
    · norm_num [kindR,r]
    · norm_num [Rows.offset,Rows.height,vec,scaled,spin,Prod.mk_zero_zero]

lemma locate {u : Rows} (a : g.Straight e) (r : e.a.r=3) (m n : ℤ)
    (pos : vec e.a (g.anchor e n).a = scaled e.x (u.origin n) (24*n))
    (step : (u.origin (n+1)=u.origin n+18 ∧ (g.turnR (g.anchor e n)).x=back e.x) ∨
      (u.origin (n+1)=u.origin n+32 ∧ (g.turnR (g.anchor e n)).x=up e.x)) (j : Fin 3) :
    ∃ k ∈ P, k.r=(kindR j:ℝ) ∧
      vec e.a k = scaled e.x (u.X m n j) (Rows.Y n j) := by
  let f := g.anchor e n
  let q := (g.shiftH^(2*m)) f
  have b : g.Straight f := a.row n
  have w : q.a.r=3 := (g.even_color m f).trans ((g.orbit_color n e).trans r)
  have x : f.x=e.x := a.dir n
  have y : q.x=e.x := a.travel (2*m) n
  have s : (g.turnR q).x=(g.turnR (g.anchor e n)).x := g.H_invariant (2*m) f
  have d : (u.origin (n+1)=u.origin n+18 ∧ (g.turnR q).x=back q.x) ∨
      (u.origin (n+1)=u.origin n+32 ∧ (g.turnR q).x=up q.x) := by rw [s,y];exact step
  obtain ⟨k,p,h,t⟩ := triples (b.shift (2*m)) w d j
  refine ⟨k,p,h,?_⟩
  have z : vec f.a q.a = scaled f.x (25*((2*m:ℤ):ℝ)) 0 := b.horizontal (2*m)
  change vec e.a f.a = _ at pos
  rw [vec_chain e.a f.a,vec_chain f.a q.a,pos,t,z,x,y,scaled_add,scaled_add]
  unfold Rows.X Rows.Y
  push_cast
  ring_nf
end Disk123.Rigidity.Net
