import Disk123.Edges.Roles

/-! The two opposite roles and the second endpoint are read in their
own counterclockwise orders. The four shared rows are AB, CD, DA, BC. -/
noncomputable section
namespace Disk123.Fan
open Real Set Disk123.Word Disk123.Fixed Disk123.Table

lemma all3_sound {p : Letter → Bool} (e : all3 p) (v : Letter) : p v := by
  simp only [all3,Bool.and_eq_true] at e
  fin_cases v
  · exact e.1.1
  · exact e.1.2
  · exact e.2
lemma all9_sound {p : Tag → Bool} (e : all9 p) (v : Tag) : p v :=
  all3_sound (all3_sound e v.1) v.2

lemma high3_ge (p : Letter → ℤ) (v : Letter) : p v ≤ high3 p := by
  unfold high3
  fin_cases v
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)
lemma high_ge (p : Tag → ℤ) (v : Tag) : p v ≤ high p :=
  (high3_ge (fun y => p (v.1,y)) v.2).trans (high3_ge _ v.1)
@[simp] lemma read_table (f : ℕ → ℤ) (a b : Tag) :
    read (tabulate f) a b = f (row a b) := by simp [read,tabulate]

lemma joint_sound {f : FourCosts} {p : ℤ} (e : joint f p) (A B C D : Tag) :
    f.x (row A B) + f.y (row C D) + f.z (row D A) + f.t (row B C) ≤ p := by
  dsimp only [joint] at e
  have k := all9_sound e A
  have l := all9_sound k C
  have h := of_decide_eq_true l
  have q := high_ge (fun b => read (tabulate f.x) A b + read (tabulate f.t) b C) B
  have r := high_ge (fun d => read (tabulate f.y) C d + read (tabulate f.z) d A) D
  have u := (add_le_add q r).trans h
  simp only [read_table] at u
  omega

variable {x y z t : Mark} {h : ℝ} {l : Limits}

lemma rows (r : Matched x y t) : opKey t.t = outer x.t := by
  unfold opKey outer
  rw [r.center,r.before,r.first,r.second,r.after,r.outer]
  omega

structure Correct (l : Limits) (h : ℝ) (p : Patch) : Prop where
  ex : EndOK l.first h p l.x
  ey : EndOK l.first h p.rev.side l.y
  z : vartheta p.k p.j p.i h ≤ r l.z * factor l.first h
  t : vartheta p.l p.i p.j h ≤ r l.t * factor l.first h
  price : cash l.price * factor l.first h ≤
    Power.pricing.f p.i p.j p.k h + Power.pricing.f p.i p.j p.l h - h/10000

def Result (x y z t : Mark) (h : ℝ) :=
  x.endPay h + y.endPay h + z.oppPay h + t.oppPay h ≤
    Power.pricing.f x.t.i x.t.j x.t.k h + Power.pricing.f x.t.i x.t.j x.t.l h - h/10000

lemma pass_sound (ux : x.ok) (uy : y.ok) (uz : z.ok) (ut : t.ok)
    (p : Matched x y t) (q : Matched y x z) (a : 0 ≤ h)
    (c : Correct l h x.t) (test : passes generated l x.t) : Result x y z t h := by
  let f := costs generated l x.t
  have any (j k m n : ℕ) (x₁ : j=81 ∨ j=row x.A x.B) (y₁ : k=81 ∨ k=row y.A y.B)
      (z₁ : m=81 ∨ m=row y.B x.A) (t₁ : n=81 ∨ n=row x.B y.A)
      (u : f.x j + f.y k + f.z m + f.t n ≤ l.price) : Result x y z t h := by
    have h₁ : x.endPay h ≤ cash (f.x j)*factor l.first h := radial_bound ux a c.ex x₁
    have h₂ : y.endPay h ≤ cash (f.y k)*factor l.first h := by
      dsimp only [f,costs]
      rw [← p.reverse]
      exact radial_bound uy a (by rw [p.reverse]; exact c.ey) y₁
    have h₃ : z.oppPay h ≤ cash (f.z m)*factor l.first h := by
      dsimp only [f,costs]
      rw [← p.reverse,← rows q]
      exact opp_bound uz a (by rw [q.center,q.first,q.second,p.reverse]; exact c.z)
        (by rw [q.left,q.right]; exact z₁)
    have h₄ : t.oppPay h ≤ cash (f.t n)*factor l.first h := by
      dsimp only [f,costs]
      rw [← rows p]
      exact opp_bound ut a (by rw [p.center,p.first,p.second]; exact c.t)
        (by rw [p.left,p.right]; exact t₁)
    have w := (scaled (i:=l.first) u a).trans c.price
    simp only [cash_add] at w
    unfold Result
    linarith only [h₁,h₂,h₃,h₄,w]
  rcases Bool.or_eq_true_iff.mp test with v|v
  · exact any 81 81 81 81 (.inl rfl) (.inl rfl) (.inl rfl) (.inl rfl) (of_decide_eq_true v)
  · exact any _ _ _ _ (.inr rfl) (.inr rfl) (.inr rfl) (.inr rfl) (joint_sound v x.A x.B y.A y.B)
end Disk123.Fan
