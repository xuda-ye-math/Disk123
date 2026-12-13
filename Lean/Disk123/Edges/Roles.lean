import Disk123.Edges.Money

/-! Apply the book to the two types of marked roles. This includes both
levels of information, the unconditional row and a fixed pair of tags. -/
noncomputable section
namespace Disk123.Fan
open Real Set Disk123.Word Disk123.Fixed Disk123.Table

def EndOK (i : Bool) (h : ℝ) (p : Patch) (l : Ends) : Prop :=
  (rhoMinus p.i p.j p.k h + rhoMinus p.i p.j p.l h ≤ r l.down * factor i h) ∧
  (rhoPlus p.i p.j p.k h + rhoPlus p.i p.j p.l h ≤ r l.up * factor i h)
variable {i : Bool} {h : ℝ} {m : Mark} {n : ℕ} {l : Ends}

lemma inactive {x y a : ℝ} (q : ¬(x < 0 ∧ y ≠ 0)) : payment x y a = 0 := by
  unfold payment
  split
  · rfl
  next e =>
    have t : 0 ≤ x := not_lt.mp (fun z => q ⟨z,e⟩)
    rw [max_eq_left (neg_nonpos.mpr t),zero_mul]

lemma tail_neg (h : ¬ordinary m) : m.c.defect < 0 := by
  have q : m.c.i.val ≠ 0 ∧ m.c.defect < -threshold m.c.i := not_not.mp h
  have p : 0 < threshold m.c.i := by unfold threshold; split <;> norm_num
  linarith only [p,q.2]

lemma radial_bound (ok : m.ok) (a : 0 ≤ h) (z : EndOK i h m.t l)
    (q : n=81 ∨ n=row m.A m.B) :
    m.endPay h ≤ cash (radial generated i m.t l n)*factor i h := by
  have e := m.c.radial_nonneg m.z a
  have down (p : m.c.defect < 0) : m.c.radial m.z h ≤ r l.down*factor i h := by
    dsimp only [Crown.radial]; rw [ite_eq_left p]; exact z.1
  have up (p : ¬m.c.defect < 0) : m.c.radial m.z h ≤ r l.up*factor i h := by
    dsimp only [Crown.radial]; rw [ite_eq_right p]; exact z.2
  have t : limit m.t.i*l.down ≤ radial generated i m.t l n := le_max_left _ _
  have x : claim i l.down (generated.read (downKey m.t) n) ≤ radial generated i m.t l n :=
    (le_max_left _ _).trans (le_max_right _ _)
  have y : claim i l.up (generated.read (upKey m.t) n) ≤ radial generated i m.t l n :=
    (le_max_right _ _).trans (le_max_right _ _)
  unfold Mark.endPay Crown.pay
  by_cases o : ordinary m
  · rw [ite_eq_right o]
    by_cases u : m.c.balance < 0 ∧ m.c.defect ≠ 0
    · have p := mark_paid ok o u.1
      split at p
      next g =>
        rcases p with k|k
        · have hn := div_nonneg (neg_nonneg.mpr u.1.le) (abs_nonneg m.c.defect)
          exact ((rate_le u.1 u.2 e).trans (by_rate _ hn e (down g) k)).trans (scaled t a)
        · exact (claim_le u.1 u.2 e a (down g) (row_bound k q)).trans (scaled x a)
      next g =>
        exact (claim_le u.1 u.2 e a (up g) (row_bound p.1 q)).trans (scaled y a)
    · rw [inactive u]; exact scaled_nn a ((claim_nn _ _ _).trans x)
  · have g := tail_neg o
    have u := not_not.mp o
    rw [ite_eq_left u]
    have k := limit_ok m.c.i u.1
    have r' : 0 ≤ r (limit m.c.i) := r_nonneg.mpr (limit_nn _)
    exact ((mul_le_mul_of_nonneg_right k e).trans
      (by_rate _ r' e (down g) le_rfl)).trans (scaled t a)

lemma opp_bound {g : ℤ} (ok : m.ok) (a : 0 ≤ h)
    (z : vartheta m.t.i m.t.j m.t.l h ≤ r g * factor i h)
    (q : n=81 ∨ n=row m.X m.Y) :
    m.oppPay h ≤ cash (opposite generated i (opKey m.t) g n)*factor i h := by
  have e := m.c.diagonal_nonneg m.z h
  have nn : 0 ≤ cash (opposite generated i (opKey m.t) g n)*factor i h :=
    scaled_nn a (claim_nn _ _ _)
  by_cases t : m.c.defect < 0
  · have u : m.oppPay h = 0 := by
      simp [Mark.oppPay,Crown.diagonal,t,Crown.pay,payment,ne_of_lt]
    exact u.le.trans nn
  have o : ordinary m := by_contra fun p => t (tail_neg p)
  unfold Mark.oppPay Crown.pay
  rw [ite_eq_right o]
  by_cases k : m.c.balance < 0 ∧ m.c.defect ≠ 0
  · have p := mark_paid ok o k.1
    rw [ite_eq_right t] at p
    have w : m.c.diagonal m.z h ≤ r g * factor i h := by
      unfold Crown.diagonal; rw [ite_eq_right t]; exact z
    exact claim_le k.1 k.2 e a w (row_bound p.2 q)
  · rw [inactive k]; exact nn

end Disk123.Fan
