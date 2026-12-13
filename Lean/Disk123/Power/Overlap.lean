import Disk123.Power.Volume
import Disk123.Power.Chart
import Disk123.Power.Atlas

/-!
Each triangle is the projection of a face supported by an affine plane
at the perturbed weights. Comparison at a strictly positive barycenter
shows that overlapping open triangles must have the same three sites.
-/
noncomputable section
open Real Set Disk123.Table
namespace Disk123.Power.Chart

variable {L : ℝ} {V : Type} {w : V → ℝ} {m : Chart L V}
variable {i j k l : V} {p y : Point}

/-- A supporting affine function written as the difference of two powers. -/
def plane (p q : Point) (u : ℝ) (x : Point) := Q x - Q (x-(p+q)) + Q q - u

lemma height_dif (x y p q r s : Point) (u v : ℝ) (a b : ℝ) :
    plane p q u (p + a • x + b • y) - plane r s v (p + a • x + b • y) =
      (1-a-b)*(plane p q u p-plane r s v p) +
      a*(plane p q u (p+x)-plane r s v (p+x)) +
      b*(plane p q u (p+y)-plane r s v (p+y)) := by
  simp [plane,Q_eq]
  ring

lemma lift_next (c : congr L p (m.pos i)) (j : V) :
    congr L (p+m.d i j) (m.pos j) := by
  simpa using c.add (m.displacement i j)

lemma lower_plane (c : congr L p (m.pos i)) (b : m.toFrame.Admissible w)
    {q : Point} (a : m.toFrame.powerCell w i q) (t : congr L y (m.pos l))
    (h : Q y - w l ≤ plane p q (w i) y) :
    y = p + m.d i l ∧ m.toFrame.Tie w i l q := by
  unfold plane at h
  rw [show y-(p+q)= - (q-(y-p)) by abel,Q_neg] at h
  have d := a.close b
  have e : Q (q-(y-p)) < w l := by linarith only [d,h]
  have u : Q (y-p) < 100 := Q_close (by linarith only [b.limit i,d]) (by linarith only [b.limit l,e])
  have s := m.identify i l (t.sub c) (by linarith only [u])
  rw [← s] at h
  refine ⟨by rw [s];abel,le_antisymm (a l) ?_⟩
  linarith only [m.toFrame.value w i l q,h]

lemma plane_le (c : congr L p (m.pos i)) (b : m.toFrame.Admissible w)
    {q : Point} (a : m.toFrame.powerCell w i q) (t : congr L y (m.pos l)) :
    plane p q (w i) y ≤ Q y-w l := by
  by_contra! ht
  obtain ⟨s,d⟩ := lower_plane c b a t ht.le
  rw [s,plane,add_sub_add_left_eq_sub,Q_flip (m.d i l) q] at ht
  linarith only [d.eq,ht]

lemma plane_tie (p : Point) {q : Point} (h : m.toFrame.Tie w i l q) :
    plane p q (w i) (p + m.d i l) = Q (p+m.d i l)-w l := by
  rw [plane,add_sub_add_left_eq_sub,Q_flip (m.d i l) q]
  linarith only [h.eq]

variable (m) (w) in
def roof (p : Point) (i j k : V) := plane p (m.tiePoint w i j k) (w i)

variable {i' j' k' : V} {p' x : Point}

theorem compare_at (h : m.toFrame.Regular w) (f : m.toFrame.Face w i j k)
    (g : m.toFrame.Face w i' j' k') (c : congr L p (m.pos i))
    (c' : congr L p' (m.pos i')) (u : x ∈ triSet p (m.d i j) (m.d i k)) :
    m.roof w p' i' j' k' x ≤ m.roof w p i j k x ∧
    (m.roof w p i j k x ≤ m.roof w p' i' j' k' x →
    ((i = i' ∨ i = j' ∨ i = k') ∧ (i = i' → p = p')) ∧
      (j = i' ∨ j = j' ∨ j = k') ∧ (k = i' ∨ k = j' ∨ k = k')) := by
  let F := m.roof w p i j k
  let G := m.roof w p' i' j' k'
  have e0 : F p = Q p-w i := by simp [F,roof,plane]
  have e1 : F (p+m.d i j) = Q (p+m.d i j)-w j := plane_tie p f.ok.2.1
  have e2 : F (p+m.d i k) = Q (p+m.d i k)-w k := plane_tie p f.ok.2.2
  have z0 : 0 ≤ F p-G p := sub_nonneg.mpr (e0.symm ▸ plane_le c' h.toAdmissible g.ok.1 c)
  have z1 : 0 ≤ F (p+m.d i j)-G (p+m.d i j) :=
    sub_nonneg.mpr (by rw [e1]; exact plane_le c' h.toAdmissible g.ok.1 (lift_next c j))
  have z2 : 0 ≤ F (p+m.d i k)-G (p+m.d i k) :=
    sub_nonneg.mpr (by rw [e2]; exact plane_le c' h.toAdmissible g.ok.1 (lift_next c k))
  obtain ⟨a,b,ha,hb,hc,rfl⟩ := tri_mem u
  have z3 : 0 < 1-a-b := by linarith
  have z4 := mul_nonneg z3.le z0
  have z5 := mul_nonneg ha.le z1
  have z6 := mul_nonneg hb.le z2
  change G _ ≤ F _ ∧ (F _ ≤ G _ → _)
  have d : F (p + a • m.d i j + b • m.d i k) - G (p + a • m.d i j + b • m.d i k) =
      (1-a-b)*(F p-G p) + a*(F (p+m.d i j)-G (p+m.d i j)) +
      b*(F (p+m.d i k)-G (p+m.d i k)) :=
    height_dif _ _ _ _ _ _ _ _ _ _
  refine ⟨by linarith only [z4,z5,z6,d],?_⟩
  intro s
  have eq0 : F p ≤ G p :=
    sub_nonpos.mp (nonpos_of_mul_nonpos_right (by linarith only [s,d,z5,z6]) z3)
  have eq1 : F (p+m.d i j) ≤ G (p+m.d i j) :=
    sub_nonpos.mp (nonpos_of_mul_nonpos_right (by linarith only [s,d,z4,z6]) ha)
  have eq2 : F (p+m.d i k) ≤ G (p+m.d i k) :=
    sub_nonpos.mp (nonpos_of_mul_nonpos_right (by linarith only [s,d,z4,z5]) hb)
  rw [e0] at eq0
  rw [e1] at eq1
  rw [e2] at eq2
  have key (l : V) (y : Point) (t : congr L y (m.pos l)) (z : Q y - w l ≤ G y) :
      (l = i' ∨ l = j' ∨ l = k') ∧ (l = i' → y = p') := by
    obtain ⟨e,r⟩ := lower_plane c' h.toAdmissible g.ok.1 t z
    constructor
    · by_contra! n
      exact h.simple _ _ _ _ g n.1 n.2.1 n.2.2 r
    intro u
    rw [u,m.self,add_zero] at e
    exact e
  exact ⟨key i p c eq0,(key j _ (lift_next c j) eq1).1,(key k _ (lift_next c k) eq2).1⟩

end Disk123.Power.Chart
