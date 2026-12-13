import Disk123.Power.Coordinates

/-! A power cell is a bounded intersection of finitely many half planes. -/
noncomputable section
open Real Set Finset
open scoped Classical
namespace Disk123.Power.Frame
variable {V : Type} (m : Frame V)

/-- Base power weight w_i = (r_i + 1)². -/
def weight (i : V) := (m.r i+1)^2

structure Admissible (w : V → ℝ) : Prop where
  lower : ∀ i, m.weight i ≤ w i
  upper : ∀ i, w i < m.weight i + 1

lemma small (i : V) : 0 < m.weight i ∧ m.weight i ≤ 16 := by
  unfold weight
  rcases m.allowed i with h|h|h <;> rw [h] <;> norm_num

lemma good : m.Admissible m.weight :=
  ⟨fun _ => le_rfl,fun _ => lt_add_one _⟩

/-- Power function φ_j(p_i + p) = ‖p - d_{ij}‖² - w_j in coordinates centered at p_i. -/
abbrev powerFn (w : V → ℝ) (i j : V) (p : Point) := Q (p - m.d i j) - w j

def height (w : V → ℝ) (i j : V) := Q (m.d i j) + w i - w j
/-- Power cell 𝒱_i (or auxiliary cell 𝒱̃_i) in local coordinates centered at p_i. -/
def powerCell (w : V → ℝ) (i : V) (p : Point) : Prop :=
  ∀ j, 2 * dot p (m.d i j) ≤ m.height w i j
def Tie (w : V → ℝ) (i j : V) (p : Point) : Prop := 2 * dot p (m.d i j) = m.height w i j
def Active (w : V → ℝ) (i j : V) : Prop := i ≠ j ∧ ∃ p, m.powerCell w i p ∧ m.Tie w i j p

def Face (w : V → ℝ) (i j k : V) : Prop :=
  0 < cut (m.d i j) (m.d i k) ∧ ∃ p, m.powerCell w i p ∧ m.Tie w i j p ∧ m.Tie w i k p
/-- Equal-power tie point ω_T of triangle T = (i, j, k) in coordinates centered at p_i. -/
def tiePoint (w : V → ℝ) (i j k : V) :=
  joint (m.d i j) (m.d i k) (m.height w i j) (m.height w i k)

variable {m} {w : V → ℝ} {i j k : V} {p : Point}

lemma Admissible.limit (h : m.Admissible w) (i : V) : w i < 17 :=
  (h.upper i).trans_le (by linarith [(m.small i).2])

lemma Admissible.separated (h : m.Admissible w) (ne : i ≠ j) : 0 < m.height w i j := by
  have t : 1 ≤ (m.r i+m.r j)^2 + m.weight i - m.weight j := by
    unfold weight
    rcases m.allowed i with a|a|a <;> rcases m.allowed j with b|b|b <;>
      rw [a,b] <;> norm_num
  unfold height
  linarith only [m.apart i j ne,h.lower i,h.upper j,t]

lemma Admissible.center (h : m.Admissible w) (i : V) : m.powerCell w i 0 := by
  intro j
  by_cases e : i = j
  · simp [e,height,m.self]
  · simpa using (h.separated e).le

lemma powerCell.scale (u : m.powerCell w i p) (h : m.Admissible w) {t : ℝ} (t₀ : 0 ≤ t) (t₁ : t ≤ 1) :
    m.powerCell w i (t • p) := by
  intro j
  have a := h.center i j
  rw [zero_dot,mul_zero] at a
  rw [dot_smul,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (u j) t₀).trans (mul_le_of_le_one_left a t₁)

lemma value (m : Frame V) (w : V → ℝ) (i j : V) (p : Point) :
    Q (p-m.d i j)-w j = Q p-w i + (m.height w i j - 2*dot p (m.d i j)) := by
  rw [Q_sub]
  unfold height
  ring

lemma powerCell.less (u : m.powerCell w i p) (h : m.Admissible w) (hp : Q p ≤ 25) : Q p < w i := by
  obtain ⟨j,hj⟩ := m.cover i p hp
  change Q (p-m.d i j) < m.weight j at hj
  linarith only [h.lower j,hj,m.value w i j p,u j]

lemma powerCell.close (u : m.powerCell w i p) (h : m.Admissible w) : Q p < w i := by
  by_cases b : Q p ≤ 25
  · exact u.less h b
  have a : 0 < Q p := by linarith
  have t : 5 < √(Q p) := by nlinarith [Real.sqrt_nonneg (Q p),Real.sq_sqrt a.le]
  have e : Q ((5 / √(Q p)) • p) = 25 := by
    rw [Q_scale,div_pow,Real.sq_sqrt a.le]
    field_simp
    norm_num
  have z := u.scale h (show 0 ≤ 5 / √(Q p) by positivity)
    ((div_le_one (by linarith : 0 < √(Q p))).mpr t.le)
  linarith only [z.less h e.le, e, h.limit i]

lemma Tie.eq (v : m.Tie w i j p) : Q (p-m.d i j)-w j = Q p-w i := by
  rw [m.value w i j p,v,sub_self,add_zero]

lemma Tie.close (v : m.Tie w i j p) (u : m.powerCell w i p) (h : m.Admissible w) :
    Q (m.d i j) < 100 :=
  Q_close ((u.close h).trans ((h.limit i).trans (by norm_num)))
    (by linarith only [h.limit j,u.close h,v.eq])

lemma powerCell.switch (u : m.powerCell w i p) (h : m.Admissible w) (v : m.Tie w i j p) :
    m.powerCell w j (p-m.d i j) := by
  intro k
  by_contra! hh
  have g := m.value w j k (p-m.d i j)
  have a : Q (p-m.d i j) < w j := by linarith only [u.close h,v.eq]
  have b : Q (m.d j k) < 100 :=
    Q_close (by linarith only [a,h.limit j]) (by linarith only [a,g,hh,h.limit k])
  have t := m.value w i k p
  rw [sub_sub p,← m.path i j k (v.close u h) b] at g
  linarith only [v.eq,t,g,u k,hh]

lemma Tie.rev (v : m.Tie w i j p) (u : m.powerCell w i p) (h : m.Admissible w) :
    m.Tie w j i (p-m.d i j) := by
  have t := m.value w j i (p-m.d i j)
  rw [m.rev i j (v.close u h),sub_neg_eq_add,sub_add_cancel] at t
  unfold Tie
  rw [m.rev i j (v.close u h)]
  linarith only [t,v.eq]

lemma Active.rev (v : m.Active w i j) (h : m.Admissible w) : m.Active w j i := by
  obtain ⟨ne,p,a,b⟩ := v
  exact ⟨ne.symm,_,a.switch h b,b.rev a h⟩

lemma Face.distinct (f : m.Face w i j k) : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  have g := f.1
  constructor
  · intro e; simp [e,m.self] at g
  constructor
  · intro e; simp [e,m.self] at g
  intro e; simp [e] at g

lemma Face.edge (f : m.Face w i j k) : m.Active w i j := by
  obtain ⟨p,u,v,_⟩ := f.2
  exact ⟨f.distinct.1,p,u,v⟩

lemma Face.other (f : m.Face w i j k) : m.Active w i k := by
  obtain ⟨p,u,_,v⟩ := f.2
  exact ⟨f.distinct.2.1,p,u,v⟩

lemma Face.ok (f : m.Face w i j k) :
    let q := m.tiePoint w i j k
    m.powerCell w i q ∧ m.Tie w i j q ∧ m.Tie w i k q := by
  obtain ⟨p,u,v,t⟩ := f.2
  have a : p = m.tiePoint w i j k := solve f.1 v t
  exact a ▸ (show m.powerCell w i p ∧ m.Tie w i j p ∧ m.Tie w i k p from ⟨u,v,t⟩)

lemma Face.path (f : m.Face w i j k) (h : m.Admissible w) : m.d j k = m.d i k - m.d i j := by
  obtain ⟨p,u,v,t⟩ := f.2
  have r := v.close u h
  rw [m.path j i k (by rw [m.rev i j r,Q_neg];exact r) (t.close u h),m.rev i j r]
  abel

lemma Face.next (f : m.Face w i j k) (h : m.Admissible w) : m.Face w j k i := by
  obtain ⟨p,u,v,t⟩ := f.2
  constructor
  · rw [f.path h,m.rev i j (v.close u h),cut_cycle]
    exact f.1
  refine ⟨_,u.switch h v,?_,v.rev u h⟩
  have q := m.value w j k (p-m.d i j)
  rw [f.path h,sub_sub_sub_cancel_right] at q
  unfold Tie
  rw [f.path h]
  linarith only [q,t.eq,v.eq]

end Disk123.Power.Frame
