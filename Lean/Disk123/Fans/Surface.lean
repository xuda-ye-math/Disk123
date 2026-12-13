import Disk123.Fans.Atlas

/-! From one triangle to the two types of charges around a vertex. -/
noncomputable section
open Real Set Finset
namespace Disk123.Table.Atlas

variable {V : Type} (m : Atlas V)

def cell (d : Dart m.n) : Cell :=
  ⟨m.i d,m.w d,m.w (m.N d),m.gap d,m.gap (m.F d),m.gap (m.F (m.F d)),
   m.height d,m.height (m.F d),m.height (m.F (m.F d))⟩

lemma cell_turn (d : Dart m.n) : m.cell (m.F d) = (m.cell d).turn := by
  have h₁ : m.i (m.F d) = m.w d := rfl
  have h₂ : m.w (m.F d) = m.w (m.N d) := m.wPA d
  have h₃ : m.w (m.N (m.F d)) = m.i d := by rw [F_eq,NP,wA]
  unfold cell
  rw [h₁,h₂,h₃,F3]
  rfl

lemma gaps (d : Dart m.n) : (m.cell d).gaps :=
  ⟨m.lengths d,m.lengths _,m.lengths _⟩

def radial (d : Dart m.n) := (m.crown d.1).radial d.2 (m.gap d)
def diagonal (d : Dart m.n) := (m.crown d.1).diagonal d.2 (m.gap (m.F d))
def spent (d : Dart m.n) :=
  (m.crown d.1).pay (m.radial d) + (m.crown d.1).pay (m.diagonal d)
def diff (d : Dart m.n) :=
  let c := m.crown d.1
  if c.defect < 0 then c.angle d.2 - (m.cell d).angle else (m.cell d).angle - c.angle d.2
def effect (d : Dart m.n) (q : Letter) :=
  if (m.crown d.1).defect < 0 then rhoMinus (m.i d) (m.w d) q (m.gap d)
  else rhoPlus (m.i d) (m.w d) q (m.gap d)

def left (d : Dart m.n) := m.effect d (m.w (m.N d))
def right (d : Dart m.n) := m.effect d (m.w (m.P d))

lemma radial_eq (d : Dart m.n) : m.radial d = m.right d + m.left d := by
  change (if (m.crown d.1).defect < 0 then
    rhoMinus (m.i d) (m.w d) (m.w (m.P d)) (m.gap d) +
    rhoMinus (m.i d) (m.w d) (m.w (m.N d)) (m.gap d)
    else rhoPlus (m.i d) (m.w d) (m.w (m.P d)) (m.gap d) +
    rhoPlus (m.i d) (m.w d) (m.w (m.N d)) (m.gap d)) = _
  unfold right left effect
  split <;> rfl

structure Realized : Prop where
  supp : ∀ d, (m.cell d).supported
  full : ∀ v, (∑ z, (m.cell ⟨v,z⟩).angle) = 2*π

structure AngleData : Prop where
  lower : ∀ d, (m.cell d).lower ≤ (m.cell d).angle
  full : ∀ v, (∑ z, (m.cell ⟨v,z⟩).angle) = 2*π

variable {m}

lemma Realized.angles (h : m.Realized) (t : TriangleLaw) : m.AngleData :=
  ⟨fun d => (t _ (m.gaps d) (h.supp d)).1,h.full⟩

lemma mark_ok (h : m.AngleData) (d : Dart m.n) : (m.mark d).ok := by
  refine ⟨m.enough _,rfl,?_⟩
  exact (sum_le_sum (s:=univ) (fun z _ => h.lower ⟨d.1,z⟩)).trans (h.full d.1).le

lemma diff_le (h : m.AngleData) (d : Dart m.n) :
    m.diff d ≤ m.left d + m.right (m.N d) + m.diagonal d := by
  have a := h.lower d
  have b := h.lower (m.F d)
  have c := h.lower (m.F (m.F d))
  simp only [cell_turn] at b c
  have p := (m.cell d).angles (m.gaps d) a b c
  have hc : (m.cell d).c = m.gap (m.N d) := by
    change m.gap (m.F (m.F d)) = _
    rw [F2,same]
  rw [hc] at p
  unfold diff left right effect diagonal
  dsimp only
  rw [iN,PN,show (m.N d).1 = d.1 by rfl]
  change (if (m.crown d.1).defect < 0 then θ (m.cell d).i (m.cell d).j (m.cell d).k -
      (m.cell d).angle else (m.cell d).angle - θ (m.cell d).i (m.cell d).j (m.cell d).k) ≤
    _ + _ + (if (m.crown d.1).defect < 0 then 0 else
      vartheta (m.cell d).i (m.cell d).j (m.cell d).k (m.cell d).b)
  by_cases hd : (m.crown d.1).defect < 0
  · simp only [hd,ite_true,add_zero]
    exact p.1
  · simp only [hd,ite_false]
    exact p.2.trans_eq (by rw [add_assoc,add_comm]; rfl)

lemma vertex_gap (h : m.AngleData) (v : V) :
    |(m.crown v).defect| ≤ (∑ z, m.radial ⟨v,z⟩) + ∑ z, m.diagonal ⟨v,z⟩ := by
  have e : (∑ z, m.diff ⟨v,z⟩) = |(m.crown v).defect| := by
    by_cases hd : (m.crown v).defect < 0
    · simp only [diff,hd,ite_true,sum_sub_distrib,h.full,abs_of_neg hd]
      rw [Crown.defect,neg_sub]
    · simp only [diff,hd,ite_false,sum_sub_distrib,h.full,abs_of_nonneg (le_of_not_gt hd)]
      rfl
  have s := sum_le_sum (s:=univ) (fun z _ => diff_le h ⟨v,z⟩)
  have r : (∑ z, m.right (m.N ⟨v,z⟩)) = ∑ z, m.right ⟨v,z⟩ :=
    Equiv.sum_comp (finRotate (m.n v)) (fun z => m.right ⟨v,z⟩)
  simp only [sum_add_distrib,r,e] at s
  simp only [radial_eq,sum_add_distrib]
  linarith only [s]

lemma vertex_bound (h : m.AngleData) (v : V) :
    0 ≤ (m.crown v).balance + ∑ z, m.spent ⟨v,z⟩ := by
  let g : Fin (m.n v) ⊕ Fin (m.n v) → ℝ :=
    Sum.elim (fun z => m.radial ⟨v,z⟩) (fun z => m.diagonal ⟨v,z⟩)
  have hg (x) : 0 ≤ g x := by
    cases x with
    | inl z => exact (m.crown v).radial_nonneg z (m.lengths ⟨v,z⟩).1
    | inr z => exact (m.crown v).diagonal_nonneg z _
  have hd : |(m.crown v).defect| ≤ ∑ x, g x := by
    rw [Fintype.sum_sum_type]
    exact vertex_gap h v
  have s := cover _ _ g hg hd (m.crown v).zero_balance
  have a := sum_le_sum (s:=univ) (fun z _ => (m.crown v).pay_lower (hg z))
  have u := s.trans (add_le_add le_rfl a)
  rw [Fintype.sum_sum_type] at u
  unfold spent
  rw [sum_add_distrib]
  exact u

end Disk123.Table.Atlas
