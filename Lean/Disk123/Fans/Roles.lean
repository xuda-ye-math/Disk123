import Disk123.Fans.Profile
import Disk123.Fans.Tail
import Disk123.Fans.Zero

/-!
Compatibility of the two endpoint and two opposite fans. All four words are
read counterclockwise. Therefore the second ending and one of the opposite
roles are reversed relative to the table in the paper.
-/
noncomputable section
open Real Set Finset
namespace Disk123.Table

/-- Adjacent-edge angular decrease response ρ⁻_{ij;k}(h). -/
def rhoMinus (i j k : Letter) (h : ℝ) :=
  loss (R i+R j) (R j+R k) (R i+R k) (R i+R j+h) (angleFloor (R i) (R j) (R k))

/-- Adjacent-edge angular increase response ρ⁺_{ij;k}(h). -/
def rhoPlus (i j k : Letter) (h : ℝ) :=
  surplus (R i+R j) (R j+R k) (R i+R k) (R i+R j+h)

/-- Opposite-edge angular increase response ϑ_{jk;i}(h) (central vertex `i` first). -/
def vartheta (i j k : Letter) (h : ℝ) :=
  max 0 (opposite (R i+R j) (R j+R k) (R i+R k) (R j+R k+h)
    (π - angleFloor (R j) (R k) (R i) - angleFloor (R k) (R i) (R j)))

lemma rhoPlus_nonneg (i j k : Letter) {h : ℝ} (hh : 0 ≤ h) : 0 ≤ rhoPlus i j k h := by
  have t := disks_box (size i) (size j) (size k) (a:=0) (b:=0) (c:=0)
    (by norm_num) (by norm_num) (by norm_num)
  exact surplus_nonneg t.tight (le_add_of_nonneg_right hh)

lemma Cell.angles (t : Cell) (g : t.gaps)
    (h₀ : t.lower ≤ t.angle) (h₁ : t.turn.lower ≤ t.turn.angle)
    (h₂ : t.turn.turn.lower ≤ t.turn.turn.angle) :
    θ t.i t.j t.k - t.angle ≤ rhoMinus t.i t.j t.k t.a + rhoMinus t.i t.k t.j t.c ∧
    t.angle - θ t.i t.j t.k ≤
      vartheta t.i t.j t.k t.b + rhoPlus t.i t.j t.k t.a + rhoPlus t.i t.k t.j t.c := by
  let x := t.side
  let y := t.turn.side
  let z := t.turn.turn.side
  have ht : Tri x y z := by
    have e := disks_box (size t.i) (size t.j) (size t.k) g.1 g.2.1 g.2.2
    have u := e.tri _ ⟨e.hx,le_rfl⟩ _ ⟨e.hy,le_rfl⟩ _ ⟨e.hz,le_rfl⟩
    unfold x y z side
    rw [edgeLen_swap t.turn.turn.i t.turn.turn.j]
    exact u
  have s : t.angle + t.turn.angle + t.turn.turn.angle = π := by
    unfold angle
    simp only [turn_three]
    rw [ang_rev t.turn.side t.turn.turn.side t.side,ang_rev t.turn.turn.side t.side t.turn.side]
    linarith only [ht.angle_sum]
  have hc : t.angle ∈ Icc t.lower (π - t.turn.lower - t.turn.turn.lower) :=
    ⟨h₀,by linarith only [s,h₁,h₂]⟩
  have H : t.angle = ang (R t.i+R t.j+t.a) (R t.j+R t.k+t.b) (R t.i+R t.k+t.c) := by
    unfold angle side
    rw [edgeLen_swap t.turn.turn.i t.turn.turn.j]
    rfl
  rw [H] at hc ⊢
  have p := angular_bounds (size t.i) (size t.j) (size t.k) g.1 g.2.1 g.2.2 hc
  unfold rhoMinus rhoPlus
  rw [add_comm (R t.k) (R t.j)]
  rw [show angleFloor (R t.i) (R t.k) (R t.j) = angleFloor (R t.i) (R t.j) (R t.k) by
    unfold angleFloor; rw [mul_comm (R t.k) (R t.j)]]
  exact ⟨p.1,p.2.trans (add_le_add (add_le_add (le_max_right _ _) le_rfl) le_rfl)⟩

namespace Crown
variable {Z : Type} [Fintype Z] (c : Crown Z)

def radial (z : Z) (h : ℝ) :=
  let t := c.patch z
  if c.defect < 0 then rhoMinus t.i t.j t.k h + rhoMinus t.i t.j t.l h
  else rhoPlus t.i t.j t.k h + rhoPlus t.i t.j t.l h

def diagonal (z : Z) (h : ℝ) :=
  if c.defect < 0 then 0 else vartheta c.i (c.w z) (c.w (c.next z)) h

def pay (g : ℝ) :=
  if c.i.val ≠ 0 ∧ c.defect < -threshold c.i then β c.i * (1 + 2*π/threshold c.i) * g
  else payment c.balance c.defect g

lemma pay_lower {g : ℝ} (hg : 0 ≤ g) : payment c.balance c.defect g ≤ c.pay g := by
  unfold pay
  split
  next h => exact c.tail_demand h.1 h.2 hg
  next => exact le_rfl

lemma radial_nonneg (z : Z) {h : ℝ} (hh : 0 ≤ h) : 0 ≤ c.radial z h := by
  unfold radial
  dsimp only
  split
  · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
  · exact add_nonneg (rhoPlus_nonneg _ _ _ hh) (rhoPlus_nonneg _ _ _ hh)

lemma diagonal_nonneg (z : Z) (h : ℝ) : 0 ≤ c.diagonal z h := by
  unfold diagonal
  split
  · exact le_rfl
  · exact le_max_left _ _

def floorAt (z : Z) := angleFloor (R c.i) (R (c.w z)) (R (c.w (c.next z)))
def feasible : Prop := (∑ z, c.floorAt z) ≤ 2*π

lemma degree (h : c.feasible) : Fintype.card Z ≤ 25 := by
  have h₀ (i j k : Letter) : 1/4 ≤ angleFloor (R i) (R j) (R k) := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [angleFloor,pairRow,R]
  have b : (∑ _ : Z, (1:ℝ)/4) ≤ 2*π :=
    (sum_le_sum (s:=univ) (fun z _ => h₀ c.i (c.w z) (c.w (c.next z)))).trans h
  simp only [sum_const,card_univ,nsmul_eq_mul] at b
  exact Nat.le_of_lt_succ (by exact_mod_cast
    (show (Fintype.card Z:ℝ) < 26 by linarith only [b,pi_lt_d2]))

end Crown

structure Mark where
  n : ℕ
  c : Crown (Fin n)
  z : Fin n

namespace Mark
variable (m : Mark)

def ok : Prop := 3 ≤ m.n ∧ m.c.next = finRotate m.n ∧ m.c.feasible
def t := m.c.patch m.z
def A := (m.c.w (m.c.next.symm (m.c.next.symm (m.c.next.symm m.z))),
  m.c.u (m.c.next.symm (m.c.next.symm m.z)))
def B := (m.c.w (m.c.next (m.c.next (m.c.next m.z))),m.c.u (m.c.next m.z))
def X := (m.c.u (m.c.next.symm m.z),m.c.w (m.c.next.symm (m.c.next.symm m.z)))
def Y := (m.c.u (m.c.next m.z),m.c.w (m.c.next (m.c.next (m.c.next m.z))))
def endPay (h : ℝ) := m.c.pay (m.c.radial m.z h)
def oppPay (h : ℝ) := m.c.pay (m.c.diagonal m.z h)

end Mark

/-- In the face left of i→j the third vertex l reads i,j in this order. -/
structure Matched (x y t : Mark) : Prop where
  reverse : y.t = x.t.rev.side
  center : t.t.i = x.t.l
  first : t.t.j = x.t.i
  second : t.t.l = x.t.j
  before : t.t.k = x.t.b
  after : t.t.b = x.t.d
  outer : t.t.d = x.t.k
  left : t.X = x.B
  right : t.Y = y.A

/-- Remaining word test. This contains no triangulation or point coordinates. -/
def EdgeLaw : Prop :=
  ∀ x y z t : Mark, x.ok → y.ok → z.ok → t.ok →
    Matched x y t → Matched y x z → ∀ h ∈ Ico (0:ℝ) 2,
      x.endPay h + y.endPay h + z.oppPay h + t.oppPay h ≤
      fee x.t.i x.t.j x.t.k h + fee x.t.i x.t.j x.t.l h - h / 10000

end Disk123.Table
