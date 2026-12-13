import Disk123.Fans.Surface
import Disk123.Plane.Coverage

/-!
The general pricing argument applies to either diagram. The auxiliary
FM reduction at the end has three hypotheses, printed in tests/Check.lean.
Disk123.Power.Mesh supplies the unconditional geometric construction for
the power diagram. The sums count faces three times and edges twice.
-/
noncomputable section
open Real Set Finset
namespace Disk123.Table
/-- The two triangulations use different profiles but identical local accounts. -/
structure Pricing where
  f : Letter → Letter → Letter → ℝ → ℝ
  y : Letter → Letter → ℝ → ℝ
  f_symm : ∀ i j k a, f i j k a = f j i k a
  y_symm : ∀ i j a, y i j a = y j i a
  ypos : ∀ i j a, 0 ≤ a → 0 ≤ y i j a

def Pricing.cost (p : Pricing) (t : Cell) :=
  p.f t.i t.j t.k t.a + p.y t.i t.j t.a * t.H

def Pricing.edge (p : Pricing) : Prop :=
  ∀ x y z t : Mark, x.ok → y.ok → z.ok → t.ok →
    Matched x y t → Matched y x z → ∀ h ∈ Ico (0:ℝ) 2,
      x.endPay h + y.endPay h + z.oppPay h + t.oppPay h ≤
      p.f x.t.i x.t.j x.t.k h + p.f x.t.i x.t.j x.t.l h - h / 10000

def fmPricing : Pricing :=
  ⟨fee,eta,fun i j k a => congrFun (fee_symm i j k) a,
    fun i j a => congrFun (eta_symm i j) a,fun _ _ _ h => interpolate_nonneg _ h⟩

namespace Atlas
variable {V : Type} {m : Atlas V} (p : Pricing)

def supply (m : Atlas V) (d : Dart m.n) :=
  p.f (m.i d) (m.w d) (m.w (m.N d)) (m.gap d)

def chargeAt (m : Atlas V) (d : Dart m.n) := p.cost (m.cell d)

lemma supply_rev (d : Dart m.n) :
    m.supply p (m.A d) = p.f (m.i d) (m.w d) (m.w (m.P d)) (m.gap d) := by
  unfold supply
  rw [iA,wA,wNA,same,p.f_symm]

lemma endPay_eq (d : Dart m.n) : (m.mark d).endPay (m.gap d) =
    (m.crown d.1).pay (m.radial d) := rfl

lemma oppPay_eq (d : Dart m.n) : (m.mark (m.F (m.F d))).oppPay (m.gap d) =
    (m.crown (m.F (m.F d)).1).pay (m.diagonal (m.F (m.F d))) := by
  unfold diagonal
  rw [F3]
  rfl

lemma two_heights (d : Dart m.n) : m.supply p d + m.supply p (m.A d) ≤
    m.chargeAt p d + m.chargeAt p (m.A d) := by
  have h : p.y (m.i (m.A d)) (m.w (m.A d)) (m.gap (m.A d)) =
      p.y (m.i d) (m.w d) (m.gap d) := by rw [iA,wA,same,p.y_symm]
  change _ ≤ m.supply p d + p.y (m.i d) (m.w d) (m.gap d)*m.height d +
    (m.supply p (m.A d) + p.y (m.i (m.A d)) (m.w (m.A d)) (m.gap (m.A d))*m.height (m.A d))
  rw [h]
  have a : 0 ≤ p.y (m.i d) (m.w d) (m.gap d) := p.ypos _ _ _ (m.lengths d).1
  linarith only [mul_nonneg a (m.signed d)]

lemma four (h : m.AngleData) (e : p.edge) (d : Dart m.n) :
    (m.mark d).endPay (m.gap d) + (m.mark (m.A d)).endPay (m.gap (m.A d)) +
      (m.mark (m.F (m.F (m.A d)))).oppPay (m.gap (m.A d)) +
      (m.mark (m.F (m.F d))).oppPay (m.gap d) ≤
      m.chargeAt p d + m.chargeAt p (m.A d) - m.gap d/10000 := by
  have y := m.matched (m.A d)
  rw [opposite] at y
  have g := e _ _ _ _ (mark_ok h _) (mark_ok h _) (mark_ok h _) (mark_ok h _)
    (m.matched d) y (m.gap d) (m.lengths d)
  rw [same]
  refine g.trans (sub_le_sub ?_ le_rfl)
  apply le_trans _ (two_heights p d)
  rw [supply_rev,add_comm (m.supply p d)]
  exact le_rfl

variable [Fintype V]

lemma twice {α : Type} [Fintype α] (f : Equiv.Perm α) (p : α → ℝ) :
    (∑ d, p (f (f d))) = ∑ d, p d :=
  Equiv.sum_comp (f.trans f) p

lemma edge_sum (h : m.AngleData) (e : p.edge) :
    (∑ d, m.spent d) + (∑ d, m.gap d) / 20000 ≤ ∑ d, m.chargeAt p d := by
  let x := fun d : Dart m.n => (m.crown d.1).pay (m.radial d)
  let y := fun d : Dart m.n => (m.crown d.1).pay (m.diagonal d)
  have g := sum_le_sum (s:=univ) (fun d _ => four p h e d)
  simp only [endPay_eq,oppPay_eq,sum_add_distrib,sum_sub_distrib,← sum_div] at g
  have u := Equiv.sum_comp m.A x
  have w := (Equiv.sum_comp m.A (fun d => y (m.F (m.F d)))).trans (twice m.F y)
  have r := twice m.F y
  have p := Equiv.sum_comp m.A (m.chargeAt p)
  unfold spent
  rw [sum_add_distrib]
  linarith only [g,u,w,r,p]

lemma vertex_sum (h : m.AngleData) :
    0 ≤ (∑ d, (m.cell d).split) + ∑ d, m.spent d := by
  have q := sum_nonneg (s:=univ) (fun v _ => vertex_bound h v)
  have g (v : V) : (m.crown v).balance =
      ∑ z, ((m.cell ⟨v,z⟩).split + W (m.mark ⟨v,z⟩).t) := rfl
  simp only [g,sum_add_distrib] at q
  have u := m.transfer_zero
  rw [Fintype.sum_sigma] at u
  rw [Fintype.sum_sigma,Fintype.sum_sigma (fun d => m.spent d)]
  linarith only [q,u]

lemma sectors (h : m.AngleData) :
    (∑ d, (m.cell d).sector) = π * ∑ v, (R (m.letter v))^2 := by
  rw [Fintype.sum_sigma,Finset.mul_sum]
  apply sum_congr rfl
  intro v _
  change (∑ z, (R (m.letter v))^2 * (m.cell ⟨v,z⟩).angle / 2) = _
  rw [← sum_div,← Finset.mul_sum,h.full]
  ring

lemma sum_face_total (m : Atlas V) (p : Cell → ℝ) :
    (∑ d, (m.cell d).total p) = 3 * ∑ d, p (m.cell d) := by
  simp only [Cell.total,← cell_turn,sum_add_distrib]
  linarith only [Equiv.sum_comp m.F (fun d => p (m.cell d)),twice m.F (fun d => p (m.cell d))]

theorem by_pricing (h : m.AngleData)
    (t : ∀ d, (m.cell d).start + (m.cell d).total p.cost ≤
      optimum*(m.cell d).A - (m.cell d).total Cell.sector) (e : p.edge) :
    π * (∑ v, (R (m.letter v))^2) + (∑ d, (m.cell d).irregular)/30000 +
    (∑ d, m.gap d)/20000 ≤ optimum * ((∑ d, (m.cell d).A)/3) := by
  have a (d : Dart m.n) : (m.cell d).total Cell.sector + (m.cell d).total Cell.split +
      (m.cell d).total p.cost + (m.cell d).irregular/10000 ≤ optimum * (m.cell d).A := by
    linarith only [t d,(m.cell d).parts]
  have q := sum_le_sum (s:=univ) (fun d _ => a d)
  simp only [sum_add_distrib,sum_face_total,← sum_div,← Finset.mul_sum,sectors h] at q
  have w := edge_sum p h e
  unfold chargeAt at w
  linarith only [q,w,vertex_sum h]

theorem stability (h : m.Realized) (t : TriangleLaw) (e : EdgeLaw) :
    π * (∑ v, (R (m.letter v))^2) + (∑ d, (m.cell d).irregular)/30000 +
    (∑ d, m.gap d)/20000 ≤ optimum * ((∑ d, (m.cell d).A)/3) :=
  by_pricing fmPricing (h.angles t) (fun d => (t _ (m.gaps d) (h.supp d)).2) e

lemma area_bound (h : m.Realized) (t : TriangleLaw) (e : EdgeLaw) :
    π * (∑ v, (R (m.letter v))^2) ≤ optimum * ((∑ d, (m.cell d).A)/3) := by
  have g := sum_nonneg (s:=univ) (fun d => fun _ => (m.lengths d).1)
  have b : 0 ≤ ∑ d, (m.cell d).irregular := by
    apply sum_nonneg
    intro d _
    unfold Cell.irregular other
    split <;> norm_num
  linarith only [g,b,stability h t e]

end Atlas

/-- Existence of the FM combinatorial data. This contains no area inequality,
    transfer constraint, or numerical profile. -/
def HasFM : Prop :=
  ∀ L : ℝ, 40 < L → ∀ s : Finset Disk, Periodic L s → Saturated L s →
    ∃ m : Atlas s, m.Realized ∧ (∀ v, R (m.letter v) = v.val.r) ∧
      (∑ d, (m.cell d).A) = 3*L^2

theorem torus_upper (geom : HasFM) (t : TriangleLaw) (e : EdgeLaw) : SaturatedUpper := by
  intro L hL s p hp
  obtain ⟨m,valid,rad,area⟩ := geom L hL s p hp
  have h := Atlas.area_bound valid t e
  simp only [rad,area,Finset.sum_coe_sort s (fun a : Disk => a.r^2)] at h
  unfold weight
  linarith only [h]

theorem maximum (geom : HasFM) (t : TriangleLaw) (e : EdgeLaw) :
    IsGreatest {δ | ∃ P : Set Disk, IsPacking P ∧ density P = δ} (7 * π / 24) :=
  (torus_upper geom t e).maximum

end Disk123.Table
