import Disk123.Power.Budget
import Disk123.Power.Mesh

/-!
A two-premise maximum theorem. Both premises are local numerical checks
with fixed tables, one on a single triangle and the other on four words.
There is no premise about a planar packing, a mesh or a density bound.
-/
noncomputable section
open Real Set Finset Disk123.Table
namespace Disk123.Power

def LongArea : Prop :=
  ∀ t : Cell, t.gaps → valid t → (3/5 < t.a ∨ 3/5 < t.b ∨ 3/5 < t.c) →
    t.start + t.total pricing.cost ≤ optimum*t.A - t.total Cell.sector

def EdgeLaw : Prop :=
  ∀ x y z t : Mark, x.ok → y.ok → z.ok → t.ok →
    Matched x y t → Matched y x z → ∀ h ∈ Ico (0:ℝ) 2,
      x.endPay h + y.endPay h + z.oppPay h + t.oppPay h ≤
      pricing.f x.t.i x.t.j x.t.k h + pricing.f x.t.i x.t.j x.t.l h - h / 10000

theorem cost (t : LongArea) (c : Cell) (g : c.gaps) (h : valid c) :
    c.start + c.total pricing.cost ≤ optimum*c.A - c.total Cell.sector := by
  by_cases q : 3/5 < c.a ∨ 3/5 < c.b ∨ 3/5 < c.c
  · exact t c g h q
  push Not at q
  exact short_cost c ⟨g.1.1,q.1⟩ ⟨g.2.1.1,q.2.1⟩ ⟨g.2.2.1,q.2.2⟩

variable {V : Type} [Fintype V] {m : Atlas V}

theorem stability (t : LongArea) (e : EdgeLaw) (h : Generated m) :
    π * (∑ v, (R (m.letter v))^2) + (∑ d, (m.cell d).irregular)/30000 +
    (∑ d, m.gap d)/20000 ≤ optimum * ((∑ d, (m.cell d).A)/3) :=
  Atlas.by_pricing pricing
    ⟨fun d => angle_lower (m.cell d) (m.gaps d) (h.supported d).1,h.full⟩
    (fun d => cost t (m.cell d) (m.gaps d) (h.supported d)) e

theorem bound (t : LongArea) (e : EdgeLaw) : SaturatedUpper := by
  intro L hL s ok full
  obtain ⟨m,h,r,area⟩ := triangulate hL ok full
  have p := stability t e h
  simp only [r,Finset.sum_coe_sort s (fun a : Disk => a.r^2)] at p
  have g := sum_nonneg (s:=univ) (fun d => fun _ => (m.lengths d).1)
  have b : 0 ≤ ∑ d, (m.cell d).irregular := by
    apply sum_nonneg
    intro d _
    unfold Cell.irregular other
    split <;> norm_num
  have u := mul_le_mul_of_nonneg_left area (show 0 ≤ optimum by unfold optimum; positivity)
  unfold weight
  linarith only [p,u,g,b]

theorem maximum (t : LongArea) (e : EdgeLaw) :
    IsGreatest {δ | ∃ P : Set Disk, IsPacking P ∧ density P = δ} (7 * π / 24) :=
  (bound t e).maximum

end Disk123.Power
