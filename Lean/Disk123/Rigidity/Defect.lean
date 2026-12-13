import Disk123.Rigidity.Contact
import Disk123.Stability.Ratio
import Disk123.Rigidity.Copies

/-!
Charge every extra vertex to its incoming darts. Consequently an
asymptotically optimal sequence has few vertices with a long incident
edge, an exceptional face, or a neighbour added during saturation.
-/
noncomputable section
open Real Finset MeasureTheory Disk123.Table
open scoped Classical
namespace Disk123.Rigidity

variable {V : Type} {m : Atlas V}

def burden (m : Atlas V) (f : V → ℝ) (v : V) :=
  Ratio.vertexDefect m v + ∑ z, f (m.A ⟨v,z⟩).1

lemma burden_pos {f : V → ℝ} (pos : ∀ i, 0 ≤ f i) (v : V) :
    0 ≤ burden m f v := add_nonneg (Ratio.vertexDefect_nonneg m v)
      (sum_nonneg fun _ _ => pos _)

lemma light {f : V → ℝ} (pos : ∀ i, 0 ≤ f i) {v : V} {ε : ℝ}
    (g : burden m f v < ε) (z : Fin (m.n v)) :
    Ratio.faceDefect (m.cell ⟨v,z⟩) < ε ∧ f (m.A ⟨v,z⟩).1 < ε := by
  have a := single_le_sum (f:=fun z => Ratio.faceDefect (m.cell ⟨v,z⟩))
    (fun _ _ => Ratio.faceDefect_nonneg (m.gaps _)) (mem_univ z)
  have b := single_le_sum (f:=fun z => f (m.A ⟨v,z⟩).1)
    (fun _ _ => pos _) (mem_univ z)
  have u := sum_nonneg (s:=univ) (f:=fun z => f (m.A ⟨v,z⟩).1) (fun _ _ => pos _)
  have t := Ratio.vertexDefect_nonneg m v
  unfold burden Ratio.vertexDefect at g
  unfold Ratio.vertexDefect at t
  constructor <;> linarith only [g,a,b,u,t]

lemma congestion [Fintype V] (h : m.AngleData) {f : V → ℝ} (p : ∀ i, 0 ≤ f i) :
    (∑ v, burden m f v) ≤ (∑ v, Ratio.vertexDefect m v) + 25*∑ v, f v := by
  unfold burden
  rw [sum_add_distrib,← Fintype.sum_sigma (fun d => f (m.A d).1),
    Equiv.sum_comp m.A (fun d => f d.1),Fintype.sum_sigma (fun d => f d.1),Finset.mul_sum]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro i _
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Ratio.degree m h i) (p i)

variable {P : Set Disk}
structure Patch (P : Set Disk) where
  pack : IsPacking P
  L : ℝ
  large : 40 < L
  s : Finset Disk
  sub : Ratio.block pack 0 L ⊆ s
  per : Periodic (L+12) s
  full : Saturated (L+12) s

namespace Patch
variable (p : Patch P)

abbrev chart := Power.chart (by linarith [p.large]) p.per p.full

def extra (a : p.s) : ℝ := if a.val ∈ Ratio.block p.pack 0 p.L then 0 else 1
lemma nonneg (a : p.s) : 0 ≤ p.extra a := by unfold extra;split <;> norm_num

lemma count_extra : (∑ a, p.extra a) ≤ weight p.s - weight (Ratio.block p.pack 0 p.L) := by
  let u := Ratio.block p.pack 0 p.L
  have d := sum_sdiff (f:=fun a => a.r^2) p.sub
  have e : (∑ a, p.extra a) = ∑ _ ∈ p.s \ u, (1:ℝ) := by
    change (∑ a : p.s, if a.val ∈ u then (0:ℝ) else 1) = _
    rw [Finset.sum_coe_sort p.s (fun a : Disk => if a ∈ u then (0:ℝ) else 1)]
    rw [show p.s \ u = p.s.filter (fun a => a ∉ u) by ext; simp]
    simp only [sum_filter,ite_not]
  rw [e,weight,weight,← mul_sub,← d,add_sub_cancel_right,Finset.mul_sum]
  apply sum_le_sum
  intro a ha
  have g := radius_ge (p.per.inside a (mem_sdiff.mp ha).1).1
  exact one_le_mul_of_one_le_of_one_le (by linarith [pi_gt_d2]) (one_le_pow₀ g)

variable {p} {w : p.s → ℝ} (h : p.chart.Regular w)
include h

theorem loss (l : Power.LongArea) (e : Power.EdgeLaw) :
    (∑ v, burden h.atlas p.extra v) ≤
      60000000*(optimum*(p.L+12)^2 - volume.real (square 0 p.L ∩ covered P)) := by
  have gen : Power.Generated h.atlas := ⟨h.valid_cell,h.angle_sum⟩
  have s := Power.stability l e gen
  have b := congestion (m:=h.atlas) ⟨fun d =>
    Power.angle_lower _ (h.atlas.gaps d) (h.valid_cell d).1,h.angle_sum⟩ p.nonneg
  rw [Ratio.totals] at b
  have c := p.chart.area_bound h
  have a := mul_le_mul_of_nonneg_left c (by unfold optimum; positivity : 0 ≤ optimum)
  have j : π * ∑ v, (R (h.atlas.letter v))^2 = weight p.s := by
    simp only [h.radii,weight]
    exact congrArg (π * ·) (Finset.sum_coe_sort p.s (fun a => a.r^2))
  rw [j] at s
  have g := sum_nonneg (s:=univ) (fun d _ => Ratio.irpos (h.atlas.cell d))
  have t := sum_nonneg (s:=univ) (fun v _ => p.nonneg v)
  linarith only [g,b,a,s,t,p.count_extra,Ratio.capture p.pack 0 p.L]

end Patch
end Disk123.Rigidity
