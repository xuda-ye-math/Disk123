import Certified.Periodic
import Certified.Windows
import Certified.Binary

/-! Sharp upper density for the three permitted radii.
The dependency graph intentionally excludes the Computed library. -/
open Real Set Filter Topology
namespace Disk123.Certified

/-- The disk-packing problem stated using only mathlib definitions.
The Euclidean plane is ℂ. No periodicity, density limit, or relative
frequencies of the three radii are assumed. -/
theorem euclidean :
    IsGreatest {δ : ℝ | ∃ P : Set (ℂ × ℝ),
      (∀ d ∈ P, d.2 ∈ ({1,2,3} : Set ℝ)) ∧
      P.PairwiseDisjoint (fun d => interior (Metric.closedBall d.1 d.2)) ∧
      limsup (fun R : ℝ => MeasureTheory.volume.real
        (Metric.closedBall (0:ℂ) R ∩ (⋃ d ∈ P, Metric.closedBall d.1 d.2)) /
        (π*R^2)) atTop = δ} (7*π/24) :=
  Plain.euclidean (Power.bound long_area edge_law) Rows.seam

/-- Even all three sizes, disjoint closed disks, and a genuine
density limit in every moving round window can be required together. -/
theorem strict_limit :
    IsGreatest {δ : ℝ | ∃ P : Set (ℂ × ℝ),
      Prod.snd '' P = ({1,2,3} : Set ℝ) ∧
      P.PairwiseDisjoint (fun d => Metric.closedBall d.1 d.2) ∧
      ∀ loc : ℝ → ℂ, Tendsto (fun R : ℝ => MeasureTheory.volume.real
        (Metric.closedBall (loc R) R ∩ (⋃ d ∈ P, Metric.closedBall d.1 d.2)) / (π*R^2))
        atTop (𝓝 δ)} (7*π/24) :=
  Plain.strict_limit (Power.bound long_area edge_law) Rows.seam

/-! ## Square and round windows -/

theorem maximum :
    IsGreatest {δ | ∃ P : Set Disk, IsPacking P ∧ density P = δ} (7*π/24) :=
  Power.maximum long_area edge_law

theorem upper {P : Set Disk} (p : IsPacking P) : density P ≤ 7*π/24 :=
  maximum.2 (show density P ∈ {δ | ∃ F : Set Disk, IsPacking F ∧ density F = δ}
    from ⟨P,p,rfl⟩)

theorem stability {V : Type} [Fintype V] {m : Table.Atlas V} (h : Power.Generated m) :
    π * (∑ v, (Table.R (m.letter v))^2) + (∑ d, (m.cell d).irregular)/30000 +
    (∑ d, m.gap d)/20000 ≤ optimum * ((∑ d, (m.cell d).A)/3) :=
  Power.stability long_area edge_law h

theorem window {P : Set Disk} (p : IsPacking P) (c : ℂ) {L : ℝ} (h : 40 < L) :
    MeasureTheory.volume.real (square c L ∩ covered P) ≤ 7*π/24*(L+12)^2 :=
  (Power.bound long_area edge_law).window p c h

theorem moving {P : Set Disk} (p : IsPacking P) (loc : ℝ → ℂ) :
    Filter.limsup (fun L => fraction P (loc L) L) Filter.atTop ≤ 7*π/24 :=
  (Power.bound long_area edge_law).plane p loc

theorem round (loc : ℝ → ℂ) :
    IsGreatest {δ | ∃ P : Set Disk, IsPacking P ∧
      Filter.limsup (fun r => roundFraction P (loc r) r) Filter.atTop = δ} (7*π/24) :=
  (Power.bound long_area edge_law).round_maximum Rows.seam loc

/-! ## Frequencies and the structure forced by equality -/

theorem frequencies {ι : Type*} {F : Filter ι} (P : ι → Set Disk) (c : ι → ℂ) (L : ι → ℝ)
    (g : ∀ n, IsPacking (P n)) (large : Tendsto L F atTop)
    (dense : Tendsto (fun n => fraction (P n) (c n) (L n)) F (𝓝 (7*π/24)))
    {r : ℝ} (hr : radius r) :
    Tendsto (fun n => (centerCount (P n) (c n) (L n) r:ℝ)/(L n)^2) F (𝓝 (1/48)) :=
  Ratio.frequencies long_area edge_law P c L g large dense hr

theorem perfect {P : Set Disk} (g : IsPacking P) (per : (areas P).Nonempty)
    (d : density P = 7*π/24) : Rigidity.Perfect P :=
  Rigidity.perfect long_area edge_law g per d

theorem classification {P : Set Disk} (g : IsPacking P) (per : (areas P).Nonempty)
    (d : density P = 7*π/24) : ∃ (f : Motion) (u : Rows), P = f.on u.pattern :=
  Rigidity.classification long_area edge_law g per d

theorem periodic_iff {P : Set Disk} (per : (areas P).Nonempty) :
    IsPacking P ∧ density P = 7*π/24 ↔ ∃ (f : Motion) (u : Rows), P = f.on u.pattern :=
  Rigidity.periodic_iff long_area edge_law per

/-! ## Defects in a square, with arbitrary choices at each size -/

theorem bounds {P : Set Disk} {g : IsPacking P} {L : ℝ} (t : Trim.Record g L) :
    π*t.b + (t.M+t.Gamma)/10000 - 24*L ≤
        optimum*L^2 - MeasureTheory.volume.real (square 0 L ∩ covered P) ∧
    optimum*L^2 - MeasureTheory.volume.real (square 0 L ∩ covered P) ≤
        π*t.b + 6000000*(t.M+t.Gamma) :=
  t.bounds long_area edge_law

theorem criterion {P : Set Disk} {g : IsPacking P} (c : Trim.Choices g) :
    density P = 7*π/24 ↔ liminf (Trim.score c) atTop = 0 :=
  Trim.criterion long_area edge_law c

theorem along {P : Set Disk} {g : IsPacking P} (c : Trim.Choices g)
    {ι : Type*} {F : Filter ι} {L : ι → ℝ} (large : Tendsto L F atTop) :
    Tendsto (fun n => fraction P 0 (L n)) F (𝓝 (7*π/24)) ↔
    Tendsto (fun n => Trim.score c (L n)) F (𝓝 0) :=
  Trim.along long_area edge_law c large

/-! ## Conventions on contact and period areas -/

theorem interior_maximum :
    IsGreatest {δ | ∃ P : Set Disk, (∀ a ∈ P, radius a.r) ∧
      P.PairwiseDisjoint (fun a => interior (diskSet a)) ∧ density P = δ} (7*π/24) := by
  simpa only [isPacking_iff,and_assoc] using maximum

theorem separated_maximum :
    IsGreatest {δ | ∃ P : Set Disk, Separated P ∧ density P = δ} (7*π/24) :=
  Spread.maximum long_area edge_law

theorem separated_periodic_lt {P : Set Disk} (p : Separated P) (per : (areas P).Nonempty) :
    density P < 7*π/24 :=
  Spread.periodic_lt long_area edge_law p per

theorem area_list {P : Set Disk} (g : IsPacking P) (d : density P = 7*π/24)
    (per : (areas P).Nonempty) :
    ∃ (f : Motion) (u : Rows), P = f.on u.pattern ∧
      ∀ A, A ∈ areas P ↔ ∃ p : ℤ, 0 < p ∧ u.IsPeriod p ∧ A = 48*(p:ℝ) :=
  Rigidity.area_list long_area edge_law g d per

theorem least_spectrum (A : ℝ) :
    (∃ P, IsPacking P ∧ density P = 7*π/24 ∧ IsLeast (areas P) A) ↔
      ∃ p : ℤ, 0 < p ∧ A = 48*(p:ℝ) :=
  Rigidity.least_spectrum long_area edge_law A

end Disk123.Certified
