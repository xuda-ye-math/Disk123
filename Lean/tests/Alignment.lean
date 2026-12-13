import Certified

/-!
Expanded statements for comparison with Pseudo-Proofs. The examples deliberately
spell out window sets, normalization factors, signs, and quantifier order.
They are consumers of the published theorems.
-/
open Real MeasureTheory Metric Filter Topology Disk123
open scoped Classical

example {P : Set Disk} (g : IsPacking P) (c : ℂ) {L : ℝ} (h : 40 < L) :
    volume.real ({z : ℂ | c.re ≤ z.re ∧ z.re ≤ c.re+L ∧ c.im ≤ z.im ∧ z.im ≤ c.im+L}
      ∩ (⋃ d ∈ P, closedBall (center d) d.r)) ≤ 7*π/24*L^2 + 24*L :=
  Certified.window_sharp g c h

example {P : Set Disk} (g : IsPacking P) (c : ℂ) {L : ℝ}
    (t : Trim.Record ((Certified.recenter c).packing g) L) :
    π*t.b + (t.M+t.Gamma)/10000 - 24*L ≤ 7*π/24*L^2 - volume.real (square c L ∩ covered P) ∧
    7*π/24*L^2 - volume.real (square c L ∩ covered P) ≤ π*t.b + 6000000*(t.M+t.Gamma) :=
  Certified.translated_bounds g c t

example {L : ℝ} (h : 40 < L) {s : Finset Disk} (p : Periodic L s) (f : Saturated L s)
    {w : s → ℝ} (r : (Power.chart h p f).Regular w) :
    π*(∑ a ∈ s, a.r^2) +
      ((∑ d, (r.atlas.cell d).irregular)/3 + (∑ d, r.atlas.gap d)/2)/10000 ≤ 7*π/24*L^2 :=
  Certified.periodic_bound h p f r

example (P : Set Disk) :
    IsPacking P ∧ density P = 7*π/24 ∧ (areas P).Nonempty ↔
      ∃ (f : Motion) (u : Rows) (p : ℤ), P = f.on u.pattern ∧
        0 < p ∧ ∀ n, u.sign (n+p) = u.sign n :=
  Certified.periodic_signs P

example (σ : ℤ → ℤ) (hs : ∀ n, σ n = -1 ∨ σ n = 1) :
    ∃ u : Rows, u.origin 0 = 0 ∧
      ∀ n, u.origin (n+1) - u.origin n = 25+7*σ n ∧ u.offset n 0 = 16*σ n := by
  obtain ⟨u,h,e⟩ := Rows.realize σ hs 0
  exact ⟨u,h,fun n => by rw [← e]; exact ⟨u.step_sign n,u.unit_offset n⟩⟩

example :
    ∃ P : Set Disk, ((∀ d ∈ P, radius d.r) ∧ P.PairwiseDisjoint diskSet) ∧
      Disk.r '' P = ({1,2,3} : Set ℝ) ∧
      ∀ c : ℝ → ℂ,
        Tendsto (fun L => volume.real (square (c L) L ∩ covered P)/L^2) atTop (𝓝 (7*π/24)) ∧
        Tendsto (fun R => volume.real (closedBall (c R) R ∩ covered P)/(π*R^2))
          atTop (𝓝 (7*π/24)) :=
  Certified.strict_both

example {ι : Type*} {F : Filter ι} (P : ι → Set Disk) (c : ι → ℂ) (R : ι → ℝ)
    (g : ∀ i, IsPacking (P i)) (large : Tendsto R F atTop)
    (dense : Tendsto (fun i => volume.real (closedBall (c i) (R i) ∩ covered (P i))/(π*(R i)^2))
      F (𝓝 (7*π/24))) {r : ℝ} (hr : radius r) :
    Tendsto (fun i => ({a : Disk | a ∈ P i ∧ center a ∈ closedBall (c i) (R i) ∧ a.r = r}.ncard:ℝ)
      /(π*(R i)^2)) F (𝓝 (1/48)) :=
  Certified.round_frequencies P c R g large dense hr

example {P : Set Disk} (g : IsPacking P) (no : ∀ a ∈ P, a.r ≠ 2) (c : ℝ → ℂ) :
    limsup (fun L => fraction P (c L) L) atTop ≤ 45000*π*(7*π/24)/(45000*π+1) ∧
    limsup (fun R => roundFraction P (c R) R) atTop ≤ 45000*π*(7*π/24)/(45000*π+1) :=
  Certified.no_two g no c

example {P : Set Disk} (g : IsPacking P) (per : (areas P).Nonempty) :
    ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, B < L → ∀ c : ℂ,
      density P * (L-B)^2 ≤ volume.real (square c L ∩ covered P) ∧
      volume.real (square c L ∩ covered P) ≤ density P * (L+B)^2 :=
  PeriodLimit.bounds g per

example {P : Set Disk} (g : IsPacking P) (per : (areas P).Nonempty) (c : ℝ → ℂ) :
    Tendsto (fun L => volume.real (square (c L) L ∩ covered P)/L^2) atTop (𝓝 (density P)) ∧
    Tendsto (fun R => volume.real (closedBall (c R) R ∩ covered P)/(π*R^2))
      atTop (𝓝 (density P)) :=
  Certified.periodic_windows g per c

-- Make the output independent of open namespaces in the host environment.
set_option pp.fullNames true in
#print Disk123.roundCount
set_option pp.fullNames true in
#print Disk123.Rows.sign
#print axioms Disk123.Certified.periodic_bound
#print axioms Disk123.Certified.periodic_balance
#print axioms Disk123.Certified.perfect_rows
#print axioms Disk123.Certified.periodic_signs
#print axioms Disk123.Certified.area_recenter
#print axioms Disk123.Certified.translated_bounds
#print axioms Disk123.Certified.window_sharp
#print axioms Disk123.Certified.moving_maximum
#print axioms Disk123.Certified.moving_limit
#print axioms Disk123.Certified.round_limit_maximum
#print axioms Disk123.Certified.row_limits
#print axioms Disk123.Certified.strict_both
#print axioms Disk123.Certified.round_frequencies
#print axioms Disk123.Certified.row_counts
#print axioms Disk123.Rows.realize
#print axioms Disk123.Rows.step_sign
#print axioms Disk123.Rows.unit_offset
#print axioms Disk123.Rows.period_sign
#print axioms Disk123.Ratio.exact_counts
#print axioms Disk123.Ratio.incidence_bounds
#print axioms Disk123.Round.uniform_upper
#print axioms Disk123.Round.uniform_limit
#print axioms Disk123.Certified.bounded_separation
#print axioms Disk123.IsPacking.ae_disjoint
#print axioms Disk123.IsPacking.finite_meeting
#print axioms Disk123.IsPacking.window_area
#print axioms Disk123.Trim.discarded_bound
#print axioms Disk123.Periodic.packing
#print axioms Disk123.Periodic.fundamental_area
#print axioms Disk123.Certified.trim_loss
#print axioms Disk123.IsPacking.delete_area
#print axioms Disk123.IsPacking.delete_limit
#print axioms Disk123.IsPacking.delete_not_rows
#print axioms Disk123.Certified.missing_disk
#print axioms Disk123.Certified.ceiling13_lt
#print axioms Disk123.Certified.no_two_period
#print axioms Disk123.Certified.no_two_window
#print axioms Disk123.Certified.no_two
#print axioms Disk123.PeriodLimit.bounds
#print axioms Disk123.PeriodLimit.squares
#print axioms Disk123.PeriodLimit.balls
#print axioms Disk123.Certified.periodic_windows
#print axioms Disk123.Certified.periodic_upper_iff
