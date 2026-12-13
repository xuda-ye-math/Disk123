import Certified.Equality
import Certified.Windows

/-!
When radius two is absent it remains absent after adding unit disks.
Every face of the resulting completion is then exceptional.
-/
noncomputable section
open Real Filter Topology MeasureTheory Disk123.Table
open scoped Classical
namespace Disk123.Certified

def ceiling13 := 45000*π*optimum / (45000*π+1)

theorem ceiling13_lt : ceiling13 < 7*π/24 := by
  unfold ceiling13 optimum
  rw [div_lt_iff₀ (by positivity)]
  linarith only [pi_pos]

private lemma all_exceptional {V : Type} (m : Atlas V)
    (no : ∀ v, R (m.letter v) ≠ 2) (d : Dart m.n) : (m.cell d).irregular = 1 := by
  have u (v : V) : R (m.letter v) = 1 ∨ R (m.letter v) = 3 := by
    rcases size (m.letter v) with t|t|t
    · exact Or.inl t
    · exact (no v t).elim
    · exact Or.inr t
  change other (R (m.letter d.1)) (R (m.letter (m.A d).1)) (R (m.letter (m.A (m.N d)).1)) = 1
  rcases u d.1 with i|i <;> rcases u (m.A d).1 with j|j <;>
    rcases u (m.A (m.N d)).1 with k|k <;> norm_num [other,i,j,k]

lemma no_two_period {P : Set Disk} {g : IsPacking P} (no : ∀ a ∈ P, a.r ≠ 2)
    {L : ℝ} (t : Trim.Record g L) : weight t.s ≤ ceiling13*L^2 := by
  have nh (v : t.s) : R (t.mesh.letter v) ≠ 2 := by
    rw [t.reg.radii v]
    change v.val.r ≠ 2
    by_cases h : v.val ∈ Trim.core g L
    · exact no _ ((Trim.mem g).mp h).1
    rw [t.units _ (Finset.mem_sdiff.mpr ⟨v.property,h⟩)]
    norm_num
  have a : t.mesh.AngleData :=
    ⟨fun d => Power.angle_lower _ (t.mesh.gaps d) (t.reg.valid_cell d).1,t.reg.angle_sum⟩
  have f : t.M = 2*(t.s.card:ℝ) := by
    have z := Ratio.six_darts t.mesh a
    rw [Fintype.card_coe] at z
    unfold Trim.Record.M
    simp only [all_exceptional t.mesh nh,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    linarith only [z]
  have n : (∑ b ∈ t.s, b.r^2) ≤ 9*(t.s.card:ℝ) := by
    calc
      _ ≤ ∑ _ ∈ t.s, (9:ℝ) := Finset.sum_le_sum fun b hb => by
        rcases (t.per.inside b hb).1 with y|y|y <;> norm_num [y]
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  have b : weight t.s + (t.M+t.Gamma)/10000 ≤ optimum*L^2 :=
    periodic_bound t.large t.per t.full t.reg
  have q : (π+1/45000)*(∑ a ∈ t.s, a.r^2) ≤ optimum*L^2 := by
    unfold weight at b
    linarith only [b,f,n,t.signs.2.2]
  rw [weight,ceiling13,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left q pi_pos.le]

theorem no_two_window {P : Set Disk} (g : IsPacking P) (no : ∀ a ∈ P, a.r ≠ 2)
    (c : ℂ) {L : ℝ} (h : 40 < L) :
    volume.real (square c L ∩ covered P) ≤ ceiling13*L^2+24*L := by
  let f := recenter c
  have n : ∀ b ∈ f.on P, b.r ≠ 2 := by
    rintro _ ⟨a,ha,rfl⟩
    exact no a ha
  obtain ⟨t⟩ := Trim.available (f.packing g) h
  have b := no_two_period n t
  rw [← area_recenter g c L]
  change volume.real (square 0 L ∩ covered (f.on P)) ≤ _
  linarith only [Trim.outer (f.packing g) h,t.more,b,mul_nonneg pi_pos.le t.signs.1]

theorem no_two {P : Set Disk} (g : IsPacking P) (no : ∀ a ∈ P, a.r ≠ 2) (c : ℝ → ℂ) :
    limsup (fun L => fraction P (c L) L) atTop ≤ ceiling13 ∧
    limsup (fun R => roundFraction P (c R) R) atTop ≤ ceiling13 := by
  have v : Tendsto (fun L : ℝ => 24/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h : ∀ᶠ L in atTop, ∀ z, fraction P z L ≤ ceiling13 + 24/L := by
    filter_upwards [eventually_gt_atTop (40:ℝ)] with L h z
    have p : 0 < L := by linarith
    unfold fraction
    field_simp
    linarith only [no_two_window g no z h]
  refine ⟨?_,Round.uniform_upper g c v h⟩
  have t := v.const_add ceiling13
  rw [add_zero] at t
  have b : IsCoboundedUnder (· ≤ ·) atTop (fun L => fraction P (c L) L) :=
    isCoboundedUnder_le_of_eventually_le _ (x:=0) (Eventually.of_forall fun _ =>
      div_nonneg measureReal_nonneg (sq_nonneg _))
  have u := h.mono fun L hL => hL (c L)
  exact (limsup_le_limsup u b t.isBoundedUnder_le).trans_eq t.limsup_eq

end Disk123.Certified
