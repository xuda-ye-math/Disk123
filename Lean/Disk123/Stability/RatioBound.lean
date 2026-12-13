import Disk123.Stability.RatioVertex

/-!
Double counting 123 corners gives a quantitative bound that only
uses the total excess of the packing. The constant is deliberately
loose. The same estimate survives the addition of disks.
-/
noncomputable section
open Real Finset Disk123.Table
open scoped Classical
namespace Disk123.Ratio

variable {V : Type} [Fintype V] (m : Atlas V)

/-- Total defect ζ_* = ∑_v ζ_v = 3M + 6000Γ (Section 6.2, `eq:Q`). -/
abbrev totalDefect := ∑ v, vertexDefect m v

lemma totals : (∑ v, vertexDefect m v) =
    (∑ d, (m.cell d).irregular) + 3000 * ∑ d, m.gap d := by
  have e (d : Dart m.n) : faceDefect (m.cell d) =
      (m.cell d).irregular + 1000*(m.gap d+m.gap (m.F d)+m.gap (m.F (m.F d))) := rfl
  unfold vertexDefect
  rw [← Fintype.sum_sigma (fun d => faceDefect (m.cell d))]
  simp only [e,sum_add_distrib,← Finset.mul_sum]
  rw [Equiv.sum_comp m.F m.gap,Atlas.twice m.F m.gap]
  ring

lemma balanced {r : ℝ} (hr : radius r) :
    (∑ v, ∑ z, entry r (m.cell ⟨v,z⟩)) = 0 := by
  rw [← Fintype.sum_sigma (fun d => entry r (m.cell d))]
  have f := m.sum_face_total (entry r)
  simp only [zero hr,sum_const_zero] at f
  linarith only [f]

lemma control {r : ℝ} (hr : radius r) (h : m.AngleData) :
    |4 * ∑ v, test r (R (m.letter v))| ≤ 273 * ∑ v, vertexDefect m v := by
  have k := (abs_sum_le_sum_abs (fun v => 4 * test r (R (m.letter v)) -
    ∑ z, entry r (m.cell ⟨v,z⟩)) univ).trans
    (sum_le_sum (fun v _ => local_bound m h v r))
  rw [sum_sub_distrib,balanced m hr,sub_zero,← Finset.mul_sum,← Finset.mul_sum] at k
  exact k

theorem global_bound (t : Power.LongArea) (e : Power.EdgeLaw) {r : ℝ} (hr : radius r)
    (g : Power.Generated m) {L : ℝ} (area : (∑ d, (m.cell d).A) ≤ 3*L^2) :
    |∑ v, test r (R (m.letter v))| ≤
      4095000000 * (optimum*L^2 - π * ∑ v, (R (m.letter v))^2) := by
  have b := control m hr ⟨fun d => Power.angle_lower (m.cell d) (m.gaps d) (g.supported d).1,g.full⟩
  rw [totals,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)] at b
  have k := Power.stability t e g
  have a := mul_le_mul_of_nonneg_left area (show 0 ≤ optimum by unfold optimum; positivity)
  have q := sum_nonneg (s:=univ) (fun d _ => irpos (m.cell d))
  linarith only [k,a,b,q]

def number (s : Finset Disk) (r : ℝ) : ℕ := (s.filter fun d => d.r = r).card

lemma interpolate (x N y : ℝ) (h : π*y ≤ optimum*x^2)
    (b : |14*N-y| ≤ 4095000000*(optimum*x^2-π*y)) :
    |N-x^2/48| ≤ 300000000*(optimum*x^2-π*y) := by
  have p : 1 ≤ π := by linarith [pi_gt_d2]
  have z : 0 ≤ optimum*x^2-π*y := sub_nonneg.mpr h
  have c : 0 ≤ 7*x^2/24-y := by
    apply nonneg_of_mul_nonneg_left _ pi_pos
    unfold optimum at h
    linarith only [h]
  have d := mul_le_mul_of_nonneg_right p c
  have q : 7*x^2/24-y ≤ optimum*x^2-π*y := by
    unfold optimum
    linarith only [d]
  rw [abs_le] at b ⊢
  constructor <;> linarith only [b.1,b.2,z,c,q]

variable {r L : ℝ} {s : Finset Disk}

theorem saturated (t : Power.LongArea) (e : Power.EdgeLaw) (hr : radius r)
    (hL : 40 < L) (p : Periodic L s) (f : Saturated L s) :
    |(number s r:ℝ)-L^2/48| ≤ 300000000*(optimum*L^2-weight s) := by
  obtain ⟨mesh,h,v,a⟩ := Power.triangulate hL p f
  have b := global_bound mesh t e hr h a
  simp only [v,test,Finset.sum_coe_sort s (fun d : Disk =>
    14 * (if d.r = r then (1:ℝ) else 0) - d.r^2),Finset.sum_coe_sort s (fun d : Disk => d.r^2),
    sum_sub_distrib,← Finset.mul_sum,sum_boole] at b
  exact interpolate _ _ _ (Power.bound t e L hL s p f) b
end Disk123.Ratio
