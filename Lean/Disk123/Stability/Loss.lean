import Disk123.Stability.Complete
import Disk123.Power.ExactArea
import Disk123.Stability.Reverse

/-! Two-sided inequalities for an arbitrary inner completion and
an arbitrary regular power refinement of that completion. -/
noncomputable section
open Real Finset MeasureTheory Disk123.Table
open scoped Classical
namespace Disk123.Trim
variable {P : Set Disk} {L : ℝ} {g : IsPacking P}

structure Record (g : IsPacking P) (L : ℝ) where
  large : 40 < L
  s : Finset Disk
  sub : core g L ⊆ s
  units : ∀ a ∈ s \ core g L, a.r = 1
  per : Periodic L s
  full : Saturated L s
  w : s → ℝ
  reg : (Power.chart large per full).Regular w

theorem available (g : IsPacking P) (h : 40 < L) : Nonempty (Record g L) := by
  obtain ⟨s,u,o,p,f⟩ := complete ((fits g L).periodic (by linarith)) (by linarith)
  obtain ⟨w,r⟩ := (Power.chart h p f).toFrame.regular_exists
  exact ⟨⟨h,s,u,o,p,f,w,r⟩⟩

namespace Record
variable (t : Record g L)

abbrev mesh := t.reg.atlas
/-- Number b of added unit-disk orbits during periodic completion. -/
def b : ℝ := (t.s \ core g L).card
/-- Number M = ∑_T I(T) of exceptional faces per period. -/
def M : ℝ := (∑ d, (t.mesh.cell d).irregular)/3
/-- Total unoriented edge gap Γ = ∑_e h_e per period. -/
def Gamma : ℝ := (∑ d, t.mesh.gap d)/2
def defect := t.b + t.M + t.Gamma

lemma signs : 0 ≤ t.b ∧ 0 ≤ t.M ∧ 0 ≤ t.Gamma := by
  exact ⟨Nat.cast_nonneg _,div_nonneg (sum_nonneg (fun d _ => Ratio.irpos (t.mesh.cell d)))
    (by norm_num),div_nonneg (sum_nonneg (fun d _ => (t.mesh.lengths d).1)) (by norm_num)⟩

lemma more : weight t.s = weight (core g L) + π*t.b := by
  have a := sum_sdiff (f:=fun a => a.r^2) t.sub
  have u : (∑ a ∈ t.s \ core g L, a.r^2) = t.b := by
    calc
      _ = ∑ _ ∈ t.s \ core g L, (1:ℝ) :=
        sum_congr rfl (fun i hi => by rw [t.units i hi,one_pow])
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one];rfl
  rw [u] at a
  rw [weight,weight,← a,mul_add,add_comm]

lemma weight_eq : π * ∑ v, (R (t.mesh.letter v))^2 = weight t.s := by
  simp only [t.reg.radii,weight]
  exact congrArg (π * ·) (Finset.sum_coe_sort t.s (fun a => a.r^2))

lemma area : (∑ d, (t.mesh.cell d).A) = 3*L^2 := by
  have u := t.large
  obtain ⟨a,h,_⟩ := t.full 0 0 le_rfl (by linarith) le_rfl (by linarith)
  have : Nonempty (↑t.s) := ⟨⟨a,h⟩⟩
  exact (Power.chart t.large t.per t.full).exact_area t.reg

/-- Two-sided coverage error for a trimmed square, with K = 6,000,000. -/
theorem bounds (l : Power.LongArea) (e : Power.EdgeLaw) :
    π*t.b + (t.M+t.Gamma)/10000 - 24*L ≤
        optimum*L^2 - volume.real (square 0 L ∩ covered P) ∧
    optimum*L^2 - volume.real (square 0 L ∩ covered P) ≤ π*t.b + 6000000*(t.M+t.Gamma) := by
  have a : Power.Generated t.mesh := ⟨t.reg.valid_cell,t.reg.angle_sum⟩
  have q := Power.stability l e a
  have v := Ratio.reverse t.mesh ⟨fun d =>
      Power.angle_lower _ (t.mesh.gaps d) (t.reg.valid_cell d).1,t.reg.angle_sum⟩
  rw [t.weight_eq,t.area,t.more] at q v
  rw [Ratio.totals] at v
  have z := t.signs.2.1
  unfold M at z
  unfold M Gamma
  constructor
  · linarith only [q,outer g t.large]
  · linarith only [v,inner g t.large,z]

theorem normalized (l : Power.LongArea) (e : Power.EdgeLaw) :
    0 ≤ t.defect/L^2 ∧
    t.defect/L^2/10000 - 24/L ≤ optimum - fraction P 0 L ∧
    optimum - fraction P 0 L ≤ 6000000*(t.defect/L^2) := by
  obtain ⟨x,y⟩ := t.bounds l e
  obtain ⟨r,a,h⟩ := t.signs
  have p : 0 < L := by linarith [t.large]
  refine ⟨div_nonneg (add_nonneg (add_nonneg r a) h) (sq_nonneg _),?_,?_⟩
  · unfold fraction defect
    field_simp
    linarith only [x,r,mul_le_mul_of_nonneg_right pi_gt_d2.le r]
  · unfold fraction defect
    field_simp
    linarith only [y,r,mul_le_mul_of_nonneg_right pi_lt_four.le r]

end Record
end Disk123.Trim
