import Disk123.Stability.FaceBound

/-! A reverse stability estimate. A high proportion of 123 and 233
faces with small total gap forces a large covered area. -/
noncomputable section
open Finset Real Disk123.Table
open scoped Classical
namespace Disk123.Ratio

variable {V : Type} [Fintype V] (m : Atlas V) (h : m.AngleData)
include h

theorem six_darts : (Fintype.card (Dart m.n) : ℝ) = 6*Fintype.card V := by
  have a (d : Dart m.n) : (m.cell d).total Cell.angle = π := by
    let t := m.cell d
    change t.angle + t.turn.angle + t.turn.turn.angle = _
    simp only [Cell.angle,Cell.turn_three]
    rw [ang_rev t.turn.turn.side t.side t.turn.side,ang_rev t.turn.side t.turn.turn.side t.side]
    rw [add_comm _ (ang t.turn.side t.side _),← add_assoc]
    exact (tri (m.gaps d)).angle_sum
  have b := m.sum_face_total Cell.angle
  rw [Fintype.sum_sigma (fun d => (m.cell d).angle)] at b
  simp only [a,h.full,sum_const,card_univ,nsmul_eq_mul] at b
  apply mul_right_cancel₀ pi_pos.ne'
  linarith only [b]

lemma count_first :
    24 * (Fintype.card V:ℝ) - 24*∑ v, vertexDefect m v ≤
      ∑ d, (if first (m.cell d) then (6:ℝ) else 0) := by
  rw [Fintype.sum_sigma (fun d => if first (m.cell d) then (6:ℝ) else 0)]
  have f (v : V) : 24-24*vertexDefect m v ≤
      ∑ z, (if first (m.cell ⟨v,z⟩) then (6:ℝ) else 0) := by
    rw [counts,zero_mul,add_zero]
    rcases lt_or_ge (vertexDefect m v) 1 with u|u
    · rw [exact_four m h v u]
      norm_num
      linarith only [vertexDefect_nonneg m v]
    · linarith only [u,show 0 ≤ (A m v:ℝ) by positivity]
  have b := sum_le_sum (s:=univ) (fun v _ => f v)
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,mul_comm _ 24] at b
  exact b

theorem area_control : (∑ d, (m.cell d).A) ≤
    48*Fintype.card V + 1024*∑ v, vertexDefect m v := by
  have u := sum_le_sum (s:=univ) (fun d _ => face_bound (m.gaps d))
  rw [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,six_darts m h,
    ← Finset.mul_sum,Fintype.sum_sigma (fun d => faceDefect (m.cell d))] at u
  have f := count_first m h
  unfold vertexDefect at f ⊢
  linarith only [u,f]

theorem radius_control : 14 * (Fintype.card V:ℝ) -
    3*(∑ v, (R (m.letter v))^2) ≤ 205*∑ v, vertexDefect m v := by
  have a := (le_abs_self _).trans (control m (show radius 1 from Or.inl rfl) h)
  have b := (le_abs_self _).trans (control m (show radius 2 from Or.inr (Or.inl rfl)) h)
  have c := (le_abs_self _).trans (control m (show radius 3 from Or.inr (Or.inr rfl)) h)
  have f (i : ℝ) (x : radius i) : test 1 i + test 2 i + test 3 i = 14 - 3*i^2 := by
    rcases x with rfl|rfl|rfl <;> norm_num [test]
  have u := sum_congr (s₁:=univ) rfl (fun v _ => f _ (size (m.letter v)))
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← Finset.mul_sum] at u
  linarith only [u,a,b,c,sum_nonneg (s:=univ) (fun v _ => vertexDefect_nonneg m v)]

theorem reverse : optimum * ((∑ d, (m.cell d).A)/3) - π * (∑ v, (R (m.letter v))^2)
    ≤ 1000*∑ v, vertexDefect m v := by
  have r := radius_control m h
  have a := area_control m h
  have p := sum_nonneg (s:=univ) (fun v _ => vertexDefect_nonneg m v)
  have t := mul_le_mul_of_nonneg_left r pi_pos.le
  have b := mul_le_mul_of_nonneg_left a pi_pos.le
  have q := mul_le_mul_of_nonneg_right pi_lt_four.le p
  unfold optimum
  linarith only [t,b,p,q]

end Disk123.Ratio
