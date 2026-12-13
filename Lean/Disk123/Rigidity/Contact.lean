import Disk123.Power.Main

/-!
Tangencies persist in every admissible perturbation of the power
weights. The point on the line of centres where the two powers
agree has strictly greater power distance to every other disk.
-/
noncomputable section
open Real
namespace Disk123.Power.Frame
variable {V : Type} {m : Frame V} {w : V → ℝ} {i j k : V}

lemma Admissible.buffer (g : m.Admissible w) (ne : i ≠ k) :
    2*(m.r i)^2 + 1 ≤ m.height w i k := by
  have e : 2*(m.r i)^2 + 2 ≤ (m.r i + m.r k)^2 + m.weight i - m.weight k := by
    unfold weight
    rcases m.allowed i with a|a|a <;> rcases m.allowed k with b|b|b <;>
      rw [a,b] <;> norm_num
  unfold height
  linarith only [e,m.apart i k ne,g.lower i,g.upper k]

lemma Admissible.fraction (g : m.Admissible w)
    (h : Q (m.d i j) = (m.r i+m.r j)^2) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ Q (t • m.d i j) ≤ w i ∧
      m.Tie w i j (t • m.d i j) := by
  let d := m.r i+m.r j
  have a := radius_ge (m.allowed i)
  have b := radius_ge (m.allowed j)
  have dp : 0 < d := by unfold d; linarith
  have ne : i ≠ j := by
    intro e
    rw [e,m.self,Q_zero] at h
    nlinarith
  have u : m.height w i j ≤ 2*d*(m.r i+1) := by
    have r := g.upper i
    have s := g.lower j
    unfold height
    unfold weight at r s
    rw [h]
    unfold d
    linarith only [r,s,b]
  let t := m.height w i j / (2*d^2)
  have tp : 0 < t := div_pos (g.separated ne) (by positivity)
  have ts : t*d ≤ m.r i+1 := by
    rw [← le_div_iff₀ dp]
    unfold t
    rw [div_le_div_iff₀ (by positivity) dp]
    linarith only [mul_le_mul_of_nonneg_right u dp.le]
  refine ⟨t,tp.le,(mul_le_mul_iff_left₀ dp).mp (by rw [one_mul]; unfold d at *; linarith only [ts,b]),?_,?_⟩
  · rw [Q_scale,h,← mul_pow]
    exact (pow_le_pow_left₀ (mul_nonneg tp.le dp.le) ts 2).trans (g.lower i)
  · rw [Tie,dot_smul]
    change 2*(t*Q (m.d i j)) = _
    rw [h]
    change 2*(t*d^2) = _
    unfold t
    field_simp

lemma interpolate_height (m : Frame V) (w : V → ℝ) (i j k : V) (t : ℝ)
    (e : m.d j k = m.d i k - m.d i j) (h : m.Tie w i j (t • m.d i j)) :
    m.height w i k - 2*dot (t • m.d i j) (m.d i k) =
    (1-t)*m.height w i k + t*m.height w j k - 2*t*(1-t)*Q (m.d i j) := by
  rw [Tie,dot_smul] at h
  change 2*(t*Q (m.d i j)) = _ at h
  unfold height at *
  rw [e,Q_sub,dot_smul,dot_swap (m.d i k)]
  linear_combination -t*h

theorem Admissible.tangent (g : m.Admissible w)
    (h : Q (m.d i j) = (m.r i+m.r j)^2) : m.Active w i j := by
  obtain ⟨t,a,b,c,p⟩ := g.fraction h
  have ne : i ≠ j := by
    intro e
    rw [e,m.self,Q_zero] at h
    nlinarith [radius_ge (m.allowed j)]
  refine ⟨ne,_,?_,p⟩
  intro k
  by_cases q : i=k
  · simp [← q,height,m.self]
  by_cases l : j=k
  · rw [← l,p]
  by_contra! v
  have d : Q (m.d i k) < 100 :=
    Q_close (by linarith only [c,g.limit i] : Q (t • m.d i j) < 25)
      (by linarith only [v,c,m.value w i k (t • m.d i j),g.limit k])
  have s : Q (m.d i j) < 100 := by
    rw [h]
    rcases m.allowed i with x|x|x <;> rcases m.allowed j with y|y|y <;>
      rw [x,y] <;> norm_num
  have r : m.d j k = m.d i k - m.d i j := by
    rw [m.path j i k (by rw [m.rev _ _ s,Q_neg];exact s) d,m.rev i j s]
    abel
  have f := interpolate_height m w i j k t r p
  rw [h] at f
  have u := mul_le_mul_of_nonneg_left (g.buffer q) (sub_nonneg.mpr b)
  have z := mul_le_mul_of_nonneg_left (g.buffer l) a
  linarith only [v,f,u,z,sq_nonneg ((1-t)*m.r i-t*m.r j)]

end Disk123.Power.Frame
