import Disk123.Stability.RatioVertex

/-!
The main counting argument uses only the number of 123 faces. Here we
record both local counts and the two estimates in the written proof.
-/
noncomputable section
open Real Finset Disk123.Table
open scoped Classical
namespace Disk123.Ratio
variable {V : Type} (m : Atlas V)

private lemma at_one {t : Cell} (g : t.irregular = 0) (e : R t.i = 1) : first t := by
  unfold first
  unfold Cell.irregular other at g
  rcases size t.j with j|j|j <;> rcases size t.k with k|k|k <;>
    norm_num [e,j,k] at g <;> norm_num [e,j,k]

/-- If the burden is less than one, every incident face is 123 or 233.
The second count is then the number of 233 faces. -/
theorem exact_counts (h : m.AngleData) (v : V) (e : vertexDefect m v < 1) :
    (∀ z, (m.cell ⟨v,z⟩).irregular = 0) ∧ A m v = 4 ∧
      B m v = if R (m.letter v) = 1 then 0 else if R (m.letter v) = 2 then 2 else 4 := by
  have t (z : Fin (m.n v)) := small (m.gaps ⟨v,z⟩)
    (lt_of_le_of_lt (single_le_sum (f := fun i => faceDefect (m.cell ⟨v,i⟩))
      (fun _ _ => faceDefect_nonneg (m.gaps _)) (mem_univ z)) e)
  have a := exact_four m h v e
  refine ⟨fun z => (t z).1,a,?_⟩
  by_cases k : R (m.letter v) = 1
  · simp only [k,↓reduceIte]
    unfold B
    apply card_eq_zero.mpr
    exact filter_eq_empty_iff.mpr fun z _ f => f (at_one (t z).1 k)
  have q (z : Fin (m.n v)) :
      20000*(m.cell ⟨v,z⟩).angle ∈ Set.Icc
        (if first (m.cell ⟨v,z⟩) then loA (R (m.letter v)) else loB (R (m.letter v)))
        (if first (m.cell ⟨v,z⟩) then hiA (R (m.letter v)) else hiB (R (m.letter v))) :=
    at_corner (t z).1 (t z).2.1 (t z).2.2.1 (t z).2.2.2
  have l := sum_le_sum (s:=univ) (fun z _ => (q z).1)
  have u := sum_le_sum (s:=univ) (fun z _ => (q z).2)
  rw [counts,← Finset.mul_sum,h.full,a] at l u
  have x : loA (R (m.letter v))*4 + loB (R (m.letter v))*B m v < 125664 := by
    push_cast at l
    linarith only [l,pi_lt_d6]
  have y : 125663 < hiA (R (m.letter v))*4 + hiB (R (m.letter v))*B m v := by
    push_cast at u
    linarith only [u,pi_gt_d6]
  rcases size (m.letter v) with o|o|o
  · exact (k o).elim
  all_goals
    norm_num [o,loA,loB,hiA,hiB] at x y ⊢
    norm_cast at x y
    omega

theorem incidence_bounds (h : m.AngleData) (v : V) :
    |(A m v:ℝ)-4| ≤ 21*vertexDefect m v ∧ 4-4*vertexDefect m v ≤ (A m v:ℝ) := by
  rcases lt_or_ge (vertexDefect m v) 1 with q|q
  · rw [exact_four m h v q]
    norm_num
    exact vertexDefect_nonneg m v
  have a : A m v ≤ 25 := (card_filter_le _ _).trans (by simpa using degree m h v)
  have ar : (A m v:ℝ) ≤ 25 := by exact_mod_cast a
  rw [abs_le]
  have b := Nat.cast_nonneg (α:=ℝ) (A m v)
  exact ⟨⟨by linarith,by linarith⟩,by linarith⟩

end Disk123.Ratio
