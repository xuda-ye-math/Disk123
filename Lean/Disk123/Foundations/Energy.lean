import Disk123.Foundations.Heron
import Mathlib.Analysis.Convex.Deriv

/-! Polynomial inequalities for the first and second derivatives of the excess. -/
noncomputable section
open Real Set
namespace Disk123
variable {x y z X Y Z : ℝ}

def energy (D k i j x y z : ℝ) :=
  D*area x y z - (k^2*ang y x z + i^2*ang x y z + j^2*ang x z y)/2

def num (D k i j x y z : ℝ) :=
  D*x^2*(y^2+z^2-x^2)+(i^2+j^2-2*k^2)*x^2+(i^2-j^2)*(y^2-z^2)

def gradX (D k i j x y z : ℝ) := num D k i j x y z / (8*x*area x y z)

def mixedTest (D k i j x y z : ℝ) :=
  16*(area x y z)^2*(D*x^2+i^2-j^2) - num D k i j x y z*(x^2+z^2-y^2)
def pureTest (D k i j x y z : ℝ) :=
  8*(area x y z)^2*(2*x^2*(D*(y^2+z^2-2*x^2)+(i^2+j^2-2*k^2))-num D k i j x y z)
    - num D k i j x y z*x^2*(y^2+z^2-x^2)

variable (D k i j : ℝ)

lemma energy_swap (x y z : ℝ) : energy D k i j x y z = energy D k j i x z y := by
  unfold energy
  rw [area_swap x y z,ang_rev y x z]
  ring

lemma energy_flip (x y z : ℝ) : energy D k i j x y z = energy D i k j y x z := by
  unfold energy
  rw [area_symm x y z,ang_rev x z y]
  ring

lemma Tri.energy_deriv (t : Tri x y z) :
    HasDerivAt (fun r => energy D k i j r y z) (gradX D k i j x y z) x := by
  have hx := t.xpos
  have ha := t.area_pos
  have h₁ := t.area_deriv.const_mul D
  have h₂ := (((t.opposite_deriv.const_mul (k^2)).add (t.adjacent_deriv.const_mul (i^2))).add
      (t.swap.adjacent_deriv.const_mul (j^2))).div_const 2
  convert h₁.sub h₂ using 1
  · rfl
  · rw [←area_swap x y z]
    unfold gradX num
    field_simp
    ring

lemma Tri.mixed_deriv (t : Tri x y z) :
    HasDerivAt (fun r => gradX D k i j x r z)
      (y*mixedTest D k i j x y z / (64*x*(area x y z)^3)) y := by
  have hx := t.xpos
  have ha := t.area_pos
  have h : HasDerivAt (fun r => num D k i j x r z)
      (2*y*(D*x^2+i^2-j^2)) y := by
    have q := (hasDerivAt_id' y).pow 2
    have h₁ := ((((q.add_const (z^2)).sub_const (x^2)).const_mul (D*x^2)).add_const
      ((i^2+j^2-2*k^2)*x^2))
    have h₂ := (q.sub_const (z^2)).const_mul (i^2-j^2)
    convert h₁.add h₂ using 1
    · rfl
    · simp; ring
  have ha' : HasDerivAt (fun r => area x r z) (y*(x^2+z^2-y^2)/(8*area x y z)) y := by
    simp_rw [area_symm x _ z]
    exact t.flip.area_deriv
  convert h.div (ha'.const_mul (8*x)) (by dsimp; positivity) using 1
  · rfl
  · unfold mixedTest
    field_simp
    ring

lemma Tri.pure_deriv (t : Tri x y z) :
    HasDerivAt (fun r => gradX D k i j r y z)
      (pureTest D k i j x y z / (64*x^2*(area x y z)^3)) x := by
  have hx := t.xpos
  have ha := t.area_pos
  have h : HasDerivAt (fun r => num D k i j r y z)
      (2*x*(D*(y^2+z^2-2*x^2)+(i^2+j^2-2*k^2))) x := by
    have q := (hasDerivAt_id' x).pow 2
    have h₁ := (q.const_mul D).mul (q.const_sub (y^2+z^2))
    have h₂ := q.const_mul (i^2+j^2-2*k^2)
    convert (h₁.add h₂).add_const ((i^2-j^2)*(y^2-z^2)) using 1
    · rfl
    · simp; ring
  have ha' := ((hasDerivAt_id' x).const_mul 8).mul t.area_deriv
  convert h.div ha' (by dsimp; positivity) using 1
  · rfl
  · unfold pureTest
    simp only [Pi.mul_apply]
    field_simp
    ring

lemma inc_on_Icc {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (h : ∀ u ∈ Icc a b, ∃ p, HasDerivAt f p u ∧ 0 ≤ p) : f a ≤ f b := by
  have d : ∀ u ∈ Icc a b, DifferentiableAt ℝ f u ∧ 0 ≤ deriv f u := by
    intro u hu
    obtain ⟨p,hp,hn⟩ := h u hu
    exact ⟨hp.differentiableAt,hp.deriv.symm ▸ hn⟩
  have m := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun u hu => (d u hu).1.continuousAt.continuousWithinAt)
    (fun u hu => (d u (interior_subset hu)).1.differentiableWithinAt)
    (fun u hu => (d u (interior_subset hu)).2)
  exact m ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab

lemma two_sides (hx : x ≤ X) (hy : y ≤ Y)
    (tri : ∀ u ∈ Icc x X, ∀ v ∈ Icc y Y, Tri u v z)
    (hm : ∀ u ∈ Icc x X, ∀ v ∈ Icc y Y, 0 ≤ mixedTest D k i j u v z) :
    energy D k i j X y z + energy D k i j x Y z ≤
    energy D k i j X Y z + energy D k i j x y z := by
  have mono : ∀ u ∈ Icc x X, gradX D k i j u y z ≤ gradX D k i j u Y z := by
    intro u hu
    apply inc_on_Icc (f := fun v => gradX D k i j u v z) hy
    intro v hv
    have t := tri u hu v hv
    have hx' := t.xpos
    have ha := t.area_pos
    exact ⟨_, t.mixed_deriv D k i j, div_nonneg (mul_nonneg t.ypos.le (hm u hu v hv)) (by positivity)⟩
  have h := inc_on_Icc (f := fun u => energy D k i j u Y z - energy D k i j u y z) hx
    (fun u hu => ⟨_,((tri u hu Y ⟨hy,le_rfl⟩).energy_deriv D k i j).sub
      ((tri u hu y ⟨le_rfl,hy⟩).energy_deriv D k i j),sub_nonneg.mpr (mono u hu)⟩)
  linarith only [h]

lemma energy_cycle (x y z : ℝ) :
    energy D k i j x y z = energy D i j k y z x := by
  rw [energy_flip D k i j x y z,energy_swap D i k j y x z]

/-- The three cyclic mixed signs imply a lower bound from the coordinate axes. -/
theorem three_sides (b : Box x y z X Y Z)
    (hm : ∀ u ∈ Icc x X, ∀ v ∈ Icc y Y, ∀ w ∈ Icc z Z,
      0 ≤ mixedTest D k i j u v w ∧ 0 ≤ mixedTest D i j k v w u ∧
      0 ≤ mixedTest D j k i w u v) :
    energy D k i j X y z + energy D k i j x Y z + energy D k i j x y Z ≤
    energy D k i j X Y Z + 2 * energy D k i j x y z := by
  have a := two_sides D k i j b.hx b.hy
    (fun u hu v hv => b.tri u hu v hv Z ⟨b.hz,le_rfl⟩)
    (fun u hu v hv => (hm u hu v hv Z ⟨b.hz,le_rfl⟩).1)
  have c := two_sides D i j k b.hy b.hz
    (fun v hv w hw => (b.tri x ⟨le_rfl,b.hx⟩ v hv w hw).flip.swap)
    (fun v hv w hw => (hm x ⟨le_rfl,b.hx⟩ v hv w hw).2.1)
  have e := two_sides D j k i b.hz b.hx
    (fun w hw u hu => (b.tri u hu y ⟨le_rfl,b.hy⟩ w hw).swap.flip)
    (fun w hw u hu => (hm u hu y ⟨le_rfl,b.hy⟩ w hw).2.2)
  simp only [←energy_cycle D i j k,←energy_cycle D k i j] at c e
  linarith only [a,c,e]

lemma axis_concavity (tri : ∀ u ∈ Icc x X, Tri u y z)
    (hp : ∀ u ∈ Icc x X, pureTest D k i j u y z ≤ 0) :
    ConcaveOn ℝ (Icc x X) (fun u => energy D k i j u y z) := by
  let f := fun u => energy D k i j u y z
  let g := fun u => gradX D k i j u y z
  have df : ∀ u ∈ Icc x X, HasDerivAt f (g u) u := fun u hu => (tri u hu).energy_deriv D k i j
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc x X)
    (fun u hu => (df u hu).continuousAt.continuousWithinAt)
    (fun u hu => (df u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
  intro a ha b hb hab
  have ha' : a ∈ Icc x X := interior_subset ha
  have hb' : b ∈ Icc x X := interior_subset hb
  change deriv f b ≤ deriv f a
  rw [(df b hb').deriv,(df a ha').deriv]
  apply neg_le_neg_iff.mp
  apply inc_on_Icc (f := fun u => -g u) hab
  intro u hu
  have h : u ∈ Icc x X := ⟨ha'.1.trans hu.1,hu.2.trans hb'.2⟩
  have t := tri u h
  have hu' := t.xpos
  have ha := t.area_pos
  exact ⟨_, (t.pure_deriv D k i j).neg, neg_nonneg.mpr
    (div_nonpos_of_nonpos_of_nonneg (hp u h) (by positivity))⟩

end Disk123
