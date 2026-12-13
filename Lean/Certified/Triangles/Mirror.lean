import Certified.Triangles.GuideProof

/-! The pure-kernel version uses reflection to avoid the largest
duplicate subdivision. This identifies 123 and 132. -/
noncomputable section
namespace Disk123.Guided
open Real Set Disk123.Fixed Disk123.Fixed.Region Disk123.Power Disk123.Table

def mirror (t : Cell) : Cell := ⟨t.j,t.i,t.k,t.a,t.c,t.b,t.H,t.L,t.K⟩
lemma mirror_side (t : Cell) : (mirror t).side = t.side := edgeLen_swap _ _ _
lemma mirror_area (t : Cell) : (mirror t).A = t.A := by
  change area (mirror t).side (mirror t.turn.turn).side (mirror t.turn).side = _
  rw [mirror_side,mirror_side,mirror_side,area_swap]
  rfl

lemma reverse_condition {x y z i j k H A : ℝ} (h : condition x y z i j k H A) :
    condition x z y j i k H A := by
  dsimp only [condition] at *
  constructor
  · rw [h.1]; ring
  · convert h.2 using 1; ring

lemma mirror_one (t : Cell) (h : validSide t) : validSide (mirror t) := by
  change condition (mirror t).side (mirror t.turn.turn).side (mirror t.turn).side
    (R t.j) (R t.i) (R t.k) t.H (mirror t).A
  rw [mirror_side,mirror_side,mirror_side,mirror_area]
  exact reverse_condition h
lemma mirror_valid (t : Cell) (h : valid t) : valid (mirror t) :=
  ⟨mirror_one t h.1,mirror_one t.turn.turn h.2.2,mirror_one t.turn h.2.1⟩

lemma mirror_cost (t : Cell) : pricing.cost (mirror t) = pricing.cost t := by
  dsimp only [mirror,Pricing.cost]
  rw [pricing.f_symm,pricing.y_symm]
lemma mirror_sum (t : Cell) : (mirror t).total pricing.cost = t.total pricing.cost := by
  change pricing.cost (mirror t) + pricing.cost (mirror t.turn.turn) + pricing.cost (mirror t.turn) = _
  rw [mirror_cost,mirror_cost,mirror_cost,Cell.total,add_right_comm]

lemma mirror_base (t : Cell) : (mirror t).start = t.start := by
  dsimp only [Cell.start,base,mirror]
  rw [energy_flip,add_comm (R t.j) (R t.i)]

lemma original (t : Cell) (h : Claim (mirror t)) : Claim t := by
  unfold Claim at *
  rw [t.as_energy]
  rw [mirror_base,mirror_sum,(mirror t).as_energy] at h
  change t.start + t.total pricing.cost ≤
    energy optimum (R t.k) (R t.j) (R t.i)
      (mirror t).side (mirror t.turn.turn).side (mirror t.turn).side at h
  rw [mirror_side,mirror_side,mirror_side,energy_swap] at h
  exact h
lemma reflect {i j k : Letter} (h : Region.At i j k) : Region.At j i k := by
  intro t a b c g s
  exact original t (h (mirror t) b a c ⟨g.1,g.2.2,g.2.1⟩ (mirror_valid t s))

theorem from_orbits
    (h111 : Region.At 0 0 0)
    (h112 : Region.At 0 0 1)
    (h113 : Region.At 0 0 2)
    (h122 : Region.At 0 1 1)
    (h123 : Region.At 0 1 2)
    (h133 : Region.At 0 2 2)
    (h222 : Region.At 1 1 1)
    (h223 : Region.At 1 1 2)
    (h233 : Region.At 1 2 2)
    (h333 : Region.At 2 2 2) :
    LongArea := by
  have h132 : Region.At 0 2 1 := rotate (rotate (reflect h123))
  suffices h : ∀ i j k, Region.At i j k by
    intro t g w _
    exact h _ _ _ t rfl rfl rfl g w
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k
  · exact h111
  · exact h112
  · exact h113
  · exact rotate (rotate (h112))
  · exact h122
  · exact h123
  · exact rotate (rotate (h113))
  · exact h132
  · exact h133
  · exact rotate (h112)
  · exact rotate (h122)
  · exact rotate (h132)
  · exact rotate (rotate (h122))
  · exact h222
  · exact h223
  · exact rotate (rotate (h123))
  · exact rotate (rotate (h223))
  · exact h233
  · exact rotate (h113)
  · exact rotate (h123)
  · exact rotate (h133)
  · exact rotate (rotate (h132))
  · exact rotate (h223)
  · exact rotate (h233)
  · exact rotate (rotate (h133))
  · exact rotate (rotate (h233))
  · exact h333

end Disk123.Guided
