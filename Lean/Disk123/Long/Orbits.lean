import Disk123.Long.Proof

/-! Cyclic rotation leaves the claim invariant. We check both cyclic
orders of the three distinct radii, so no reflection is assumed. -/
noncomputable section
namespace Disk123.Fixed.Region
open Real Set Disk123.Power Disk123.Table

def At (i j k : Letter) : Prop :=
  ∀ t : Cell, t.i = i → t.j = j → t.k = k → t.gaps → valid t → Claim t

lemma one {i j k : Letter} (e : test i j k) : At i j k := by
  intro t a b c g h
  subst i j k
  have all {x : ℝ} (l : x ∈ Ico (0:ℝ) 2) : whole.Has x := by
    norm_num [B.Has,whole,r]; exact ⟨l.1,l.2.le⟩
  exact sound (t:=t) ⟨rfl,rfl,rfl,all g.1,all g.2.1,all g.2.2,
    le_rfl,le_rfl,le_rfl,g,h⟩ (tight_has t).2 e

lemma rotate {i j k : Letter} (p : At j k i) : At i j k := by
  intro t a b c g h
  exact turn_claim (p t.turn b c a (t.gaps_turn g)
    ⟨h.2.1,h.2.2,by rw [Cell.turn_three]; exact h.1⟩)

theorem from_orbits
    (h111 : test 0 0 0)
    (h112 : test 0 0 1)
    (h113 : test 0 0 2)
    (h122 : test 0 1 1)
    (h123 : test 0 1 2)
    (h132 : test 0 2 1)
    (h133 : test 0 2 2)
    (h222 : test 1 1 1)
    (h223 : test 1 1 2)
    (h233 : test 1 2 2)
    (h333 : test 2 2 2) :
    LongArea := by
  suffices h : ∀ i j k, At i j k by
    intro t g w _
    exact h _ _ _ t rfl rfl rfl g w
  intro i j k
  fin_cases i <;> fin_cases j <;> fin_cases k
  · exact one h111
  · exact one h112
  · exact one h113
  · exact rotate (rotate (one h112))
  · exact one h122
  · exact one h123
  · exact rotate (rotate (one h113))
  · exact one h132
  · exact one h133
  · exact rotate (one h112)
  · exact rotate (one h122)
  · exact rotate (one h132)
  · exact rotate (rotate (one h122))
  · exact one h222
  · exact one h223
  · exact rotate (rotate (one h123))
  · exact rotate (rotate (one h223))
  · exact one h233
  · exact rotate (one h113)
  · exact rotate (one h123)
  · exact rotate (one h133)
  · exact rotate (rotate (one h132))
  · exact rotate (one h223)
  · exact rotate (one h233)
  · exact rotate (rotate (one h133))
  · exact rotate (rotate (one h233))
  · exact one h333

end Disk123.Fixed.Region
