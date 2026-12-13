import Disk123.Plane.Coverage
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! The usual convention permits boundary contacts. For clarity we
also consider genuinely disjoint closed sets, allowing distances to
approach the contact distance at infinity. -/
noncomputable section
open Real Metric
namespace Disk123
variable {P : Set Disk}

theorem isPacking_iff :
    IsPacking P ↔ (∀ a ∈ P, radius a.r) ∧
      P.PairwiseDisjoint (fun a => interior (diskSet a)) := by
  constructor
  · intro g
    refine ⟨g.size,?_⟩
    intro a ha b hb n
    have x := radius_ge (g.size a ha)
    have y := radius_ge (g.size b hb)
    change Disjoint (interior (diskSet a)) (interior (diskSet b))
    rw [diskSet,diskSet,interior_closedBall _ (by linarith : a.r ≠ 0),
      interior_closedBall _ (by linarith : b.r ≠ 0)]
    exact g.disjoint ha hb n
  · rintro ⟨s,d⟩
    refine ⟨s,?_⟩
    intro a ha b hb n
    have x : 0 < a.r := by linarith [radius_ge (s a ha)]
    have y : 0 < b.r := by linarith [radius_ge (s b hb)]
    have k : Disjoint (ball (center a) a.r) (ball (center b) b.r) :=
      (d ha hb n).mono ball_subset_interior_closedBall ball_subset_interior_closedBall
    rw [← dist_sq]
    exact pow_le_pow_left₀ (add_pos x y).le ((disjoint_ball_ball_iff x y).mp k) 2

def Separated (P : Set Disk) := (∀ a ∈ P, radius a.r) ∧ P.PairwiseDisjoint diskSet

theorem Separated.packing (p : Separated P) : IsPacking P :=
  isPacking_iff.mpr ⟨p.1,fun _ ha _ hb n => (p.2 ha hb n).mono interior_subset interior_subset⟩

namespace Spread

def move1 (x : ℝ) := x + arctan x
def send (a : Disk) : Disk := ⟨move1 a.x,move1 a.y,a.r⟩

lemma strict : StrictMono move1 := fun _ _ p => add_lt_add p (arctan_strictMono p)
lemma inject : Function.Injective send := by
  rintro ⟨x,y,r⟩ ⟨u,v,t⟩ h
  simpa [send,strict.injective.eq_iff] using h

lemma displacement (x : ℝ) : |move1 x-x| ≤ 2 := by
  rw [move1,add_sub_cancel_left,abs_le]
  constructor <;> linarith [arctan_mem_Ioo x |>.1,arctan_mem_Ioo x |>.2,pi_lt_four]

lemma longer {x y : ℝ} (h : x ≠ y) : (x-y)^2 < (move1 x-move1 y)^2 := by
  unfold move1
  rcases lt_or_gt_of_ne h with q|q
  · nlinarith only [mul_pos (sub_pos.mpr (arctan_strictMono q)) (sub_pos.mpr q),
      sq_nonneg (arctan x-arctan y)]
  · nlinarith only [mul_pos (sub_pos.mpr (arctan_strictMono q)) (sub_pos.mpr q),
      sq_nonneg (arctan x-arctan y)]

lemma weak (x y : ℝ) : (x-y)^2 ≤ (move1 x-move1 y)^2 := by
  rcases eq_or_ne x y with rfl|h
  · simp
  · exact (longer h).le

theorem separated (g : IsPacking P) : Separated (send '' P) := by
  constructor
  · rintro _ ⟨a,h,rfl⟩
    exact g.size a h
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ n
  have u := g.apart a ha b hb (fun h => n (congrArg send h))
  have r := radius_ge (g.size a ha)
  have s := radius_ge (g.size b hb)
  apply closedBall_disjoint_closedBall
  by_contra! v
  have f := pow_le_pow_left₀ dist_nonneg v 2
  rw [dist_sq] at f
  simp only [distSq,send,add_zero] at f u
  rcases eq_or_ne a.x b.x with x|x
  · rcases eq_or_ne a.y b.y with y|y
    · rw [x,y] at u
      nlinarith
    · linarith only [f,u,longer y,weak a.x b.x]
  · linarith only [f,u,longer x,weak a.y b.y]

end Spread
end Disk123
