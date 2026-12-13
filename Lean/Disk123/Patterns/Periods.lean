import Disk123.Patterns.StripLimit

/-!
Translation symmetries and primitive areas of the strip packings.
A symmetry must preserve the rows of radius-three disks. The two
possible increments differ by 14, which is not divisible by 50.
-/
noncomputable section
namespace Disk123
open Real
abbrev Vector2 := ℝ × ℝ
def slide (v : Vector2) (a : Disk) := Disk.mk (a.x+v.1) (a.y+v.2) a.r
def Carries (P : Set Disk) (v : Vector2) := ∀ a ∈ P, slide v a ∈ P
def Translation (P : Set Disk) (v : Vector2) := Carries P v ∧ Carries P (-v)
def det2 (v w : Vector2) := v.1*w.2-v.2*w.1
def areas (P : Set Disk) : Set ℝ :=
  {A | 0 < A ∧ ∃ v w, Translation P v ∧ Translation P w ∧ A = |det2 v w|}

namespace Rows
variable (u : Rows) {v : Vector2}

lemma large (h : Carries u.pattern v) (n : ℤ) :
    ∃ m q : ℤ, (u.origin n:ℝ)+5*v.1 = 50*m+u.origin q ∧
      24*(n:ℝ)+5*v.2 = 24*(q:ℝ) := by
  obtain ⟨m,q,k,e⟩ := h (u.disk 0 n 2) ⟨0,n,2,rfl⟩
  have a := congrArg Disk.r e
  have b : k=2 := by
    have f : kindR k = kindR (2:Fin 3) := Int.cast_injective (α:=ℝ) a
    unfold kindR at f
    omega
  subst k
  have x := congrArg Disk.x e
  have y := congrArg Disk.y e
  norm_num [disk,X,Y,slide,offset,height] at x y
  exact ⟨m,q,by linarith,by linarith⟩

def Difference (d : ℤ) :=
  ∀ n, u.origin (n+d)-u.origin n = u.origin d-u.origin 0

lemma necessary (h : Carries u.pattern v) :
    ∃ m d : ℤ, u.Difference d ∧
      5*v.1 = 50*m+u.origin d-u.origin 0 ∧ 5*v.2 = 24*(d:ℝ) := by
  obtain ⟨m,d,x,y⟩ := u.large h 0
  norm_num at y
  have rows (n : ℤ) : ∃ r : ℤ, (u.origin n:ℝ)+5*v.1 = 50*r+u.origin (n+d) := by
    obtain ⟨r,q,t,k⟩ := u.large h n
    have eq : q = n+d := by
      have eq' : (q:ℝ) = (n:ℝ)+d := by linarith only [y,k]
      exact_mod_cast eq'
    exact ⟨r,by rwa [← eq]⟩
  let f (n : ℤ) := u.origin (n+d)-u.origin n
  have same_step (n : ℤ) : f (n+1)=f n := by
    obtain ⟨a,t⟩ := rows n
    obtain ⟨b,q⟩ := rows (n+1)
    have c : (u.origin (n+1):ℝ) - u.origin n =
        (50*b+u.origin (n+1+d)) - (50*a+u.origin (n+d)) := by linarith only [t,q]
    have k : u.origin (n+1) - u.origin n =
        (50*b+u.origin (n+1+d)) - (50*a+u.origin (n+d)) := by exact_mod_cast c
    have s := u.step (n+d)
    have g := u.step n
    dsimp only [f]
    rw [show n+1+d=n+d+1 by omega] at k ⊢
    omega
  refine ⟨m,d,?_,by linarith only [x],y⟩
  intro n
  change f n = _
  induction n using Int.induction_on with
  | zero => simp [f]
  | succ n ih => exact (same_step n).trans ih
  | pred n ih =>
    have r := same_step (-(n:ℤ)-1)
    rw [sub_add_cancel] at r
    exact r.symm.trans ih

lemma carries_of (m d : ℤ) (h : u.Difference d)
    (x : 5*v.1 = 50*m+u.origin d-u.origin 0) (y : 5*v.2 = 24*(d:ℝ)) :
    Carries u.pattern v := by
  rintro _ ⟨p,q,k,rfl⟩
  have a := h q
  have b := h (q+1)
  rw [show q+1+d=q+d+1 by omega] at b
  have eq : u.offset (q+d) k = u.offset q k := by unfold offset; split_ifs <;> omega
  have z : (u.origin (q+d):ℝ)-u.origin q = (u.origin d:ℝ)-u.origin 0 := by exact_mod_cast a
  refine ⟨p+m,q+d,k,?_⟩
  dsimp only [disk,slide,X,Y]
  rw [eq]
  push_cast
  congr 1 <;> linarith

theorem criterion :
    Translation u.pattern v ↔ ∃ m d : ℤ, u.Difference d ∧
      5*v.1 = 50*m+u.origin d-u.origin 0 ∧ 5*v.2 = 24*(d:ℝ) := by
  refine ⟨fun h => u.necessary h.1,?_⟩
  rintro ⟨m,d,g,x,y⟩
  have back : u.origin 0 - u.origin (-d) = u.origin d - u.origin 0 := by
    simpa using g (-d)
  have r : u.Difference (-d) := by
    intro n
    have b := g (n + -d)
    simp only [neg_add_cancel_right] at b
    omega
  refine ⟨u.carries_of m d g x y,u.carries_of (-m) (-d) r ?_ ?_⟩
  · have z : (u.origin 0:ℝ) - u.origin (-d) = (u.origin d:ℝ) - u.origin 0 := by exact_mod_cast back
    simp only [Prod.fst_neg,Int.cast_neg]; linarith
  · simp only [Prod.snd_neg,Int.cast_neg]; linarith

theorem horizontal : Translation u.pattern (10,0) := by
  apply u.criterion.mpr
  exact ⟨1,0,by intro n; simp,by norm_num,by norm_num⟩

end Rows
end Disk123
