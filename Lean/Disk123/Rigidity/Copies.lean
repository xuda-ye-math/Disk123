import Disk123.Patterns.Examples
import Disk123.Power.Coordinates

/-! Two independent periods allow one to place a translate of any
fixed disk near each point of a coarse grid. The approximation error
depends only on the two periods. -/
noncomputable section
open Real
namespace Disk123

variable {P : Set Disk} {v w : Vector2}

lemma slide_zero (a : Disk) : slide 0 a = a := by simp [slide]

lemma slide_add (v w : Vector2) (a : Disk) : slide (v+w) a = slide w (slide v a) := by
  simp [slide,add_assoc]

lemma Translation.zero (P : Set Disk) : Translation P 0 := by
  rw [Translation,neg_zero]
  have h : Carries P 0 := fun a m => by rwa [slide_zero]
  exact ⟨h,h⟩

lemma Translation.add (h : Translation P v) (g : Translation P w) :
    Translation P (v+w) := by
  constructor
  · intro a ha
    rw [slide_add]
    exact g.1 _ (h.1 _ ha)
  · intro a ha
    rw [neg_add,slide_add]
    exact g.2 _ (h.2 _ ha)

lemma Translation.neg (h : Translation P v) : Translation P (-v) :=
  ⟨h.2,by rw [neg_neg];exact h.1⟩

lemma Translation.scale (h : Translation P v) (n : ℤ) : Translation P (n • v) := by
  induction n using Int.induction_on with
  | zero => rw [zero_smul];exact Translation.zero _
  | succ n ih => rw [add_smul,one_smul];exact ih.add h
  | pred n ih => rw [sub_smul,one_smul,sub_eq_add_neg];exact ih.add h.neg

lemma Translation.mem (h : Translation P v) (a : Disk) : slide v a ∈ P ↔ a ∈ P := by
  refine ⟨fun ha => ?_,h.1 _⟩
  simpa only [← slide_add,add_neg_cancel,slide_zero] using h.2 _ ha

namespace Copies

lemma combination (ne : det2 v w ≠ 0) (x y : ℝ) :
    ∃ a b : ℝ, a*v.1+b*w.1=x ∧ a*v.2+b*w.2=y := by
  refine ⟨(x*w.2-y*w.1)/det2 v w,(v.1*y-v.2*x)/det2 v w,?_,?_⟩ <;>
    field_simp <;> unfold det2 <;> ring

lemma floor_bound (x a : ℝ) : |(⌊x⌋:ℝ)*a - x*a| ≤ |a| := by
  rw [← sub_mul,abs_mul]
  have t : |(⌊x⌋:ℝ)-x| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Int.lt_floor_add_one x],by linarith [Int.floor_le x]⟩
  exact mul_le_of_le_one_left (abs_nonneg _) t

lemma close (a : Disk) (h : (areas P).Nonempty) :
    ∃ B : ℝ, 30 ≤ B ∧ ∀ x y : ℝ, ∃ v : Vector2, Translation P v ∧
      |(slide v a).x-x| ≤ B ∧ |(slide v a).y-y| ≤ B := by
  obtain ⟨_,p,v,w,hv,hw,rfl⟩ := h
  refine ⟨30+|v.1|+|v.2|+|w.1|+|w.2|,by linarith [abs_nonneg v.1,abs_nonneg v.2,abs_nonneg w.1,abs_nonneg w.2],?_⟩
  intro x y
  obtain ⟨b,c,f,g⟩ := combination (abs_pos.mp p) (x-a.x) (y-a.y)
  refine ⟨_,(hv.scale ⌊b⌋).add (hw.scale ⌊c⌋),?_,?_⟩
  · simp only [slide,Prod.fst_add,Prod.smul_fst]
    simp only [zsmul_eq_mul]
    obtain ⟨b₁,b₂⟩ := abs_le.mp (floor_bound b v.1)
    obtain ⟨c₁,c₂⟩ := abs_le.mp (floor_bound c w.1)
    rw [abs_le]
    constructor <;> linarith [abs_nonneg v.2,abs_nonneg w.2]
  · simp only [slide,Prod.snd_add,Prod.smul_snd]
    simp only [zsmul_eq_mul]
    obtain ⟨b₁,b₂⟩ := abs_le.mp (floor_bound b v.2)
    obtain ⟨c₁,c₂⟩ := abs_le.mp (floor_bound c w.2)
    rw [abs_le]
    constructor <;> linarith [abs_nonneg v.1,abs_nonneg w.1]

def N (B L : ℝ) := ⌊L/(3*B)⌋₊ - 1

lemma scales {B L : ℝ} (p : 30 ≤ B) (q : 12*B < L) :
    0 < N B L ∧ 3*B*(N B L+1) ≤ L ∧ L ≤ 6*B*(N B L) := by
  have t : 0 < 3*B := by linarith
  have a : 4 ≤ L/(3*B) := (le_div_iff₀ t).mpr (by linarith)
  have b : 4 ≤ ⌊L/(3*B)⌋₊ := Nat.le_floor (by norm_num; exact a)
  refine ⟨by unfold N; omega,?_,?_⟩
  · rw [mul_comm,← le_div_iff₀ t]
    unfold N
    rw [Nat.cast_sub (by omega),Nat.cast_one,sub_add_cancel]
    exact Nat.floor_le (by linarith)
  · have x := (div_lt_iff₀ t).mp (Nat.lt_floor_add_one (L/(3*B)))
    have y : (4:ℝ) ≤ ⌊L/(3*B)⌋₊ := by exact_mod_cast b
    unfold N
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    linarith only [x,mul_le_mul_of_nonneg_right y (show 0 ≤ B by linarith),p]

lemma coordinate {B L : ℝ} (p : 30 ≤ B) (q : 12*B < L)
    (i : Fin (N B L)) {x : ℝ} (h : |x-3*B*(i.val+1)| ≤ B) : 12 < x ∧ x < L-12 := by
  have e : (i.val:ℝ)+1 ≤ N B L := by exact_mod_cast i.isLt
  have r := mul_le_mul_of_nonneg_left e (by linarith : 0 ≤ 3*B)
  obtain ⟨u,v⟩ := abs_le.mp h
  constructor <;> linarith [(scales p q).2.1,mul_nonneg (show 0 ≤ B by linarith)
    (Nat.cast_nonneg (α:=ℝ) i.val)]

lemma separate {B x : ℝ} (p : 30 ≤ B) {i j : ℕ}
    (a : |x-3*B*(i+1)| ≤ B) (b : |x-3*B*(j+1)| ≤ B) : i = j := by
  obtain ⟨u,v⟩ := abs_le.mp a
  obtain ⟨s,t⟩ := abs_le.mp b
  rcases lt_trichotomy i j with h|h|h
  · have e : (i:ℝ)+1 ≤ j := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_left e (show 0 ≤ B by linarith)]
  · exact h
  · have e : (j:ℝ)+1 ≤ i := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_left e (show 0 ≤ B by linarith)]

end Copies
end Disk123
