import Disk123.Power.OrbitCount

/-! Exact area via integral periods. The position terms telescope over
oppositely directed edges. The remaining determinant is divisible by six. -/
noncomputable section
open Finset Disk123.Table Disk123.Power
namespace Disk123.Winding

def edge (p q v : Point) := cut (p+q) v - cut p q

lemma telescope (p q r v w : Point) :
    cut v w = cut (v-(q-p)) (w-(r-q)) +
      (edge p q v + edge q r w + edge r p (-(v+w))) := by
  simp [edge,cut];ring

lemma opposite (p q v : Point) : edge q p (-v) = -edge p q v := by
  simp [edge,cut];ring

def embed (L : ℝ) (x : ℤ × ℤ) := shift L x.1 x.2
lemma inject {L : ℝ} (l : 0 < L) : Function.Injective (embed L) := by
  intro u v e
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  exact Prod.ext (Int.cast_injective (α:=ℝ) (mul_right_cancel₀ l.ne' a))
    (Int.cast_injective (α:=ℝ) (mul_right_cancel₀ l.ne' b))

lemma paired_area {D : Type} [Fintype D] (A : Equiv.Perm D) (b : D → ℝ)
    (rev : ∀ d, b (A d) = -b d) : (∑ d, b d) = 0 := by
  have h := Equiv.sum_comp A b
  simp only [rev,sum_neg_distrib] at h
  linarith only [h]

theorem quantized {D : Type} [Fintype D] (L : ℝ) (l : 0 < L)
    (A F : Equiv.Perm D) (invol : ∀ d, A (A d)=d) (nea : ∀ d, A d ≠ d)
    (cycle : ∀ d, F (F (F d))=d) (ne : ∀ d, F d ≠ d)
    (p v : D → Point) (rev : ∀ d, p (A d) = p (F d))
    (back : ∀ d, v (A d) = -v d) (close : ∀ d, v (F (F d)) = -(v d + v (F d)))
    (modulo : ∀ d, Power.congr L (v d) (p (F d)-p d))
    (pos : 0 < ∑ d, cut (v d) (v (F d))) :
    6*L^2 ≤ ∑ d, cut (v d) (v (F d)) := by
  have mod' (d : D) : ∃ x : ℤ × ℤ, embed L x = v d - (p (F d)-p d) := by
    obtain ⟨m,n,g⟩ := modulo d
    exact ⟨(m,n), by rw [g,add_sub_cancel_left]; rfl⟩
  choose u hu using mod'
  have f (d : D) : u (A d) = -u d := by
    apply inject l
    have a : p (F (A d)) = p d := by rw [← rev,invol]
    rw [show embed L (-u d) = -embed L (u d) by simp [embed,shift],
      hu,hu,back,a,rev]
    abel
  have c (d : D) : u (F (F d)) = -(u d + u (F d)) := by
    apply inject l
    rw [show embed L (-(u d + u (F d))) = -(embed L (u d) + embed L (u (F d))) by
      simp [embed,shift,add_mul],hu,hu,hu,close,cycle]
    abel
  let b (d : D) := edge (p d) (p (F d)) (v d)
  have zero : (∑ d, b d) = 0 := by
    apply paired_area A
    intro d
    unfold b
    rw [← rev (A d),invol,rev,back,opposite]
  have t (d : D) : cut (v d) (v (F d)) =
      L^2 * (det (u d) (u (F d)) : ℝ) + (b d + b (F d) + b (F (F d))) := by
    have z := telescope (p d) (p (F d)) (p (F (F d))) (v d) (v (F d))
    unfold b
    rw [cycle,close]
    rw [← hu,← hu] at z
    rw [z]
    congr 1
    simp [embed,shift,cut,det];ring
  have s := sum_congr (s₁:=univ) rfl (fun d _ => t d)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← Finset.mul_sum,
    Equiv.sum_comp F b,Atlas.twice F b,zero,add_zero,add_zero,add_zero,← Int.cast_sum] at s
  rw [s] at pos ⊢
  have k : 0 < ∑ d, det (u d) (u (F d)) := by
    exact_mod_cast pos_of_mul_pos_right pos (sq_nonneg L)
  rw [mul_comm 6]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast six F A invol nea cycle ne u f c k)
    (sq_nonneg L)

end Disk123.Winding
