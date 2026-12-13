import Disk123.Power.Main

/-! Divisibility on the sets of directed edges and corners. Each
orbit contributes twice or three times the same integer. -/
noncomputable section
open Finset
namespace Disk123.Winding
variable {D : Type} [Fintype D] (σ : Equiv.Perm D)

private def order (d : D) : ℕ := (Fintype.equivFin D d).val
private theorem separate {x y : D} (n : x ≠ y) : order x ≠ order y :=
  fun h => n ((Fintype.equivFin D).injective (Fin.ext h))

lemma paired (invol : ∀ d, σ (σ d)=d) (ne : ∀ d, σ d ≠ d)
    (f : D → ℤ) (same : ∀ d, f (σ d) = f d) : ∃ n : ℤ, ∑ d, f d = 2*n := by
  let g (d : D) := if order d < order (σ d) then f d else 0
  have b (d : D) : f d = g d + g (σ d) := by
    unfold g
    rw [invol,same]
    rcases lt_or_gt_of_ne (separate (ne d)) with h|h <;> simp [h,h.not_gt]
  refine ⟨∑ d, g d,?_⟩
  calc
    _ = ∑ d, (g d + g (σ d)) := sum_congr rfl (fun d _ => b d)
    _ = _ := by rw [sum_add_distrib,Equiv.sum_comp σ g,two_mul]

lemma triple (cycle : ∀ d, σ (σ (σ d))=d) (ne : ∀ d, σ d ≠ d)
    (f : D → ℤ) (same : ∀ d, f (σ d) = f d) : ∃ n : ℤ, ∑ d, f d = 3*n := by
  let g (d : D) := if order d < order (σ d) ∧ order d < order (σ (σ d)) then f d else 0
  have b (d : D) : f d = g d + g (σ d) + g (σ (σ d)) := by
    have n := separate (ne d)
    have m := separate (ne (σ d))
    have o := separate (ne (σ (σ d)))
    rw [cycle] at o
    unfold g
    simp only [cycle,same]
    split_ifs <;> omega
  refine ⟨∑ d, g d,?_⟩
  have s : (∑ d, g (σ (σ d))) = ∑ d, g d := Equiv.sum_comp (σ.trans σ) g
  calc
    _ = ∑ d, (g d + g (σ d)+g (σ (σ d))) := sum_congr rfl (fun d _ => b d)
    _ = _ := by rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp σ g,s];ring

def det (x y : ℤ × ℤ) := x.1*y.2-x.2*y.1
def prod (x : ℤ × ℤ) := x.1*x.2

theorem six (A : Equiv.Perm D) (invol : ∀ d, A (A d)=d) (nea : ∀ d, A d ≠ d)
    (cycle : ∀ d, σ (σ (σ d))=d) (ne : ∀ d, σ d ≠ d)
    (u : D → ℤ × ℤ) (flip : ∀ d, u (A d) = -u d)
    (close : ∀ d, u (σ (σ d)) = -(u d + u (σ d)))
    (pos : 0 < ∑ d, det (u d) (u (σ d))) :
    6 ≤ ∑ d, det (u d) (u (σ d)) := by
  have f (d : D) : det (u (σ d)) (u (σ (σ d))) = det (u d) (u (σ d)) := by
    rw [close];simp [det];ring
  have a (d : D) : prod (u (A d))=prod (u d) := by rw [flip];simp [prod]
  obtain ⟨i,h⟩ := paired A invol nea (fun d => prod (u d)) a
  obtain ⟨j,k⟩ := triple σ cycle ne (fun d => det (u d) (u (σ d))) f
  have b (d : D) : det (u d) (u (σ d)) = 2*((u d).1*(u (σ d)).2) +
      prod (u d) + prod (u (σ d)) - prod (u (σ (σ d))) := by
    rw [close];simp [det,prod];ring
  have g := sum_congr (s₁:=univ) rfl (fun d _ => b d)
  have v : (∑ d, prod (u (σ (σ d)))) = ∑ d, prod (u d) :=
    Equiv.sum_comp (σ.trans σ) (fun d => prod (u d))
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← Finset.mul_sum,v,
    Equiv.sum_comp σ (fun d => prod (u d)),h] at g
  omega
end Disk123.Winding
