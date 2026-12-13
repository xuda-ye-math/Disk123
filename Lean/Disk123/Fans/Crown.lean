import Disk123.Fans.Graph

/-!
A crown uses any finite cyclic indexing. Allowing an arbitrary permutation
(instead of requiring one cycle) gives a slightly stronger result. The six
different adjacent pairs are indexed by their products 1,2,3,4,6,9.
-/
noncomputable section
open Real Finset
namespace Disk123.Table

def θ (i j k : Letter) :=
  ang (R i+R j) (R j+R k) (R i+R k)

def microradians (i j k : Letter) :=
  if i.val = 0 then pairRow (R j*R k) 1047197 1230959 1318116 1459455 1570796 1696124
  else if i.val = 1 then pairRow (R j*R k) 679673 841068 927295 1047197 1159279 1287002
  else pairRow (R j*R k) 505360 643501 722734 823033 927295 1047197

lemma bound_of_tests {x b : ℝ} (hl : 0 ≤ b) (hu : b+1 ≤ 2000000)
    (l : x ≤ Taylor.C 9 (b/1000000)) (u : Taylor.C 8 ((b+1)/1000000) ≤ x) :
    1000000 * arccos x ∈ Set.Icc b (b+1) := by
  have a := Taylor.lower 4 (by positivity) (by linarith [pi_gt_d2]) l
  have c := Taylor.upper 4 (by positivity) (by linarith [pi_gt_d2]) u
  constructor <;> linarith only [a,c]

set_option maxHeartbeats 5000000 in
theorem tight_bounds (i j k : Letter) :
    1000000 * θ i j k ∈ Set.Icc (microradians i j k) (microradians i j k + 1) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> apply bound_of_tests <;>
    norm_num [microradians,pairRow,cosine,R,Taylor.C,Nat.factorial]

structure Crown (Z : Type) where
  i : Letter
  w : Z → Letter
  u : Z → Letter
  next : Equiv.Perm Z

namespace Crown
variable {Z : Type} (c : Crown Z)

def patch (z : Z) := Patch.mk c.i (c.w z) (c.w (c.next.symm z)) (c.w (c.next z))
  (c.w (c.next.symm (c.next.symm z))) (c.w (c.next (c.next z)))
  (c.u (c.next.symm z)) (c.u z)

lemma connect (z : Z) : target (c.patch z) = source (c.patch (c.next z)) := by
  simp only [target,source,patch,Equiv.symm_apply_apply]

def angle (z : Z) := θ c.i (c.w z) (c.w (c.next z))
def cost (z : Z) := allocation (R c.i) (R (c.w z)) (R (c.w (c.next z))) + W (c.patch z)

variable [Fintype Z]
/-- Vertex balance Ψ_v = ∑_z (V_i(w_z, w_{z+1}) + W_z). -/
def balance := ∑ z, c.cost z
/-- Tight angle defect Δ_v = 2π - ∑_z θ_i⁰(w_z, w_{z+1}). -/
def defect := 2*π - ∑ z, c.angle z
/-- Vertex shortfall L_v = [-Ψ_v]_+. -/
abbrev shortfall := max 0 (-c.balance)

lemma sum_of_steps (p : ℕ → ℝ) (cost : Z → ℝ)
    (h : ∀ z, p (target (c.patch z)) ≤ p (source (c.patch z)) + cost z) :
    0 ≤ ∑ z, cost z := by
  have hh := sum_le_sum (s:=univ) (fun z _ => h z)
  simp only [c.connect,sum_add_distrib] at hh
  have he := Equiv.sum_comp c.next (fun z => p (source (c.patch z)))
  linarith only [he,hh]

end Crown
end Disk123.Table
