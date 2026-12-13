import Disk123.Words.Scan

/-! Reconcile the abstract walk with an actual marked cyclic word.
The initial step is the predecessor of the marked step. -/
noncomputable section
namespace Disk123.Word
open Real Finset Disk123.Table Disk123.Fixed

variable {n : ℕ} (c : Crown (Fin n))
def stateAt (z : Fin n) : Four :=
  ⟨c.w (c.next.symm (c.next.symm z)),c.w (c.next.symm z),c.w z,c.w (c.next z)⟩
def extAt (z : Fin n) := c.w (c.next (c.next z))
def tipAt (z : Fin n) := c.u (c.next.symm z)

lemma shift (z : Fin n) : stateAt c (c.next z) = (stateAt c z).next (extAt c z) := by
  simp [stateAt,Four.next,extAt]
def walkSum (z : Fin n) (k : ℕ) : V :=
  ⟨∑ u ∈ range k, c.angle (c.next^[u] z),∑ u ∈ range k, c.floorAt (c.next^[u] z),
    ∑ u ∈ range k, c.cost (c.next^[u] z)⟩

lemma step_sum (z : Fin n) (k : ℕ) :
    walkSum c z (k+1) =
      arc c.i (stateAt c z) (extAt c z) (tipAt c z) (tipAt c (c.next z)) +
      walkSum c (c.next z) k := by
  ext <;> simp only [walkSum,angle_add,floor_add,cost_add,sum_range_succ',
      Function.iterate_succ_apply,Function.iterate_zero_apply,arc,stateAt,extAt,
      tipAt,Equiv.symm_apply_apply,Four.patch,Crown.angle,Crown.cost,Crown.floorAt,Crown.patch]
  all_goals exact add_comm _ _

lemma itinerary (z : Fin n) (k : ℕ) :
    Walk c.i k (stateAt c z) (tipAt c z) (stateAt c (c.next^[k] z)) (tipAt c (c.next^[k] z))
      (walkSum c z k) := by
  induction k generalizing z with
  | zero =>
    rw [show walkSum c z 0 = 0 by simp [walkSum]; rfl]
    exact Walk.nil _ _
  | succ k ih =>
    rw [step_sum,Function.iterate_succ_apply]
    apply Walk.cons
    have h := ih (c.next z)
    rw [shift] at h
    exact h

open Fin.NatCast
lemma shift_full [NeZero n] (h : c.next = finRotate n) (z : Fin n) (k : ℕ) :
    c.next^[k] z = z+(k:Fin n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,h,finRotate_apply,add_assoc]
    congr 1
    apply Fin.ext
    simp only [Fin.val_add,Fin.val_natCast,Fin.val_one']
    rw [← Nat.add_mod]

lemma turn_sum (h : c.next = finRotate n) (z : Fin n) (f : Fin n → ℝ) :
    ∑ k ∈ range n, f (c.next^[k] z) = ∑ t, f t := by
  let _ := z.neZero
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [shift_full c h,Fin.cast_val_eq_self]
  exact Equiv.sum_comp (Equiv.addLeft z) f

def total : V := ⟨∑ z, c.angle z,∑ z, c.floorAt z,c.balance⟩
lemma entire (h : c.next = finRotate n) (z : Fin n) : walkSum c z n = total c := by
  unfold walkSum total Crown.balance
  rw [turn_sum c h z c.angle, turn_sum c h z c.floorAt, turn_sum c h z c.cost]

lemma loop_end (h : c.next = finRotate n) (z : Fin n) : c.next^[n] z = z := by
  let _ := z.neZero
  rw [shift_full c h,Fin.natCast_self,add_zero]

def sourceSeed (m : Mark) : Seed :=
  ⟨m.c.i,stateAt m.c (m.c.next.symm m.z), m.c.w (m.c.next m.z),extAt m.c m.z,
    extAt m.c (m.c.next m.z)⟩

def remainder (m : Mark) := walkSum m.c (m.c.next (m.c.next m.z)) (m.n-3)

lemma tail_walk (m : Mark) (g : m.ok) :
    Walk (sourceSeed m).i (m.n-3) (sourceSeed m).t3 m.B.2 (sourceSeed m).s m.A.2 (remainder m) := by
  let z := m.c.next.symm m.z
  have h : m.c.next^[m.n-3] (m.c.next (m.c.next m.z)) = z := by
    have q := loop_end m.c g.2.1 z
    have n3 := g.1
    have w : m.c.next^[m.n-3+1+1+1] z = z := by
      rw [show m.n-3+1+1+1 = m.n by omega,q]
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,
      Function.iterate_succ_apply,show m.c.next z = m.z from m.c.next.apply_symm_apply _] at w
    exact w
  have p := itinerary m.c (m.c.next (m.c.next m.z)) (m.n-3)
  rw [h] at p
  simpa [sourceSeed,Mark.B,Mark.A,tipAt,remainder,z,Seed.t3,Seed.t2,Seed.t1,Four.next,stateAt,extAt] using p

lemma full_sum (m : Mark) (g : m.ok) :
    lead (sourceSeed m) m.A.2 m.t.c m.t.d m.B.2 + remainder m = total m.c := by
  have n3 := g.1
  let z := m.c.next.symm m.z
  have q : walkSum m.c z (m.n-3+1+1+1) = total m.c := by
    rw [show m.n-3+1+1+1 = m.n by omega,entire m.c g.2.1]
  rw [step_sum,step_sum,step_sum] at q
  simpa [lead,V_assoc,sourceSeed,Mark.B,Mark.A,Mark.t,Crown.patch,tipAt,remainder,z,
    Seed.t2,Seed.t1,Four.next,stateAt,extAt] using q

def ordinary (m : Mark) := ¬ (m.c.i.val ≠ 0 ∧ m.c.defect < -threshold m.c.i)

lemma ordinary_paid {m : Mark} (g : m.ok) (p : ordinary m) :
    Paid (sourceSeed m) m.A.2 m.t.c m.t.d m.B.2 (total m.c) generated := by
  have hn := m.c.degree g.2.2
  rw [Fintype.card_fin] at hn
  have ok : Admissible (sourceSeed m).i (total m.c) := by
    refine ⟨g.2.2,?_,m.c.near_balance⟩
    intro h
    have q : -threshold m.c.i ≤ m.c.defect := not_lt.mp (fun z => p ⟨h,z⟩)
    change (∑ z, m.c.angle z) ≤ 2*π+threshold m.c.i
    unfold Crown.defect at q
    linarith
  rw [← full_sum m g] at ok ⊢
  exact enrolled (tail_walk m g) (by omega) ok
end Disk123.Word
