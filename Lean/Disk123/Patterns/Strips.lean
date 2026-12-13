import Disk123.Plane.Coverage

/-!
Five times the real coordinates are integers. A row of large circles
has period 50 in these units. Consecutive rows are 24 units apart.
The next row of large circles starts either 18 or 32 units to the right,
which is a shift of -7 or +7 relative to the intermediate lattice.
-/
noncomputable section
namespace Disk123

structure Rows where
  origin : ℤ → ℤ
  step : ∀ n, origin (n+1) = origin n + 18 ∨ origin (n+1) = origin n + 32

namespace Rows
open Real
variable (u : Rows)

def offset (n : ℤ) (k : Fin 3) : ℤ :=
  if k = 0 then (if u.origin (n+1) = u.origin n + 32 then 16 else -16)
  else if k = 1 then 25 else 0
def height (k : Fin 3) : ℤ := if k = 0 then 12 else 0
def X (m n : ℤ) (k : Fin 3) := 50*m + u.origin n + u.offset n k
def Y (n : ℤ) (k : Fin 3) := 24*n + height k
def disk (m n : ℤ) (k : Fin 3) : Disk := ⟨u.X m n k / (5:ℝ), Y n k / (5:ℝ), kindR k⟩
def pattern := {d : Disk | ∃ m n : ℤ, ∃ k : Fin 3, u.disk m n k = d}

lemma offset_range (n : ℤ) (k : Fin 3) : -16 ≤ u.offset n k ∧ u.offset n k ≤ 25 := by
  unfold offset; split_ifs <;> omega
lemma height_range (k : Fin 3) : 0 ≤ height k ∧ height k ≤ 12 := by
  unfold height; split <;> omega

def same (k l : Fin 3) : ℤ :=
  if k=0 ∧ l≠0 ∨ k≠0 ∧ l=0 then (if k=1 ∨ l=1 then 9 else 16)
  else 5*(kindR k+kindR l)
def next (k l : Fin 3) : ℤ :=
  if l=0 then 0
  else if k=0 then (if l=1 then 9 else 16)
  else if k=l then (if k=2 then 18 else 0)
  else 7

lemma same_ok (k l : Fin 3) : 0 ≤ same k l ∧
    (5*(kindR k+kindR l))^2 ≤ same k l ^ 2 + (height k - height l)^2 := by
  fin_cases k <;> fin_cases l <;> decide +kernel

lemma next_ok (k l : Fin 3) : 0 ≤ next k l ∧
    (5*(kindR k+kindR l))^2 ≤ next k l ^ 2 + (height k - (24+height l))^2 := by
  fin_cases k <;> fin_cases l <;> decide +kernel

variable {m p n q : ℤ} {k l : Fin 3}

set_option maxHeartbeats 1800000 in
lemma same_row (ne : m ≠ p ∨ k ≠ l) (n : ℤ) :
    same k l ≤ u.X m n k - u.X p n l ∨ u.X m n k - u.X p n l ≤ -same k l := by
  fin_cases k <;> fin_cases l <;> norm_num [X,offset,same,kindR] at ne ⊢ <;> (try split_ifs) <;> omega

set_option maxHeartbeats 2000000 in
lemma next_row (k l : Fin 3) (m p n : ℤ) :
    next k l ≤ u.X m n k - u.X p (n+1) l ∨ u.X m n k - u.X p (n+1) l ≤ -next k l := by
  have j := u.step n
  fin_cases k <;> fin_cases l <;> norm_num [X,offset,next] <;> (try split_ifs) <;> omega

lemma forward (le : n ≤ q) (d : m ≠ p ∨ n ≠ q ∨ k ≠ l) :
    (5*(kindR k+kindR l))^2 ≤ (u.X m n k-u.X p q l)^2 + (Y n k-Y q l)^2 := by
  rcases le.eq_or_lt with rfl|h
  · refine (same_ok k l).2.trans (add_le_add (int_sq _ _ (same_ok k l).1
      (u.same_row (by omega : m ≠ p ∨ k ≠ l) n)) ?_)
    rw [Y,Y,add_sub_add_left_eq_sub]
  by_cases b : q=n+1
  · subst q
    refine (next_ok k l).2.trans (add_le_add (int_sq _ _ (next_ok k l).1
      (u.next_row k l m p n)) ?_)
    exact le_of_eq (by unfold Y; ring)
  obtain ⟨_,_,_,_,a,c,_⟩ := size_bounds k
  obtain ⟨_,_,_,_,e,f,_⟩ := size_bounds l
  have hy : Y n k - Y q l ≤ -30 := by unfold Y; have := height_range k; have := height_range l; omega
  exact (pow_le_pow_left₀ (show 0 ≤ 5*(kindR k+kindR l) by omega)
    (show 5*(kindR k+kindR l) ≤ 30 by omega) 2).trans
      ((int_sq 30 _ (by decide) (.inr hy)).trans (le_add_of_nonneg_left (sq_nonneg _)))

lemma apart (ne : m ≠ p ∨ n ≠ q ∨ k ≠ l) :
    ((u.disk m n k).r+(u.disk p q l).r)^2 ≤ distSq (u.disk m n k) (u.disk p q l) 0 0 := by
  have h : (5*(kindR k+kindR l))^2 ≤ (u.X m n k-u.X p q l)^2 + (Y n k-Y q l)^2 := by
    rcases le_total n q with e|e
    · exact u.forward e ne
    have t := u.forward e (by omega : p ≠ m ∨ q ≠ n ∨ l ≠ k)
    have rev (a b : ℤ) : (a-b)^2 = (b-a)^2 := by ring
    rwa [add_comm (kindR l),rev (u.X p q l),rev (Y q l)] at t
  have e : (5*((kindR k:ℝ)+kindR l))^2 ≤
      ((u.X m n k:ℝ)-u.X p q l)^2 + ((Y n k:ℝ)-Y q l)^2 := by exact_mod_cast h
  simp only [distSq,disk,add_zero]
  linarith only [e]

lemma distinct (h : u.disk m n k = u.disk p q l) : m=p ∧ n=q ∧ k=l := by
  by_contra! g
  have s := u.apart (by tauto : m ≠ p ∨ n ≠ q ∨ k ≠ l)
  rw [h] at s
  have a : 1 ≤ (u.disk p q l).r := radius_ge (size_bounds l).2.2.2.2.2.2
  simp only [distSq,sub_self,add_zero,zero_pow (by decide : 2 ≠ 0)] at s
  nlinarith

theorem packing : IsPacking u.pattern := by
  constructor
  · rintro _ ⟨m,n,k,rfl⟩
    exact (size_bounds k).2.2.2.2.2.2
  · rintro _ ⟨m,n,k,rfl⟩ _ ⟨p,q,l,rfl⟩ ne
    apply u.apart
    by_contra! h
    exact ne (by rw [h.1,h.2.1,h.2.2])

end Rows
end Disk123
