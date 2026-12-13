import Disk123.Words.Orbit

/-!
Exact minimization over outer letters, supplementing the lower bounds
used by the certificate. The matrices have real entries. Their product
has an infinite off-diagonal for a path of length zero. No sentinel
integer or numerical approximation is used here.
-/
noncomputable section
namespace OuterWords
open Disk123 Disk123.Table Disk123.Word Finset

/-- A lower bound with an attaining argument whenever the bound is finite.
An infinite minimum thus signifies the empty feasible set. -/
structure Minimum {α : Type} (ok : α → Prop) (f : α → ℝ) (m : WithTop ℝ) : Prop where
  lower : ∀ u, ok u → m ≤ ↑(f u)
  attained : m ≠ ⊤ → ∃ u, ok u ∧ m = ↑(f u)

lemma Minimum.infinite {α : Type} {ok : α → Prop} {f : α → ℝ} {m : WithTop ℝ}
    (h : Minimum ok f m) : m = ⊤ ↔ ¬ ∃ u, ok u := by
  constructor
  · rintro rfl ⟨u,hu⟩
    exact (not_le.mpr (WithTop.coe_lt_top _)) (h.lower u hu)
  · intro g
    by_contra hv
    obtain ⟨u,s,_⟩ := h.attained hv
    exact g ⟨u,s⟩

abbrev Matrix := Letter → Letter → ℝ
abbrev Path := ℕ → Letter

def least (f : Letter → WithTop ℝ) := min (f 0) (min (f 1) (f 2))

lemma least_le (f : Letter → WithTop ℝ) (i : Letter) : least f ≤ f i := by
  fin_cases i
  · exact min_le_left _ _
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (min_le_right _ _)

lemma choose (f : Letter → WithTop ℝ) : ∃ i, least f = f i := by
  unfold least
  rcases min_choice (f 0) (min (f 1) (f 2)) with a | a
  · exact ⟨0,a⟩
  · rcases min_choice (f 1) (f 2) with b | b
    · exact ⟨1,a.trans b⟩
    · exact ⟨2,a.trans b⟩

/-- Entry of the product starting at t and having n factors. -/
def product (M : ℕ → Matrix) (t n : ℕ) (a b : Letter) : WithTop ℝ :=
  match n with
  | 0 => if a = b then 0 else ⊤
  | n+1 => least fun j => ↑(M t a j) + product M (t+1) n j b

def sumCost (M : ℕ → Matrix) (t n : ℕ) (u : Path) :=
  ∑ j ∈ range n, M (t+j) (u j) (u (j+1))

def drop (u : Path) (j : ℕ) := u (j+1)

lemma head (M : ℕ → Matrix) (t n : ℕ) (u : Path) :
    sumCost M t (n+1) u = M t (u 0) (u 1) + sumCost M (t+1) n (drop u) := by
  rw [sumCost, sum_range_succ', add_comm]
  simp only [sumCost, drop, add_zero, Nat.add_right_comm t 1, add_assoc]

theorem path_minimum (M : ℕ → Matrix) (t n : ℕ) (a b : Letter) :
    Minimum (fun u : Path => u 0 = a ∧ u n = b) (sumCost M t n)
      (product M t n a b) := by
  induction n generalizing t a with
  | zero =>
    constructor
    · rintro u ⟨rfl,rfl⟩
      simp [product,sumCost]
    · intro h
      by_cases he : a = b
      · exact ⟨fun _ => a,⟨rfl,he⟩,by simp [product,he,sumCost]⟩
      · simp [product,he] at h
  | succ n ih =>
    let f (j : Letter) := (↑(M t a j) : WithTop ℝ) + product M (t+1) n j b
    rw [product]
    constructor
    · rintro u ⟨hs,he⟩
      refine (least_le f (u 1)).trans ?_
      rw [head,hs,WithTop.coe_add]
      exact add_le_add_right ((ih (t+1) (u 1)).lower (drop u) ⟨rfl,he⟩) _
    · intro h
      obtain ⟨j,hj⟩ := choose f
      have finite : product M (t+1) n j b ≠ ⊤ := by
        intro ht
        exact h (hj.trans (by simp [f,ht]))
      obtain ⟨v,⟨hv,hw⟩,he⟩ := (ih (t+1) j).attained finite
      let u : Path := fun k => Nat.casesOn k a (fun r => v r)
      have hu : u 1 = j := hv
      refine ⟨u,⟨rfl,hw⟩,hj.trans ?_⟩
      rw [head,hu,WithTop.coe_add]
      exact congrArg (fun x : WithTop ℝ => (↑(M t a j) : WithTop ℝ) + x) he

/-- Closing a path takes the minimum on the diagonal. -/
def traceMin (M : ℕ → Matrix) (n : ℕ) := least fun a => product M 0 n a a

theorem loop_minimum (M : ℕ → Matrix) (n : ℕ) :
    Minimum (fun u : Path => u n = u 0) (sumCost M 0 n) (traceMin M n) := by
  constructor
  · intro u h
    exact (least_le (fun a => product M 0 n a a) (u 0)).trans
      ((path_minimum M 0 n (u 0) (u 0)).lower u ⟨rfl,h⟩)
  · intro h
    obtain ⟨a,ha⟩ := choose (fun a => product M 0 n a a)
    obtain ⟨u,⟨hs,he⟩,ht⟩ := (path_minimum M 0 n a a).attained
      (fun ht => h (ha.trans ht))
    exact ⟨u,he.trans hs.symm,ha.trans ht⟩

def four (e c d f : Letter) (u : Path) := u 0 = e ∧ u 1 = c ∧ u 2 = d ∧ u 3 = f

def markedMin (M : ℕ → Matrix) (r : ℕ) (e c d f : Letter) : WithTop ℝ :=
  ↑(M 0 e c + M 1 c d + M 2 d f) + product M 3 r f e

lemma split (M : ℕ → Matrix) (r : ℕ) (u : Path) :
    sumCost M 0 (r+3) u =
      M 0 (u 0) (u 1) + M 1 (u 1) (u 2) + M 2 (u 2) (u 3)
      + sumCost M 3 r (drop (drop (drop u))) := by
  rw [head,head,head]
  simp only [drop,add_assoc]
  rfl

/-- Prescribing four successive letters leaves three fixed steps and a return path. -/
theorem marked_minimum (M : ℕ → Matrix) (r : ℕ) (e c d f : Letter) :
    Minimum (fun u => four e c d f u ∧ u (r+3) = u 0) (sumCost M 0 (r+3))
      (markedMin M r e c d f) := by
  have back := path_minimum M 3 r f e
  constructor
  · rintro u ⟨⟨a,b,g,h⟩,z⟩
    rw [split,a,b,g,h,WithTop.coe_add]
    exact add_le_add_right (back.lower (drop (drop (drop u))) ⟨h,z.trans a⟩) _
  · intro ht
    obtain ⟨v,⟨h,z⟩,b⟩ := back.attained (fun hi => ht (by simp [markedMin,hi]))
    let u : Path
      | 0 => e
      | 1 => c
      | 2 => d
      | j+3 => v j
    refine ⟨u,⟨⟨rfl,rfl,rfl,h⟩,z⟩,?_⟩
    rw [split,show u 3 = f from h,WithTop.coe_add]
    exact congrArg (fun x : WithTop ℝ => (↑(M 0 e c + M 1 c d + M 2 d f) : WithTop ℝ) + x) b

theorem three (M : ℕ → Matrix) (e c d f : Letter) :
    markedMin M 0 e c d f = ⊤ ↔ e ≠ f := by
  by_cases h : f = e
  · simp [markedMin,product,h]
  · simp [markedMin,product,h,Ne.symm h]

/-! Relate the preceding minimization to the actual balance Ψ_v. The rotation
starts at the state holding the first prescribed outer letter. The first
matrix belongs to the following inner letter. -/
variable {n : ℕ} (C : Crown (Fin n)) (z : Fin n)

def coeff (i j k : Letter) : ℝ :=
  if R i = 2 then
    if R j*R k = 3 then 1 else if R j*R k = 9 then -2 else 0
  else 0

def rational (i j k : Letter) : ℝ :=
  if R i = 1 then pairRow (R j*R k) 538 (-1232) (-1852) (-1530) (-4971) (-8942) / 100000
  else if R i = 2 then pairRow (R j*R k) 2589 949 4256 2166 298 (-5222) / 100000
  else pairRow (R j*R k) (-653) 715 475 5114 2611 4627 / 100000

lemma share_split (i j k : Letter) :
    allocation (R i) (R j) (R k) = coeff i j k * X₀ + rational i j k := by
  unfold allocation coeff rational
  split_ifs <;> linarith

def s := ∑ q, coeff C.i (C.w q) (C.w (C.next q))

def atCorner (q : Fin n) (a b : Letter) :=
  rational C.i (C.w q) (C.w (C.next q)) +
    W { C.patch q with c := a, d := b }

def mats (k : ℕ) : Matrix := atCorner C (C.next^[k] (C.next z))

def states (u : Fin n → Letter) (k : ℕ) := u (C.next^[k] z)
def balance (u : Fin n → Letter) := ({ C with u := u } : Crown (Fin n)).balance

lemma balance_eq (rot : C.next = finRotate n) (u : Fin n → Letter) :
    balance C u = s C * X₀ + sumCost (mats C z) 0 n (states C z u) := by
  let g (q : Fin n) := atCorner C q (u (C.next.symm q)) (u q)
  have each (q : Fin n) :
      ({ C with u := u } : Crown (Fin n)).cost q =
      coeff C.i (C.w q) (C.w (C.next q)) * X₀ + g q := by
    simp only [Crown.cost,share_split,g,atCorner,Crown.patch,add_assoc]
  unfold balance Crown.balance
  simp_rw [each]
  rw [sum_add_distrib,s,sum_mul,← turn_sum C rot (C.next z) g]
  congr 1
  apply sum_congr rfl
  intro j _
  dsimp only [mats,states,g]
  rw [zero_add,← Function.iterate_succ_apply C.next j z,Function.iterate_succ_apply']
  simp only [Equiv.symm_apply_apply]

/-- Every closed sequence of states is realized by an outer word. The
last occurrence of the initial state is deliberately included. -/
lemma realize (rot : C.next = finRotate n) (v : Path) (hv : v n = v 0) :
    ∃ u, ∀ k ≤ n, states C z u k = v k := by
  let _ := z.neZero
  refine ⟨fun q => v (q - z).val,?_⟩
  intro k hk
  rcases eq_or_lt_of_le hk with rfl | lt
  · rw [states,loop_end C rot z,hv]
    simp
  · rw [states,shift_full C rot z]
    simp only [add_sub_cancel_left, Fin.val_natCast, Nat.mod_eq_of_lt lt]

lemma read_back (v w : Path) (h : ∀ k ≤ n, v k = w k) :
    sumCost (mats C z) 0 n v = sumCost (mats C z) 0 n w := by
  unfold sumCost
  apply sum_congr rfl
  intro k hk
  have le := mem_range.mp hk
  rw [h k le.le,h (k+1) le]

lemma transport (rot : C.next = finRotate n)
    (P : Path → Prop)
    (depends : ∀ v w, (∀ k ≤ n, v k = w k) → P v → P w)
    (m : WithTop ℝ)
    (h : Minimum (fun u => P u ∧ u n = u 0) (sumCost (mats C z) 0 n) m) :
    Minimum (fun u => P (states C z u)) (balance C) (↑(s C * X₀) + m) := by
  constructor
  · intro u hu
    have he : states C z u n = states C z u 0 := by
      rw [states,states,loop_end C rot z,Function.iterate_zero_apply]
    rw [balance_eq C z rot u,WithTop.coe_add]
    exact add_le_add_right (h.lower _ ⟨hu,he⟩) _
  · intro ht
    obtain ⟨v,⟨hp,he⟩,hm⟩ := h.attained (fun g => ht (by simp [g]))
    obtain ⟨u,hu⟩ := realize C z rot v he
    refine ⟨u,depends v _ (fun k hk => (hu k hk).symm) hp,?_⟩
    rw [balance_eq C z rot u,read_back C z _ v hu,WithTop.coe_add,hm]

/-- Exact least balance over all outer words. The predicate is unrestricted. -/
theorem unrestricted (rot : C.next = finRotate n) :
    Minimum (fun _ => True) (balance C) (↑(s C * X₀) + traceMin (mats C z) n) := by
  apply transport C z rot (fun _ => True) (fun _ _ _ _ => trivial)
  simpa only [true_and] using loop_minimum (mats C z) n

/-- The four letters occupy cyclic positions z, z+1, z+2, z+3.
The mark in the written proof is the third of these positions. -/
theorem prescribed (rot : C.next = finRotate n) (hn : 3 ≤ n) (e c d f : Letter) :
    Minimum (fun u => four e c d f (states C z u)) (balance C)
      (↑(s C * X₀) + markedMin (mats C z) (n-3) e c d f) := by
  apply transport C z rot (four e c d f)
  · intro v w he hv
    unfold four
    rw [← he 0 (by omega),← he 1 (by omega),← he 2 (by omega),← he 3 hn]
    exact hv
  · simpa only [Nat.sub_add_cancel hn] using marked_minimum (mats C z) (n-3) e c d f

theorem consistent (rot : C.next = finRotate n) (hn : 3 ≤ n) (e c d f : Letter) :
    (∃ u, four e c d f (states C z u)) ↔ (n ≠ 3 ∨ e = f) := by
  have crit := (prescribed C z rot hn e c d f).infinite
  by_cases eq : n = 3
  · subst n
    have h : (↑(s C * X₀) + markedMin (mats C z) 0 e c d f : WithTop ℝ) = ⊤ ↔
        e ≠ f := by
      rw [WithTop.add_eq_top,three]
      exact or_iff_right WithTop.coe_ne_top
    simp only [Nat.sub_self] at crit
    exact (not_iff_not.mp (by simpa using crit.symm.trans h))
  · let v : Path := fun i => if i = 1 then c else if i = 2 then d else if i = 3 then f else e
    have h : v n = v 0 := by simp [v,show n ≠ 1 by omega,show n ≠ 2 by omega,eq]
    obtain ⟨u,hu⟩ := realize C z rot v h
    refine iff_of_true ⟨u,?_⟩ (Or.inl eq)
    unfold four
    rw [hu 0 (by omega),hu 1 (by omega),hu 2 (by omega),hu 3 hn]
    exact ⟨rfl,rfl,rfl,rfl⟩

#print axioms unrestricted
#print axioms prescribed
#print axioms consistent
end OuterWords
