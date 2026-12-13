import Certified.Intervals.Pay
import Certified.Fans.RequestProof

/-! Validation of simultaneous upper bounds from the immutable list.
Four independent maxima suffice on easy patches. In the other case
the two sums have to share the same two tags. -/
namespace Disk123.Catalog
open Disk123.Word Disk123.Table Disk123.Fan Disk123.Fixed

lemma upperN_eq (x y : ℕ) : upperN x y = max x y := by
  unfold upperN
  by_cases h : x ≤ y
  · rw [Nat.ble_eq.mpr h,max_eq_right h]; rfl
  · have u : Nat.ble x y = false := Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp h)
    rw [u,max_eq_left (not_le.mp h).le]; rfl
lemma lowerN_eq (x y : ℕ) : lowerN x y = min x y := by
  unfold lowerN
  by_cases h : x ≤ y
  · rw [Nat.ble_eq.mpr h,min_eq_left h]; rfl
  · have u : Nat.ble x y = false := Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp h)
    rw [u,min_eq_right (not_le.mp h).le]; rfl

variable {book : Book} {first : Bool} {g : ℤ} {s k n : ℕ} {x y : Bid} {l r : List Bid}

lemma quote_ge (h : Within x y) (a : 0 ≤ g) :
    due first g x ≤ (quoteN first g.toNat y : ℤ) := by
  have u : x.rate*g ≤ (y.rate.toNat*g.toNat : ℕ) := by
    push_cast
    rw [Int.toNat_of_nonneg a]
    exact mul_le_mul_of_nonneg_right (h.2.trans (Int.self_le_toNat _)) a
  cases first
  · simp only [quoteN,due,Bool.false_eq_true,ite_false,lowerN_eq,Nat.cast_min]
    refine min_le_min ?_ u
    push_cast
    exact mul_le_mul_of_nonneg_right (h.1.trans (Int.self_le_toNat _)) (by decide : 0 ≤ S)
  · exact u

lemma best_ge (h : y ∈ r) (g : ℕ) :
    quoteN first g y ≤ best first g r := by
  induction r with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons z r ih =>
    rw [best,upperN_eq]
    rcases List.mem_cons.mp h with rfl|m
    · exact le_max_left _ _
    exact (ih m).trans (le_max_right _ _)

lemma quote_zero (x : Bid) : quoteN first 0 x = 0 := by
  cases first <;> simp [quoteN,lowerN_eq]

lemma total_eq : totalN first n k s = best first n (atSlot k s) := by
  have e (z : List Bid) : best first 0 z = 0 := by
    induction z with
    | nil => rfl
    | cons b bs ih => simp [best,upperN_eq,quote_zero,ih]
  by_cases q : n=0
  · subst n; rw [e]; rfl
  · have h : (n==0) = false := by simp [q]
    rw [totalN,h]; rfl

lemma best_bound (p : Below l r) (a : 0 ≤ g) :
    claim first g l ≤ (best first g.toNat r : ℤ) := by
  induction l with
  | nil => exact Int.natCast_nonneg _
  | cons w z ih =>
    rw [claim]
    obtain ⟨v,m,h⟩ := p w List.mem_cons_self
    exact max_le ((quote_ge h a).trans (Int.ofNat_le.mpr (best_ge m _)))
      (ih (fun b e => p _ (List.mem_cons_of_mem _ e)))

lemma priced (ok : Safe book) (a : 0 ≤ g) :
    claim first g (book.read k s) ≤ (totalN first g.toNat k s : ℤ) := by
  rw [total_eq]; exact best_bound (ok k s) a

lemma endpoint (ok : Safe book) (p : Patch) {e : Ends} (h : 0 ≤ e.down)
    (l : 0 ≤ e.up) :
    radial book first p e s ≤ (allowance first p e s : ℤ) := by
  simp only [allowance,upperN_eq,Nat.cast_max,radial]
  refine max_le_max ?_ (max_le_max (priced ok h) (priced ok l))
  push_cast; rw [Int.toNat_of_nonneg h]
  exact mul_le_mul_of_nonneg_right (Int.self_le_toNat _) h

def Natural (l : Limits) : Prop :=
  0 ≤ l.x.down ∧ 0 ≤ l.x.up ∧ 0 ≤ l.y.down ∧ 0 ≤ l.y.up ∧
  0 ≤ l.z ∧ 0 ≤ l.t ∧ 0 ≤ l.price

structure Over (f : FourCosts) (v : Prices) : Prop where
  x : ∀ j, f.x j ≤ (v.x j : ℤ)
  y : ∀ j, f.y j ≤ (v.y j : ℤ)
  z : ∀ j, f.z j ≤ (v.z j : ℤ)
  t : ∀ j, f.t j ≤ (v.t j : ℤ)

lemma estimate_ok (ok : Safe book) (p : Patch) {l : Limits} (h : Natural l) :
    Over (costs book l p) (estimate l p) := by
  obtain ⟨a,b,c,d,e,f,_⟩ := h
  exact ⟨fun j => endpoint (s:=j) (first:=l.first) (e:=l.x) ok p a b,
    fun j => endpoint (s:=j) (first:=l.first) (e:=l.y) ok p.rev.side c d,
    fun j => by
      dsimp only [costs,estimate,opposite]
      exact priced ok e,
    fun j => by
      dsimp only [costs,estimate,opposite]
      exact priced ok f⟩

lemma max3_ge {f : Letter → ℤ} {p : Letter → ℕ} (h : ∀ i, f i ≤ (p i : ℤ)) :
    high3 f ≤ (max3 p : ℤ) := by
  simp only [max3,upperN_eq,high3,Nat.cast_max]
  exact max_le_max (h _) (max_le_max (h _) (h _))
lemma max9_ge {f : Tag → ℤ} {p : Tag → ℕ} (h : ∀ i, f i ≤ (p i : ℤ)) :
    high f ≤ (max9 p : ℤ) := by
  exact max3_ge fun a => max3_ge fun b => h (a,b)
lemma all9_of {f : Tag → Bool} (h : ∀ a, f a) : all9 f := by
  unfold all9
  apply three <;> apply three <;> apply h

variable {p : ℤ} {q : FourCosts} {v : Prices}
lemma free_ok (h : Over q v) (a : 0 ≤ p) (e : free v p.toNat) :
    q.x 81 + q.y 81 + q.z 81 + q.t 81 ≤ p := by
  have g := Int.ofNat_le.mpr (Nat.ble_eq.mp e)
  rw [Int.toNat_of_nonneg a] at g
  push_cast at g
  exact (add_le_add (add_le_add (add_le_add (h.x _) (h.y _)) (h.z _)) (h.t _)).trans g

lemma bind_ok (h : Over q v) (a : 0 ≤ p) (e : Catalog.bind v p.toNat) :
    joint q p := by
  unfold joint
  refine all9_of fun A => all9_of fun C => ?_
  have g := Int.ofNat_le.mpr (Nat.ble_eq.mp (all9_sound (all9_sound e A) C))
  rw [Int.toNat_of_nonneg a] at g
  push_cast at g
  apply decide_eq_true
  simp only [read_table]
  refine le_trans ?_ g
  refine add_le_add (max9_ge fun B => ?_) (max9_ge fun D => ?_)
  · push_cast; exact add_le_add (h.x _) (h.t _)
  · push_cast; exact add_le_add (h.y _) (h.z _)

lemma budget_ok {l : Limits} {x : Patch} (ok : Safe book) (h : Natural l)
    (v : free (estimate l x) l.price.toNat ∨ Catalog.bind (estimate l x) l.price.toNat) :
    passes book l x := by
  have r := estimate_ok ok x h
  have u := h.2.2.2.2.2.2
  exact Bool.or_eq_true_iff.mpr (v.imp (fun z => decide_eq_true (free_ok r u z)) (bind_ok r u))

end Disk123.Catalog
