import Certified.Fans.Search
import Disk123.Edges.Cover

/-!
A proposed list can overestimate the requested amounts. Every write
must fit both the unconditional list and the list for its two tags.
-/
namespace Disk123.Catalog
open Disk123.Word Disk123.Table Disk123.Fan

def Within (x y : Bid) := x.cap ≤ y.cap ∧ x.rate ≤ y.rate
def Below (l r : List Bid) := ∀ x ∈ l, ∃ y ∈ r, Within x y
def Safe (b : Book) := ∀ k s, Below (b.read k s) (atSlot k s)
def Respects (v : Action) := ∀ b, Safe b → Safe (v.run b)
variable {x y : Bid} {l : List Bid} {k s n w : ℕ} {b : Book}

lemma entry_nonneg (h : y ∈ bids n w) : 0 ≤ y.cap ∧ 0 ≤ y.rate := by
  induction n generalizing w with
  | zero => simp [bids] at h
  | succ n ih =>
    rw [bids] at h
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨Int.natCast_nonneg _,Int.natCast_nonneg _⟩
    exact ih h

lemma served (h : sufficient x (atSlot k s)) : ∃ y ∈ atSlot k s, Within x y := by
  obtain ⟨y,m,u⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,Nat.ble_eq] at u
  have p := entry_nonneg (n:=code (slot k s)%16) (w:=word (code (slot k s))) m
  refine ⟨y,m,?_⟩
  unfold Within
  omega

lemma belongs (h : y ∈ keep x l) : y=x ∨ y ∈ l := by
  induction l with
  | nil => simpa [keep] using h
  | cons a l ih =>
    rw [keep] at h
    split at h
    · exact .inr h
    split at h
    · exact (ih h).imp_right (List.mem_cons_of_mem _)
    rcases List.mem_cons.mp h with rfl|h
    · exact .inr List.mem_cons_self
    exact (ih h).imp_right (List.mem_cons_of_mem _)

lemma Safe.write (ok : Safe b) (h : sufficient x (atSlot k s)) : Safe (b.write k s x) := by
  intro i j v m
  dsimp only [Book.read,Book.write] at m
  rw [Array.getElem_modify] at m
  split at m
  next a =>
    rcases belongs m with rfl|p
    · have t : atSlot i j = atSlot k s := by unfold atSlot; rw [a]
      rw [t]; exact served h
    exact ok i j v p
  next => exact ok i j v m

lemma start_empty : Safe Book.empty := by
  intro i j v m
  simp [Book.read,Book.empty] at m

lemma note (h : fits k s x) : Respects (Action.save k s x) := by
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
  intro b p
  exact (p.write v).write u
lemma nothing : Respects Action.skip := fun _ p => p
lemma Respects.seq {v z : Action} (p : Respects v) (q : Respects z) : Respects (v.seq z) :=
  fun _ x => q _ (p _ x)
lemma together {v : Letter → Action} (ok : ∀ u, Respects (v u)) : Respects (Action.all v) := by
  intro b h
  exact ok 2 _ (ok 1 _ (ok 0 _ h))

variable {a : Front} {m : Mat} {g : Graph} {r : Seed} {neg : Bool} {gap cost : ℤ}
  {e c u f : Letter}

lemma record (ok : logOK r neg gap cost e c u f) :
    Respects (register r neg gap cost e c u f) := by
  dsimp only [logOK,register] at ok ⊢
  split at ok
  next p =>
    rw [ite_eq_left p]
    split at ok
    next q =>
      rw [ite_eq_left q]
      exact note ok
    next q =>
      rw [ite_eq_right q]
      obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok
      exact (note x).seq (note y)
  next p => rw [ite_eq_right p]; exact nothing

lemma many (ok : storeOK a m neg gap) : Respects (collect a m neg gap) := by
  exact together fun i => together fun j => together fun k => together fun l =>
    record (all3_sound (all3_sound (all3_sound (all3_sound ok i) j) k) l)

lemma inspected {z : Data} (ok : inspectOK a z) : Respects (inspect a z) := by
  have step (t u : Bool) (h : ℤ) :
      (if t then storeOK a z.m u h else true) = true →
        Respects (if t then collect a z.m u h else Action.skip) := by
    cases t
    · exact fun _ => nothing
    · exact fun p => many p
  dsimp only [inspectOK,inspect] at ok ⊢
  exact step _ _ _ ok

lemma brief_checked (ok : briefOK g a n) : Respects (brief g a n) := by
  unfold brief briefOK at *
  split at ok
  next p => rw [ite_eq_left p]; exact inspected ok
  next p => rw [ite_eq_right p]; exact nothing
end Disk123.Catalog
