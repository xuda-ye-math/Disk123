import Engine.Book
import Disk123.Words.Matrix

/-!
Dominance pruning and the state-indexed book of possible payments.
A write is monotone. Hash collisions could only enlarge upper bounds.
Row 81 is used for the unconditional bound, rows 0..80 for shared labels.
-/
namespace Disk123.Word
open Disk123.Table Disk123.Fixed

def Holds (l : List Bid) (c d : ℝ) : Prop := ∃ b ∈ l, c ≤ r b.cap ∧ d ≤ r b.rate

theorem retained {x : Bid} {l : List Bid} {c h : ℝ}
    (p : (c ≤ r x.cap ∧ h ≤ r x.rate) ∨ Holds l c h) : Holds (keep x l) c h := by
  induction l with
  | nil =>
    simp [Holds] at p
    exact ⟨x,by simp [keep],p⟩
  | cons y ys ih =>
    have tail (s : List Bid) (q : Holds s c h) : Holds (y::s) c h := by
      obtain ⟨a,b,t⟩ := q
      exact ⟨a,List.mem_cons_of_mem _ b,t⟩
    rw [keep]
    split
    next u =>
      rcases p with ⟨a,b⟩|p
      · exact ⟨y,by simp,a.trans (r_le.mpr u.1),b.trans (r_le.mpr u.2)⟩
      · exact p
    next =>
      split
      next u =>
        apply ih
        rcases p with p|⟨z,hz,a,b⟩
        · exact .inl p
        rcases List.mem_cons.mp hz with rfl|hz
        · exact .inl ⟨a.trans (r_le.mpr u.1),b.trans (r_le.mpr u.2)⟩
        · exact .inr ⟨z,hz,a,b⟩
      next =>
        rcases p with p|⟨z,hz,a,b⟩
        · exact tail _ (ih (.inl p))
        rcases List.mem_cons.mp hz with rfl|hz
        · exact ⟨_,List.mem_cons_self,a,b⟩
        · exact tail _ (ih (.inr ⟨z,hz,a,b⟩))

namespace Book
instance : Preorder Book where
  le u v := ∀ k s c h, Holds (u.read k s) c h → Holds (v.read k s) c h
  le_refl _ := fun _ _ _ _ p => p
  le_trans _ _ _ a b := fun k s c h q => b k s c h (a k s c h q)

def Both (b : Book) (k s : ℕ) (c h : ℝ) :=
  Holds (b.read k 81) c h ∧ Holds (b.read k s) c h

variable {a b : Book} {k s : ℕ} {c h : ℝ} {x : Bid}

lemma Both.mono (u : a.Both k s c h) (l : a ≤ b) : b.Both k s c h :=
  ⟨l _ _ _ _ u.1,l _ _ _ _ u.2⟩

lemma le_write (b : Book) (k s : ℕ) (x : Bid) : b ≤ b.write k s x := by
  intro k' s' c h q
  dsimp only [read,write]
  rw [Array.getElem_modify]
  split
  · exact retained (.inr q)
  · exact q
lemma le_put (b : Book) (k s : ℕ) (x : Bid) : b ≤ b.put k s x :=
  (b.le_write k s x).trans (le_write _ _ _ _)

lemma wrote (b : Book) (k s : ℕ) (p : c ≤ r x.cap ∧ h ≤ r x.rate) :
    Holds ((b.write k s x).read k s) c h := by
  dsimp only [read,write]
  rw [Array.getElem_modify,ite_eq_left rfl]
  exact retained (.inl p)
lemma stored (b : Book) (k s : ℕ) (p : c ≤ r x.cap ∧ h ≤ r x.rate) :
    (b.put k s x).Both k s c h :=
  ⟨wrote _ k 81 p,(le_write _ k 81 x) k s c h (b.wrote k s p)⟩

end Book

theorem Gain.mono {u v : Book} (h : Gain u v) : u ≤ v :=
  h (fun t => u ≤ t) (fun t k s x z => z.trans (t.le_put k s x)) le_rfl

namespace Action
/-- Every certificate contributed by a sub-action survives in the whole action. -/
def Includes (u v : Action) := ∀ b, ∃ a, v.run a ≤ u.run b

lemma Includes.refl (u : Action) : u.Includes u := fun b => ⟨b,le_rfl⟩
lemma Includes.trans {u v w : Action} (h : u.Includes v) (g : v.Includes w) : u.Includes w := by
  intro b
  obtain ⟨a,k⟩ := h b
  obtain ⟨t,e⟩ := g a
  exact ⟨t,e.trans k⟩
lemma first (u v : Action) : (seq u v).Includes u := fun b => ⟨b,(v.grows _).mono⟩
lemma second (u v : Action) : (seq u v).Includes v := fun b => ⟨u.run b,le_rfl⟩
lemma each (f : Letter → Action) (i : Letter) : (all f).Includes (f i) := by
  fin_cases i
  · exact first _ _
  · exact (second _ _).trans (first _ _)
  · exact (second _ _).trans (second _ _)
end Action
end Disk123.Word
