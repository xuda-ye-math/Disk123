import Certified.Fans.Ledger

/-! Compare the certificate walk with the mutable book generator.
The Bellman inequalities imply a lower bound on every iterate, so the
certificate may inspect extra writes but cannot skip a required one. -/
namespace Disk123.Catalog
open Disk123.Word Disk123.Table Disk123.Fan Disk123.Fixed

variable {i : Letter} {s t : Four} {a : Front} {z : Data} {w : Seed} {n : ℕ}

lemma path_lower (h : pathCheck i t) (nz : i.val ≠ 0) (s : Four) (k : ℕ) :
    potential i t s ≤ fetch (relax (graph i) i (Word.grid (pad (graph i) t 4)) k) s := by
  have q := (Bool.or_eq_true_iff.mp h).resolve_left (by simpa using nz)
  induction k generalizing s with
  | zero =>
    rw [relax,fetch_grid,fetch_grid]
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp q s (in_quads s))).1
  | succ k ih =>
    rw [relax,fetch_grid,fetch_grid]
    obtain ⟨d,r⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp q s (in_quads s))
    have p (j : Letter) := (of_decide_eq_true (all3_sound r j)).trans
      (add_le_add (le_refl _) (ih (s.next j)))
    exact le_min (of_decide_eq_true d) (le_min (p 0) (le_min (p 1) (p 2)))

lemma caught (h : pathCheck a.w.i a.w.s) (ok : skip a s z) :
    prune a s z (Word.bound a.w) := by
  obtain ⟨u,q⟩ := Bool.and_eq_true_iff.mp ok
  refine decide_eq_true ((of_decide_eq_true q).trans ?_)
  exact mul_le_mul_of_nonneg_right (add_le_add (le_refl _)
    (path_lower h (of_decide_eq_true u) s 18)) (by decide : 0 ≤ S)

lemma visited (h : pathCheck w.i w.s)
    (ok : visit (graph w.i) (front (graph w.i) w) (Word.grid (pad (graph w.i) w.s 4)) n s z) :
    Respects (Word.traverse w n s z) := by
  induction n generalizing s z with
  | zero =>
    rw [Word.traverse,scan]
    rw [visit] at ok
    exact inspected ok
  | succ n ih =>
    rw [Word.traverse,scan]
    split
    next => exact nothing
    next neg =>
      rw [visit] at ok
      rw [ite_eq_right (by
        intro r
        apply neg
        exact Bool.or_eq_true_iff.mpr
          ((Bool.or_eq_true_iff.mp r).imp_right (fun e => caught h e)))] at ok
      obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
      exact (inspected p).seq (together fun j => ih (all3_sound q j))

lemma seed_ok (h : pathCheck w.i w.s) (ok : seed w) :
    Respects (perSeed (graph w.i) (Word.grid (pad (graph w.i) w.s 4)) (Word.bound w) w) := by
  obtain ⟨p,r⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨v,q⟩ := Bool.and_eq_true_iff.mp p
  exact (together fun i => brief_checked (all3_sound v i)).seq
    ((brief_checked q).seq (visited h r))

lemma state_ok (h : start i s) : Respects (perState (graph i) i s) := by
  obtain ⟨p,r⟩ := Bool.and_eq_true_iff.mp h
  exact together fun l => together fun b => together fun o =>
    seed_ok (w:=⟨i,s,l,b,o⟩) p (all3_sound (all3_sound (all3_sound r l) b) o)

theorem envelope (h : full) : Safe generated := by
  have ok : Respects everything :=
    together fun i => together fun p => together fun a => together fun k => together fun j =>
      state_ok (all3_sound (all3_sound (all3_sound (all3_sound (all3_sound h i) p) a) k) j)
  exact ok _ start_empty

end Disk123.Catalog
