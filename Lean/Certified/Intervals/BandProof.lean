import Certified.Intervals.PayProof
import Certified.Intervals.Bands

/-! From masks of accepted patches to a bound for every real gap.
At a split, only labels covered on both children can be added. -/
noncomputable section
namespace Disk123.Catalog
open Real Set Disk123.Word Disk123.Fan Disk123.Fixed Disk123.Table

lemma real_values {v u : Limits} (p : authentic v u) : v = u ∧ Natural v := by
  rcases v with ⟨x,⟨y,z⟩,⟨a,b⟩,c,d,e⟩
  rcases u with ⟨f,⟨g,h⟩,⟨i,j⟩,k,m,n⟩
  simp only [authentic,decide_eq_true_eq] at p
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,s⟩ := p
  exact ⟨rfl,s⟩

variable {w : Core} {l : Limits} {n m : ℕ} {s : Four} {a b : ℤ} {h : ℝ}

lemma Accepted.test (x : Accepted w l m) (t : selected m s) :
    free (estimate l (w.patch s)) l.price.toNat ∨
      Catalog.bind (estimate l (w.patch s)) l.price.toNat := by
  induction x with
  | one hard m ok =>
    have q := List.all_eq_true.mp ok s (in_quads s)
    rw [ite_eq_left t] at q
    cases hard
    · exact .inl q
    · exact .inr q
  | merge x y p q =>
    rw [selected,Nat.testBit_or] at t
    exact (Bool.or_eq_true_iff.mp t).elim p q

lemma Covered.find (ok : Safe generated) (x : Covered w n a b m)
    (e : Interval n a b h) (t : selected m s) :
    ∃ v, Correct v h (w.patch s) ∧ passes generated v (w.patch s) := by
  induction x with
  | here u check =>
    obtain ⟨rfl,z⟩ := (real_values check).imp_left Eq.symm
    exact ⟨_,limits_ok w s e,Catalog.budget_ok ok z (u.test t)⟩
  | both u l r p q d =>
    rw [selected,Nat.testBit_or,Nat.testBit_and] at t
    rcases Bool.or_eq_true_iff.mp t with t|t
    · exact p e t
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp t
    exact (middle e).elim (fun g => q g x) (fun g => d g y)

lemma includes_all (s : Four) : selected every s :=
  List.all_eq_true.mp (by decide +kernel : quads.all (selected every) = true) s (in_quads s)

lemma Complete.pick {k : ℕ} (u : Complete w k) (t : n < k) : Band w n := by
  induction u with
  | start => omega
  | @step k p d ih =>
    by_cases g : n=k
    · subst n; exact d
    exact ih (by omega)

lemma extract {p : Letter → Prop} (x : Trio p) (i : Letter) : p i := by
  fin_cases i
  · exact x.1
  · exact x.2.1
  · exact x.2.2

lemma all_intervals (req : full) (c : coveredAll) (p : Patch) (a : h ∈ Ico (0:ℝ) 2) :
    ∃ l, Correct l h p ∧ passes generated l p := by
  let w : Core := ⟨p.i,p.j,p.k,p.l⟩
  let s : Four := ⟨p.a,p.b,p.c,p.d⟩
  have u : Complete w 40 := extract (extract (extract (extract c p.i) p.j) p.k) p.l
  obtain ⟨t,e⟩ := indexed a
  exact Covered.find (envelope req) (u.pick t) e (includes_all s)

theorem edge_law (req : full) (c : coveredAll) : Power.EdgeLaw := by
  intro x y z t ux uy uz ut p q h a
  obtain ⟨l,e,g⟩ := all_intervals req c x.t a
  exact pass_sound ux uy uz ut p q a.1 e g

end Disk123.Catalog
