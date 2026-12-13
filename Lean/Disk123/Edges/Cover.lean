import Disk123.Edges.Budget

/-! From a single closed Boolean test to the continuous four-word law. -/
noncomputable section
namespace Disk123.Fan
open Real Set Disk123.Word Disk123.Fixed Disk123.Table

lemma in_list (i : Letter) : i ∈ ([0,1,2] : List Letter) := by fin_cases i <;> decide
lemma in_quads (s : Four) : s ∈ quads := by
  exact List.mem_flatMap.mpr ⟨s.p,in_list _,List.mem_flatMap.mpr ⟨s.a,in_list _,
    List.mem_flatMap.mpr ⟨s.k,in_list _,List.mem_map.mpr ⟨s.j,in_list _,rfl⟩⟩⟩⟩

variable {n k : ℕ} {a b : ℤ} {h : ℝ} {s : Four} {t : List Four} {w : Core}

lemma middle (e : Interval n a b h) :
    Interval n a ((a+b)/2) h ∨ Interval n ((a+b)/2) b h := by
  have l := e.start
  have u := e.stop
  have ab := r_le.mp (e.mem.1.trans e.mem.2)
  rcases le_total h (r ((a+b)/2)) with v|v
  · exact .inl ⟨e.which,l,by omega,e.mem.1,v⟩
  · exact .inr ⟨e.which,by omega,u,v,e.mem.2⟩

lemma covered (e : Interval n a b h) (q : s ∈ t) (u : split generated w n k a b t) :
    ∃ l, Correct l h (w.patch s) ∧ passes generated l (w.patch s) := by
  induction k generalizing a b t with
  | zero =>
    refine ⟨_,limits_ok w s e,?_⟩
    by_contra v
    have z : s ∈ pending generated w n a b t := List.mem_filter.mpr ⟨q,by simp [v]⟩
    rw [split,List.isEmpty_iff] at u
    rw [u] at z
    exact List.not_mem_nil z
  | succ k ih =>
    by_cases v : passes generated (limits w n a b) (w.patch s)
    · exact ⟨_,limits_ok w s e,v⟩
    have z : s ∈ pending generated w n a b t := List.mem_filter.mpr ⟨q,by simp [v]⟩
    simp only [split,Bool.or_eq_true,Bool.and_eq_true,List.isEmpty_iff] at u
    rcases u with r|⟨p,r⟩
    · rw [r] at z; exact (List.not_mem_nil z).elim
    rcases middle e with j|j
    · exact ih j z p
    · exact ih j z r

lemma indexed (a : h ∈ Ico (0:ℝ) 2) :
    let n := ⌊20*h⌋₊
    n < 40 ∧ Interval n (5000000*n) (5000000*((n:ℤ)+1)) h := by
  have z : 0 ≤ 20*h := by linarith [a.1]
  have u : ⌊20*h⌋₊ < 40 := (Nat.floor_lt z).mpr (by norm_num; linarith [a.2])
  refine ⟨u,rfl,le_rfl,le_rfl,?_,?_⟩
  · unfold r; push_cast; linarith only [Nat.floor_le z]
  · unfold r; push_cast; linarith only [Nat.lt_floor_add_one (20*h)]

lemma find (p : Patch) (a : h ∈ Ico (0:ℝ) 2) (t : check generated) :
    ∃ l, Correct l h p ∧ passes generated l p := by
  let w : Core := ⟨p.i,p.j,p.k,p.l⟩
  let s : Four := ⟨p.a,p.b,p.c,p.d⟩
  have q : pieces generated w :=
    all3_sound (all3_sound (all3_sound (all3_sound t p.i) p.j) p.k) p.l
  obtain ⟨u,e⟩ := indexed a
  have z := List.all_eq_true.mp q _ (List.mem_range.mpr u)
  exact covered e (in_quads s) z

theorem edge_law (t : check generated) : Power.EdgeLaw := by
  intro x y z w ux uy uz uw p q h a
  obtain ⟨l,g,k⟩ := find x.t a t
  exact pass_sound ux uy uz uw p q a.1 g k

theorem from_finite_checks
    (u : ∀ i j k : Letter, Region.test i j k)
    (t : check generated) :
    IsGreatest {δ | ∃ P : Set Disk, IsPacking P ∧ density P = δ} (7 * π / 24) :=
  Power.maximum (Region.long_area u) (edge_law t)
end Disk123.Fan
