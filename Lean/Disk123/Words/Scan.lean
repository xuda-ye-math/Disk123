import Disk123.Words.Prune

/-! Every admissible completion of an anchor is represented in the book.
The induction invariant remembers both tips at the cut, an accumulated
matrix, and an upper bound for the angular rounding error. -/
noncomputable section
namespace Disk123.Word
open Real Disk123.Table Disk123.Fixed
variable {i : Letter} {w : Seed} {e c u f a : Letter} {v p : V}
  {m : Data} {s : Four} {n k : ℕ}

lemma width_pad (i : Letter) (t : Four) (n : ℕ) (s : Four) :
    (pad (graph i) t n s).hi - (pad (graph i) t n s).lo = n := by
  induction n generalizing s with
  | zero => simp [pad,Data.unit]
  | succ n ih =>
    have := ih (s.next (t.back n))
    simp only [pad,read_graph,Data.mul,Data.edge,Nat.cast_succ]
    omega

lemma no_barrier (z : Walk w.i (n+4) s a w.s e v)
    (x : Covers m f a p) (ok : Admissible w.i (lead w e c u f+(p+v))) :
    barrier (graph w.i) (front (graph w.i) w) s m = false := by
  have h := lead_cover w e c u f
  obtain ⟨q,r⟩ := z.tail_min
  let b := front (graph w.i) w
  change barrier (graph w.i) b s m = _
  have hb : b.w = w := rfl
  simp only [barrier,read_graph,hb]
  apply ok.check
  · simp only [d_add,Data.edge,angle_add]
    have y : d b.summary.lo ≤ (lead w e c u f).angle := h.lo
    linarith only [q,x.lo,y]
  · simp only [d_add,Data.edge,floor_add]
    have y : d b.summary.fl ≤ (lead w e c u f).floor := h.fl
    linarith only [r,x.fl,y]

def bound (w : Seed) := relax (graph w.i) w.i (grid (pad (graph w.i) w.s 4)) 18

def traverse (w : Seed) (k : ℕ) (s : Four) (m : Data) :=
  scan (graph w.i) (front (graph w.i) w) (grid (pad (graph w.i) w.s 4)) (bound w) k s m

lemma scan_pays (z : Walk w.i (n+4) s a w.s e v)
    (x : Covers m f a p) (ok : Admissible w.i (lead w e c u f+(p+v)))
    (width : m.hi-m.lo+n ≤ 18) (steps : n ≤ k) :
    Pays (traverse w k s m) w e c u f (lead w e c u f+(p+v)) := by
  by_cases want : Wants w.i (lead w e c u f+(p+v))
  case neg => exact automatic want
  induction n generalizing s a v m p k with
  | zero =>
    have d := (z.close (by decide)).2
    have g := inspect_pays (x.mul d) (by
      simp only [Data.mul,Nat.zero_add]
      have y := width_pad w.i w.s 4 s
      norm_num at y
      omega) ok
    have b := no_barrier z x ok
    have np := no_prune z x want (show 0 ≤ 18 by decide)
    unfold traverse
    cases k with
    | zero => rw [scan,fetch_grid]; exact g
    | succ k =>
      rw [scan,ite_eq_right (by simp [b,bound,np]),fetch_grid]
      exact g.transfer (Action.first _ _)
  | succ n ih =>
    have b := no_barrier z x ok
    have sz := (d_le.mp (x.lo.trans x.hi))
    have np := no_prune z x want (show n+1 ≤ 18 by omega)
    cases k with
    | zero => omega
    | succ k =>
      unfold traverse
      rw [scan,ite_eq_right (by simp [b,bound,np])]
      cases z with
      | @cons _ _ j _ t _ _ v' z' =>
        rw [← V_assoc p] at ok want ⊢
        have h := x.mul (edge_cover w.i s j a t)
        have g := ih (k:=k) z' h ok (by
          simp only [Data.mul,Data.edge]
          omega) (by omega) want
        refine g.transfer ((Action.second _ _).trans ?_)
        refine (Action.each _ j).trans ?_
        rw [read_graph]
        exact Action.Includes.refl _

lemma brief_pays (z : Walk w.i n w.t3 f w.s e v) (hn : n < 4)
    (ok : Admissible w.i (lead w e c u f+v)) :
    Pays (brief (graph w.i) (front (graph w.i) w) n) w e c u f (lead w e c u f+v) := by
  obtain ⟨h,x⟩ := z.close hn.le
  unfold brief
  rw [show (front (graph w.i) w).w = w by rfl,ite_eq_left h]
  exact inspect_pays x (by rw [width_pad]; omega) ok

lemma seed_pays (z : Walk w.i n w.t3 f w.s e v) (hn : n ≤ 22)
    (ok : Admissible w.i (lead w e c u f+v)) :
    Pays (perSeed (graph w.i) (grid (pad (graph w.i) w.s 4)) (bound w) w) w e c u f (lead w e c u f+v) := by
  dsimp only [perSeed]
  by_cases h : n < 3
  · exact (brief_pays z (by omega) ok).transfer ((Action.first _ _).trans
      (Action.each _ (⟨n,h⟩ : Letter)))
  by_cases q : n = 3
  · subst n
    exact (brief_pays z (by decide) ok).transfer ((Action.second _ _).trans (Action.first _ _))
  obtain ⟨n,rfl⟩ : ∃ m, n=m+4 := ⟨n-4,by omega⟩
  have t := scan_pays (k:=18) z (unit_cover f) (c:=c) (u:=u)
      (by simpa only [zero_V] using ok) (by dsimp [Data.unit]; omega) (by omega)
  rw [zero_V] at t
  exact t.transfer ((Action.second _ _).trans (Action.second _ _))

lemma includes_seed (w : Seed) : everything.Includes
    (perSeed (graph w.i) (grid (pad (graph w.i) w.s 4)) (bound w) w) := by
  refine (Action.each perCenter w.i).trans ?_
  dsimp only [perCenter]
  refine (Action.each _ w.s.p).trans ?_
  refine (Action.each _ w.s.a).trans ?_
  refine (Action.each _ w.s.k).trans ?_
  refine (Action.each _ w.s.j).trans ?_
  dsimp only [perState]
  refine (Action.each _ w.l).trans ?_
  refine (Action.each _ w.b).trans ?_
  exact Action.each _ w.o

theorem enrolled (z : Walk w.i n w.t3 f w.s e v) (hn : n ≤ 22)
    (ok : Admissible w.i (lead w e c u f+v)) :
    Paid w e c u f (lead w e c u f+v) generated :=
  ((seed_pays z hn ok).transfer (includes_seed w)) Book.empty

end Disk123.Word
