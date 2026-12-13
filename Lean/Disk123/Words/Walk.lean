import Disk123.Words.Check

/-! Walks and the forced final transitions. A claim about an arbitrary
inner and outer cyclic word will be obtained by cutting it after the
first three steps of a closed walk. -/
noncomputable section
namespace Disk123.Word
open Real Disk123.Table Disk123.Fixed

inductive Walk (i : Letter) : ℕ → Four → Letter → Four → Letter → V → Prop
  | nil (s e) : Walk i 0 s e s e 0
  | cons {n s b e c t f v} : Walk i n (s.next b) c t f v →
      Walk i (n+1) s e t f (arc i s b e c+v)

variable {i b e c f : Letter} {s t : Four} {n : ℕ} {v : V}

lemma Walk.forced (z : Walk i n (s.next b) c t f v) (hn : n < 4) :
    t.back n = b := by
  interval_cases n
  · cases z; rfl
  · cases z with | cons a => cases a; rfl
  · cases z with | cons a => cases a with | cons a => cases a; rfl
  · cases z with | cons a => cases a with | cons a => cases a with | cons a => cases a; rfl

lemma Walk.close (z : Walk i n s e t f v) (hn : n ≤ 4) :
    dest t n s = t ∧ Covers (pad (graph i) t n s) e f v := by
  induction z with
  | nil => exact ⟨rfl,unit_cover _⟩
  | @cons n s b e c t f v z ih =>
    obtain ⟨d,a⟩ := ih (by omega)
    rw [dest,pad,z.forced (by omega),read_graph]
    exact ⟨d,(edge_cover _ _ _ _ _).mul a⟩

lemma floor_pos (i : Letter) (s : Four) (b c e : Letter) : 0 ≤ (arc i s b c e).floor :=
  (d_nonneg.mpr (floor_nn i s.k s.j)).trans (floor_eq _ _ _).le
lemma angle_pos (i : Letter) (s : Four) (b c e : Letter) : 0 ≤ (arc i s b c e).angle :=
  (d_nonneg.mpr (turn_nn i s.k s.j)).trans (angle_bounds _ _ _).1

lemma Walk.tail_min (z : Walk i (n+4) s e t f v) :
    d (turn i s.k s.j) + d (turn i t.p t.a) + d (turn i t.a t.k) ≤ v.angle ∧
    d (floorQ i s.k s.j) + d (floorQ i t.p t.a) + d (floorQ i t.a t.k) ≤ v.floor := by
  induction n generalizing s e t f v with
  | zero =>
    cases z with
    | @cons _ s x a b _ _ _ z =>
      cases z with
      | @cons _ _ y _ c _ _ _ z =>
        cases z with
        | @cons _ _ u _ h _ _ _ z =>
          cases z with
          | @cons _ _ w _ g _ _ _ z =>
            cases z
            have e₀ := edge_cover i s x e b
            have e₁ := edge_cover i (s.next x) y b c
            have e₂ := edge_cover i ((s.next x).next y) u c h
            have e₃ := edge_cover i (((s.next x).next y).next u) w h f
            simp only [V_zero,angle_add,floor_add,Four.next]
            constructor
            · have h1 := angle_pos i (s.next x) y b c
              have h0 := e₀.lo
              have h2 := e₂.lo
              have h3 := e₃.lo
              dsimp only [Data.edge,Four.next] at h0 h1 h2 h3
              linarith only [h0,h1,h2,h3]
            · have h1 := floor_pos i (s.next x) y b c
              have h0 := e₀.fl
              have h2 := e₂.fl
              have h3 := e₃.fl
              dsimp only [Data.edge,Four.next] at h0 h1 h2 h3
              linarith only [h0,h1,h2,h3]
  | succ n ih =>
    cases z with
    | @cons _ s b e c _ _ _ z =>
      obtain ⟨u,w⟩ := ih z
      have x := (edge_cover i s b e c).lo
      have y := (edge_cover i s b e c).fl
      dsimp only [Data.edge] at x y
      rw [angle_add,floor_add]
      exact ⟨by linarith only [u,x,d_nonneg.mpr (turn_nn i (s.next b).k (s.next b).j)],
        by linarith only [w,y,d_nonneg.mpr (floor_nn i (s.next b).k (s.next b).j)]⟩

structure Admissible (i : Letter) (v : V) : Prop where
  floor : v.floor ≤ 2*π
  tight : i.val ≠ 0 → v.angle ≤ 2*π+threshold i
  near : |2*π-v.angle| ≤ 1/10000000 → 0 ≤ v.cost

theorem Admissible.check {l a : ℤ} (p : Admissible i v)
    (u : d l ≤ v.angle) (w : d a ≤ v.floor) : exclude i l a = false := by
  have x := d_le.mp (w.trans (p.floor.trans circle_hi))
  refine decide_eq_false (not_or.mpr ⟨not_lt.mpr x,?_⟩)
  rintro ⟨h,q⟩
  have z : d l ≤ d (circle+1+cutoff i) := by
    rw [d_add,cutoff_eq]
    exact u.trans ((p.tight h).trans (add_le_add circle_hi le_rfl))
  exact (not_lt.mpr (d_le.mp z)) q

end Disk123.Word
