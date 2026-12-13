import Disk123.Long.Local

/-! Soundness of the recursive test on the long-edge region. -/
noncomputable section
namespace Disk123.Fixed.Region
open Real Set Disk123.Power Disk123.Table

structure Fits (v : Region) (t : Cell) : Prop where
  i : v.i = t.i
  j : v.j = t.j
  k : v.k = t.k
  a : v.a.Has t.a
  b : v.b.Has t.b
  c : v.c.Has t.c
  x : 0 ≤ v.a.l
  y : 0 ≤ v.b.l
  z : 0 ≤ v.c.l
  gaps : t.gaps
  geom : valid t

variable {v : Region} {t : Cell} {A : B} {u : ℤ}

lemma Fits.turn (e : v.Fits t) : v.turn.Fits t.turn :=
  ⟨e.j,e.k,e.i,e.b,e.c,e.a,e.y,e.z,e.x,t.gaps_turn e.gaps,
    e.geom.2.1,e.geom.2.2,by rw [Cell.turn_three]; exact e.geom.1⟩

lemma Fits.side (e : v.Fits t) : v.side.Has t.side := by
  unfold Region.side
  rw [e.i,e.j]
  exact ((radius_has _).add (radius_has _)).add e.a

lemma Fits.eq (e : v.Fits t) : t.side - v.lo = t.a - r v.a.l := by
  unfold lo Cell.side edgeLen
  rw [e.i,e.j]; ring
lemma Fits.low (e : v.Fits t) : v.lo ≤ t.side := by linarith only [e.eq,e.a.1]
lemma Fits.tight (e : v.Fits t) : R t.i + R t.j ≤ v.lo := by
  unfold lo
  rw [e.i,e.j]
  exact le_add_of_nonneg_right (r_nonneg.mpr e.x)
lemma Fits.box (e : v.Fits t) : Box v.lo v.turn.lo v.turn.turn.lo t.side t.turn.side t.turn.turn.side := by
  refine ⟨e.low,e.turn.low,e.turn.turn.low,?_⟩
  intro x hx y hy z hz
  have g := e.gaps
  have q := disks_box (size t.i) (size t.j) (size t.k) g.1 g.2.1 g.2.2
  apply q.tri x ⟨e.tight.trans hx.1,hx.2⟩ y ⟨e.turn.tight.trans hy.1,hy.2⟩
  rw [add_comm (R t.i) (R t.k)]
  exact ⟨e.turn.turn.tight.trans hz.1,hz.2⟩

lemma Fits.volume (e : v.Fits t) : v.four.Has (4*t.A) :=
  fourA_has (e.box.tri _ ⟨e.low,le_rfl⟩ _ ⟨e.turn.low,le_rfl⟩ _ ⟨e.turn.turn.low,le_rfl⟩)
    e.side e.turn.side e.turn.turn.side

lemma turn_A (t : Cell) : t.turn.A = t.A := by
  unfold Cell.A
  rw [Cell.turn_three,area_cycle]
lemma turn_volume (h : A.Has (4*t.A)) : A.Has (4*t.turn.A) := by rw [turn_A]; exact h

lemma Fits.cond (e : v.Fits t) :
    condition t.side t.turn.side t.turn.turn.side (R v.i) (R v.j) (R v.k) t.H t.A := by
  rw [e.i,e.j,e.k]; exact e.geom.1
lemma Fits.possible (e : v.Fits t) (h : A.Has (4*t.A)) : v.invalid A = false :=
  Region.possible e.side e.turn.side e.turn.turn.side h e.cond

lemma Fits.payment (e : v.Fits t) (h : A.Has (4*t.A)) (hd : 0 < (v.den A).l) :
    pricing.cost t - r (v.slope A)*(t.side-v.lo) ≤ r (v.line A).bill := by
  have w := height e.side e.turn.side e.turn.turn.side h hd e.cond
  have f := (v.line A).upper e.a e.gaps.1.1
  rw [e.eq]
  have p : pricing.cost t ≤
      curve (v.line A).f t.a + curve (v.line A).y t.a * r (v.line A).H := by
    apply le_trans (add_le_add (le_refl (pricing.f t.i t.j t.k t.a))
      (mul_le_mul_of_nonneg_left w (pricing.ypos t.i t.j t.a e.gaps.1.1)))
    have eq₁ : (v.line A).f = 3*rowIndex t.i t.j+t.k.val := by
      dsimp only [line]; rw [e.i,e.j,e.k]
    have eq₂ : (v.line A).y = 18+rowIndex t.i t.j := by
      dsimp only [line]; rw [e.i,e.j]
    rw [eq₁,eq₂]; exact le_rfl
  exact (sub_le_sub p le_rfl).trans f

def Claim (t : Cell) := t.start + t.total pricing.cost ≤ optimum*t.A - t.total Cell.sector

theorem checked (e : v.Fits t) (b : t.start ≤ r u) (h : v.check u) : Claim t := by
  have a := e.volume
  have d := turn_volume a
  have f := turn_volume d
  simp only [check,e.possible a,e.turn.possible d,e.turn.turn.possible f,
    Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨p,q,s⟩,g⟩ := h
  have w := r_le.mpr g
  simp only [r_add] at w
  have E := variation e.side e.turn.side e.turn.turn.side e.box p q s
  rw [e.i,e.j,e.k] at E
  unfold Claim
  rw [t.as_energy]
  unfold Cell.total
  linarith only [b,w,E,e.payment a p,e.turn.payment d q,e.turn.turn.payment f s]

lemma small_case (e : v.Fits t) (h : v.small) : Claim t := by
  obtain ⟨p,q,s⟩ := of_decide_eq_true h
  have near {a : B} {x : ℝ} (ha : a.Has x) (u : a.u ≤ 60000000) (l : x ∈ Ico (0:ℝ) 2) :
      Short.gap x :=
    ⟨l.1,ha.2.trans ((r_le.mpr u).trans (by norm_num [r]))⟩
  exact short_cost t (near e.a p e.gaps.1) (near e.b q e.gaps.2.1) (near e.c s e.gaps.2.2)

lemma turn_start (t : Cell) : t.turn.start = t.start := by
  rw [Short.start_eq]
  rfl
lemma turn_claim (q : Claim t.turn) : Claim t := by
  unfold Claim at *
  rw [turn_start,turn_A] at q
  unfold Cell.total at *
  rw [Cell.turn_three] at q
  linarith only [q]

lemma Fits.left_or_right (e : v.Fits t) :
    (v.branch v.a.left).Fits t.turn ∨ (v.branch v.a.right).Fits t.turn := by
  let m := (v.a.l+v.a.u)/2
  have w := e.a.ord
  by_cases h : t.a ≤ r m
  · left
    exact Fits.turn (t:=t) (v:={v with a:=v.a.left}) ⟨e.i,e.j,e.k,⟨e.a.1,h⟩,e.b,e.c,e.x,e.y,e.z,e.gaps,e.geom⟩
  · right
    have l : 0 ≤ m := by unfold m; have := e.x; omega
    exact Fits.turn (t:=t) (v:={v with a:=v.a.right}) ⟨e.i,e.j,e.k,⟨(not_le.mp h).le,e.a.2⟩,e.b,e.c,l,e.y,e.z,e.gaps,e.geom⟩

theorem sound {n : ℕ} (e : v.Fits t) (b : t.start ≤ r u) (h : run u n v) : Claim t := by
  induction n generalizing v t with
  | zero =>
    rw [run,Bool.or_eq_true] at h
    exact h.elim (small_case e) (checked e b)
  | succ n ih =>
    rw [run,Bool.or_eq_true,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with (q|q)|⟨p,q⟩
    · exact small_case e q
    · exact checked e b q
    apply turn_claim
    rw [← turn_start t] at b
    exact e.left_or_right.elim (fun a => ih a b p) (fun a => ih a b q)

theorem long_area (e : ∀ i j k : Letter, test i j k) : LongArea := by
  intro t g h _
  have whole_b {x : ℝ} (l : x ∈ Ico (0:ℝ) 2) : whole.Has x := by
    norm_num [B.Has,whole,r]; exact ⟨l.1,l.2.le⟩
  exact sound (t:=t) ⟨rfl,rfl,rfl,whole_b g.1,whole_b g.2.1,whole_b g.2.2,
    le_rfl,le_rfl,le_rfl,g,h⟩ (tight_has t).2 (e t.i t.j t.k)
end Disk123.Fixed.Region
