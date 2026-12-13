import Certified

/-!
Run `lake env lean tests/Independent.lean` from the Lean directory after building Certified.

This test reconstructs two parts of the written argument from the imported results.
The power diagram uses every lift of every center in the plane. The edge estimate
uses the two traversal directions and the exact payments of the written proof.
The seven axiom reports at the end cover these comparisons and the cell bounds.
-/

namespace Independent
section Minima
open Disk123.Power

/-! ## Power minima in the plane

See Pseudo-Proofs/1_plane/3_power.md, especially power, cells and perturb.
The auxiliary weights are indexed by the orbit. Each position congruent to its
representative is an actual center. The formulas below compare squared Euclidean
distances to all of them, including all translates of the reference center.
-/

variable {V : Type} {L : ℝ} {m : Chart L V} {w : V → ℝ}
  {i j k l : V} {a b c d x : Point}

/-- The power at the specified lift is at most that at every competing lift. -/
def Minimizes (m : Chart L V) (w : V → ℝ) (i : V) (a x : Point) :=
  ∀ (j : V) (b : Point), Disk123.Power.congr L b (m.pos j) →
    Q (x - a) - w i ≤ Q (x - b) - w j

/-- On an admissible diagram the finite inequalities give exactly the full power cell. -/
lemma all_iff (h : m.toFrame.Admissible w) (ca : Disk123.Power.congr L a (m.pos i)) :
    m.toFrame.powerCell w i (x - a) ↔ Minimizes m w i a x := by
  constructor
  · intro u j b cb
    have v := Chart.plane_le ca h u cb
    rw [Chart.plane, add_sub_cancel, Q_flip] at v
    linarith only [v]
  · intro u j
    have v := u j (a + m.d i j) (Chart.lift_next ca j)
    rw [← sub_sub] at v
    have e := m.toFrame.value w i j (x - a)
    linarith only [v, e]

/-- Equality at a minimum forces the chart displacement, even across a period boundary. -/
lemma tie_iff (h : m.toFrame.Admissible w) (ca : Disk123.Power.congr L a (m.pos i))
    (cb : Disk123.Power.congr L b (m.pos j)) (u : Minimizes m w i a x) :
    Q (x - a) - w i = Q (x - b) - w j ↔
      b = a + m.d i j ∧ m.toFrame.Tie w i j (x - a) := by
  constructor
  · intro eq
    apply Chart.lower_plane ca h ((all_iff h ca).mpr u) cb
    rw [Chart.plane, add_sub_cancel, Q_flip]
    linarith only [eq]
  · rintro ⟨rfl, ht⟩
    rw [← sub_sub, ht.eq]

/-- Two different lifts of one orbit cannot both minimize at the same point. -/
lemma lift_unique (h : m.toFrame.Admissible w) (ca : Disk123.Power.congr L a (m.pos i))
    (cb : Disk123.Power.congr L b (m.pos i)) (u : Minimizes m w i a x)
    (v : Minimizes m w i b x) : b = a := by
  have e := ((tie_iff h ca cb u).mp (le_antisymm (u _ _ cb) (v _ _ ca))).1
  simpa [m.self] using e

/-- No four distinct orbits realize the minimum. `lift_unique` rules out repeated orbits. -/
def Pure (m : Chart L V) (w : V → ℝ) :=
  ∀ (i j k l : V) (a b c d x : Point), i ≠ j → i ≠ k → j ≠ k → l ≠ i → l ≠ j → l ≠ k →
    Disk123.Power.congr L a (m.pos i) → Disk123.Power.congr L b (m.pos j) →
    Disk123.Power.congr L c (m.pos k) → Disk123.Power.congr L d (m.pos l) →
    Minimizes m w i a x → Q (x - a) - w i = Q (x - b) - w j → Q (x - a) - w i = Q (x - c) - w k →
    Q (x - a) - w i ≠ Q (x - d) - w l

/-- Excluding fourth minima in the finite chart is equivalent to excluding them in the plane. -/
theorem four (h : m.toFrame.Admissible w) : m.toFrame.NoFour w ↔ Pure m w := by
  constructor
  · intro q i j k l a b c d x ij ik jk li lj lk ca cb cc cd u eqb eqc eqd
    exact q i j k l _ ij ik jk li lj lk ((all_iff h ca).mpr u)
      ((tie_iff h ca cb u).mp eqb).2 ((tie_iff h ca cc u).mp eqc).2 ((tie_iff h ca cd u).mp eqd).2
  · intro q i j k l p ij ik jk li lj lk u tj tk tl
    have ca := Disk123.Power.congr.refl L (m.pos i)
    have t : Minimizes m w i (m.pos i) (p + m.pos i) := by
      rw [← all_iff h ca, add_sub_cancel_right]
      exact u
    apply q i j k l _ _ _ _ _ ij ik jk li lj lk ca (Chart.lift_next (m := m) (i := i) ca j)
      (Chart.lift_next (m := m) (i := i) ca k) (Chart.lift_next (m := m) (i := i) ca l) t
    · apply (tie_iff h ca (Chart.lift_next ca j) t).mpr
      exact ⟨rfl, by rw [add_sub_cancel_right]; exact tj⟩
    · apply (tie_iff h ca (Chart.lift_next ca k) t).mpr
      exact ⟨rfl, by rw [add_sub_cancel_right]; exact tk⟩
    · apply (tie_iff h ca (Chart.lift_next ca l) t).mpr
      exact ⟨rfl, by rw [add_sub_cancel_right]; exact tl⟩

/-- A triple ties somewhere in the plane. Additional centers may tie there. -/
def Three (m : Chart L V) (w : V → ℝ) (i j k : V) (a b c : Point) :=
  ∃ x, Minimizes m w i a x ∧ Q (x - a) - w i = Q (x - b) - w j ∧ Q (x - a) - w i = Q (x - c) - w k

lemma three_iff (h : m.toFrame.Admissible w) (ca : Disk123.Power.congr L a (m.pos i))
    (cb : Disk123.Power.congr L b (m.pos j)) (cc : Disk123.Power.congr L c (m.pos k)) :
    Three m w i j k a b c ↔ b = a + m.d i j ∧ c = a + m.d i k ∧
      ∃ p, m.toFrame.powerCell w i p ∧ m.toFrame.Tie w i j p ∧ m.toFrame.Tie w i k p := by
  constructor
  · rintro ⟨x, mn, e, f⟩
    rw [tie_iff h ca cb mn] at e
    rw [tie_iff h ca cc mn] at f
    exact ⟨e.1, f.1, _, (all_iff h ca).mpr mn, e.2, f.2⟩
  · rintro ⟨rfl, rfl, p, u, v, t⟩
    have mn : Minimizes m w i a (p + a) := by rw [← all_iff h ca, add_sub_cancel_right]; exact u
    exact ⟨p + a, mn, (tie_iff h ca cb mn).mpr ⟨rfl, by rw [add_sub_cancel_right]; exact v⟩,
      (tie_iff h ca cc mn).mpr ⟨rfl, by rw [add_sub_cancel_right]; exact t⟩⟩

/-- The same three lifts tie at the original weights, possibly at a new point. -/
def Stays (m : Chart L V) (w : V → ℝ) :=
  ∀ (i j k : V) (a b c : Point), i ≠ j → i ≠ k → j ≠ k →
    Disk123.Power.congr L a (m.pos i) → Disk123.Power.congr L b (m.pos j) →
    Disk123.Power.congr L c (m.pos k) →
    Three m w i j k a b c → Three m m.toFrame.weight i j k a b c

theorem stays [Fintype V] (h : m.toFrame.Admissible w) (no : Pure m w) :
    m.toFrame.Stable w ↔ Stays m w := by
  have s := ((four h).mpr no).simple
  constructor
  · intro t i j k a b c ij ik jk ca cb cc u
    rw [three_iff h ca cb cc] at u
    rw [three_iff m.toFrame.good ca cb cc]
    refine ⟨u.1, u.2.1, ?_⟩
    obtain ⟨p, mn, v, q⟩ := u.2.2
    rcases lt_trichotomy 0 (cut (m.d i j) (m.d i k)) with a|a|a
    · exact (t i j k ⟨a, p, mn, v, q⟩).2
    -- Collinearity would put a second active ray at the boundary of an existing face.
    · have hj : 0 < dot p (m.d i j) := by
        unfold Frame.Tie at v
        linarith only [v, h.separated ij]
      have hk : 0 < dot p (m.d i k) := by
        unfold Frame.Tie at q
        linarith only [q, h.separated ik]
      have aj : m.toFrame.Active w i j := ⟨ij, p, mn, v⟩
      have ak : m.toFrame.Active w i k := ⟨ik, p, mn, q⟩
      obtain ⟨r, f⟩ := aj.face h
      have z := mul_pos f.1 hk
      rw [relation, ← a, zero_mul, add_zero] at z
      have pos : 0 < cut (m.d i k) (m.d i r) := pos_of_mul_pos_left z hj.le
      have e := (f.excludes s ak a.le pos.le).resolve_left jk.symm
      rw [e, cut_self] at pos
      exact False.elim (lt_irrefl _ pos)
    · have b : 0 < cut (m.d i k) (m.d i j) := by rw [cut_swap]; linarith
      obtain ⟨x, u, v, r⟩ := (t i k j ⟨b, p, mn, q, v⟩).2
      exact ⟨x, u, r, v⟩
  · intro t i j k f
    have ca := Disk123.Power.congr.refl L (m.pos i)
    have cb := Chart.lift_next (m := m) (i := i) ca j
    have cc := Chart.lift_next (m := m) (i := i) ca k
    have u := t i j k _ _ _ f.distinct.1 f.distinct.2.1 f.distinct.2.2 ca cb cc
      ((three_iff h ca cb cc).mpr ⟨rfl, rfl, f.2⟩)
    exact ⟨f.1, ((three_iff m.toFrame.good ca cb cc).mp u).2.2⟩

/-- The diagram hypotheses on arbitrary refinements in terms of actual lifts. -/
theorem actual [Fintype V] : m.toFrame.Regular w ↔ m.toFrame.Admissible w ∧ Pure m w ∧ Stays m w := by
  rw [Frame.regular_iff]
  constructor
  · rintro ⟨a, b, c⟩
    have r := (four (m := m) a).mp b
    exact ⟨a, r, (stays a r).mp c⟩
  · rintro ⟨a, b, c⟩
    exact ⟨a, (four a).mpr b, (stays a b).mpr c⟩

/-- Existence with all increments strictly between zero and one. -/
theorem pp [Fintype V] (m : Chart L V) :
    ∃ w, (∀ i, 0 < w i - m.toFrame.weight i ∧ w i - m.toFrame.weight i < 1) ∧ Pure m w ∧ Stays m w := by
  obtain ⟨w, h, g⟩ := m.toFrame.regular_exists_strict
  exact ⟨w, g, ((actual (m := m)).mp h).2⟩

end Minima

section Cells
open Disk123.Power Set Topology Filter

/-- A compact convex polygon given by finitely many linear inequalities.
The origin is the center in local coordinates. For the original weights the
bound by `w i` is the squared radius bound `(r i + 1)^2`. -/
theorem polygon {V : Type} [Fintype V] {m : Frame V} {w : V → ℝ} (h : m.Admissible w) (i : V) :
    IsCompact {p | m.powerCell w i p} ∧ Convex ℝ {p | m.powerCell w i p} ∧
    (0 : Point) ∈ interior {p | m.powerCell w i p} ∧
    ∀ p, m.powerCell w i p → Q p < w i ∧ Q p < 5^2 := by
  have e : {p | m.powerCell w i p} = ⋂ j, {p | 2 * dot p (m.d i j) ≤ m.height w i j} := by
    ext p; simp [Frame.powerCell]
  have g (j : V) : Continuous (fun p => 2 * dot p (m.d i j)) := by unfold dot; fun_prop
  have c : IsClosed {p | m.powerCell w i p} := by
    rw [e]
    exact isClosed_iInter fun j => isClosed_le (g j) continuous_const
  have z (p : Point) (t : m.powerCell w i p) : Q p < w i ∧ Q p < 5^2 :=
    ⟨t.close h, (t.close h).trans ((h.limit i).trans (by norm_num))⟩
  refine ⟨?_, ?_, ?_, z⟩
  · refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset c
      (show {p | m.powerCell w i p} ⊆ Icc (-5) 5 ×ˢ Icc (-5) 5 from ?_)
    intro p u
    obtain ⟨⟨a, b⟩, d, f⟩ := coord (z p u).2 (by norm_num)
    exact ⟨⟨a.le, b.le⟩, d.le, f.le⟩
  · intro p u q v a b ha hb f j
    rw [dot_add, dot_smul, dot_smul]
    have w := congrArg (fun x => x * m.height w i j) f
    linarith only [w, mul_le_mul_of_nonneg_left (u j) ha, mul_le_mul_of_nonneg_left (v j) hb]
  · rw [mem_interior_iff_mem_nhds]
    change ∀ᶠ x in 𝓝 (0 : Point), m.powerCell w i x
    unfold Frame.powerCell
    refine eventually_all.mpr ?_
    intro j
    by_cases e : i = j
    · exact Eventually.of_forall fun p => by simp [e, Frame.height, m.self]
    have gt : 2 * dot 0 (m.d i j) < m.height w i j := by simpa using h.separated e
    exact ((g j).continuousAt.eventually_lt continuousAt_const (x₀ := (0 : Point)) gt).mono
      fun _ hu => hu.le

end Cells

noncomputable section Payments
open Disk123 Disk123.Table Disk123.Power Real

/-! ## Payments and four matching fans

See Pseudo-Proofs/3_fans/1_transfer.md and 3_edge.md. The central letter of
`opp i j k` is the opposite vertex, so it denotes ϑ_{jk;i} in the written proof.
The cap from the two angle floors is already at least the tight angle.
-/

def opp (i j k : Letter) (h : ℝ) : ℝ :=
  min (ang (R i+R j) (R j+R k+h) (R i+R k))
    (π - angleFloor (R j) (R k) (R i) - angleFloor (R k) (R i) (R j)) - θ i j k

set_option maxHeartbeats 2000000 in
lemma cap (i j k : Letter) :
    θ i j k ≤ π - angleFloor (R j) (R k) (R i) - angleFloor (R k) (R i) (R j) := by
  have t := (tight_bounds i j k).2
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [angleFloor, R, pairRow, microradians] at t ⊢ <;> linarith only [t, Real.pi_gt_d2]

lemma no_clip (i j k : Letter) {h : ℝ} (hh : 0 ≤ h) : vartheta i j k h = opp i j k h := by
  change max 0 (opp i j k h) = _
  apply max_eq_right
  apply sub_nonneg.mpr
  exact le_min (Real.arccos_le_arccos (cos_dec (Disk123.Fan.base_tri i j k).xpos
    (Disk123.Fan.base_tri i j k).zpos (Disk123.Fan.base_tri i j k).ypos
    (le_add_of_nonneg_right hh))) (cap i j k)

/-- The capped payment. A vertex with zero angular defect always pays zero. -/
def P (b d g : ℝ) :=
  if d = 0 then 0 else min (max 0 (-b)) ((max 0 (-b) / |d|) * g)

lemma exact_P (b d g : ℝ) : P b d g = payment b d (if d = 0 then 0 else g) := by
  unfold P payment
  by_cases h : d = 0
  · simp [h]
  rw [ite_eq_right h, ite_eq_right h, ite_eq_right h,
    mul_min_of_nonneg _ _ (le_max_left _ _), mul_one, ← mul_div_assoc, mul_div_right_comm]

def endpoint (m : Mark) (h : ℝ) := P m.c.balance m.c.defect
  (if m.c.defect = 0 then 0 else if m.c.defect < 0 then rhoMinus m.t.i m.t.j m.t.k h + rhoMinus m.t.i m.t.j m.t.l h
    else rhoPlus m.t.i m.t.j m.t.k h + rhoPlus m.t.i m.t.j m.t.l h)

def apex (m : Mark) (h : ℝ) := P m.c.balance m.c.defect
  (if m.c.defect = 0 then 0 else if m.c.defect < 0 then 0 else opp m.c.i (m.c.w m.z) (m.c.w (m.c.next m.z)) h)

/-- The certified estimate may overpay in the large negative defect range. -/
lemma end_le (m : Mark) {h : ℝ} (hh : 0 ≤ h) : endpoint m h ≤ m.endPay h := by
  refine le_trans (b := payment m.c.balance m.c.defect (m.c.radial m.z h)) ?_
    (m.c.pay_lower (m.c.radial_nonneg m.z hh))
  apply le_of_eq
  rw [endpoint, exact_P]
  by_cases q : m.c.defect = 0
  · simp [payment, q]
  simp only [q, ite_false]
  rfl

lemma opp_le (m : Mark) {h : ℝ} (hh : 0 ≤ h) : apex m h ≤ m.oppPay h := by
  refine le_trans (b := payment m.c.balance m.c.defect (m.c.diagonal m.z h)) ?_
    (m.c.pay_lower (m.c.diagonal_nonneg m.z h))
  apply le_of_eq
  rw [apex, exact_P]
  by_cases q : m.c.defect = 0
  · simp [payment, q]
  simp only [q, ite_false, Crown.diagonal, no_clip _ _ _ hh]

/-- The exact payments obey the edge inequality in the atlas orientation. -/
theorem edge_exact (x y z t : Mark) (a : x.ok) (b : y.ok) (c : z.ok) (d : t.ok)
    (p : Matched x y t) (q : Matched y x z) (h : ℝ) (hh : h ∈ Set.Ico (0 : ℝ) 2) :
    endpoint x h + endpoint y h + apex z h + apex t h ≤
      pricing.f x.t.i x.t.j x.t.k h + pricing.f x.t.i x.t.j x.t.l h - h / 10000 :=
  (add_le_add (add_le_add (add_le_add (end_le x hh.1) (end_le y hh.1)) (opp_le z hh.1))
    (opp_le t hh.1)).trans (Disk123.Certified.edge_law x y z t a b c d p q h hh)

/-! ## Reversing the traversal

Radius words are read in reverse order. The outer letter at index z belongs to
an edge from z to its successor, so reversing the order shifts that index by
one. The angle defect and the balance are invariant under this operation.
-/

def mirror {n : ℕ} : Equiv.Perm (Fin n) :=
  match n with
  | 0 => Equiv.refl _
  | _n+1 => Equiv.neg _

variable {n : ℕ}
@[simp] lemma mirrormirror (z : Fin n) : mirror (mirror z) = z := by
  cases n <;> simp [mirror]
@[simp] lemma mirrorsymm (z : Fin n) : mirror.symm z = mirror z := by
  cases n <;> simp [mirror]

def backwards (c : Crown (Fin n)) : Crown (Fin n) :=
  ⟨c.i, fun z => c.w (mirror z), fun z => c.u (c.next.symm (mirror z)),
    (mirror.trans c.next.symm).trans mirror⟩

variable (v : Crown (Fin n)) (r : Fin n)
@[simp] lemma bi : (backwards v).i = v.i := rfl
@[simp] lemma bw : (backwards v).w r = v.w (mirror r) := rfl
@[simp] lemma bu : (backwards v).u r = v.u (v.next.symm (mirror r)) := rfl
@[simp] lemma bn : mirror ((backwards v).next r) = v.next.symm (mirror r) := by simp [backwards]
@[simp] lemma bp : mirror ((backwards v).next.symm r) = v.next (mirror r) := by simp [backwards]
lemma bn_ok (h : v.next = finRotate n) : (backwards v).next = finRotate n := by
  cases n with
  | zero => ext i; exact Fin.elim0 i
  | succ n =>
    ext i
    simp only [backwards, h, Equiv.trans_apply, mirror, Equiv.neg_apply,
      finRotate_apply, finRotate_symm_apply]
    abel_nf

lemma swapθ (i j k : Letter) : θ i k j = θ i j k := by
  unfold θ
  rw [ang_rev, add_comm (R k) (R j)]

lemma flo (i j k : Letter) : angleFloor (R i) (R k) (R j) = angleFloor (R i) (R j) (R k) := by
  unfold angleFloor
  rw [mul_comm (R k) (R j)]

lemma feasible_rev (h : v.feasible) : (backwards v).feasible := by
  change ∑ z, (backwards v).floorAt z ≤ 2 * π
  apply le_trans _ h
  apply le_of_eq
  rw [← Equiv.sum_comp (mirror.trans v.next.symm) v.floorAt]
  apply Finset.sum_congr rfl
  intro z _
  simp [Crown.floorAt, flo]

@[simp] lemma d_rev : (backwards v).defect = v.defect := by
  unfold Crown.defect
  rw [← Equiv.sum_comp (mirror.trans v.next.symm) v.angle]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  simp [Crown.angle, swapθ]

lemma patch_rev : (backwards v).patch r = (v.patch (mirror r)).side := by simp [Crown.patch, Patch.side]
@[simp] lemma B_rev : (backwards v).balance = v.balance := by
  simp only [Crown.balance, Crown.cost, Finset.sum_add_distrib]
  congr 1
  · let f := fun z => allocation (R v.i) (R (v.w z)) (R (v.w (v.next z)))
    change _ = ∑ z, f z
    rw [← Equiv.sum_comp (mirror.trans v.next.symm) f]
    apply Finset.sum_congr rfl
    intro z _
    simp [f, Allocation.symm]
  · let f := fun z => W (v.patch z)
    change _ = ∑ z, f z
    rw [← Equiv.sum_comp mirror f]
    apply Finset.sum_congr rfl
    intro z _
    rw [patch_rev]
    exact (transfer_symmetry _).1.symm

/-- Reversing an endpoint fan fixes the marked neighbor. -/
def flipE (m : Mark) : Mark := ⟨m.n, backwards m.c, mirror m.z⟩

/-- Reversing an opposite fan exchanges the marked consecutive neighbors. -/
def flipO (m : Mark) : Mark := ⟨m.n, backwards m.c, mirror (m.c.next m.z)⟩

variable (m : Mark)

lemma okE (h : m.ok) : (flipE m).ok := ⟨h.1, bn_ok _ h.2.1, feasible_rev _ h.2.2⟩
lemma okO (h : m.ok) : (flipO m).ok := ⟨h.1, bn_ok _ h.2.1, feasible_rev _ h.2.2⟩
@[simp] lemma et : (flipE m).t = m.t.side := by simp [flipE, Mark.t, patch_rev]
@[simp] lemma ea : (flipE m).A = m.B := by cases m; simp +instances [flipE, Mark.A, Mark.B]
@[simp] lemma eb : (flipE m).B = m.A := by cases m; simp +instances [flipE, Mark.A, Mark.B]
@[simp] lemma ox : (flipO m).X = m.Y := by cases m; simp +instances [flipO, Mark.X, Mark.Y]
@[simp] lemma oy : (flipO m).Y = m.X := by cases m; simp +instances [flipO, Mark.X, Mark.Y]
@[simp] lemma ot : (flipO m).t =
    ⟨m.t.i, m.t.l, m.t.b, m.t.j, m.c.w (m.c.next (m.c.next (m.c.next m.z))),
      m.t.k, m.c.u (m.c.next m.z), m.t.d⟩ := by
  cases m; simp +instances [flipO, Mark.t, Crown.patch]

lemma end_symm (h : ℝ) : endpoint (flipE m) h = endpoint m h := by
  unfold endpoint
  rw [et]
  cases m
  simp +instances only [flipE, Patch.side, B_rev, d_rev]
  rw [add_comm (rhoMinus _ _ _ _) _, add_comm (rhoPlus _ _ _ _) _]

lemma opp_symm (i j k : Letter) (h : ℝ) : opp i k j h = opp i j k h := by
  unfold opp
  rw [ang_rev, add_comm (R k) (R j), swapθ, flo k j i, flo j k i]
  rw [sub_right_comm π]

lemma apex_symm (h : ℝ) : apex (flipO m) h = apex m h := by
  unfold apex
  cases m
  simp +instances [flipO, opp_symm]

/-- Matching in the order of the four rows of the table in 3_edge.md.
The patch at x gives i, j, k, l, a, b, c, d. The patch at y reads j, i, k, l, c, d, a, b.
The two opposite fans read k, a, i, j, c, l and l, b, i, j, d, k. Their labels
are (A, C) and (B, 𝒟), using the endpoint labels (A, B) and (C, 𝒟). -/
structure PPMatch (x y z t : Mark) : Prop where
  e : y.t = x.t.rev
  ki : z.t.i = x.t.k
  kj : z.t.j = x.t.i
  kl : z.t.l = x.t.j
  kk : z.t.k = x.t.a
  kb : z.t.b = x.t.c
  kd : z.t.d = x.t.l
  li : t.t.i = x.t.l
  lj : t.t.j = x.t.i
  ll : t.t.l = x.t.j
  lk : t.t.k = x.t.b
  lb : t.t.b = x.t.d
  ld : t.t.d = x.t.k
  A : z.X = x.A
  C : z.Y = y.A
  B : t.X = x.B
  D : t.Y = y.B

/-- The written edge inequality for arbitrary admissible matching words.
The atlas reads every fan counterclockwise. Reversing just y and z converts
the matching table into the two `Matched` hypotheses of the certified estimate. -/
theorem original_edge (x y z t : Mark) (a : x.ok) (b : y.ok) (c : z.ok) (d : t.ok)
    (q : PPMatch x y z t) (h : ℝ) (hh : h ∈ Set.Ico (0 : ℝ) 2) :
    endpoint x h + endpoint y h + apex z h + apex t h ≤
      pricing.f x.t.i x.t.j x.t.k h + pricing.f x.t.i x.t.j x.t.l h - h / 10000 := by
  have left : Matched x (flipE y) t := by
    constructor <;> simp only [et, ea, q.e, q.li, q.lj, q.ll, q.lk, q.lb, q.ld, q.B, q.D]
  have right : Matched (flipE y) x (flipO z) := by
    constructor <;> simp only [et, eb, ot, ox, oy, q.e, q.ki, q.kj, q.kl, q.kk, q.kb, q.kd, q.A, q.C,
      Patch.side, Patch.rev]
  simpa only [end_symm, apex_symm] using
    edge_exact x (flipE y) (flipO z) t a (okE _ b) (okO _ c) d left right h hh

end Payments

#print axioms four
#print axioms lift_unique
#print axioms actual
#print axioms pp
#print axioms polygon
#print axioms edge_exact
#print axioms original_edge

end Independent
