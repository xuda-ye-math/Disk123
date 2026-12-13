import Disk123.Words.Walk

/-! Soundness of the rounding and filtering used to store an individual
claim in the book. All bounds are inequalities on real balances. -/
noncomputable section
namespace Disk123.Word
open Real Disk123.Table Disk123.Fixed

def Paid (w : Seed) (e c u f : Letter) (v : V) (b : Book) : Prop :=
  let t := w.patch c u
  let r₁ := row (w.left e) (w.right f)
  let r₂ := row (w.before c) (w.after f)
  let loss := -v.cost
  let rate := loss / |2*π-v.angle|
  v.cost < 0 →
  if 2*π < v.angle then
    rate ≤ r (limit w.i) ∨ b.Both (downKey t) r₁ loss rate
  else b.Both (upKey t) r₁ loss rate ∧ b.Both (opKey t) r₂ loss rate

def Pays (a : Action) (w : Seed) (e c u f : Letter) (v : V) : Prop :=
  ∀ b, Paid w e c u f v (a.run b)

variable {w : Seed} {e c u f : Letter} {v : V} {a b : Action}

theorem Paid.mono {x y : Book} (h : Paid w e c u f v x) (l : x ≤ y) :
    Paid w e c u f v y := by
  intro nc
  specialize h nc
  split at h
  next g =>
    rw [ite_eq_left g]
    exact h.imp_right (fun q => q.mono l)
  next g =>
    rw [ite_eq_right g]
    exact ⟨h.1.mono l,h.2.mono l⟩

theorem Pays.transfer (p : Pays a w e c u f v) (h : b.Includes a) : Pays b w e c u f v := by
  intro t
  obtain ⟨x,z⟩ := h t
  exact (p x).mono z

lemma rounded {gap cost : ℤ} (g : 0 < gap) (t : v.cost < 0) (h : d cost ≤ v.cost)
    (e : d gap ≤ |2*π-v.angle|) :
    -v.cost ≤ r (quoted gap cost).cap ∧ -v.cost / |2*π-v.angle| ≤ r (quoted gap cost).rate := by
  constructor
  · have q : ((cost/10000:ℤ):ℝ)*10000 ≤ cost := by
      exact_mod_cast Int.ediv_mul_le cost (by decide : (10000:ℤ) ≠ 0)
    change -v.cost ≤ r (-(cost/10000))
    rw [r_neg]
    simp only [r,d] at h ⊢
    linarith only [q,h]
  · refine ((div_le_div_of_nonneg_left (neg_nonneg.mpr t.le) (d_pos.mpr g) e).trans (div_le_div_of_nonneg_right (neg_le_neg h) (d_pos.mpr g).le)).trans ?_
    have q : ((cost*S/gap:ℤ):ℝ) * gap ≤ (cost:ℝ)*100000000 := by
      exact_mod_cast Int.ediv_mul_le (cost*S) g.ne'
    rw [div_le_iff₀ (d_pos.mpr g)]
    change _ ≤ r (-(cost*S/gap))*_
    rw [r_neg]
    unfold d r
    linarith only [q]

def Wants (i : Letter) (v : V) :=
  v.cost < 0 ∧ (2*π < v.angle → r (limit i) < -v.cost / |2*π-v.angle|)

lemma automatic (h : ¬ Wants w.i v) : Pays a w e c u f v := by
  intro b nc
  have z : 2*π < v.angle := by
    by_contra hn
    exact h ⟨nc,fun g => (hn g).elim⟩
  rw [ite_eq_left z]
  exact .inl (le_of_not_gt fun l => h ⟨nc,fun _ => l⟩)

lemma Wants.required {gap cost : ℤ} {neg : Bool} (h : Wants w.i v)
    (g : 0 < gap) (l : d cost ≤ v.cost) (e : d gap ≤ |2*π-v.angle|)
    (n : neg = true ↔ 2*π < v.angle) : needed w.i neg gap cost = true := by
  have nc : cost < 0 := by
    by_contra! q
    exact h.1.not_ge ((d_nonneg.mpr q).trans l)
  simp only [needed,nc,decide_true,Bool.true_and,Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_true_eq]
  by_cases z : neg = true
  · right
    have p := (lt_div_iff₀ ((d_pos.mpr g).trans_le e)).mp (h.2 (n.mp z))
    have t := (mul_le_mul_of_nonneg_left e (r_nonneg.mpr (limit_nn w.i))).trans_lt p
    have j : (limit w.i:ℝ)*gap < -(cost:ℝ)*100000000 := by
      simp only [r,d] at t l
      linarith only [t,l]
    exact_mod_cast j
  · exact .inl (by cases neg <;> simp_all)

theorem register_pays {gap cost : ℤ} {neg : Bool} (h : Wants w.i v) (g : 0 < gap)
    (l : d cost ≤ v.cost) (y : d gap ≤ |2*π-v.angle|)
    (n : neg = true ↔ 2*π < v.angle) :
    Pays (register w neg gap cost e c u f) w e c u f v := by
  have q := rounded g h.1 l y
  have u₀ := h.required g l y n
  dsimp only [register]
  rw [ite_eq_left u₀]
  intro book _
  by_cases r : neg = true
  · rw [ite_eq_left r,ite_eq_left (n.mp r)]
    exact .inr (Book.stored _ _ _ q)
  · rw [ite_eq_right r,ite_eq_right (mt n.mpr r)]
    exact ⟨(Book.stored _ _ _ q).mono (Book.le_put _ _ _ _),Book.stored _ _ _ q⟩

theorem collect_includes (a : Front) (m : Mat) (neg : Bool) (gap : ℤ) (e c u f : Letter) :
    (collect a m neg gap).Includes
      (register a.w neg gap (actual a m e c u f) e c u f) := by
  unfold collect
  refine (Action.each _ e).trans ?_
  refine (Action.each _ c).trans ?_
  refine (Action.each _ u).trans ?_
  exact Action.each _ f
end Disk123.Word
