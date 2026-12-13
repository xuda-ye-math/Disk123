import Certified.Triangles.Partition
import Disk123.Long.Orbits

/-! Verification of angle hints and of the complete binary partition.
Success of a tree implies the local inequality for every actual triangle
in its root box. The proof needs no hypothesis on how the bits were found. -/
noncomputable section
namespace Disk123.Guided
open Real Set Disk123.Fixed Disk123.Fixed.Region Disk123.Power Disk123.Table

lemma approx_cos {a : B} {x : ℝ} (h : a.Has x) (n : ℕ) :
    (approx a.l n).Has (arccos x) := by
  refine ⟨by change r 0 ≤ _; rw [r_zero]; exact arccos_nonneg x,?_⟩
  apply (arccos_le_arccos h.1).trans
  have e := (arccos_le_pi (r a.l)).trans B.pi_has.2
  change arccos (r a.l) ≤ r (if bound a.l n then (n:ℤ) else 314159266)
  split
  next q =>
    rcases of_decide_eq_true q with p|p
    · exact e.trans (r_le.mpr (by change (314159266:ℤ) ≤ _; exact_mod_cast p))
    · exact bounded (by omega) p
  next => exact e

variable {v : Region} {t : Cell} {u : ℤ} {p n : ℕ}
lemma corner (h : Tri v.lo v.turn.lo v.turn.turn.lo) (p : ℕ) :
    (lower v p).Has (energy optimum (R v.k) (R v.i) (R v.j) v.lo v.turn.lo v.turn.turn.lo) := by
  have hx := v.lower_has
  have hy := v.turn.lower_has
  have hz := v.turn.turn.lower_has
  have A := (fourA_has h hx hy hz).mul quart_has
  rw [show 4 * area v.lo v.turn.lo v.turn.turn.lo * (1/4) =
      area v.lo v.turn.lo v.turn.turn.lo by ring] at A
  have a := ((radius_has v.k).sq.mul (approx_cos (cos_has h.flip hy hx hz) (digit p)))
  have b := ((radius_has v.i).sq.mul (approx_cos (cos_has h hx hy hz) (digit (p >>> 29))))
  have c := ((radius_has v.j).sq.mul (approx_cos (cos_has h.swap hx hz hy) (digit (p >>> 58))))
  unfold energy
  rw [div_eq_mul_one_div]
  exact (opt_has.mul A).sub (((a.add b).add c).mul half_has)

lemma regular (e : v.Fits t) (b : t.start ≤ r u) (h : good u v p) : Claim t := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨a,q,s⟩,g⟩ := h
  have w := r_le.mpr g
  simp only [r_add] at w
  have E := variation_from e.side e.turn.side e.turn.turn.side e.box a q s
    (corner e.box.tight p).1
  rw [e.i,e.j,e.k] at E
  unfold Claim
  rw [t.as_energy]
  unfold Cell.total
  linarith only [b,w,E,e.payment e.volume a,e.turn.payment (turn_volume e.volume) q,
    e.turn.turn.payment (turn_volume (turn_volume e.volume)) s]

lemma irrelevant (e : v.Fits t) (h : discarded v) : Claim t := by
  have a := e.volume
  have b := turn_volume a
  have c := turn_volume b
  simp only [discarded,e.possible a,e.turn.possible b,e.turn.turn.possible c,
    Bool.or_false] at h
  exact small_case e h

lemma check (e : v.Fits t) (b : t.start ≤ r u) (h : tree u n v p ≠ 0) : Claim t := by
  induction n generalizing v t p with
  | zero => exact False.elim (h rfl)
  | succ n ih =>
    rw [tree] at h
    split at h
    next =>
      dsimp only at h
      split at h
      next => exact False.elim (h rfl)
      next l =>
        apply turn_claim
        rw [← turn_start t] at b
        rcases e.left_or_right with w|w
        · exact ih w b l
        · exact ih w b h
    next =>
      split at h
      · split at h
        next g => exact irrelevant e g
        next => exact False.elim (h rfl)
      · split at h
        next g => exact regular e b g
        next => exact False.elim (h rfl)

theorem Cover.sound (c : Cover u v) (e : v.Fits t) (b : t.start ≤ r u) : Claim t := by
  induction c generalizing t with
  | leaf v n p h => exact check e b (ne_of_eq_of_ne h (by decide))
  | node v l r il ir =>
    apply turn_claim
    rw [← turn_start t] at b
    exact e.left_or_right.elim (fun w => il w b) (fun w => ir w b)

theorem establish {i j k : Letter}
    (h : Cover (tight i j k).u ⟨i,j,k,whole,whole,whole⟩) : Region.At i j k := by
  intro t a b c g q
  subst i j k
  have all {x : ℝ} (l : x ∈ Ico (0:ℝ) 2) : whole.Has x := by
    norm_num [B.Has,whole,r]; exact ⟨l.1,l.2.le⟩
  exact h.sound (t:=t) ⟨rfl,rfl,rfl,all g.1,all g.2.1,all g.2.2,
    le_rfl,le_rfl,le_rfl,g,q⟩ (tight_has t).2

end Disk123.Guided
