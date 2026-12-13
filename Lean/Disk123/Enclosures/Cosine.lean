import Disk123.Enclosures.Arithmetic

/-!
The cosine polynomial of degree 16 is an upper bound. Evaluate its
numerator exactly by Horner's rule. The binary search only needs to
preserve the upper-end invariant, even near the endpoints ±1.
-/
namespace Disk123.Fixed
open Real

set_option maxHeartbeats 1600000 in
lemma poly (b : ℤ) : Taylor.C 8 (r b) = (polynomial b:ℝ)/(unitCos*100000000) := by
  norm_num [polynomial,unitCos,Taylor.C,r,Nat.factorial]
  ring

lemma bounded {q b : ℤ} (hb : 0 ≤ b) (v : polynomial b ≤ q * unitCos) :
    arccos (r q) ≤ r b := by
  by_cases h : r b ≤ π
  · apply Taylor.upper 4 (r_nonneg.mpr hb) h
    rw [show 2*4=8 by rfl,poly]
    have u : (polynomial b:ℝ) ≤ (q:ℝ)*unitCos := by exact_mod_cast v
    have e : (0:ℝ) < unitCos := by norm_num [unitCos]
    unfold r
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [u]
  · exact (arccos_le_pi _).trans (not_le.mp h).le

lemma invariant (q : ℤ) (n : ℕ) (a b : ℤ) (ha : 0 ≤ a) (hab : a ≤ b)
    (valid : arccos (r q) ≤ r b) : arccos (r q) ≤ r (bisect (q * unitCos) n a b) := by
  induction n generalizing a b with
  | zero => exact valid
  | succ n ih =>
    rw [bisect]
    split
    next h => exact ih _ _ ha (by omega) (bounded (by omega) h)
    next => exact ih _ _ (by omega) (by omega) valid

lemma upper_bound (q : ℤ) : arccos (r q) ≤ r (upper q) :=
  invariant q _ _ _ le_rfl (by decide) ((arccos_le_pi _).trans (by
    norm_num [r]; linarith only [pi_lt_d20]))

namespace B

lemma Has.acos {a : B} {x : ℝ} (h : a.Has x) : a.acos.Has (arccos x) := by
  have lo := (arccos_le_arccos (neg_le_neg h.2)).trans
    (show arccos (-r a.u) ≤ r (upper (-a.u)) by rw [← r_neg]; exact upper_bound _)
  rw [arccos_neg] at lo
  constructor
  · change r (pi.l - _) ≤ _
    rw [r_sub]
    linarith only [lo,pi_has.1]
  · exact (arccos_le_arccos h.1).trans (upper_bound _)

end B
end Disk123.Fixed
