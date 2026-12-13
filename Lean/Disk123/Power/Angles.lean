import Disk123.Power.Faces
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Polar coordinates of an active direction. Positive determinant
corresponds to an angular step strictly between 0 and π. -/
noncomputable section
open Real Set
namespace Disk123.Power

def z (a : Point) : ℂ := ⟨a.1,a.2⟩
def len (a : Point) := ‖z a‖
def dir (a : Point) := Complex.arg (z a)

variable {a b : Point}

lemma len_sq (a : Point) : len a ^ 2 = Q a := by
  rw [len,Complex.sq_norm,Complex.normSq_apply,Q_eq]
  simp [z,pow_two]

lemma len_nn (a : Point) : 0 ≤ len a := norm_nonneg _
lemma len_pos {a : Point} (h : 0 < Q a) : 0 < len a := by
  nlinarith only [len_nn a,len_sq a,h]

lemma z_ne (p : 0 < len a) : z a ≠ 0 := norm_pos_iff.mp p

lemma dir_range (a : Point) : dir a ∈ Ioc (-π) π := Complex.arg_mem_Ioc _

lemma cut_dir (pa : 0 < len a) (pb : 0 < len b) :
    cut a b = len a * len b * sin (dir b - dir a) := by
  rw [sin_sub,dir,dir,Complex.sin_arg,Complex.sin_arg,Complex.cos_arg (z_ne pa),Complex.cos_arg (z_ne pb)]
  change _ = _ * _ * (b.2/len b * (a.1/len a) - b.1/len b * (a.2/len a))
  unfold cut
  field_simp

lemma dot_dir (pa : 0 < len a) (pb : 0 < len b) :
    dot a b = len a * len b * cos (dir b - dir a) := by
  rw [cos_sub,dir,dir,Complex.sin_arg,Complex.sin_arg,Complex.cos_arg (z_ne pa),Complex.cos_arg (z_ne pb)]
  change _ = _ * _ * (b.1/len b * (a.1/len a) + b.2/len b * (a.2/len a))
  unfold dot
  field_simp

def arc (a b : Point) :=
  dir b - dir a + (if dir a < dir b then 0 else 2*π)

lemma sin_arc (a b : Point) : sin (arc a b) = sin (dir b-dir a) := by
  unfold arc
  split <;> simp [sin_add_two_pi]

lemma cos_arc (a b : Point) : cos (arc a b) = cos (dir b-dir a) := by
  unfold arc
  split <;> simp [cos_add_two_pi]

lemma arc_pos (a b : Point) : 0 < arc a b ∧ arc a b ≤ 2*π := by
  obtain ⟨u,v⟩ := dir_range a
  obtain ⟨u',v'⟩ := dir_range b
  unfold arc
  split <;> constructor <;> linarith

lemma short_arc (pa : 0 < len a) (pb : 0 < len b) (h : 0 < cut a b) :
    arc a b < π := by
  rw [cut_dir pa pb, ← sin_arc] at h
  have g := pos_of_mul_pos_right h (mul_pos pa pb).le
  by_contra! p
  have s := sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.mpr (arc_pos a b).2)
    (by linarith only [p])
  rw [sin_sub_two_pi] at s
  exact (not_lt_of_ge s) g

lemma arc_eq (pa : 0 < len a) (pb : 0 < len b) (h : 0 < cut a b) :
    ang (len a) (len (b-a)) (len b) = arc a b := by
  have e : cosine (len a) (len (b-a)) (len b) = cos (arc a b) := by
    unfold cosine
    rw [div_eq_iff (by positivity),len_sq,len_sq,len_sq,Q_sub,dot_swap b a,
      dot_dir pa pb,cos_arc]
    ring
  rw [ang,e,arccos_cos (arc_pos a b).1.le (short_arc pa pb h).le]

namespace Frame
variable {V : Type} {m : Frame V} {w : V → ℝ} {i j k l : V}
lemma Admissible.length (_h : m.Admissible w) (ne : i ≠ j) : 0 < len (m.d i j) := by
  apply len_pos
  exact (show 0 < (m.r i+m.r j)^2 by
    have a : 0 < m.r i := by linarith [radius_ge (m.allowed i)]
    have b : 0 < m.r j := by linarith [radius_ge (m.allowed j)]
    positivity).trans_le (m.apart i j ne)

lemma Face.arc_lt (h : m.Admissible w) (f : m.Face w i j k) :
    arc (m.d i j) (m.d i k) < π :=
  short_arc (h.length f.distinct.1) (h.length f.distinct.2.1) f.1

lemma Face.outside (h : m.Regular w) (f : m.Face w i j k)
    (p : m.Active w i l) (ne : l ≠ j) (ne' : l ≠ k) {t : ℝ}
    (ht : sin (t-dir (m.d i j)) = sin (dir (m.d i l)-dir (m.d i j)))
    (ht' : sin (dir (m.d i j)+arc (m.d i j) (m.d i k)-t) =
      sin (dir (m.d i k)-dir (m.d i l))) :
    ¬(dir (m.d i j) ≤ t ∧ t ≤ dir (m.d i j)+arc (m.d i j) (m.d i k)) := by
  rintro ⟨a,b⟩
  have x := h.length f.distinct.1
  have y := h.length f.distinct.2.1
  have z' := h.length p.1
  have d := f.arc_lt h.toAdmissible
  have l1 : 0 ≤ cut (m.d i j) (m.d i l) := by
    rw [cut_dir x z',← ht]
    exact mul_nonneg (mul_pos x z').le
      (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr a) (by linarith))
  have l2 : 0 ≤ cut (m.d i l) (m.d i k) := by
    rw [cut_dir z' y,← ht']
    exact mul_nonneg (mul_pos z' y).le
      (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr b) (by linarith))
  exact (f.excludes h.simple p l1 l2).elim ne ne'

end Frame
end Disk123.Power
