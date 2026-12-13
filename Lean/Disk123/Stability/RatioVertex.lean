import Disk123.Stability.RatioAngles
import Disk123.Power.Main

/-!
The statistic 14 [i = r] − i² vanishes on summing over a 123 face.
For a vertex with low total penalty we can sum four copies of it.
At every other vertex use a uniform degree bound.
-/
noncomputable section
open Real Finset Disk123.Table Disk123.Near
open scoped Classical
namespace Disk123.Ratio

/-- Local face defect ζ_T = I(T) + 1000 ∑_{e ⊂ T} h_e (Section 6.2, `eq:Q`). -/
def faceDefect (t : Cell) := t.irregular + 1000*(t.a+t.b+t.c)
lemma irregular (t : Cell) : t.irregular = 0 ∨ t.irregular = 1 := by
  unfold Cell.irregular other
  split <;> simp

lemma irpos (t : Cell) : 0 ≤ t.irregular := by
  rcases irregular t with h|h <;> norm_num [h]

lemma faceDefect_nonneg {t : Cell} (h : t.gaps) : 0 ≤ faceDefect t := by
  unfold faceDefect
  linarith only [irpos t,h.1.1,h.2.1.1,h.2.2.1]

lemma small {t : Cell} (h : t.gaps) (x : faceDefect t < 1) :
    t.irregular = 0 ∧ short t.a ∧ short t.b ∧ short t.c := by
  unfold faceDefect at x
  have e : t.irregular = 0 := (irregular t).resolve_right fun y =>
    by linarith only [x,y,h.1.1,h.2.1.1,h.2.2.1]
  refine ⟨e,⟨h.1.1,?_⟩,⟨h.2.1.1,?_⟩,⟨h.2.2.1,?_⟩⟩ <;>
    unfold δ <;> linarith only [x,e,h.1.1,h.2.1.1,h.2.2.1]

variable {V : Type} (m : Atlas V)
/-- Local vertex defect ζ_v = ∑_{T ∋ v} ζ_T (Section 6.2, `eq:Q`). -/
def vertexDefect (v : V) := ∑ z, faceDefect (m.cell ⟨v,z⟩)
def A (v : V) := (univ.filter (fun z => first (m.cell ⟨v,z⟩))).card
def B (v : V) := (univ.filter (fun z => ¬first (m.cell ⟨v,z⟩))).card

lemma vertexDefect_nonneg (v : V) : 0 ≤ vertexDefect m v :=
  sum_nonneg fun _ _ => faceDefect_nonneg (m.gaps _)

lemma counts (v : V) (a b : ℝ) :
    (∑ z, if first (m.cell ⟨v,z⟩) then a else b) = a * A m v + b * B m v := by
  rw [sum_ite,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_comm _ a,mul_comm _ b]
  rfl

theorem exact_four (h : m.AngleData) (v : V) (e : vertexDefect m v < 1) : A m v = 4 := by
  have q (z : Fin (m.n v)) :
      20000*(m.cell ⟨v,z⟩).angle ∈ Set.Icc
        (if first (m.cell ⟨v,z⟩) then loA (R (m.letter v)) else loB (R (m.letter v)))
        (if first (m.cell ⟨v,z⟩) then hiA (R (m.letter v)) else hiB (R (m.letter v))) := by
    have f : faceDefect (m.cell ⟨v,z⟩) ≤ vertexDefect m v :=
      single_le_sum (f := fun i => faceDefect (m.cell ⟨v,i⟩))
        (fun _ _ => faceDefect_nonneg (m.gaps _)) (mem_univ z)
    obtain ⟨g,a,b,c⟩ := small (m.gaps ⟨v,z⟩) (f.trans_lt e)
    exact at_corner g a b c
  have l := sum_le_sum (s:=univ) (fun z _ => (q z).1)
  have u := sum_le_sum (s:=univ) (fun z _ => (q z).2)
  rw [counts,← Finset.mul_sum,h.full] at l
  rw [counts,← Finset.mul_sum,h.full] at u
  exact four (size (m.letter v)) _ (B m v) (by linarith only [l]) (by linarith only [u])

def test (r i : ℝ) : ℝ := 14 * (if i = r then 1 else 0) - i^2
def entry (r : ℝ) (t : Cell) := if first t then test r (R t.i) else 0

lemma test_bound {i : ℝ} (h : radius i) (r : ℝ) : |test r i| ≤ 13 := by
  unfold test
  rcases h with rfl|rfl|rfl <;> split <;> norm_num

lemma face_sum {r i j k : ℝ} (hr : radius r) (hi : radius i) (hj : radius j) (hk : radius k)
    (e : i*j*k = 6) : test r i + test r j + test r k = 0 := by
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> rcases hk with rfl|rfl|rfl <;>
    norm_num at e <;> rcases hr with rfl|rfl|rfl <;> norm_num [test]

lemma zero {r : ℝ} (hr : radius r) (t : Cell) : t.total (entry r) = 0 := by
  have q (c : Cell) : first c.turn ↔ first c := by
    dsimp only [first,Cell.turn]
    rw [show R c.j*R c.k*R c.i = R c.i*R c.j*R c.k by ring]
  simp only [Cell.total,entry,q]
  split
  · exact face_sum hr (size t.i) (size t.j) (size t.k) (by assumption)
  · simp

lemma degree (h : m.AngleData) (v : V) : m.n v ≤ 25 := by
  have e : (m.crown v).feasible :=
    (sum_le_sum (s:=univ) (fun z _ => h.lower ⟨v,z⟩)).trans (h.full v).le
  simpa using (m.crown v).degree e

lemma local_bound (h : m.AngleData) (v : V) (r : ℝ) :
    |4 * test r (R (m.letter v)) - ∑ z, entry r (m.cell ⟨v,z⟩)| ≤ 273 * vertexDefect m v := by
  change |4 * test r (R (m.letter v)) - ∑ z,
    if first (m.cell ⟨v,z⟩) then test r (R (m.letter v)) else 0| ≤ _
  rw [counts,zero_mul,add_zero,mul_comm _ (A m v:ℝ),← sub_mul,abs_mul]
  rcases lt_or_ge (vertexDefect m v) 1 with g|g
  · rw [exact_four m h v g]
    norm_num
    exact vertexDefect_nonneg m v
  have a : A m v ≤ 25 := (card_filter_le _ _).trans (by simpa using degree m h v)
  have ar : (A m v:ℝ) ≤ 25 := by exact_mod_cast a
  have b : |4-(A m v:ℝ)| ≤ 21 := abs_le.mpr
    ⟨by linarith,by linarith [Nat.cast_nonneg (α:=ℝ) (A m v)]⟩
  exact (mul_le_mul b (test_bound (size _) _) (abs_nonneg _) (by norm_num)).trans
    (by linarith only [g])
end Disk123.Ratio
