import Disk123.Short.ShortAngles
import Disk123.Short.NodeBound
import Disk123.Fans.Reduction

/-!
The entire continuous local geometry comparison on the cube [0,3/5]^3.
All 324 sample checks are kernel proofs. Only larger gaps need to appear
in the remaining TriangleLaw premise.
-/
noncomputable section
open Real Set Disk123.Table
namespace Disk123.Short

lemma interp {f : ℝ → ℝ} {B X : ℝ} {q : ℕ} {h : ℝ} (hg : gap h)
    (hc : ConcaveOn ℝ (Icc X (X+3/5)) f)
    (hs : ∀ n : ℕ, n ≤ 12 → B+(knot q n:ℝ)/100000 ≤ f (X+n/20)) :
    B+interpolate q h ≤ f (X+h) := by
  let n := ⌊20*h⌋₊
  let t := 20*h-n
  have hn : (n:ℝ) ≤ 20*h := Nat.floor_le (mul_nonneg (by norm_num) hg.1)
  have hn' : 20*h < (n:ℝ)+1 := Nat.lt_floor_add_one (20*h)
  have hp : 0 ≤ t := sub_nonneg.mpr hn
  have hp' : 0 ≤ 1-t := by unfold t; linarith
  have hn₂ : (n:ℝ) ≤ 12 := by linarith [hg.2]
  have hn₃ : n ≤ 12 := by exact_mod_cast hn₂
  change B+((1-t)*knot q n+t*knot q (n+1))/100000 ≤ _
  by_cases h12 : n = 12
  · have hh : h = (n:ℝ)/20 := by
      have h' : (n:ℝ) = 12 := by exact_mod_cast h12
      linarith only [h',hg.2,hn]
    have hz : t = 0 := by unfold t; linarith only [hh]
    rw [hh,hz]
    simpa using hs n hn₃
  have hm : n+1 ≤ 12 := by omega
  have inside (l : ℕ) (p : l ≤ 12) : X+l/20 ∈ Icc X (X+3/5) := by
    have h' : (l:ℝ) ≤ 12 := by exact_mod_cast p
    exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩
  have s := hc.2 (inside n hn₃) (inside (n+1) hm) hp' hp (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at s
  have e : (1-t)*(X+n/20)+t*(X+((n+1:ℕ):ℝ)/20) = X+h := by
    unfold t
    push_cast
    ring
  rw [e] at s
  refine le_trans ?_ s
  have l := mul_le_mul_of_nonneg_left (hs n hn₃) hp'
  have r := mul_le_mul_of_nonneg_left (hs (n+1) hm) hp
  linarith only [l,r]

variable {k i j : Letter} {a b c : ℝ}

lemma box (k i j : Letter) (ha : gap a) (hb : gap b) (hc : gap c) :
    Box (R i+R j) (R k+R j) (R k+R i) (R i+R j+a) (R k+R j+b) (R k+R i+c) := by
  simpa only [add_comm (R j) (R k),add_comm (R i) (R k)] using
    disks_box (size i) (size j) (size k) ha.range hb.range hc.range

lemma inside {x v : ℝ} (ha : gap a) (h : v ∈ Icc x (x+a)) :
    v ∈ Icc x (x+3/5) := ⟨h.1,h.2.trans (add_le_add le_rfl ha.2)⟩

lemma axis (k i j : Letter) (ha : gap a) :
    base (R k) (R i) (R j) + fee i j k a ≤
    energy optimum (R k) (R i) (R j) (R i+R j+a) (R k+R j) (R k+R i) := by
  have b := box k i j (show gap (3/5) by norm_num [gap]) ha ha
  have t : ∀ u ∈ Icc (R i+R j) (R i+R j+3/5), Tri u (R k+R j) (R k+R i) :=
    fun u hu => b.tri u hu _ ⟨le_rfl,b.hy⟩ _ ⟨le_rfl,b.hz⟩
  have hc := axis_concavity optimum (R k) (R i) (R j) t
    (fun u hu => pure_bound (size k) (size i) (size j) hu (t u hu))
  exact interp ha hc (fun n hn => Nodes.knot_le k i j n hn)

lemma gain (k i j : Letter) (ha : gap a) (hb : gap b) (hc : gap c) :
    base (R k) (R i) (R j) + (fee i j k a + fee j k i b + fee k i j c) ≤
    energy optimum (R k) (R i) (R j) (R i+R j+a) (R k+R j+b) (R k+R i+c) := by
  have q := box k i j ha hb hc
  have p := three_sides optimum (R k) (R i) (R j) q (by
    intro x hx y hy z hz
    have t := q.tri x hx y hy z hz
    have x' := inside ha hx
    have y' := inside hb hy
    have z' := inside hc hz
    refine ⟨mixed_bound (size k) (size i) (size j) hx.1 hy.1 ?_ t,
      mixed_bound (size i) (size j) (size k) ?_ ?_ ?_ t.flip.swap,
      mixed_bound (size j) (size k) (size i) ?_ ?_ ?_ t.swap.flip⟩
    · rwa [add_comm (R i) (R k)]
    · rw [add_comm]; exact hy.1
    · rw [add_comm]; exact hz.1
    · rwa [add_comm (R j) (R i)]
    · exact hz.1
    · rw [add_comm]; exact hx.1
    · exact y')
  have A := axis k i j ha
  have B := axis i j k hb
  have C := axis j k i hc
  unfold base at A B C ⊢
  rw [add_comm (R j) (R k),add_comm (R i) (R k)] at B
  rw [add_comm (R j) (R i),add_comm (R j) (R k)] at C
  simp only [← energy_cycle optimum (R i) (R j) (R k),← energy_cycle optimum (R k) (R i) (R j)] at B C
  linarith only [A,B,C,p]

lemma eta_zero (i j : Letter) (h : gap a) : eta i j a = 0 := by
  have q : ∀ n : ℕ, n ≤ 12 → knot (18 + rowIndex i j) n = 0 := by
    intro n hn
    fin_cases i <;> fin_cases j <;> interval_cases n <;> decide +kernel
  have x := interp (f:=fun _ => 0) (B:=0) (X:=0) (q:=18+rowIndex i j) h
    (concaveOn_const 0 (convex_Icc _ _)) (fun n hn => by simp [q n hn])
  rw [zero_add] at x
  exact le_antisymm x (interpolate_nonneg _ h.1)


lemma start_eq (t : Cell) : t.start = base (R t.k) (R t.i) (R t.j) := by
  unfold Cell.start base
  rw [energy_cycle optimum (R t.k) (R t.i) (R t.j)]
  rw [add_comm (R t.j) (R t.k),add_comm (R t.i) (R t.k)]

/-- On the full small cube the support constraint can be dropped. -/
theorem short_law (t : Cell) (ha : gap t.a) (hb : gap t.b) (hc : gap t.c) :
    t.lower ≤ t.angle ∧ t.start + t.total Cell.charge ≤ optimum*t.A - t.total Cell.sector := by
  constructor
  · have q := angle_bound (size t.i) (size t.j) (size t.k) ha hb hc
    unfold Cell.angle Cell.side Cell.lower
    rw [edgeLen_swap t.turn.turn.i t.turn.turn.j]
    exact q
  have e := gain t.k t.i t.j ha hb hc
  rw [t.as_energy,start_eq]
  simp only [Cell.total,Cell.charge,Cell.turn,eta_zero _ _ ha,eta_zero _ _ hb,eta_zero _ _ hc,
    zero_mul,add_zero,Cell.side,edgeLen]
  rw [add_comm (R t.j) (R t.k)]
  exact e

def LongLaw : Prop :=
  ∀ t : Cell, t.gaps → t.supported → (3/5 < t.a ∨ 3/5 < t.b ∨ 3/5 < t.c) →
    t.lower ≤ t.angle ∧ t.start + t.total Cell.charge ≤ optimum*t.A - t.total Cell.sector

theorem triangle_law (h : LongLaw) : TriangleLaw := by
  intro t g s
  by_cases d : 3/5 < t.a ∨ 3/5 < t.b ∨ 3/5 < t.c
  · exact h t g s d
  push Not at d
  exact short_law t ⟨g.1.1,d.1⟩ ⟨g.2.1.1,d.2.1⟩ ⟨g.2.2.1,d.2.2⟩

theorem maximum (geom : HasFM) (t : LongLaw) (e : EdgeLaw) :
    IsGreatest {δ | ∃ P : Set Disk, IsPacking P ∧ density P = δ} (7 * π / 24) :=
  Table.maximum geom (triangle_law t) e

end Disk123.Short
