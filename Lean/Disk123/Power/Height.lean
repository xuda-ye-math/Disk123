import Disk123.Power.Darts
import Disk123.Fans.Surface

/-! Use the original weights at the vertices selected by the perturbation.
The signed height is the cross product divided by the edge length. -/
noncomputable section
open Real Set Disk123.Table
namespace Disk123.Power
variable {a b p : Point}

lemma len_neg (a : Point) : len (-a) = len a := by
  unfold len
  rw [show z (-a) = -z a by apply Complex.ext <;> simp [z],norm_neg]

lemma len_sub (a b : Point) : len (a-b) = len (b-a) := by rw [← len_neg (a-b),neg_sub]

lemma add_len (a b : Point) : len a ≤ len b + len (b-a) := by
  have h := norm_sub_le (z b) (z (b-a))
  rw [show z b-z (b-a)= z a by apply Complex.ext <;> simp [z]] at h
  exact h

lemma area_cut (h : 0 < cut a b) :
    area (len a) (len (b-a)) (len b) = cut a b / 2 := by
  have d : rad (len a) (len (b-a)) (len b) = (2 * cut a b)^2 := by
    unfold rad
    rw [mul_pow,mul_pow,len_sq,len_sq,len_sq,Q_sub,dot_swap b a]
    linarith only [cross_dot_identity a b]
  rw [area,d,Real.sqrt_sq (by positivity)]
  ring

lemma cross_product (a b p : Point) :
    cut a b * cut a p = Q a * dot p b - dot p a * dot a b := by
  unfold cut Q dot
  ring

/-- The power-center equation and the bound on the signed height. -/
def condition (x y z i j k H A : ℝ) :=
  let X := x^2
  let Z := z^2
  let a := (i+1)^2
  let b := (j+1)^2
  let c := (k+1)^2
  8*A*x*H = 2*X*(Z+a-c)-(X+a-b)*(X+Z-y^2) ∧
    (2*x*H)^2 ≤ 4*X*a-(X+a-b)^2

def validSide (t : Cell) := condition t.side t.turn.side t.turn.turn.side
    (R t.i) (R t.j) (R t.k) t.H t.A
def valid (t : Cell) := validSide t ∧ validSide t.turn ∧ validSide t.turn.turn

lemma condition_of_ties {i j k : ℝ} (h : 0 < cut a b) (ha : 0 < len a)
    (u : 2*dot p a = Q a+(i+1)^2-(j+1)^2)
    (v : 2*dot p b = Q b+(i+1)^2-(k+1)^2)
    (w : Q p < (i+1)^2) :
    condition (len a) (len (b-a)) (len b) i j k (cut a p / len a)
      (area (len a) (len (b-a)) (len b)) := by
  rw [area_cut h]
  dsimp only [condition]
  rw [len_sq,len_sq,len_sq,Q_sub,dot_swap b a,← u,← v]
  have d : len a * (cut a p / len a) = cut a p := mul_div_cancel₀ _ ha.ne'
  constructor
  · rw [mul_assoc _ (len a),d]
    linarith only [cross_product a b p]
  rw [mul_assoc 2 (len a),d]
  have c := mul_le_mul_of_nonneg_left w.le (Q_pos a)
  rw [dot_swap p a]
  linarith only [cross_dot_identity a p,c]

namespace Frame
variable {V : Type} {m : Frame V} {i j k l : V}

lemma Active.len_bounds (a : m.Active m.weight i j) :
    m.r i+m.r j ≤ len (m.d i j) ∧ len (m.d i j) < m.r i+m.r j+2 := by
  obtain ⟨ne,p,u,t⟩ := a
  have n := m.apart _ _ ne
  have s := u.close m.good
  have x : len p < m.r i+1 := by
    unfold weight at s
    nlinarith only [s,len_sq p,radius_ge (m.allowed i)]
  have v := t.eq
  unfold weight at s v
  have y : len (p-m.d i j) < m.r j+1 := by
    nlinarith only [s,v,len_sq (p-m.d i j),radius_ge (m.allowed j)]
  exact ⟨le_of_sq_le_sq (n.trans_eq (len_sq _).symm) (len_nn _),
    by linarith only [x,y,add_len (m.d i j) p]⟩

lemma Face.opposite (f : m.Face m.weight i j k) (g : m.Face m.weight j i l) :
    0 ≤ cut (m.d i j) (m.tiePoint m.weight i j k) / len (m.d i j) +
      cut (m.d j i) (m.tiePoint m.weight j i l) / len (m.d j i) := by
  let x := m.d i j
  let y := m.d i k
  let u := m.tiePoint m.weight i j k
  let v := m.tiePoint m.weight j i l
  have a : m.powerCell m.weight i u := f.ok.1
  have b : m.Tie m.weight i j u := f.ok.2.1
  have c : m.Tie m.weight i k u := f.ok.2.2
  have h₀ := m.rev _ _ (b.close a m.good)
  have r := g.ok.1.switch m.good g.ok.2.1
  have s := g.ok.2.1.rev g.ok.1 m.good
  rw [h₀,sub_neg_eq_add] at r s
  have sy : 0 ≤ dot (u - (v+x)) y := by
    rw [dot_sub]; unfold Tie at c; unfold y v x
    linarith only [c,r k]
  have sx : dot (u - (v+x)) x = 0 := by
    rw [dot_sub]; unfold Tie at b s; unfold x v
    linarith only [s,b]
  have t : 0 ≤ cut x y * cut x (u-(v+x)) := by
    rw [cross_product,sx,zero_mul,sub_zero]
    exact mul_nonneg (Q_pos _) sy
  have q : 0 ≤ cut x u + cut (-x) v := by
    have n := nonneg_of_mul_nonneg_right t f.1
    rw [show cut x (u - (v+x)) = cut x u + cut (-x) v by simp [cut];ring] at n
    exact n
  have lp := m.good.length f.distinct.1
  rw [h₀,len_neg,← add_div]
  exact div_nonneg q lp.le

end Frame
end Disk123.Power
