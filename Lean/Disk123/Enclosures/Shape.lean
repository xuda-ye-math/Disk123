import Disk123.Enclosures.Cosine
import Disk123.Enclosures.Profile
import Disk123.Power.Main

/-! Interval expressions on a box of edge lengths. E, gradX and the
signed height are enclosed separately. The last two share a denominator. -/
namespace Disk123.Fixed
open Real Disk123.Power Disk123.Table

lemma radius_has (i : Letter) : (radB i).Has (R i) := by
  simpa [R,radB] using B.num_has (i.val+1)

lemma opt_has : opt.Has optimum := by
  constructor <;> norm_num [opt,optimum,r] <;> linarith only [pi_lt_d20,pi_gt_d20]

lemma two_has : double.Has 2 := by simpa [double] using B.num_has 2
lemma half_has : half.Has (1/2) := by constructor <;> norm_num [half,B.point,r]
lemma quart_has : quart.Has (1/4) := by constructor <;> norm_num [quart,B.point,r]

variable {x y z : B} {a b c : ℝ}

lemma fourA_has (h : Tri a b c) (hx : x.Has a) (hy : y.Has b) (hz : z.Has c) :
    (fourA x y z).Has (4 * area a b c) := by
  rw [show 4 * area a b c = √((a+b+c)*(b+c-a)*(c+a-b)*(a+b-c)) by
    unfold area; rw [heron]; ring]
  exact (((((hx.add hy).add hz).mul ((hy.add hz).sub hx)).mul
    ((hz.add hx).sub hy)).mul ((hx.add hy).sub hz)).sqrt (by rw [← heron]; exact h.rad_pos.le)

lemma cos_has (h : Tri a b c) (hx : x.Has a) (hy : y.Has b) (hz : z.Has c) :
    (cosBox x y z).Has (cosine a b c) := by
  dsimp only [cosBox]
  split
  next h' => exact ((hx.sq.add hz.sq).sub hy.sq).div ((two_has.mul hx).mul hz) h'
  next =>
    have e := h.cosine_mem
    constructor <;> norm_num [r,S] <;> linarith only [e.1,e.2]

lemma energy_has (k i j : Letter) (h : Tri a b c) (hx : x.Has a) (hy : y.Has b) (hz : z.Has c) :
    (energyBox k i j x y z).Has (energy optimum (R k) (R i) (R j) a b c) := by
  have A := (fourA_has h hx hy hz).mul quart_has
  rw [show 4 * area a b c * (1/4) = area a b c by ring] at A
  have p := ((radius_has k).sq.mul (cos_has h.flip hy hx hz).acos)
  have q := ((radius_has i).sq.mul (cos_has h hx hy hz).acos)
  have v := ((radius_has j).sq.mul (cos_has h.swap hx hz hy).acos)
  unfold energy
  rw [div_eq_mul_one_div]
  exact (opt_has.mul A).sub (((p.add q).add v).mul half_has)

lemma tight_has (t : Cell) : (tight t.i t.j t.k).Has t.start := by
  rw [Short.start_eq]
  have f := (disks_box (size t.i) (size t.j) (size t.k) (a:=0) (b:=0) (c:=0)
    (by norm_num) (by norm_num) (by norm_num)).tight
  unfold base
  rw [add_comm (R t.k) (R t.j),add_comm (R t.k) (R t.i)]
  exact energy_has _ _ _ f ((radius_has _).add (radius_has _))
    ((radius_has _).add (radius_has _)) ((radius_has _).add (radius_has _))

lemma numerator (i j k : Letter) (hx : x.Has a) (hy : y.Has b) (hz : z.Has c) :
    (scaledNum opt (radB i * radB i) (radB j * radB j) (radB k * radB k) x y z).Has
      (Disk123.num optimum (R k) (R i) (R j) a b c) := by
  have p := (radius_has i).sq
  have q := (radius_has j).sq
  have s := (radius_has k).sq
  convert (hx.sq.mul ((opt_has.mul ((hy.sq.add hz.sq).sub hx.sq)).add
      ((p.add q).sub (two_has.mul s)))).add ((p.sub q).mul (hy.sq.sub hz.sq)) using 1 <;> try rfl
  unfold Disk123.num
  ring

lemma w_has (i : Letter) : (w i).Has ((R i+1)^2) := by
  convert B.num_has ((i.val+2)^2) using 1 <;> try rfl
  unfold R; push_cast; ring

lemma moment_has {H A : ℝ} {i j k : Letter} (hx : x.Has a) (hy : y.Has b) (hz : z.Has c)
    (p : condition a b c (R i) (R j) (R k) H A) :
    (moment i j k x y z).Has (8*A*a*H) := by
  rw [p.1]
  convert (hx.sq.mul (((B.num_has 1).mul ((hy.sq.add hz.sq).sub hx.sq)).add
      (((w_has i).add (w_has j)).sub (two_has.mul (w_has k))))).add
        (((w_has i).sub (w_has j)).mul (hy.sq.sub hz.sq)) using 1 <;> try rfl
  norm_num; ring

lemma cap_has (i j : Letter) (hx : x.Has a) : (cap i j x).Has
    (4*a^2*(R i+1)^2-(a^2+(R i+1)^2-(R j+1)^2)^2) := by
  have u := ((radius_has i).add (radius_has j)).add two_has
  have v := (radius_has i).sub (radius_has j)
  convert (u.sq.sub hx.sq).mul (hx.sq.sub v.sq) using 1 <;> try rfl
  ring
end Disk123.Fixed
