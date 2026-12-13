import Disk123.Stability.RatioBound

/-! Coarse upper continuity bound for the area of every face. We only
compare Heron polynomials, so no uniform angle assumption is necessary. -/
noncomputable section
open Finset Real Disk123.Table
open scoped Classical
namespace Disk123.Ratio

lemma tri {t : Cell} (g : t.gaps) : Tri t.side t.turn.side t.turn.turn.side := by
  have b := disks_box (size t.i) (size t.j) (size t.k) g.1 g.2.1 g.2.2
  unfold Cell.side
  rw [edgeLen_swap t.turn.turn.i t.turn.turn.j]
  exact b.tri _ ⟨b.hx,le_rfl⟩ _ ⟨b.hy,le_rfl⟩ _ ⟨b.hz,le_rfl⟩

private lemma step {d x y a b K : ℝ} (p : 0 ≤ d) (k : 0 ≤ K)
    (m : 0 ≤ x) (r : x ≤ 24) (h : x ≤ a+d)
    (e : 0 ≤ b ∧ b ≤ K ∧ y ≤ b+K*d) :
    x*y ≤ a*b+25*K*d := by
  linarith only [mul_le_mul_of_nonneg_left e.2.2 m,
    mul_le_mul_of_nonneg_right h e.1,mul_le_mul_of_nonneg_left e.2.1 p,
    mul_le_mul_of_nonneg_right r (mul_nonneg k p)]

private lemma multiply {d x y a b K : ℝ} (p : 0 ≤ d) (k : 0 ≤ K)
    (m : 0 ≤ x) (r : x ≤ 24) (h : x ≤ a+d) (u : 0 ≤ a) (v : a ≤ 24)
    (e : 0 ≤ b ∧ b ≤ K ∧ y ≤ b+K*d) :
    0 ≤ a*b ∧ a*b ≤ 25*K ∧ x*y ≤ a*b+25*K*d := by
  exact ⟨mul_nonneg u e.1,mul_le_mul (by linarith only [v]) e.2.1 e.1 (by norm_num),
    step p k m r h e⟩

private lemma enlarge {x y z i j k d : ℝ} (m : Tri x y z)
    (hi : radius i) (hj : radius j) (hk : radius k)
    (h : x+y+z ≤ 24) (u : i+j ≤ x) (v : j+k ≤ y) (w : k+i ≤ z)
    (s : x+y+z = i+j+(j+k)+(k+i)+d) :
    rad x y z ≤ rad (i+j) (j+k) (k+i) + 375000*d := by
  have p : 0 ≤ d := by linarith only [s,u,v,w]
  have r := m.xpos
  have t := m.ypos
  have l := m.zpos
  have a := radius_ge hi
  have b := radius_ge hj
  have c := radius_ge hk
  have j1 : 0 ≤ i+j+(j+k)+(k+i) ∧ i+j+(j+k)+(k+i) ≤ 24 ∧
      x+y+z ≤ i+j+(j+k)+(k+i)+24*d := by
    refine ⟨?_,?_,?_⟩ <;> linarith
  have j2 := multiply (x:=y+z-x) (a:=j+k+(k+i)-(i+j)) p (by norm_num)
    (by linarith [m.xlt]) (by linarith) (by linarith) (by linarith) (by linarith) j1
  have j3 := multiply (x:=z+x-y) (a:=k+i+(i+j)-(j+k)) p (by norm_num)
    (by linarith [m.ylt]) (by linarith) (by linarith) (by linarith) (by linarith) j2
  have j4 := step (x:=x+y-z) (a:=i+j+(j+k)-(k+i)) p (by norm_num)
    (by linarith [m.zlt]) (by linarith) (by linarith) j3
  rw [heron,heron]
  linarith only [j4]

private lemma tight {i j k : ℝ} (hi : radius i) (hj : radius j) (hk : radius k) :
    rad (i+j) (j+k) (k+i) ≤ 16*(12-(if i*j*k=6 then (6:ℝ) else 0))^2 + 100000*other i j k := by
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> rcases hk with rfl|rfl|rfl <;>
    norm_num [rad,other]

private lemma small_side {t : Cell} (g : t.gaps) :
    t.side + t.turn.side + t.turn.turn.side ≤ 24 := by
  simp only [Cell.side,Cell.turn,edgeLen]
  linarith only [radius_le (size t.i),radius_le (size t.j),radius_le (size t.k),
    g.1.2,g.2.1.2,g.2.2.2]

theorem face_bound {t : Cell} (g : t.gaps) :
    t.A ≤ 12 - (if first t then (6:ℝ) else 0) + 1000*faceDefect t := by
  have h := enlarge (d:=t.a+t.b+t.c) (tri g) (size t.i) (size t.j) (size t.k) (small_side g)
    (le_add_of_nonneg_right g.1.1) (le_add_of_nonneg_right g.2.1.1)
    (le_add_of_nonneg_right g.2.2.1) (by simp only [Cell.side,Cell.turn,edgeLen]; ring)
  have b := tight (size t.i) (size t.j) (size t.k)
  have e : 16*t.A^2 ≤ 16*(12-(if first t then (6:ℝ) else 0))^2 + 100000 * faceDefect t := by
    unfold Cell.A faceDefect Cell.irregular first
    rw [(tri g).area_sq]
    linarith only [h,b,g.1.1,g.2.1.1,g.2.2.1]
  split_ifs at e ⊢ with c
  · linarith only [e,faceDefect_nonneg g,sq_nonneg (t.A-6)]
  · linarith only [e,faceDefect_nonneg g,sq_nonneg (t.A-12)]

end Disk123.Ratio
