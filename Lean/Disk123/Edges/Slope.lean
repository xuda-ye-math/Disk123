import Disk123.Edges.Point

/-! The interval incident with zero has to work at every length, however
small. Use analytic derivatives there, before taking positive parts. -/
noncomputable section
namespace Disk123.Fan
open Real Set Disk123.Word Disk123.Fixed Disk123.Table

variable {x y z X Y Z : ℝ} {b : ℤ}

lemma area_large {i j k x : ℝ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (l : i+j ≤ x) (u : x ≤ i+j+1/20) : 1 ≤ 4*area x (j+k) (i+k) := by
  rw [area,heron,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  apply le_sqrt_of_sq_le
  rw [one_pow]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)) (by linarith)) (by linarith)

lemma arcs (i j k : Letter) (q : r b ≤ 1/20) (t : ℝ) (ht : t ∈ Icc (R i+R j) (R i+R j+r b)) :
    let y := R j+R k
    let z := R i+R k
    let x := span i j+B.mk 0 b
    let A := fourA x (span j k) (span i k)
    Tri t y z ∧ (x*x+span j k*span j k-span i k*span i k : B).Has (t^2+y^2-z^2) ∧
    (x*A).Has (4*t*area t y z) ∧ (1 ≤ 4*t*area t y z) ∧ (double*x).Has (2*t) ∧
    A.Has (4*area t y z) ∧ 1 ≤ 4*area t y z := by
  have hx : (span i j + B.mk 0 b).Has t := by
    have e : (B.mk 0 b).Has (t-(R i+R j)) :=
      ⟨by rw [r_zero]; linarith [ht.1],by linarith [ht.2]⟩
    simpa only [add_sub_cancel] using (span_has i j).add e
  have g := base_tri i j k
  have l := ht.1
  have u : t ≤ R i + R j + 1/20 := by linarith [ht.2]
  have a := radius_ge (size i)
  have c := radius_ge (size j)
  have e := radius_ge (size k)
  have f : Tri t (R j+R k) (R i+R k) := by constructor <;> linarith
  have h := fourA_has f hx (span_has j k) (span_has i k)
  have v := area_large a c e l u
  have w := hx.mul h
  rw [show t*(4*area t (R j+R k) (R i+R k)) = 4*t*area t (R j+R k) (R i+R k) by ring] at w
  refine ⟨f,(hx.sq.add (span_has j k).sq).sub (span_has i k).sq,w,?_,two_has.mul hx,h,v⟩
  rw [mul_assoc,mul_left_comm]
  exact one_le_mul_of_one_le_of_one_le (by linarith) v

lemma slopes (i j k : Letter) (q : r b ≤ 1/20) (t : ℝ) (ht : t ∈ Icc (R i+R j) (R i+R j+r b)) :
    ∃ p m : ℝ, HasDerivAt (fun s => ang s (R j+R k) (R i+R k)) p t ∧
    HasDerivAt (fun s => ang (R k+R i) s (R k+R j)) m t ∧
    -r (initial i j k b).down ≤ p ∧ p ≤ r (initial i j k b).up ∧
    m ≤ r (initial i j k b).opp := by
  obtain ⟨a,e,h,h',w,u,v⟩ := arcs i j k q t ht
  have s := e.div (guarded h h') (lt_of_lt_of_le (by decide : (0:ℤ)<1) (le_max_left _ _))
  have f := w.div (guarded u v) (lt_of_lt_of_le (by decide : (0:ℤ)<1) (le_max_left _ _))
  have g := a.swap.opposite_deriv
  rw [area_swap,add_comm (R i) (R k),add_comm (R j) (R k)] at g
  refine ⟨_,_,a.adjacent_deriv,g,?_,?_,?_⟩
  · dsimp only [initial]
    rw [neg_div,r_max]
    exact neg_le_neg (s.2.trans (le_max_right _ _))
  · dsimp only [initial]
    rw [neg_div,r_max,r_neg]
    exact (neg_le_neg s.1).trans (le_max_right _ _)
  · dsimp only [initial]
    rw [r_max,add_comm (R k) (R i),add_comm (R k) (R j)]
    refine le_trans ?_ (le_max_right _ _)
    convert f.2 using 1
    ring

lemma rising {f : ℝ → ℝ} {p : ℝ} (a : x ≤ X)
    (u : ∀ t ∈ Icc x X, ∃ m, HasDerivAt f m t ∧ m ≤ p) : f X-f x ≤ p*(X-x) := by
  have z : p*x - f x ≤ p*X - f X := by
    apply inc_on_Icc (f:=fun t => p*t-f t) a
    intro t ht
    obtain ⟨m,dm,h⟩ := u t ht
    exact ⟨_,((hasDerivAt_id' t).const_mul p).sub dm,by simpa only [mul_one] using sub_nonneg.mpr h⟩
  linarith

lemma init_nn (i j k : Letter) (b : ℤ) :
    0 ≤ r (initial i j k b).down ∧ 0 ≤ r (initial i j k b).up ∧ 0 ≤ r (initial i j k b).opp :=
  ⟨r_nonneg.mpr (le_max_left _ _),r_nonneg.mpr (le_max_left _ _),r_nonneg.mpr (le_max_left _ _)⟩

variable (i j k : Letter) {h : ℝ}
lemma init_down (a : 0 ≤ h) (z : h ≤ r b) (q : r b ≤ 1/20) :
    rhoMinus i j k h ≤ r (initial i j k b).down*h := by
  apply max_le (mul_nonneg (init_nn _ _ _ _).1 a)
  refine (sub_le_sub le_rfl (le_max_left _ _)).trans ?_
  have w := rising (p:=r (initial i j k b).down)
    (f:=fun t => -ang t (R j + R k) (R i + R k))
    (le_add_of_nonneg_right a : R i+R j ≤ R i+R j+h) (by
      intro t ht
      obtain ⟨p,_,d,_,v,_⟩ := slopes i j k q t ⟨ht.1,ht.2.trans (add_le_add le_rfl z)⟩
      exact ⟨_,d.neg,by linarith only [v]⟩)
  linarith only [w]

lemma init_up (a : 0 ≤ h) (z : h ≤ r b) (q : r b ≤ 1/20) :
    rhoPlus i j k h ≤ r (initial i j k b).up*h := by
  unfold rhoPlus surplus
  split
  next e =>
    have v : R i+R j ≤ √((R i+R k)^2-(R j+R k)^2) :=
      le_sqrt_of_sq_le (by linarith)
    have w := rising (p:=r (initial i j k b).up)
      (f:=fun t => ang t (R j+R k) (R i+R k))
      (le_min (le_add_of_nonneg_right a) v) (by
        intro t ht
        obtain ⟨p,_,d,_,_,u,_⟩ := slopes i j k q t ⟨ht.1,
          (ht.2.trans (min_le_left _ _)).trans (add_le_add le_rfl z)⟩
        exact ⟨p,d,u⟩)
    exact w.trans (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (min_le_left _ _))
      (init_nn _ _ _ _).2.1)
  next => exact mul_nonneg (init_nn _ _ _ _).2.1 a

lemma init_opp (a : 0 ≤ h) (z : h ≤ r b) (q : r b ≤ 1/20) :
    vartheta k i j h ≤ r (initial i j k b).opp*h := by
  apply max_le (mul_nonneg (init_nn _ _ _ _).2.2 a)
  unfold Disk123.opposite
  refine (sub_le_sub (min_le_left _ _) le_rfl).trans ?_
  have w := rising (p:=r (initial i j k b).opp)
    (f:=fun t => ang (R k+R i) t (R k+R j))
    (le_add_of_nonneg_right a : R i+R j ≤ R i+R j+h) (by
      intro t ht
      obtain ⟨_,m,_,d,_,_,v⟩ := slopes i j k q t ⟨ht.1,ht.2.trans (add_le_add le_rfl z)⟩
      exact ⟨m,d,v⟩)
  linarith only [w]
end Disk123.Fan
