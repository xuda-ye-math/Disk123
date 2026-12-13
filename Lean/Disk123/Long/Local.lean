import Disk123.Long.Check

/-! Correctness of the edge charges and first-order lower bound for one
box of side lengths. The height is only used at the actual triangle.
The path along which one integrates the energy can leave the power locus. -/
noncomputable section
namespace Disk123.Fixed.Region
open Real Set Disk123.Power Disk123.Table

variable {v : Region} {A : B} {x y z : ℝ}

lemma area_cycle (x y z : ℝ) : area y z x = area x y z := by
  rw [area_swap y z x,area_symm]

lemma den_has (v : Region) (hx : v.side.Has x) (h : A.Has (4 * area x y z)) :
    (v.den A).Has (8*x*area x y z) := by
  rw [show 8*x*area x y z = 2*(4*area x y z)*x by ring]
  exact (two_has.mul h).mul hx

lemma gradient (hx : v.side.Has x) (hy : v.turn.side.Has y) (hz : v.turn.turn.side.Has z)
    (h : A.Has (4 * area x y z)) (hd : 0 < (v.den A).l) :
    r (v.slope A) ≤ gradX optimum (R v.k) (R v.i) (R v.j) x y z :=
  ((numerator v.i v.j v.k hx hy hz).div (v.den_has hx h) hd).1

lemma possible {H : ℝ} (hx : v.side.Has x) (hy : v.turn.side.Has y) (hz : v.turn.turn.side.Has z)
    (h : A.Has (4 * area x y z))
    (q : condition x y z (R v.i) (R v.j) (R v.k) H (area x y z)) :
    v.invalid A = false := by
  have p := (moment_has hx hy hz q).sq
  have u := (h.sq.mul (cap_has v.i v.j hx))
  have w := mul_le_mul_of_nonneg_left q.2 (sq_nonneg (4 * area x y z))
  rw [show (4*area x y z)^2 * (2*x*H)^2 = (8*area x y z*x*H)^2 by ring] at w
  exact decide_eq_false (not_lt.mpr (r_le.mp (p.1.trans (w.trans u.2))))

lemma height {H : ℝ} (hx : v.side.Has x) (hy : v.turn.side.Has y) (hz : v.turn.turn.side.Has z)
    (h : A.Has (4 * area x y z)) (hd : 0 < (v.den A).l)
    (q : condition x y z (R v.i) (R v.j) (R v.k) H (area x y z)) :
    H ≤ r (v.line A).H := by
  have f := v.den_has hx h
  have e := ((moment_has hx hy hz q).div f hd).2
  have t : 8*area x y z*x*H / (8*x*area x y z) = H :=
    (div_eq_iff (f.low hd).ne').mpr (by ring)
  rw [t] at e
  exact e

def lo (v : Region) := R v.i + R v.j + r v.a.l
lemma lower_has (v : Region) : v.lower.Has v.lo :=
  ((radius_has _).add (radius_has _)).add (B.point_has _)

lemma has_inside {X u : ℝ} (hx : v.side.Has X) (hu : u ∈ Icc v.lo X) :
    v.side.Has u := by
  have q := v.lower_has
  exact ⟨q.1.trans hu.1,hu.2.trans hx.2⟩

lemma area_inside {X Y Z : ℝ} (hx : v.side.Has X) (hy : v.turn.side.Has Y)
    (hz : v.turn.turn.side.Has Z) (t : Tri x y z)
    (a : x ∈ Icc v.lo X) (b : y ∈ Icc v.turn.lo Y) (c : z ∈ Icc v.turn.turn.lo Z) :
    v.four.Has (4 * area x y z) :=
  fourA_has t (has_inside hx a) (has_inside hy b) (has_inside hz c)

/-- Descent of a differentiable function minus a fixed slope. -/
lemma step {u p i j k : ℝ} (h : u ≤ x)
    (g : ∀ t ∈ Icc u x, Tri t y z ∧ p ≤ gradX optimum k i j t y z) :
    energy optimum k i j u y z + p*(x-u) ≤ energy optimum k i j x y z := by
  have q : energy optimum k i j u y z - p*u ≤ energy optimum k i j x y z - p*x := by
    apply inc_on_Icc (f:=fun t => energy optimum k i j t y z - p*t) h
    intro t ht
    obtain ⟨e,b⟩ := g t ht
    exact ⟨_, (e.energy_deriv _ _ _ _).sub ((hasDerivAt_id' t).const_mul p), by
      simpa only [mul_one] using sub_nonneg.mpr b⟩
  linarith only [q]

lemma variation_from {c : ℤ} {X Y Z : ℝ} (hx : v.side.Has X) (hy : v.turn.side.Has Y)
    (hz : v.turn.turn.side.Has Z) (e : Box v.lo v.turn.lo v.turn.turn.lo X Y Z)
    (p : 0 < (v.den v.four).l) (q : 0 < (v.turn.den v.four).l)
    (s : 0 < (v.turn.turn.den v.four).l)
    (a : r c ≤ energy optimum (R v.k) (R v.i) (R v.j) v.lo v.turn.lo v.turn.turn.lo) :
    r c + r (v.slope v.four)*(X-v.lo) + r (v.turn.slope v.four)*(Y-v.turn.lo) +
      r (v.turn.turn.slope v.four)*(Z-v.turn.turn.lo) ≤
      energy optimum (R v.k) (R v.i) (R v.j) X Y Z := by
  have b0 : v.turn.lo ∈ Icc v.turn.lo Y := ⟨le_rfl,e.hy⟩
  have c0 : v.turn.turn.lo ∈ Icc v.turn.turn.lo Z := ⟨le_rfl,e.hz⟩
  have a1 : X ∈ Icc v.lo X := ⟨e.hx,le_rfl⟩
  have b1 : Y ∈ Icc v.turn.lo Y := ⟨e.hy,le_rfl⟩
  have g := step (k:=R v.k) (i:=R v.i) (j:=R v.j) (p:=r (v.slope v.four))
    (y:=v.turn.lo) (z:=v.turn.turn.lo) e.hx (by
      intro x h
      have t := e.tri x h _ b0 _ c0
      exact ⟨t,gradient (has_inside hx h) (has_inside hy b0) (has_inside hz c0)
        (area_inside hx hy hz t h b0 c0) p⟩)
  have f := step (k:=R v.i) (i:=R v.j) (j:=R v.k) (p:=r (v.turn.slope v.four))
    (y:=v.turn.turn.lo) (z:=X) e.hy (by
      intro y h
      have t := e.tri _ a1 y h _ c0
      have k := area_inside hx hy hz t a1 h c0
      rw [← area_cycle X y v.turn.turn.lo] at k
      exact ⟨t.flip.swap,gradient (has_inside hy h) (has_inside hz c0) hx k q⟩)
  have d := step (k:=R v.j) (i:=R v.k) (j:=R v.i) (p:=r (v.turn.turn.slope v.four))
    (y:=X) (z:=Y) e.hz (by
      intro z h
      have t := e.tri _ a1 _ b1 z h
      have k := area_inside hx hy hz t a1 b1 h
      rw [← area_cycle X Y z,← area_cycle Y z X] at k
      exact ⟨t.rev.swap,gradient (has_inside hz h) hx hy k s⟩)
  rw [← energy_cycle optimum (R v.k) (R v.i) (R v.j),
      ← energy_cycle optimum (R v.k) (R v.i) (R v.j)] at f
  rw [energy_cycle optimum (R v.j) (R v.k) (R v.i),
      energy_cycle optimum (R v.j) (R v.k) (R v.i)] at d
  linarith only [a,g,f,d]

lemma variation {X Y Z : ℝ} (hx : v.side.Has X) (hy : v.turn.side.Has Y)
    (hz : v.turn.turn.side.Has Z) (e : Box v.lo v.turn.lo v.turn.turn.lo X Y Z)
    (p : 0 < (v.den v.four).l) (q : 0 < (v.turn.den v.four).l)
    (s : 0 < (v.turn.turn.den v.four).l) :
    r v.corner.l + r (v.slope v.four)*(X-v.lo) + r (v.turn.slope v.four)*(Y-v.turn.lo) +
      r (v.turn.turn.slope v.four)*(Z-v.turn.turn.lo) ≤
      energy optimum (R v.k) (R v.i) (R v.j) X Y Z := by
  have a := (energy_has v.k v.i v.j e.tight v.lower_has v.turn.lower_has v.turn.turn.lower_has).1
  exact variation_from hx hy hz e p q s a

end Disk123.Fixed.Region
