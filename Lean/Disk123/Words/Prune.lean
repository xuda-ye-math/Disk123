import Disk123.Words.Inspect

/-!
Shortest-path filter. Any deficit requiring an explicit bid has
cost + R * angle < R * 2π, including positive angular defects.
Relax the endpoint tips and minimize the linear combination over
all return paths with at most 18 free and four fixed final steps.
-/
noncomputable section
namespace Disk123.Word
open Real Disk123.Table Disk123.Fixed

variable {i a b e c f : Letter} {w : Seed} {s t : Four} {n k : ℕ} {v p : V} {m : Data}

def weight (i : Letter) (v : V) := v.cost + r (limit i)*v.angle

lemma weight_add (i : Letter) (x y : V) : weight i (x+y) = weight i x+weight i y := by
  simp only [weight,cost_add,angle_add]
  ring

lemma Wants.upper (h : Wants i v) : weight i v < r (limit i)*(2*π) := by
  unfold weight
  by_cases p : 2*π < v.angle
  · have q := h.2 p
    rw [abs_of_neg (sub_neg.mpr p),lt_div_iff₀ (by linarith)] at q
    linarith only [q]
  · linarith only [h.1,mul_le_mul_of_nonneg_left (not_lt.mp p) (r_nonneg.mpr (limit_nn i))]

lemma least_le (g : Letter → ℤ) (i : Letter) : least g ≤ g i := by
  fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

lemma score_ok (i : Letter) (h : Covers m a b v) : d (score i m) ≤ weight i v := by
  unfold score weight
  rw [d_add]
  refine add_le_add ((d_le.mpr ((least_le _ a).trans (least_le _ b))).trans h.cost) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h.lo (r_nonneg.mpr (limit_nn i)))
  have p : ((m.lo * limit i / S:ℤ):ℝ)*100000000 ≤ (m.lo:ℝ)*limit i := by
    exact_mod_cast Int.ediv_mul_le (m.lo * limit i) (by decide : S ≠ 0)
  unfold r d
  linarith only [p]

lemma Walk.return_bound (z : Walk i (n+4) s a t b v) (hn : n ≤ k) :
    d (fetch (relax (graph i) i (grid (pad (graph i) t 4)) k) s) ≤ weight i v := by
  induction k generalizing n s a v with
  | zero =>
    have e : n=0 := by omega
    subst n
    rw [relax,fetch_grid,fetch_grid]
    exact score_ok i (z.close (by decide)).2
  | succ k ih =>
    rw [relax,fetch_grid,fetch_grid]
    cases n with
    | zero => exact (d_le.mpr (min_le_left _ _)).trans (score_ok i (z.close (by decide)).2)
    | succ n =>
      cases z with
      | @cons _ _ j _ c _ _ v' z' =>
        refine (d_le.mpr ((min_le_right _ _).trans (least_le _ j))).trans ?_
        rw [d_add,weight_add,read_graph]
        exact add_le_add (score_ok i (edge_cover _ _ _ _ _)) (ih z' (by omega))

lemma no_prune (z : Walk w.i (n+4) s a w.s e v) (x : Covers m f a p)
    (want : Wants w.i (lead w e c b f+(p+v))) (hn : n ≤ 18) :
    prune (front (graph w.i) w) s m (relax (graph w.i) w.i (grid (pad (graph w.i) w.s 4)) 18) =
      false := by
  have y := (add_le_add (add_le_add (score_ok w.i (lead_cover w e c b f)) (score_ok w.i x))
    (z.return_bound hn))
  rw [← weight_add,← weight_add,V_assoc,← d_add,← d_add] at y
  have u := y.trans_lt (want.upper.trans_le
    (mul_le_mul_of_nonneg_left circle_hi (r_nonneg.mpr (limit_nn w.i))))
  suffices ∀ l : ℤ, d l < r (limit w.i)*d (circle+1) →
      ¬ (circle+1)*limit w.i ≤ l*S from decide_eq_false (this _ u)
  intro l v' q
  have g : ((circle:ℝ)+1) * limit w.i ≤ (l:ℝ)*100000000 := by exact_mod_cast q
  simp only [d,r,Int.cast_add,Int.cast_one] at v'
  linarith only [g,v']
end Disk123.Word
