import Disk123.Rigidity.Pick

/-! Undo the translation of an interior vertex. Its adjacent centres
are in a fixed finite subset of the original packing. -/
noncomputable section
open Real Disk123.Power Disk123.Table
open scoped Classical
namespace Disk123.Rigidity

def touch (a b : Disk) : Prop := Q (basePoint b-basePoint a) = (a.r+b.r)^2
def distanceGap (a b : Disk) := len (basePoint b-basePoint a) - (a.r+b.r)
def box (P : Set Disk) (a : Disk) := near P ⟨a.x-10,a.y-10⟩ 20
structure Corner (a b c : Disk) : Prop where
  ab : touch a b
  bc : touch b c
  ac : touch a c
  left : 0 < cut (basePoint b-basePoint a) (basePoint c-basePoint a)
  kind : other a.r b.r c.r = 0

variable {P : Set Disk} {a b : Disk} {v : Vector2} {ε : ℝ}

lemma touch.symm (h : touch a b) : touch b a := by
  rw [touch,Q_flip,add_comm]
  exact h

lemma bound_touch (g : IsPacking P) (u : a ∈ P) (s : b ∈ P) (f : touch a b) :
    Q (basePoint b-basePoint a) < 100 := by
  rw [f]
  have x := g.size a u
  have y := g.size b s
  nlinarith only [radius_ge x,radius_ge y,radius_le x,radius_le y,
    pow_le_pow_left₀ (show 0 ≤ a.r+b.r by linarith [radius_ge x,radius_ge y])
      (show a.r+b.r ≤ 6 by linarith [radius_le x,radius_le y]) 2]

lemma inbox (s : b ∈ P) (e : Q (basePoint b-basePoint a) < 100) : b ∈ box P a := by
  obtain ⟨⟨u,v⟩,w,t⟩ := coord (a:=10) (by norm_num;exact e) (by norm_num)
  simp only [basePoint,Prod.fst_sub,Prod.snd_sub] at u v w t
  exact ⟨s,by linarith,by linarith,by linarith,by linarith⟩

lemma finite_gap {X : Type} {s : Set X} (h : s.Finite) (f : X → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ i ∈ s, 0 ≤ f i → f i < ε → f i = 0 := by
  induction s, h using Set.Finite.induction_on with
  | empty => exact ⟨1,one_pos,le_rfl,by simp⟩
  | @insert x t _ _ ih =>
    obtain ⟨δ,p,q,g⟩ := ih
    let r := if f x > 0 then f x else 1
    have u : 0 < r := by unfold r;split <;> linarith
    refine ⟨min δ r,lt_min p u,(min_le_left δ r).trans q,?_⟩
    rintro i (rfl|a) b c
    · have y := c.trans_le (min_le_right _ _)
      unfold r at y
      split at y <;> linarith
    · exact g i a b (c.trans_le (min_le_left _ _))

def Threshold (P : Set Disk) (a : Disk) (ε : ℝ) : Prop :=
  ε ≤ 1 ∧ ∀ b ∈ box P a, ∀ c ∈ box P a,
    0 ≤ distanceGap b c → distanceGap b c < ε → touch b c

lemma threshold (g : IsPacking P) (a : Disk) : ∃ ε, 0 < ε ∧ Threshold P a ε := by
  have k : (box P a).Finite := g.finite_near _ _
  obtain ⟨ε,h,p,f⟩ := finite_gap (k.prod k) (fun t => distanceGap t.1 t.2)
  refine ⟨ε,h,p,?_⟩
  intro b x c y m n
  have e := f (b,c) ⟨x,y⟩ m n
  have u : len (basePoint c-basePoint b) = b.r+c.r := sub_eq_zero.mp e
  rw [touch,← len_sq,u]

def decode (v : Vector2) (b : Disk) := Disk.mk (b.x-6-v.1) (b.y-6-v.2) b.r

lemma undo (v : Vector2) (a : Disk) : decode v (move 0 (slide v a)) = a := by
  cases a
  simp [move,slide,decode]

lemma decode_diff (v : Vector2) (a b : Disk) :
    basePoint (decode v b)-basePoint (decode v a) = basePoint b-basePoint a := by
  ext <;> simp [decode,basePoint]

lemma no_shift {x y z L : ℝ} (h : 40 < L) (p : 10 < x ∧ x < L-10)
    (k : 0 ≤ y ∧ y < L) (t : -10 < z ∧ z < 10) (n : ℤ)
    (e : z = y-x+n*L) : z = y-x := by
  rcases lt_trichotomy n 0 with q|q|q
  · have b : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right b (show 0 ≤ L by linarith)]
  · rw [q] at e;simpa using e
  · have b : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    linarith [mul_le_mul_of_nonneg_right b (show 0 ≤ L by linarith)]

namespace Patch
variable (p : Patch P)
def orig (v : Vector2) (j : p.s) := decode v j.val

variable {p} {i j : p.s}
lemma original (g : Translation P v) (x : p.extra j < 1) : p.orig v j ∈ P := by
  have hj : j.val ∈ Ratio.block p.pack 0 p.L := by
    unfold extra at x
    split at x
    · assumption
    · linarith
  obtain ⟨d,hd,e⟩ := Finset.mem_image.mp hj
  apply (g.mem _).mp
  unfold orig
  rw [← e]
  have eq : slide v (decode v (move 0 d)) = d := by
    cases d; simp [decode,slide,move]
  rw [eq]
  exact ((p.pack.finite_near _ _).mem_toFinset.mp hd).1

lemma lifted (h : deep p.L (slide v a)) (e : i.val = move 0 (slide v a))
    (u : Q (p.chart.d i j) < 100) :
    p.chart.d i j = basePoint (p.orig v j)-basePoint a := by
  have b : p.orig v i = a := by rw [orig,e,undo]
  have f : basePoint (p.orig v j)-basePoint a = basePoint j.val-basePoint i.val := by
    rw [← b]
    exact decode_diff _ _ _
  rw [f]
  obtain ⟨m,n,g⟩ := p.chart.displacement i j
  obtain ⟨x,y⟩ := coord (x:=p.chart.d i j) (a:=10) (by norm_num; exact u) (by norm_num)
  have r := p.chart.inbox j
  obtain ⟨s,t,w,k⟩ := h
  have hi : 10 < (p.chart.pos i).1 ∧ (p.chart.pos i).1 < p.L+12-10 := by
    change 10 < i.val.x ∧ i.val.x < p.L+12-10
    rw [e];simp only [move,Complex.zero_re];constructor <;> linarith
  have hj : 10 < (p.chart.pos i).2 ∧ (p.chart.pos i).2 < p.L+12-10 := by
    change 10 < i.val.y ∧ i.val.y < p.L+12-10
    rw [e];simp only [move,Complex.zero_im];constructor <;> linarith
  exact point_eq (no_shift p.chart.large hi r.1 x m (congrArg Prod.fst g))
    (no_shift p.chart.large hj r.2 y n (congrArg Prod.snd g))

end Patch
end Disk123.Rigidity
