import Disk123.Patterns.Examples

/-! For an arbitrary strip the areas of all period parallelograms are
exactly 48 times the positive periods of the sequence of steps. -/
noncomputable section
namespace Disk123.Rows
variable (u : Rows)

def IsPeriod (p : ℤ) : Prop :=
  ∀ n, u.origin (n+p+1) - u.origin (n+p) = u.origin (n+1) - u.origin n

theorem difference_iff (p : ℤ) : u.Difference p ↔ u.IsPeriod p := by
  constructor
  · intro h n
    have e := h (n+1)
    rw [show n+1+p=n+p+1 by omega] at e
    have := h n
    omega
  intro h n
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have := h n
    rw [show n+1+p=n+p+1 by omega]
    omega
  | pred n ih =>
    have x := h (-(n:ℤ)-1)
    rw [show -(n:ℤ)-1+p+1 = -(n:ℤ)+p by omega,sub_add_cancel] at x
    omega

lemma plus {p q : ℤ} (a : u.Difference p) (b : u.Difference q) : u.Difference (p+q) := by
  intro n
  rw [← add_assoc]
  have f := a n
  have r := b (n+p)
  have t := b p
  omega

lemma negative {p : ℤ} (a : u.Difference p) : u.Difference (-p) := by
  intro n
  have k := a (n + -p)
  have h := a (-p)
  simp only [neg_add_cancel,neg_add_cancel_right] at k h
  omega

lemma times {p : ℤ} (a : u.Difference p) (m : ℤ) :
    u.Difference (m*p) ∧ u.origin (m*p) - u.origin 0 = m*(u.origin p-u.origin 0) := by
  induction m using Int.induction_on with
  | zero => simp [Difference]
  | succ n ih =>
    rw [add_mul,one_mul,add_mul,one_mul]
    exact ⟨u.plus ih.1 a,by linarith only [ih.2,a (n*p)]⟩
  | pred n ih =>
    rw [sub_mul,one_mul,sub_mul,one_mul,sub_eq_add_neg]
    have f := a ((-(n:ℤ))*p + -p)
    rw [neg_add_cancel_right] at f
    exact ⟨u.plus ih.1 (u.negative a),by linarith only [ih.2,f]⟩

lemma cross {p q : ℤ} (a : u.Difference p) (b : u.Difference q) :
    (u.origin p:ℝ)*q - (u.origin 0:ℝ)*q = (u.origin q:ℝ)*p - (u.origin 0:ℝ)*p := by
  have k := (u.times a q).2
  rw [mul_comm q p] at k
  have e : u.origin p*q - u.origin 0*q = u.origin q*p - u.origin 0*p := by
    linarith only [k,(u.times b p).2]
  exact_mod_cast e

lemma det_period {v w : Vector2} (x : Translation u.pattern v) (y : Translation u.pattern w) :
    ∃ p : ℤ, u.Difference p ∧ det2 v w = 48*p := by
  obtain ⟨m,r,a,c,d⟩ := u.criterion.mp x
  obtain ⟨n,s,b,e,f⟩ := u.criterion.mp y
  refine ⟨m*s + -(n*r),u.plus (u.times b m).1 (u.negative (u.times a n).1),?_⟩
  have div (x y : ℝ) (e : 5*x=y) : x=y/5 := by linarith
  rw [det2,div _ _ c,div _ _ d,div _ _ e,div _ _ f]
  push_cast
  linarith only [u.cross a b]

theorem period_areas {A : ℝ} :
    A ∈ areas u.pattern ↔ ∃ p : ℤ, 0 < p ∧ u.IsPeriod p ∧ A = 48*(p:ℝ) := by
  constructor
  · rintro ⟨z,v,w,x,y,rfl⟩
    obtain ⟨p,h,r⟩ := u.det_period x y
    rw [r,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<48)] at z ⊢
    rcases le_or_gt 0 p with b|b
    · rw [abs_of_nonneg (by exact_mod_cast b : (0:ℝ) ≤ p)] at z ⊢
      exact ⟨p,by exact_mod_cast (show (0:ℝ)<p by linarith), (u.difference_iff p).mp h,rfl⟩
    · rw [abs_of_neg (by exact_mod_cast b : (p:ℝ) < 0)]
      exact ⟨-p,by omega,(u.difference_iff _).mp (u.negative h),by push_cast; rfl⟩
  rintro ⟨p,b,h,rfl⟩
  let w : Vector2 := (((u.origin p:ℝ)-u.origin 0)/5,24*(p:ℝ)/5)
  have z : 0 < 48*(p:ℝ) := by positivity
  refine ⟨z,(10,0),w,u.horizontal,u.criterion.mpr ?_,?_⟩
  · exact ⟨0,p,(u.difference_iff p).mpr h,by dsimp [w];push_cast;ring,by dsimp [w];ring⟩
  · rw [show det2 (10,0) w = 48*p by dsimp [det2,w]; ring,abs_of_pos z]

theorem least_equiv {p : ℤ} : IsLeast (areas u.pattern) (48*(p:ℝ)) ↔
    IsLeast {q : ℤ | 0 < q ∧ u.IsPeriod q} p := by
  constructor
  · intro h
    obtain ⟨q,k,r,e⟩ := u.period_areas.mp h.1
    have eq : p = q := by exact_mod_cast (show (p:ℝ) = q by linarith)
    refine ⟨eq.symm ▸ (show q ∈ {d : ℤ | 0 < d ∧ u.IsPeriod d} from ⟨k,r⟩),?_⟩
    rintro d ⟨j,b⟩
    have l := h.2 (u.period_areas.mpr ⟨d,j,b,rfl⟩)
    exact_mod_cast (show (p:ℝ) ≤ d by linarith)
  · intro h
    refine ⟨u.period_areas.mpr ⟨p,h.1.1,h.1.2,rfl⟩,?_⟩
    intro x r
    obtain ⟨q,k,a,rfl⟩ := u.period_areas.mp r
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast h.2 (show q ∈
      {d : ℤ | 0 < d ∧ u.IsPeriod d} from ⟨k,a⟩)) (by norm_num)

end Disk123.Rows
