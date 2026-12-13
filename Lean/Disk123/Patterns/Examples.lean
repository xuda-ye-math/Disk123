import Disk123.Patterns.Periods

/-!
A family whose primitive cell areas are exactly 48p. Matching `o_n = 32n - 14 ⌊n/p⌋`,
the negative step occurs immediately before each row whose index is divisible by p (p ∣ (n + 1)).
The limiting density and the translation calculation here require
no local certificates.
-/
noncomputable section
open Real
namespace Disk123.Rows

section
variable (p : ℤ) (hp : 0 < p)

def repeatRows : Rows where
  origin n := 32*n - 14*(n/p)
  step n := by
    have a : n/p ≤ (n+1)/p := Int.ediv_le_ediv hp (by omega)
    have b : (n+1)/p ≤ (n+1*p)/p := Int.ediv_le_ediv hp (by omega)
    rw [Int.add_mul_ediv_right n 1 hp.ne'] at b
    omega

lemma forced {d : ℤ} (e : (repeatRows p hp).Difference d) : p ∣ d := by
  have f := e (-1)
  dsimp only [repeatRows] at f
  rw [Int.zero_ediv,Int.neg_one_ediv,Int.sign_eq_one_of_pos hp,
    show -1+d=d-1 by omega] at f
  have q : d/p=(d-1)/p+1 := by omega
  have a := Int.lt_ediv_add_one_mul_self (d-1) hp
  rw [← q] at a
  exact ⟨d/p,by rw [mul_comm]; exact le_antisymm (by omega) (Int.ediv_mul_le d hp.ne')⟩

lemma shift (d : ℤ) : (repeatRows p hp).Difference (p*d) := by
  intro n
  dsimp only [repeatRows]
  rw [Int.add_mul_ediv_left n d hp.ne',Int.mul_ediv_cancel_left d hp.ne',Int.zero_ediv]
  ring

lemma displacement (d : ℤ) :
    ((repeatRows p hp).origin (p*d):ℝ)-(repeatRows p hp).origin 0 = (32*(p:ℝ)-14)*d := by
  dsimp only [repeatRows]
  rw [Int.mul_ediv_cancel_left d hp.ne',Int.zero_ediv]
  push_cast; ring

theorem periods (v : Vector2) : Translation (repeatRows p hp).pattern v ↔
    ∃ m d : ℤ, 5*v.1 = 50*m+(32*(p:ℝ)-14)*d ∧ 5*v.2 = 24*(p:ℝ)*d := by
  rw [criterion]
  constructor
  · rintro ⟨m,n,t,a,b⟩
    obtain ⟨d,rfl⟩ := forced p hp t
    refine ⟨m,d,?_,?_⟩
    · linarith only [a,displacement p hp d]
    · rw [b,Int.cast_mul]; ring
  · rintro ⟨m,d,a,b⟩
    refine ⟨m,p*d,shift p hp d,?_,?_⟩
    · linarith only [a,displacement p hp d]
    · rw [b,Int.cast_mul]; ring

lemma multiple {v w : Vector2} (r : Translation (repeatRows p hp).pattern v)
    (s : Translation (repeatRows p hp).pattern w) :
    ∃ m : ℤ, det2 v w = 48*p*(m:ℝ) := by
  obtain ⟨a,b,x,y⟩ := (periods p hp v).mp r
  obtain ⟨c,d,h,g⟩ := (periods p hp w).mp s
  refine ⟨a*d-b*c,?_⟩
  have div (u v : ℝ) (e : 5*u=v) : u=v/5 := by linarith
  unfold det2
  rw [div _ _ x,div _ _ y,div _ _ h,div _ _ g]
  push_cast; ring

theorem primitive : IsLeast (areas (repeatRows p hp).pattern) (48*(p:ℝ)) := by
  have pos : 0 < 48*(p:ℝ) := by positivity
  constructor
  · let v : Vector2 := ((32*(p:ℝ)-14)/5,24*(p:ℝ)/5)
    refine ⟨pos,(10,0),v,horizontal _,(periods p hp v).mpr ?_,?_⟩
    · exact ⟨0,1,by dsimp [v]; push_cast; ring,by dsimp [v]; push_cast; ring⟩
    · rw [show det2 (10,0) v = 48*p by dsimp [det2,v]; ring,abs_of_pos pos]
  · rintro A ⟨h,x,y,f,g,rfl⟩
    obtain ⟨z,e⟩ := multiple p hp f g
    have ne : z ≠ 0 := by
      rintro rfl
      simp [e] at h
    have u : 1 ≤ |(z:ℝ)| := by exact_mod_cast Int.one_le_abs ne
    rw [e,abs_mul,abs_of_pos pos]
    exact le_mul_of_one_le_right pos.le u

theorem infinitely_many :
    {A : ℝ | ∃ P, IsPacking P ∧ density P = 7*π/24 ∧ IsLeast (areas P) A}.Infinite := by
  let f : ℕ → ℝ := fun n => 48*((n:ℝ)+1)
  have k : Function.Injective f := by
    intro x y h
    dsimp only [f] at h
    exact_mod_cast (show (x:ℝ) = y by linarith)
  apply (Set.infinite_range_of_injective k).mono
  rintro _ ⟨n,rfl⟩
  let p : ℤ := (n:ℤ)+1
  have h : 0 < p := by unfold p; omega
  refine ⟨(repeatRows p h).pattern,packing _,exact_density _,?_⟩
  simpa [p,f] using primitive p h

end

/-- One change of direction gives an optimal packing with no second
independent translation. -/
def seam : Rows where
  origin n := 32*n - (if n < 0 then 0 else 14)
  step n := by split_ifs <;> omega

theorem seam_optimal :
    IsPacking seam.pattern ∧ density seam.pattern = 7*π/24 ∧ areas seam.pattern = ∅ := by
  refine ⟨packing _,exact_density _,Set.eq_empty_of_forall_notMem ?_⟩
  have flat (v : Vector2) (t : Translation seam.pattern v) : v.2 = 0 := by
    obtain ⟨_,d,e,_,h⟩ := (criterion seam).mp t
    have h1 := e (-1)
    dsimp only [seam] at h1
    have ed : d = 0 := by split_ifs at h1 <;> omega
    rw [ed] at h
    push_cast at h
    linarith
  rintro _ ⟨h,v,w,a,b,rfl⟩
  simp [det2,flat v a,flat w b] at h

end Disk123.Rows
