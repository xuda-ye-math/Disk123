import Disk123.Rigidity.Motion

/-! In units of one fifth, the nearest row is at most twelve away.
Only two boundary cases can escape the large and medium disks of
that row. The previous row excludes both. -/
noncomputable section
open Real
namespace Disk123.Rows

lemma boundary_only {x y : ℝ} (l : -25 ≤ x) (u : x < 25)
    (a : -12 ≤ y) (b : y < 12)
    (g : 400 ≤ x^2+y^2) (s : 225 ≤ (x-25)^2+y^2) (t : 225 ≤ (x+25)^2+y^2) :
    y = -12 ∧ (x = -16 ∨ x = 16) := by
  have y₂ : y^2 ≤ 144 := by nlinarith
  have xl : -16 ≤ x := by nlinarith only [t,y₂,l]
  have xu : x ≤ 16 := by nlinarith only [s,y₂,u]
  have x₂ : x^2 ≤ 256 := by nlinarith only [xl,xu]
  have f : x^2 = 256 := by linarith
  have d : y^2 = 144 := by linarith
  exact ⟨by nlinarith,by rcases eq_or_ne x (-16) with p|p
                         · exact Or.inl p
                         · right
                           nlinarith only [f,lt_of_le_of_ne xl (Ne.symm p),xu]⟩

variable (u : Rows)

lemma obstruct (x y : ℝ) :
    ∃ (m n : ℤ) (k : Fin 3),
      (x-u.X m n k)^2 + (y-Y n k)^2 < (5*(1+(kindR k:ℝ)))^2 := by
  let n := ⌊(y+12)/24⌋
  let m := ⌊(x-(u.origin n:ℝ)+25)/50⌋
  let z := x-50*m-(u.origin n:ℝ)
  let v := y-24*n
  have nn : -12 ≤ v ∧ v < 12 := by
    dsimp [v,n]
    constructor <;> linarith [Int.floor_le ((y+12)/24),Int.lt_floor_add_one ((y+12)/24)]
  have mm : -25 ≤ z ∧ z < 25 := by
    dsimp [z,m]
    constructor <;> linarith [Int.floor_le ((x-(u.origin n:ℝ)+25)/50),
      Int.lt_floor_add_one ((x-(u.origin n:ℝ)+25)/50)]
  by_contra! q
  have g := q m n 2
  have s := q m n 1
  have t := q (m-1) n 1
  norm_num [kindR,X,Y,offset,height] at g s t
  obtain ⟨vy,xz⟩ := boundary_only mm.1 mm.2 nn.1 nn.2
    (by unfold z v;linarith only [g]) (by unfold z v;linarith only [s])
    (by unfold z v;linarith only [t])
  unfold z at xz
  unfold v at vy
  have yg : y=24*(n:ℝ)-12 := by linarith
  rw [yg] at q
  have f := u.step (n-1)
  rw [sub_add_cancel] at f
  rcases f with f|f
  · have a : (u.origin n:ℝ) = u.origin (n-1)+18 := by exact_mod_cast f
    have e : u.origin n ≠ u.origin (n-1)+32 := by omega
    rcases xz with h|h
    · have j := q m (n-1) 2
      norm_num [X,Y,kindR,height,offset] at j
      rw [show x = 50*(m:ℝ) + u.origin (n-1)+2 by linarith only [a,h]] at j
      linarith only [j]
    · have j := q (m+1) (n-1) 0
      norm_num [X,Y,kindR,height,offset,e] at j
      rw [show x = 50*(m:ℝ) + u.origin (n-1)+34 by linarith only [a,h]] at j
      linarith only [j]
  · have a : (u.origin n:ℝ) = u.origin (n-1)+32 := by exact_mod_cast f
    rcases xz with h|h
    · have j := q m (n-1) 0
      norm_num [X,Y,kindR,height,offset,f] at j
      rw [show x = 50*(m:ℝ) + u.origin (n-1)+16 by linarith only [a,h]] at j
      linarith only [j]
    · have j := q (m+1) (n-1) 2
      norm_num [X,Y,kindR,height,offset] at j
      rw [show x = 50*(m:ℝ) + u.origin (n-1)+48 by linarith only [a,h]] at j
      linarith only [j]

theorem saturated (a : Disk) (h : radius a.r) :
    ∃ b ∈ u.pattern, distSq a b 0 0 < (a.r+b.r)^2 := by
  obtain ⟨m,n,k,f⟩ := u.obstruct (5*a.x) (5*a.y)
  refine ⟨u.disk m n k,⟨m,n,k,rfl⟩,?_⟩
  apply lt_of_lt_of_le _ (pow_le_pow_left₀
    (show 0 ≤ 1+(u.disk m n k).r by
      linarith [radius_ge (u.packing.size _ ⟨m,n,k,rfl⟩)])
    (add_le_add_left (radius_ge h) (u.disk m n k).r) 2)
  dsimp [distSq,disk]
  linarith only [f]

theorem maximal (f : Motion) {P : Set Disk} (g : IsPacking P) (sub : f.on u.pattern ⊆ P) :
    P = f.on u.pattern := by
  refine Set.Subset.antisymm ?_ sub
  intro d hd
  obtain ⟨a,rfl⟩ := f.onto_disk d
  obtain ⟨b,hb,k⟩ := u.saturated a (g.size (f.disk a) hd)
  by_contra h
  have p : f.disk a ≠ f.disk b := fun q => h ⟨b,hb,q.symm⟩
  have z := g.apart (f.disk a) hd (f.disk b) (sub ⟨b,hb,rfl⟩) p
  rw [f.preserve] at z
  exact k.not_ge z

end Disk123.Rows
