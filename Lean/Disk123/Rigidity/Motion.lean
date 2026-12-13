import Disk123.Rigidity.Marks

/-! Orientation-preserving Euclidean motions of the plane. -/
noncomputable section
open Real MeasureTheory Disk123.Power
namespace Disk123

structure Motion where
  offset : ℂ
  phase : ℂ
  unit : ‖phase‖ = 1

namespace Motion
variable (f : Motion)
def act (p : ℂ) := f.offset + f.phase*p
def disk (a : Disk) := Disk.mk (f.act (center a)).re (f.act (center a)).im a.r
def on (P : Set Disk) := f.disk '' P

@[simp] lemma center_disk (a : Disk) : center (f.disk a) = f.act (center a) := rfl

lemma ne : f.phase ≠ 0 := norm_ne_zero_iff.mp (by rw [f.unit];norm_num)

def linear : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := f.phase*z
  invFun z := z/f.phase
  left_inv z := mul_div_cancel_left₀ _ f.ne
  right_inv z := mul_div_cancel₀ _ f.ne
  map_add' _ _ := mul_add _ _ _
  map_smul' r z := by simp [Complex.real_smul,mul_left_comm]
  norm_map' z := by change ‖f.phase*z‖=‖z‖;rw [Complex.norm_mul,f.unit,one_mul]

lemma volume : MeasurePreserving f.act :=
  (measurePreserving_add_left MeasureTheory.volume f.offset).comp f.linear.measurePreserving
lemma iso : Isometry f.act := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  rw [act,act,dist_add_left,dist_eq_norm,← mul_sub,Complex.norm_mul,f.unit,one_mul,dist_eq_norm]
lemma onto : Function.Surjective f.act := by
  intro y
  exact ⟨(y-f.offset)/f.phase,by rw [act,mul_div_cancel₀ _ f.ne,add_sub_cancel]⟩

lemma onto_disk : Function.Surjective f.disk := by
  intro a
  obtain ⟨p,x⟩ := f.onto (center a)
  refine ⟨⟨p.re,p.im,a.r⟩,?_⟩
  change Disk.mk (f.act p).re (f.act p).im a.r = a
  rw [x];rfl

lemma preserve (a b : Disk) :
    distSq (f.disk a) (f.disk b) 0 0 = distSq a b 0 0 := by
  rw [← dist_sq,← dist_sq,center_disk,center_disk,f.iso.dist_eq]

theorem packing {P : Set Disk} (g : IsPacking P) : IsPacking (f.on P) := by
  constructor
  · rintro _ ⟨a,h,rfl⟩
    exact g.size a h
  rintro _ ⟨a,h,rfl⟩ _ ⟨b,k,rfl⟩ u
  rw [preserve]
  exact g.apart a h b k (fun q => u (congrArg f.disk q))

lemma preimage (P : Set Disk) : f.act ⁻¹' covered (f.on P) = covered P := by
  ext z
  simp only [covered,Set.mem_preimage,Set.mem_iUnion,on,Set.mem_image,diskSet,Metric.mem_closedBall]
  constructor
  · rintro ⟨_,⟨a,h,rfl⟩,g⟩
    rw [center_disk,f.iso.dist_eq] at g
    exact ⟨_,h,g⟩
  · rintro ⟨a,h,g⟩
    refine ⟨_,⟨a,h,rfl⟩,?_⟩
    rw [center_disk,f.iso.dist_eq];exact g
end Motion

namespace Rigidity
variable {P : Set Disk}

def place (e : Bond P) : Motion where
  offset := center e.a
  phase := z e.x/5
  unit := by
    have h : len e.x = 5 := by nlinarith [len_nn e.x,len_sq e.x,e.length]
    rw [norm_div,show ‖z e.x‖ = 5 from h]
    norm_num

lemma placed (e : Bond P) (u : Rows) (m n : ℤ) (j : Fin 3) :
    vec e.a ((place e).disk (u.disk m n j)) = scaled e.x (u.X m n j) (Rows.Y n j) := by
  ext <;> simp [vec,basePoint,place,Motion.disk,Motion.act,z,Rows.disk,center,scaled,spin] <;> ring

lemma contains (g : Net P) (e : Bond P) (a : g.Straight e) (r : e.a.r=3) :
    ∃ u : Rows, (place e).on u.pattern ⊆ P := by
  obtain ⟨u,k⟩ := a.read
  refine ⟨u,?_⟩
  rintro _ ⟨_,⟨m,n,j,rfl⟩,rfl⟩
  obtain ⟨b,p,t,f⟩ := Net.locate a r m n (k n).1 (k n).2 j
  have c : b = (place e).disk (u.disk m n j) := disk_eq_vec
    (f.trans (placed _ _ _ _ _).symm) t
  rwa [← c]

theorem included (g : Net P) (d : P.Nonempty) :
    ∃ (f : Motion) (u : Rows), f.on u.pattern ⊆ P := by
  obtain ⟨e,r⟩ := initial g d
  rcases g.select_axis e with a|a
  · exact ⟨_,contains g e a r⟩
  · exact ⟨_,contains g _ a (by rw [g.same,r])⟩

end Rigidity
end Disk123
