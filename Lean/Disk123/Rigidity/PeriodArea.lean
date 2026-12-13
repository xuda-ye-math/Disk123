import Disk123.Patterns.PeriodSet
import Disk123.Rigidity.Classification

/-! Passage from the periods of strips to the possible primitive
period areas of arbitrary optimal plane packings. -/
noncomputable section
open Real
namespace Disk123
namespace Motion
variable (f : Motion)

def vector (v : Vector2) : Vector2 :=
  ((f.phase * (⟨v.1,v.2⟩:ℂ)).re,(f.phase * (⟨v.1,v.2⟩:ℂ)).im)

lemma vector_neg (v : Vector2) : f.vector (-v) = -f.vector v := by
  ext <;> simp [vector] <;> ring

lemma vector_onto : Function.Surjective f.vector := by
  intro v
  let w := (⟨v.1,v.2⟩:ℂ)/f.phase
  refine ⟨(w.re,w.im),?_⟩
  change ((f.phase*w).re,(f.phase*w).im) = _
  unfold w
  rw [mul_div_cancel₀ _ f.ne]

lemma determinant (v w : Vector2) : det2 (f.vector v) (f.vector w) = det2 v w := by
  have h := congrArg (fun x : ℝ => x^2) f.unit
  rw [Complex.sq_norm,Complex.normSq_apply,one_pow] at h
  calc
    _ = (f.phase.re*f.phase.re+f.phase.im*f.phase.im)*det2 v w := by
      simp [det2,vector];ring
    _ = _ := by rw [h,one_mul]

lemma commutes (v : Vector2) (a : Disk) :
    f.disk (slide v a) = slide (f.vector v) (f.disk a) := by
  simp [disk,slide,act,center,vector]
  constructor <;> ring

lemma injective : Function.Injective f.disk := by
  rintro ⟨x,y,r⟩ ⟨u,v,t⟩ h
  have p := f.iso.injective (show f.act (⟨x,y⟩:ℂ) = f.act (⟨u,v⟩:ℂ) from
    congrArg center h)
  have q : r=t := congrArg Disk.r h
  rw [q,show x=u from congrArg Complex.re p,show y=v from congrArg Complex.im p]

lemma carries (P : Set Disk) (v : Vector2) :
    Carries (f.on P) (f.vector v) ↔ Carries P v := by
  constructor
  · intro a d h
    obtain ⟨b,k,r⟩ := a _ ⟨d,h,rfl⟩
    rw [← commutes] at r
    exact f.injective r ▸ k
  · rintro a _ ⟨d,h,rfl⟩
    exact ⟨_,a d h,f.commutes _ _⟩

lemma translation (P : Set Disk) (v : Vector2) :
    Translation (f.on P) (f.vector v) ↔ Translation P v := by
  rw [Translation,← f.vector_neg,f.carries,f.carries,Translation]

theorem period_areas (P : Set Disk) : areas (f.on P) = areas P := by
  ext A
  constructor
  · rintro ⟨h,v,w,a,b,r⟩
    obtain ⟨x,rfl⟩ := f.vector_onto v
    obtain ⟨y,rfl⟩ := f.vector_onto w
    rw [f.determinant] at r
    exact ⟨h,x,y,(f.translation _ _).mp a,(f.translation _ _).mp b,r⟩
  · rintro ⟨h,v,w,a,b,r⟩
    exact ⟨h,_,_,(f.translation _ _).mpr a,(f.translation _ _).mpr b,by rw [f.determinant];exact r⟩
end Motion

namespace Rigidity

/-- Half-open fundamental parallelogram Ω = {s u + t v : s, t ∈ [0, 1)} (Lemma `lem:period-limit`). -/
def Omega (u v : ℂ) : Set ℂ :=
  {z | ∃ s t : ℝ, 0 ≤ s ∧ s < 1 ∧ 0 ≤ t ∧ t < 1 ∧ z = (s : ℂ) * u + (t : ℂ) * v}

theorem area_list (l : Power.LongArea) (e : Power.EdgeLaw) {P : Set Disk}
    (g : IsPacking P) (d : density P = 7*π/24) (per : (areas P).Nonempty) :
    ∃ (f : Motion) (u : Rows), P = f.on u.pattern ∧
      ∀ A, A ∈ areas P ↔ ∃ p : ℤ, 0 < p ∧ u.IsPeriod p ∧ A = 48*(p:ℝ) := by
  obtain ⟨f,u,rfl⟩ := classification l e g per d
  exact ⟨f,u,rfl,fun _ => by rw [f.period_areas,u.period_areas]⟩

theorem least_spectrum (l : Power.LongArea) (e : Power.EdgeLaw) (A : ℝ) :
    (∃ P, IsPacking P ∧ density P = 7*π/24 ∧ IsLeast (areas P) A) ↔
      ∃ p : ℤ, 0 < p ∧ A = 48*(p:ℝ) := by
  constructor
  · rintro ⟨P,g,d,t⟩
    obtain ⟨_,_,_,b⟩ := area_list l e g d ⟨A,t.1⟩
    obtain ⟨p,h,_,v⟩ := (b A).mp t.1
    exact ⟨p,h,v⟩
  · rintro ⟨p,h,rfl⟩
    exact ⟨(Rows.repeatRows p h).pattern,Rows.packing _,Rows.exact_density _,Rows.primitive p h⟩
end Rigidity
end Disk123
