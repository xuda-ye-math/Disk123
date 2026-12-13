import Disk123.Plane.Separated
import Disk123.Round.Limit

/-! Express the density problem using only standard mathlib objects.
Each disk is a pair (centre, radius) in the Euclidean complex plane. -/
noncomputable section
open Real Metric MeasureTheory Filter
namespace Disk123.Plain

def code : ℂ × ℝ ≃ Disk where
  toFun d := ⟨d.1.re,d.1.im,d.2⟩
  invFun d := (center d,d.r)
  left_inv _ := rfl
  right_inv _ := rfl

lemma decode (a : ℂ × ℝ) : diskSet (code a) = closedBall a.1 a.2 := rfl

lemma condition (P : Set (ℂ × ℝ)) :
    IsPacking (code '' P) ↔ (∀ d ∈ P, d.2 ∈ ({1,2,3} : Set ℝ)) ∧
      P.PairwiseDisjoint (fun d => interior (closedBall d.1 d.2)) := by
  rw [isPacking_iff]
  constructor
  · rintro ⟨u,v⟩
    constructor
    · intro a h
      have f : radius a.2 := u (code a) ⟨a,h,rfl⟩
      simpa [radius] using f
    · intro a ha b hb n
      have r := v (show code a ∈ code '' P from ⟨a,ha,rfl⟩) (show code b ∈ code '' P from
        ⟨b,hb,rfl⟩) (code.injective.ne n)
      change Disjoint (interior (diskSet (code a))) (interior (diskSet (code b))) at r
      rw [decode,decode] at r
      exact r
  · rintro ⟨u,v⟩
    constructor
    · rintro _ ⟨a,h,rfl⟩
      change radius a.2
      simpa [radius] using u a h
    · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ n
      change Disjoint (interior (diskSet (code a))) (interior (diskSet (code b)))
      rw [decode,decode]
      exact v ha hb (fun x => n (congrArg code x))

lemma union (P : Set (ℂ × ℝ)) :
    covered (code '' P) = ⋃ d ∈ P, closedBall d.1 d.2 := by
  ext z
  constructor
  · intro h
    obtain ⟨_,⟨a,m,rfl⟩,p⟩ := Set.mem_iUnion₂.mp h
    exact Set.mem_iUnion₂.mpr ⟨a,m,p⟩
  · intro h
    obtain ⟨a,m,p⟩ := Set.mem_iUnion₂.mp h
    exact Set.mem_iUnion₂.mpr ⟨code a,⟨a,m,rfl⟩,p⟩

theorem identify (window : ℝ → Set ℂ) (area : ℝ → ℝ) :
    {δ : ℝ | ∃ P : Set (ℂ × ℝ), (∀ d ∈ P, d.2 ∈ ({1,2,3} : Set ℝ)) ∧
        P.PairwiseDisjoint (fun d => interior (closedBall d.1 d.2)) ∧
        limsup (fun R : ℝ => volume.real
          (window R ∩ (⋃ d ∈ P, closedBall d.1 d.2)) / area R) atTop = δ} =
    {δ : ℝ | ∃ Q : Set Disk, IsPacking Q ∧
        limsup (fun R : ℝ => volume.real (window R ∩ covered Q) / area R) atTop = δ} := by
  ext δ
  constructor
  · rintro ⟨P,x,y,t⟩
    exact ⟨code '' P,(condition P).mpr ⟨x,y⟩,by rw [union];exact t⟩
  · rintro ⟨Q,g,t⟩
    let P := code ⁻¹' Q
    have eq : code '' P = Q := Set.image_preimage_eq _ code.surjective
    have q := (condition P).mp (eq.symm ▸ g)
    exact ⟨P,q.1,q.2,by rw [← union,eq];exact t⟩

theorem euclidean (cert : SaturatedUpper) (u : Rows) :
    IsGreatest {δ : ℝ | ∃ P : Set (ℂ × ℝ), (∀ d ∈ P, d.2 ∈ ({1,2,3} : Set ℝ)) ∧
      P.PairwiseDisjoint (fun d => interior (closedBall d.1 d.2)) ∧
      limsup (fun R : ℝ => volume.real
        (closedBall (0:ℂ) R ∩ (⋃ d ∈ P, closedBall d.1 d.2)) / (π*R^2)) atTop = δ}
        (7*π/24) := by
  rw [identify (closedBall (0:ℂ)) (fun R => π*R^2)]
  exact cert.round_maximum u (fun _ => 0)

end Disk123.Plain
