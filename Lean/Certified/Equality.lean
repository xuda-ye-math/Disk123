import Disk123
import Certified.Long
import Certified.Edge

/-!
The saturated period inequality and the equality classification.
Each face has three darts and each unoriented edge has two.
-/
noncomputable section
open Real
open scoped Classical
namespace Disk123.Certified

/-- The quantitative estimate for an actual saturated square period. -/
theorem periodic_bound {L : ℝ} (h : 40 < L) {s : Finset Disk}
    (p : Periodic L s) (f : Saturated L s) {w : s → ℝ}
    (r : (Power.chart h p f).Regular w) :
    weight s + ((∑ d, (r.atlas.cell d).irregular)/3 + (∑ d, r.atlas.gap d)/2)/10000
      ≤ optimum * L^2 := by
  obtain ⟨a,ha,_⟩ := f 0 0 le_rfl (by linarith) le_rfl (by linarith)
  have : Nonempty (↑s) := ⟨⟨a,ha⟩⟩
  have b := Power.stability long_area edge_law (m := r.atlas) ⟨r.valid_cell,r.angle_sum⟩
  have mass : π * ∑ v, (Table.R (r.atlas.letter v))^2 = weight s := by
    simp only [r.radii,weight]
    exact congrArg (π * ·) (Finset.sum_coe_sort s (fun a => a.r^2))
  rw [mass,(Power.chart h p f).exact_area r] at b
  linarith only [b]

/-- One face contributes three copies of its excess to the sum over darts. -/
theorem periodic_balance {L : ℝ} (h : 40 < L) {s : Finset Disk}
    (p : Periodic L s) (f : Saturated L s) {w : s → ℝ}
    (r : (Power.chart h p f).Regular w) :
    let m := r.atlas
    let M := (∑ d, (m.cell d).irregular)/3
    let Γ := (∑ d, m.gap d)/2
    optimum*L^2 - weight s =
        (∑ d, (optimum*(m.cell d).A - (m.cell d).total Table.Cell.sector))/3 ∧
    (M+Γ)/10000 ≤ optimum*L^2 - weight s ∧
    optimum*L^2 - weight s ≤ 1000*(3*M+6000*Γ) ∧
    1000*(3*M+6000*Γ) ≤ 6000000*(M+Γ) := by
  dsimp only
  obtain ⟨a,ha,_⟩ := f 0 0 le_rfl (by linarith) le_rfl (by linarith)
  have : Nonempty (↑s) := ⟨⟨a,ha⟩⟩
  have area := (Power.chart h p f).exact_area r
  have angles : r.atlas.AngleData :=
    ⟨fun d => Power.angle_lower _ (r.atlas.gaps d) (r.valid_cell d).1,r.angle_sum⟩
  have mass : π * ∑ v, (Table.R (r.atlas.letter v))^2 = weight s := by
    simp only [r.radii,weight]
    exact congrArg (π * ·) (Finset.sum_coe_sort s (fun a => a.r^2))
  refine ⟨?_,?_,?_,?_⟩
  · rw [Finset.sum_sub_distrib,← Finset.mul_sum,area,r.atlas.sum_face_total,
      Table.Atlas.sectors angles,mass]
    ring
  · linarith only [periodic_bound h p f r]
  · have v := Ratio.reverse r.atlas angles
    rw [area,mass,Ratio.totals] at v
    linarith only [v]
  · have v : 0 ≤ ∑ d, (r.atlas.cell d).irregular :=
      Finset.sum_nonneg fun d _ => Ratio.irpos _
    linarith only [v]

/-- The perfect-star hypothesis does not require any period. -/
theorem perfect_rows {P : Set Disk} (g : IsPacking P) (ne : P.Nonempty)
    (h : Rigidity.Perfect P) : ∃ (f : Motion) (u : Rows), P = f.on u.pattern := by
  obtain ⟨f,u,p⟩ := Rigidity.included ⟨g,h⟩ ne
  exact ⟨f,u,u.maximal f g p⟩

/-- Periodicity of the chosen sign sequence is explicit on the right. -/
theorem periodic_signs (P : Set Disk) :
    IsPacking P ∧ density P = 7*π/24 ∧ (areas P).Nonempty ↔
      ∃ (f : Motion) (u : Rows) (p : ℤ), P = f.on u.pattern ∧
        0 < p ∧ ∀ n, u.sign (n+p) = u.sign n := by
  constructor
  · rintro ⟨g,d,h⟩
    obtain ⟨f,u,q,hs⟩ := Rigidity.area_list long_area edge_law g d h
    obtain ⟨A,hA⟩ := h
    obtain ⟨p,x,y,_⟩ := (hs A).mp hA
    exact ⟨f,u,p,q,x,(u.period_sign p).mp y⟩
  rintro ⟨f,u,p,rfl,hp,h⟩
  refine ⟨(f.optimal u).1,(f.optimal u).2,48*(p:ℝ),?_⟩
  rw [f.period_areas,u.period_areas]
  exact ⟨p,hp,(u.period_sign p).mpr h,rfl⟩

end Disk123.Certified
