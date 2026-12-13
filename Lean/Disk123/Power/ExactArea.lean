import Disk123.Power.Winding

/-! The chart has no missing area. This strengthens the inequality used
for the maximum theorem and is only needed for the reverse estimate. -/
noncomputable section
open Finset Disk123.Table
namespace Disk123.Power.Chart

variable {L : ℝ} {V : Type} [Fintype V] [Nonempty V] (m : Chart L V) {w : V → ℝ}
variable (h : m.toFrame.Regular w)

theorem exact_area : (∑ d, (h.atlas.cell d).A) = 3*L^2 := by
  let p (d : Dart (m.n w)) := m.pos d.1
  let v (d : Dart (m.n w)) := m.d d.1 (h.ray d)
  have a (d : Dart (m.n w)) : h.J d ≠ d :=
    fun e => (h.face d).distinct.1 (congrArg Sigma.fst e.symm)
  have b (d : Dart (m.n w)) : h.phi d ≠ d :=
    fun e => (h.face d).distinct.1 (congrArg Sigma.fst e.symm)
  have rev (d : Dart (m.n w)) : v (h.J d) = -v d := by
    change m.d (h.ray d) (h.ray (h.flip d)) = _
    rw [h.flip_ray,h.reversed]
  have path (d : Dart (m.n w)) : v (h.phi d) = m.d d.1 (h.third d) - v d := by
    unfold v
    rw [(h.triple _).1,(h.triple _).2.1,(h.trueFace d).path m.good]
  have cls (d : Dart (m.n w)) : v (h.phi (h.phi d)) = -(v d + v (h.phi d)) := by
    rw [path,(h.triple _).1,(h.triple _).2.2,h.reversed]
    show -v d - v (h.phi d) = _
    abel
  have area (d : Dart (m.n w)) : cut (v d) (v (h.phi d)) = 2*(h.atlas.cell d).A := by
    rw [h.area_eq,path]
    unfold v
    simp [cut];ring
  have two : (∑ d, cut (v d) (v (h.phi d))) = 2*∑ d, (h.atlas.cell d).A := by
    simp only [area,Finset.mul_sum]
  obtain ⟨i⟩ := ‹Nonempty V›
  have pos : 0 < ∑ d, cut (v d) (v (h.phi d)) := by
    have : Nonempty (Dart (m.n w)) := ⟨⟨i,⟨0,by have := h.enough i; omega⟩⟩⟩
    apply sum_pos _ univ_nonempty
    intro d _
    rw [area,h.area_eq]
    exact mul_pos (by norm_num) (div_pos (h.face d).1 (by norm_num))
  have g := Winding.quantized L (by linarith [m.large]) h.J h.phi
    h.flip_flip a h.phi3 b p v (fun _ => rfl) rev cls (fun d => m.displacement _ (h.ray d)) pos
  exact le_antisymm (m.area_bound h) (by linarith only [g,two])

end Disk123.Power.Chart
