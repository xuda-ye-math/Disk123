import Disk123.Rigidity.Saturation

/-!
Necessity in the complete classification of periodic maximizers.
The only periodicity hypothesis is existence of two independent
translations of the disk set.
-/
noncomputable section
open Real MeasureTheory Filter Topology
namespace Disk123.Rigidity

lemma nonempty {P : Set Disk} (d : density P = 7*π/24) : P.Nonempty := by
  by_contra h
  have q := Set.not_nonempty_iff_eq_empty.mp h
  have t : Tendsto (fraction P 0) atTop (𝓝 0) := by
    rw [q,show fraction ∅ 0 = fun _ => (0:ℝ) by
      ext; simp [fraction,covered]]
    exact tendsto_const_nhds
  have p : density P = 0 := t.limsup_eq
  linarith only [p,d,pi_pos]

theorem classification (l : Power.LongArea) (e : Power.EdgeLaw)
    {P : Set Disk} (g : IsPacking P) (per : (areas P).Nonempty)
    (d : density P = 7*π/24) : ∃ (f : Motion) (u : Rows), P = f.on u.pattern := by
  obtain ⟨f,u,p⟩ := included ⟨g,perfect l e g per d⟩ (nonempty d)
  exact ⟨f,u,u.maximal f g p⟩

end Disk123.Rigidity
