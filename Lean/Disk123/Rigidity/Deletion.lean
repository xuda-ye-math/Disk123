import Disk123.Rigidity.Classification

/-!
Deleting a single disk from a whole row pattern preserves its limiting
coverage, but the resulting packing is no longer a whole row pattern.
-/
noncomputable section
open Real Set Filter Topology MeasureTheory Metric
namespace Disk123
variable {P : Set Disk} {a : Disk}

theorem IsPacking.delete (g : IsPacking P) (a : Disk) : IsPacking (P \ {a}) :=
  ⟨fun b hb => g.size b hb.1,fun b hb c hc => g.apart b hb.1 c hc.1⟩

theorem IsPacking.delete_area (g : IsPacking P) (ha : a ∈ P)
    {W : Set ℂ} (w : volume W ≠ ⊤) :
    volume.real (W ∩ covered P) - 9*π ≤ volume.real (W ∩ covered (P \ {a})) ∧
    volume.real (W ∩ covered (P \ {a})) ≤ volume.real (W ∩ covered P) := by
  have s : W ∩ covered P ⊆ (W ∩ covered (P \ {a})) ∪ diskSet a := by
    rintro z ⟨x,y⟩
    obtain ⟨b,hb,t⟩ := mem_iUnion₂.mp y
    by_cases u : b = a
    · exact Or.inr (u ▸ t)
    exact Or.inl ⟨x,mem_iUnion₂.mpr ⟨b,⟨hb,u⟩,t⟩⟩
  have sub : W ∩ covered (P \ {a}) ⊆ W ∩ covered P := by
    rintro z ⟨x,y⟩
    obtain ⟨b,hb,t⟩ := mem_iUnion₂.mp y
    exact ⟨x,mem_iUnion₂.mpr ⟨b,hb.1,t⟩⟩
  have b := (measureReal_mono (μ:=volume) s
    (measure_union_lt_top (lt_top_iff_ne_top.mpr (measure_ne_top_of_subset inter_subset_left w))
      measure_closedBall_lt_top).ne).trans (measureReal_union_le _ _)
  rw [disk_area a (g.size a ha)] at b
  refine ⟨?_,measureReal_mono sub (measure_ne_top_of_subset inter_subset_left w)⟩
  have t : a.r^2 ≤ 9 := by rcases g.size a ha with e|e|e <;> norm_num [e]
  linarith only [b,mul_le_mul_of_nonneg_left t pi_pos.le]

theorem IsPacking.delete_limit (g : IsPacking P) (ha : a ∈ P)
    (W : ℝ → Set ℂ) (A : ℝ → ℝ) (w : ∀ᶠ t in atTop, volume (W t) ≠ ⊤)
    (v : Tendsto A atTop atTop) {d : ℝ}
    (q : Tendsto (fun t => volume.real (W t ∩ covered P)/A t) atTop (𝓝 d)) :
    Tendsto (fun t => volume.real (W t ∩ covered (P \ {a}))/A t) atTop (𝓝 d) := by
  have l := q.sub ((tendsto_const_nhds (x:=9*π)).div_atTop v)
  rw [sub_zero] at l
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l q
  · filter_upwards [w,v.eventually (eventually_ge_atTop (0:ℝ))] with t hw p
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (g.delete_area ha hw).1 p
  · filter_upwards [w,v.eventually (eventually_ge_atTop (0:ℝ))] with t hw p
    exact div_le_div_of_nonneg_right (g.delete_area ha hw).2 p

theorem IsPacking.delete_not_rows (g : IsPacking P) (ha : a ∈ P) :
    ¬ ∃ (f : Motion) (u : Rows), P \ {a} = f.on u.pattern := by
  rintro ⟨f,u,h⟩
  have k := u.maximal f g (by rw [← h]; exact sdiff_subset)
  have t : a ∈ P \ {a} := h.symm ▸ (show a ∈ f.on u.pattern from k ▸ ha)
  exact t.2 rfl

end Disk123
