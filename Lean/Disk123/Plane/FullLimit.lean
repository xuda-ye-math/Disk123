import Disk123.Plane.Plain
import Disk123.Plane.Strict

/-! A stronger witness. All three sizes occur. The closed disks are
disjoint even on their boundaries. For any family of centres, the
covered fraction of observation disks has an actual limit. -/
noncomputable section
open Real MeasureTheory Metric Filter Topology
namespace Disk123.Spread
open Round

lemma fills_inner (u : Rows) {s : ℝ} (h : 301 ≤ s) (k : Key) :
    optimum*(s-301)^2 ≤ volume.real (tile s k ∩ covered (send '' u.pattern)) := by
  have p : 0 < s := by linarith
  have hl := u.lower (Round.base s k) (by linarith : 140 ≤ s-1)
  have hd := change u.packing (separated u.packing).packing (there _)
    (Round.base s k) (by linarith : 40 < s-1)
  have hdens : 7/8 ≤ optimum := by unfold optimum; linarith [pi_gt_three]
  have e := mul_nonneg (sub_nonneg.mpr hdens) (show 0 ≤ 320*s-70720 by linarith)
  apply le_trans _ (measureReal_mono (μ:=volume)
    (show square (Round.base s k) (s-1) ∩ covered (send '' u.pattern) ⊆
      tile s k ∩ covered (send '' u.pattern) from fun _ x => ⟨Round.inner x.1,x.2⟩)
    (measure_ne_top_of_subset Set.inter_subset_left (tile_fin p k)))
  linarith only [e,hl,hd,h]

theorem round_limit (cert : SaturatedUpper) (u : Rows) (loc : ℝ → ℂ) :
    Tendsto (fun r => roundFraction (send '' u.pattern) (loc r) r)
      atTop (𝓝 (7*π/24)) := by
  have g := (separated u.packing).packing
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (convergence (-4) (-301)) (convergence 4 12) ?_
    (upper_limit _ g loc (fun _ h => within cert g (by linarith)))
  filter_upwards [tendsto_sqrt_atTop.eventually (eventually_ge_atTop (301:ℝ)),
    eventually_gt_atTop (0:ℝ)] with r hr pos
  apply (le_div_iff₀ (show 0 < π*r^2 by positivity)).mpr
  apply (mul_le_mul_iff_left₀ (show 0 < (√r)^2 by positivity)).mp
  rw [rescale _ _ pos,neg_mul,← sub_eq_add_neg,← sub_eq_add_neg]
  exact lower_of_tiles g (loc r) (sqrt_pos_of_pos pos) (enough (by linarith) pos)
    (by unfold optimum; positivity) (fills_inner u hr)

end Disk123.Spread

namespace Disk123.Plain
open Spread

lemma all_sizes (u : Rows) :
    Prod.snd '' (code ⁻¹' (send '' u.pattern)) = ({1,2,3} : Set ℝ) := by
  ext r
  constructor
  · rintro ⟨a,h,rfl⟩
    have t : radius a.2 := (separated u.packing).1 (code a) h
    simpa [radius] using t
  · intro h
    have f (k : Fin 3) : (kindR k:ℝ) ∈ Prod.snd '' (code ⁻¹' (send '' u.pattern)) := by
      let a := u.disk 0 0 k
      refine ⟨code.symm (send a),?_,rfl⟩
      rw [Set.mem_preimage,Equiv.apply_symm_apply]
      exact ⟨a,⟨0,0,k,rfl⟩,rfl⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl|rfl
    · simpa [kindR] using f 0
    · simpa [kindR] using f 1
    · simpa [kindR] using f 2

theorem strict_limit (cert : SaturatedUpper) (u : Rows) :
    IsGreatest {δ : ℝ | ∃ P : Set (ℂ × ℝ),
      Prod.snd '' P = ({1,2,3} : Set ℝ) ∧
      P.PairwiseDisjoint (fun d => closedBall d.1 d.2) ∧
      ∀ loc : ℝ → ℂ, Tendsto (fun R : ℝ => volume.real
        (closedBall (loc R) R ∩ (⋃ d ∈ P, closedBall d.1 d.2)) / (π*R^2))
        atTop (𝓝 δ)} (7*π/24) := by
  constructor
  · refine ⟨_,all_sizes u,?_,?_⟩
    · intro a ha b hb n
      exact (separated u.packing).2 (show code a ∈ send '' u.pattern from ha)
        (show code b ∈ send '' u.pattern from hb) (code.injective.ne n)
    · intro loc
      have t := round_limit cert u loc
      unfold roundFraction at t
      rw [← union,Set.image_preimage_eq _ code.surjective]
      exact t
  · rintro δ ⟨P,h,g,l⟩
    apply (euclidean cert u).2
    refine ⟨P,?_,?_,(l (fun _ => 0)).limsup_eq⟩
    · intro d hd
      rw [← h]
      exact Set.mem_image_of_mem _ hd
    · exact fun _ ha _ hb n => (g ha hb n).mono interior_subset interior_subset

end Disk123.Plain
