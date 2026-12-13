import Disk123.Plane.Perturb
import Disk123.Rigidity.Classification

/-! Excluding even tangencies leaves the entire density spectrum
unchanged. Equality then requires loss of double periodicity. -/
noncomputable section
open Real Metric Filter Topology
namespace Disk123.Spread

theorem spectrum : {δ | ∃ P, Separated P ∧ density P = δ} =
    {δ | ∃ P, IsPacking P ∧ density P = δ} := by
  ext δ
  constructor
  · rintro ⟨P,p,rfl⟩
    exact ⟨P,p.packing,rfl⟩
  · rintro ⟨P,p,rfl⟩
    exact ⟨_,separated p,density_eq p⟩

theorem limit (u : Rows) (loc : ℝ → ℂ) :
    Tendsto (fun L => fraction (send '' u.pattern) (loc L) L) atTop (𝓝 (7*π/24)) := by
  have v : Tendsto (fun L : ℝ => 36/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have a := (u.tendsto loc).sub v
  have b := (u.tendsto loc).add v
  rw [sub_zero] at a
  rw [add_zero] at b
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' a b
  · filter_upwards [eventually_gt_atTop (40:ℝ)] with L h
    exact sub_le_iff_le_add.mpr (compare u.packing (separated u.packing).packing
      (there _) (loc L) h)
  · filter_upwards [eventually_gt_atTop (40:ℝ)] with L h
    exact compare (separated u.packing).packing u.packing (back _) (loc L) h

theorem maximum (l : Power.LongArea) (e : Power.EdgeLaw) :
    IsGreatest {δ | ∃ P, Separated P ∧ density P = δ} (7*π/24) := by
  rw [spectrum]
  exact Power.maximum l e

open Rigidity Power

lemma no_contacts {P : Set Disk} (p : Separated P) {a b : Disk}
    (i : a ∈ P) (j : b ∈ P) : ¬touch a b := by
  intro t
  have x := radius_ge (p.1 a i)
  have y := radius_ge (p.1 b j)
  have n : a ≠ b := by
    rintro rfl
    rw [touch,sub_self,Q_zero] at t
    nlinarith
  have r : a.r+b.r < dist (center a) (center b) :=
    (disjoint_closedBall_closedBall_iff (by linarith : 0 ≤ a.r)
      (by linarith : 0 ≤ b.r)).mp (p.2 i j n)
  have g := pow_lt_pow_left₀ r (by linarith) (by norm_num : (2:ℕ) ≠ 0)
  rw [dist_sq] at g
  rw [touch,Q_eq] at t
  simp only [basePoint,Prod.fst_sub,Prod.snd_sub,distSq,add_zero] at t g
  linarith only [t,g]

theorem periodic_lt (l : Power.LongArea) (e : Power.EdgeLaw)
    {P : Set Disk} (p : Separated P) (per : (areas P).Nonempty) :
    density P < 7*π/24 := by
  apply lt_of_le_of_ne ((Power.bound l e).plane p.packing (fun _ => 0))
  intro d
  obtain ⟨a,i⟩ := Rigidity.nonempty d
  obtain ⟨b,j,_,_,z⟩ := (Rigidity.perfect l e p.packing per d a i).1
  exact no_contacts p i j z.ab

end Disk123.Spread
