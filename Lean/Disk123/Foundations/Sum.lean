import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
Local-to-global accounting of corner shares and edge payments. All incidences are encoded by
functions that are extended by zero to nonincident pairs and triples.
The theorem is independent of planarity and of the values of the tables.
-/
noncomputable section
open Finset Real
namespace Disk123

/-- Vertex shortfall L_v = [-Ψ_v]_+. -/
abbrev shortfall (balance : ℝ) : ℝ := max 0 (-balance)

/-- Edge payment ψ_{v,e}(h) = min(L_v, L_v g_{v,e}(h) / |Δ_v|) for Δ_v ≠ 0, and 0 for Δ_v = 0. -/
def payment (balance defect g : ℝ) : ℝ :=
  if defect = 0 then 0 else max 0 (-balance) * min 1 (g / |defect|)

variable {V E T : Type*} [Fintype V] [Fintype E] [Fintype T]

/-- Capping the contribution of each edge separately still covers the deficit. -/
theorem cover (b d : ℝ) (g : E → ℝ) (gz : ∀ e, 0 ≤ g e)
    (gd : |d| ≤ ∑ e, g e) (zero : d = 0 → 0 ≤ b) :
    0 ≤ b + ∑ e, payment b d (g e) := by
  by_cases hd : d = 0
  · simpa [payment,hd] using zero hd
  have pos : 0 < |d| := abs_pos.mpr hd
  have large : 1 ≤ ∑ e, min 1 (g e / |d|) := by
    by_cases exists_large : ∃ e, |d| ≤ g e
    · obtain ⟨e,he⟩ := exists_large
      have hn : ∀ i ∈ (univ : Finset E), 0 ≤ min 1 (g i / |d|) :=
        fun i _ => le_min zero_le_one (div_nonneg (gz i) pos.le)
      have hl := single_le_sum hn (mem_univ e)
      exact le_trans (le_min le_rfl ((one_le_div pos).mpr he)) hl
    · have small : ∀ e, min 1 (g e / |d|) = g e / |d| := fun e =>
        min_eq_right ((div_le_one pos).mpr (le_of_not_ge (fun h => exists_large ⟨e,h⟩)))
      simp only [small, ← Finset.sum_div]
      exact (one_le_div pos).mpr gd
  simp only [payment,ite_eq_right hd, ← Finset.mul_sum]
  have hm := mul_le_mul_of_nonneg_left large (le_max_left 0 (-b))
  linarith only [hm, le_max_right 0 (-b)]

def initial (share : T → V → ℝ) (transfer : V → V → ℝ) (v : V) :=
  (∑ t, share t v) + ∑ u, transfer v u

def defect (tight : T → V → ℝ) (v : V) := 2 * π - ∑ t, tight t v

def change (tight : T → V → ℝ) (down up : T → V → E → ℝ) (v : V) (e : E) :=
  if defect tight v < 0 then ∑ t, down t v e else ∑ t, up t v e

lemma cancel_transfers (transfer : V → V → ℝ)
    (anti : ∀ v w, transfer v w = -transfer w v) :
    (∑ v, ∑ w, transfer v w) = 0 := by
  have h : (∑ v, ∑ w, transfer v w) = -(∑ v, ∑ w, transfer v w) := by
    calc
      _ = ∑ v, ∑ w, -transfer w v := sum_congr rfl fun v _ => sum_congr rfl fun w _ => anti v w
      _ = -(∑ v, ∑ w, transfer v w) := by
        simp only [sum_neg_distrib]
        rw [sum_comm]
  linarith only [h]

omit [Fintype V] in
lemma covers_angle (actual tight : T → V → ℝ) (down up : T → V → E → ℝ)
    (full : ∀ v, (∑ t, actual t v) = 2*π)
    (low : ∀ t v, tight t v - actual t v ≤ ∑ e, down t v e)
    (high : ∀ t v, actual t v - tight t v ≤ ∑ e, up t v e) (v : V) :
    |defect tight v| ≤ ∑ e, change tight down up v e := by
  by_cases h : defect tight v < 0
  · simp only [change,ite_eq_left h,abs_of_neg h]
    have hl := sum_le_sum (s := univ) (fun t _ => low t v)
    rw [sum_sub_distrib,full, sum_comm (f := fun t e => down t v e)] at hl
    simpa only [defect,neg_sub] using hl
  · simp only [change,ite_eq_right h,abs_of_nonneg (le_of_not_gt h)]
    have hu := sum_le_sum (s := univ) (fun t _ => high t v)
    rw [sum_sub_distrib,full, sum_comm (f := fun t e => up t v e)] at hu
    exact hu

def excess (D : ℝ) (area : T → ℝ) (radius : V → ℝ) (actual : T → V → ℝ) (t : T) :=
  D*area t - (∑ v, radius v ^ 2 * actual t v) / 2

lemma total_excess (D : ℝ) (area : T → ℝ) (radius : V → ℝ) (actual : T → V → ℝ)
    (full : ∀ v, (∑ t, actual t v) = 2*π) :
    (∑ t, excess D area radius actual t) =
    D * (∑ t, area t) - π * ∑ v, radius v ^ 2 := by
  unfold excess
  rw [sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, sum_comm]
  simp only [← Finset.mul_sum,full,← Finset.sum_mul]
  ring

/-- Sum the face estimates, charging signed heights at the same rate on both sides. -/
lemma sum_geometry (energy base : T → ℝ) (fee height : T → E → ℝ) (eta : E → ℝ)
    (price : ∀ e, 0 ≤ eta e) (signed : ∀ e, 0 ≤ ∑ t, height t e)
    (geom : ∀ t, base t + (∑ e, (fee t e + eta e * height t e)) ≤ energy t) :
    (∑ t, base t) + (∑ e, ∑ t, fee t e) ≤ ∑ t, energy t := by
  have h := sum_le_sum (s := univ) (fun t _ => geom t)
  rw [sum_add_distrib, sum_comm (f := fun t e => fee t e + eta e * height t e)] at h
  refine le_trans (add_le_add le_rfl (sum_le_sum fun e _ => ?_)) h
  rw [sum_add_distrib, ← Finset.mul_sum]
  exact le_add_of_nonneg_right (mul_nonneg (price e) (signed e))

/-- Sum the corner shares and cancel the antisymmetric transfers. -/
lemma sum_shares (eps : ℝ) (bad base : T → ℝ) (share : T → V → ℝ) (transfer : V → V → ℝ)
    (parts : ∀ t, (∑ v, share t v) ≤ base t - eps * bad t)
    (anti : ∀ v w, transfer v w = -transfer w v) :
    eps * (∑ t, bad t) + (∑ v, initial share transfer v) ≤ ∑ t, base t := by
  have h := sum_le_sum (s := univ) (fun t _ => parts t)
  rw [sum_sub_distrib, ← Finset.mul_sum, sum_comm] at h
  unfold initial
  rw [sum_add_distrib,cancel_transfers transfer anti]
  linarith only [h]

/-- The total deficit controls the exceptional faces and the sum of gaps.
The inputs include the face inequalities, the edge budgets and the full
angle sums. The proof below sums the inequalities over incidences. -/
theorem local_to_global
    (D eps : ℝ) (area base bad : T → ℝ) (r : V → ℝ)
    (actual tight share : T → V → ℝ)
    (transfer : V → V → ℝ) (fee height : T → E → ℝ)
    (eta gap : E → ℝ) (down up : T → V → E → ℝ)
    (full : ∀ v, (∑ t, actual t v) = 2*π)
    (price : ∀ e, 0 ≤ eta e) (signed : ∀ e, 0 ≤ ∑ t, height t e)
    (geom : ∀ t, base t + (∑ e, (fee t e + eta e * height t e)) ≤
      excess D area r actual t)
    (parts : ∀ t, (∑ v, share t v) ≤ base t - eps * bad t)
    (anti : ∀ v w, transfer v w = -transfer w v)
    (nonneg : ∀ t v e, 0 ≤ down t v e ∧ 0 ≤ up t v e)
    (low : ∀ t v, tight t v - actual t v ≤ ∑ e, down t v e)
    (high : ∀ t v, actual t v - tight t v ≤ ∑ e, up t v e)
    (zero : ∀ v, defect tight v = 0 → 0 ≤ initial share transfer v)
    (edge : ∀ e, (∑ v, payment (initial share transfer v) (defect tight v)
      (change tight down up v e)) ≤ (∑ t, fee t e) - eps * gap e) :
    eps * ((∑ t, bad t) + ∑ e, gap e) ≤ D * (∑ t, area t) - π * ∑ v, r v ^ 2 := by
  have hg := sum_geometry _ _ _ _ _ price signed geom
  rw [total_excess _ _ _ _ full] at hg
  have hs := sum_shares _ _ _ _ _ parts anti
  have hc : ∀ v e, 0 ≤ change tight down up v e := by
    intro v e
    unfold change
    split
    · exact sum_nonneg (fun t _ => (nonneg t v e).1)
    · exact sum_nonneg (fun t _ => (nonneg t v e).2)
  have hv := sum_nonneg (s := univ) (fun v _ => cover _ _ (change tight down up v)
    (hc v) (covers_angle _ _ _ _ full low high v) (zero v))
  rw [sum_add_distrib, sum_comm] at hv
  have he := sum_le_sum (s := univ) (fun e _ => edge e)
  rw [sum_sub_distrib, ← Finset.mul_sum] at he
  linarith only [hg,hs,hv,he]

/-- Nonnegative slack on a finite torus implies the ordinary upper bound;
equality forces all gaps and all exceptional-face weights to vanish. -/
theorem consequences (D eps A covered : ℝ) (bad : T → ℝ) (gap : E → ℝ)
    (he : 0 < eps) (hb : ∀ t, 0 ≤ bad t) (hg : ∀ e, 0 ≤ gap e)
    (ineq : eps * ((∑ t, bad t) + ∑ e, gap e) ≤ D * A - covered) :
    covered ≤ D*A ∧
    (covered = D*A → (∀ t, bad t = 0) ∧ (∀ e, gap e = 0)) := by
  have h₁ := sum_nonneg (s := univ) (fun t _ => hb t)
  have h₂ := sum_nonneg (s := univ) (fun e _ => hg e)
  refine ⟨sub_nonneg.mp ((mul_nonneg he.le (add_nonneg h₁ h₂)).trans ineq), ?_⟩
  intro eq
  have hh : (∑ t, bad t) + ∑ e, gap e ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ he
    linarith only [ineq,eq]
  constructor
  · intro t
    have ht := single_le_sum (f := bad) (fun i _ => hb i) (mem_univ t)
    linarith only [hh,h₂,ht,hb t]
  · intro e
    have h := single_le_sum (f := gap) (fun j _ => hg j) (mem_univ e)
    linarith only [hh,h₁,h,hg e]

end Disk123
