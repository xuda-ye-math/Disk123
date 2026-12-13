import Disk123.Plane.Period

/-! The construction and the limiting optimality statement for finite squares. -/
noncomputable section
open Finset Real Filter Topology
open scoped Classical
namespace Disk123

/-- x- and y-offsets, in the order small, medium, large. -/
def offX (k : Fin 3) : ℤ := if k = 1 then 3 else 0
def offY (k : Fin 3) : ℤ := if k = 2 then 0 else 4
def kindR (k : Fin 3) : ℤ := (k.val : ℤ) + 1

def lattice (m n : ℤ) (k : Fin 3) : Disk :=
  ⟨(6*m + offX k + 3 : ℤ), (8*n + offY k + 3 : ℤ), kindR k⟩

lemma size_bounds (k : Fin 3) :
    0 ≤ offX k ∧ offX k ≤ 3 ∧ 0 ≤ offY k ∧ offY k ≤ 4 ∧
      1 ≤ kindR k ∧ kindR k ≤ 3 ∧ radius (kindR k) := by
  fin_cases k <;> norm_num [offX,offY,kindR,radius]

lemma int_sq (a b : ℤ) (ha : 0 ≤ a) (hb : a ≤ b ∨ b ≤ -a) : a^2 ≤ b^2 := by
  rcases hb with h|h
  · exact pow_le_pow_left₀ ha h 2
  · simpa only [neg_sq] using pow_le_pow_left₀ ha (by linarith : a ≤ -b) 2

lemma cell_separation {m n p q : ℤ} {k l : Fin 3}
    (h : m ≠ p ∨ n ≠ q ∨ k ≠ l) :
    (kindR k+kindR l)^2 ≤
    ((6*m + offX k + 3)-(6*p + offX l + 3))^2 +
    ((8*n + offY k + 3)-(8*q + offY l + 3))^2 := by
  let x := (6*m + offX k + 3)-(6*p + offX l + 3)
  let y := (8*n + offY k + 3)-(8*q + offY l + 3)
  change _ ≤ x^2 + y^2
  by_cases e : k = l
  · subst l
    obtain ⟨_,_,_,_,h1,h2,_⟩ := size_bounds k
    have hk : (kindR k + kindR k)^2 ≤ (6:ℤ)^2 :=
      pow_le_pow_left₀ (by omega) (by omega) 2
    by_cases a : m = p
    · have hy : 6 ≤ y ∨ y ≤ -6 := by unfold y; omega
      exact hk.trans ((int_sq 6 y (by decide) hy).trans (le_add_of_nonneg_left (sq_nonneg _)))
    · have hx : 6 ≤ x ∨ x ≤ -6 := by unfold x; omega
      exact hk.trans ((int_sq 6 x (by decide) hx).trans (le_add_of_nonneg_right (sq_nonneg _)))
  let dx := if offX k = offX l then (0:ℤ) else 3
  let dy := if offY k = offY l then (0:ℤ) else 4
  have hx : dx^2 ≤ x^2 := by
    apply int_sq _ _ (by unfold dx; split <;> omega)
    unfold dx x offX
    split_ifs <;> omega
  have hy : dy^2 ≤ y^2 := by
    apply int_sq _ _ (by unfold dy; split <;> omega)
    unfold dy y offY
    split_ifs <;> omega
  have he : (kindR k+kindR l)^2 = dx^2+dy^2 := by
    unfold dx dy
    fin_cases k <;> fin_cases l <;> norm_num [kindR,offX,offY] at *
  rw [he]
  exact add_le_add hx hy

theorem lattice_separation {m n p q : ℤ} {k l : Fin 3} (h : m ≠ p ∨ n ≠ q ∨ k ≠ l) :
    ((lattice m n k).r+(lattice p q l).r)^2 ≤ distSq (lattice m n k) (lattice p q l) 0 0 := by
  simp only [distSq,lattice,add_zero]
  exact_mod_cast cell_separation h

abbrev Index := (ℕ × ℕ) × Fin 3
def site (v : Index) := lattice v.1.1 v.1.2 v.2
def indices (n : ℕ) := (range (4*n) ×ˢ range (3*n)) ×ˢ (univ : Finset (Fin 3))
def patch (n : ℕ) := (indices n).image site

lemma site_separation {v w : Index} (h : v ≠ w) :
    ((site v).r+(site w).r)^2 ≤ distSq (site v) (site w) 0 0 := by
  apply lattice_separation
  by_contra! eq
  exact h (Prod.ext (Prod.ext (Int.ofNat_inj.mp eq.1) (Int.ofNat_inj.mp eq.2.1)) eq.2.2)

lemma site_injective : Function.Injective site := by
  intro v w e
  by_contra ne
  have h := site_separation ne
  rw [e] at h
  have r := radius_ge (size_bounds w.2).2.2.2.2.2.2
  change 1 ≤ (site w).r at r
  simp only [distSq,sub_self,add_zero,zero_pow (by decide : 2 ≠ 0)] at h
  nlinarith

theorem patch_fits (n : ℕ) : Fits (24*n+6) (patch n) := by
  constructor
  · intro a ha
    obtain ⟨⟨⟨u,v⟩,k⟩,mem,rfl⟩ := mem_image.mp ha
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := size_bounds k
    simp only [indices,mem_product,mem_range,mem_univ,and_true] at mem
    simp only [site,lattice]
    refine ⟨h₇,?_,?_,?_,?_⟩ <;> norm_cast <;> omega
  · intro a ha b hb h
    obtain ⟨v,_,rfl⟩ := mem_image.mp ha
    obtain ⟨w,_,rfl⟩ := mem_image.mp hb
    exact site_separation (fun he => h (congrArg site he))

lemma cell_weight : (∑ k : Fin 3, (kindR k : ℝ)^2) = 14 := by
  norm_num [Fin.sum_univ_succ,kindR]

theorem patch_weight (n : ℕ) : weight (patch n) = 168 * π * n^2 := by
  unfold weight patch indices
  rw [sum_image site_injective.injOn, sum_product]
  simp only [site,lattice,cell_weight,sum_const,card_product,card_range,nsmul_eq_mul]
  push_cast
  ring

def fractions : Set ℝ :=
  {d | ∃ L : ℝ, 40 < L ∧ ∃ s : Finset Disk, Fits L s ∧ weight s / L^2 = d}

lemma patch_limit :
    Tendsto (fun n : ℕ => weight (patch n)/(24*(n:ℝ)+6)^2) atTop (𝓝 optimum) := by
  have h : Tendsto (fun n : ℕ => (6:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have g := (tendsto_const_nhds (x := (168:ℝ)*π)).div
    (((tendsto_const_nhds (x := (24:ℝ))).add h).pow 2) (by norm_num)
  have e : 168 * π / (24+0)^2 = optimum := by unfold optimum; ring
  rw [e] at g
  apply g.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  dsimp
  rw [patch_weight]
  field_simp

theorem patch_lower {b : ℝ} (ub : b ∈ upperBounds fractions) : optimum ≤ b := by
  apply le_of_tendsto patch_limit
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  exact ub ⟨24*n+6,by linarith,patch n,patch_fits n,rfl⟩

/-- Explicitly conditional on the existence of the local certificates. -/
theorem square_supremum (cert : HasLocalData) : IsLUB fractions optimum := by
  refine ⟨?_, fun _ hb => patch_lower hb⟩
  rintro d ⟨L,hL,s,p,rfl⟩
  have hl : 0 < L := by linarith
  exact (div_le_iff₀ (by positivity)).mpr (finite_upper cert hL p)

end Disk123
