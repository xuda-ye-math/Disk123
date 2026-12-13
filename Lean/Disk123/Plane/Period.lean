import Disk123.Foundations.Angle
import Disk123.Foundations.Sum

/-!
A version of the periodic reduction using finite patches in a square.
The square is [0,L]^2. A periodic configuration is stored by representatives
whose centers are in [0,L)^2. A finite patch is required to have its entire
disks in the closed square. Squared distances avoid any boundary convention
for square roots. No measure theory is required for this version.
-/
noncomputable section
open Finset Real
namespace Disk123

structure Disk where
  x : ℝ
  y : ℝ
  r : ℝ

open scoped Classical

def distSq (a b : Disk) (dx dy : ℝ) :=
  (a.x-b.x+dx)^2 + (a.y-b.y+dy)^2

def weight (s : Finset Disk) := π * ∑ a ∈ s, a.r^2

def optimum := 7*π/24

structure Fits (L : ℝ) (s : Finset Disk) : Prop where
  inside : ∀ a ∈ s, radius a.r ∧ a.r ≤ a.x ∧ a.x+a.r ≤ L ∧ a.r ≤ a.y ∧ a.y+a.r ≤ L
  apart : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (a.r+b.r)^2 ≤ distSq a b 0 0

structure Periodic (L : ℝ) (s : Finset Disk) : Prop where
  inside : ∀ a ∈ s, radius a.r ∧ 0 ≤ a.x ∧ a.x < L ∧ 0 ≤ a.y ∧ a.y < L
  apart : ∀ a ∈ s, ∀ b ∈ s, ∀ m n : ℤ, a ≠ b ∨ m ≠ 0 ∨ n ≠ 0 →
    (a.r+b.r)^2 ≤ distSq a b (m*L) (n*L)

def Saturated (L : ℝ) (s : Finset Disk) :=
  ∀ x y : ℝ, 0 ≤ x → x < L → 0 ≤ y → y < L →
  ∃ a ∈ s, ∃ m n : ℤ, distSq ⟨x,y,1⟩ a (m*L) (n*L) < (1+a.r)^2

variable {L : ℝ} {s : Finset Disk}

lemma moved_coordinate {a b r t : ℝ}
    (hL : 0 ≤ L) (hr : 0 ≤ r) (ht : 0 ≤ t) (ha : r ≤ a) (ha' : a+r ≤ L)
    (hb : t ≤ b) (hb' : b+t ≤ L) {m : ℤ} (hm : m ≠ 0) :
    (r+t)^2 ≤ (a-b+(m:ℝ)*L)^2 := by
  rcases lt_or_gt_of_ne hm with hn|hp
  · have h : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    have h' : r+t ≤ -(a-b+m*L) := by linarith [mul_le_mul_of_nonneg_right h hL]
    have hh := pow_le_pow_left₀ (add_nonneg hr ht) h' 2
    rw [neg_sq] at hh
    exact hh
  · have h : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    exact pow_le_pow_left₀ (add_nonneg hr ht) (by linarith [mul_le_mul_of_nonneg_right h hL]) 2

theorem Fits.periodic (p : Fits L s) (hL : 0 ≤ L) : Periodic L s := by
  constructor
  · intro a ha
    obtain ⟨h,x,X,y,Y⟩ := p.inside a ha
    have := radius_ge h
    exact ⟨h, by linarith, by linarith, by linarith, by linarith⟩
  · intro a ha b hb m n h
    obtain ⟨ra,ax,aX,ay,aY⟩ := p.inside a ha
    obtain ⟨rb,bx,bX,by',bY⟩ := p.inside b hb
    have ua := (by linarith [radius_ge ra] : 0 ≤ a.r)
    have ub := (by linarith [radius_ge rb] : 0 ≤ b.r)
    by_cases hm : m = 0
    · by_cases hn : n = 0
      · have he : a ≠ b := by tauto
        simpa [hm,hn] using p.apart a ha b hb he
      · exact le_trans (moved_coordinate hL ua ub ay aY by' bY hn)
          (le_add_of_nonneg_left (sq_nonneg _))
    · exact le_trans (moved_coordinate hL ua ub ax aX bx bX hm)
        (le_add_of_nonneg_right (sq_nonneg _))

lemma common_cell {x y : ℝ} (h : ⌊x⌋ = ⌊y⌋) : (x-y)^2 < 1 := by
  have h₁ := Int.floor_le x
  have h₂ := Int.lt_floor_add_one x
  rw [h] at h₁ h₂
  have ha : 0 < 1-(x-y) := by linarith [Int.floor_le y]
  have hb : 0 < 1+(x-y) := by linarith [Int.lt_floor_add_one y]
  nlinarith only [mul_pos ha hb]

def grid (L : ℝ) := Finset.Icc (0:ℤ) ⌊L⌋ ×ˢ Finset.Icc (0:ℤ) ⌊L⌋

lemma Periodic.card_bound (p : Periodic L s) : s.card ≤ (grid L).card := by
  apply card_le_card_of_injOn (fun a : Disk => (⌊a.x⌋,⌊a.y⌋))
  · intro a ha
    obtain ⟨_,x,X,y,Y⟩ := p.inside a ha
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨Int.floor_nonneg.mpr x,Int.floor_mono X.le⟩,
      mem_Icc.mpr ⟨Int.floor_nonneg.mpr y,Int.floor_mono Y.le⟩⟩
  · intro a ha b hb h
    by_contra ne
    have x := common_cell (show ⌊a.x⌋ = ⌊b.x⌋ from congrArg Prod.fst h)
    have y := common_cell (show ⌊a.y⌋ = ⌊b.y⌋ from congrArg Prod.snd h)
    have d := p.apart a ha b hb 0 0 (Or.inl ne)
    simp only [distSq,Int.cast_zero,zero_mul,add_zero] at d
    have lt : 2 ≤ a.r+b.r :=
      by linarith [radius_ge (p.inside a ha).1,radius_ge (p.inside b hb).1]
    nlinarith only [x,y,d,pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)) lt 2]

lemma unit_period {m : ℤ} (hL : 2 ≤ L) (hm : m ≠ 0) : (2:ℝ)^2 ≤ (m*L)^2 := by
  have h := moved_coordinate (show 0 ≤ L by linarith) zero_le_one zero_le_one
    (le_refl 1) (by linarith) (le_refl 1) (by linarith) hm
  norm_num at h ⊢
  exact h

lemma Periodic.extend_once (p : Periodic L s) (hL : 2 ≤ L) (hole : ¬ Saturated L s) :
    ∃ a : Disk, a ∉ s ∧ Periodic L (insert a s) := by
  unfold Saturated at hole
  push Not at hole
  obtain ⟨x,y,hx,hX,hy,hY,dist⟩ := hole
  let q : Disk := ⟨x,y,1⟩
  refine ⟨q, ?_, ?_, ?_⟩
  · intro hq
    have h := dist q hq 0 0
    norm_num [q,distSq] at h
  · intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · exact ⟨Or.inl rfl,hx,hX,hy,hY⟩
    · exact p.inside a ha
  · intro a ha b hb m n h
    rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
    · simp only [not_true_eq_false,ne_eq, false_or] at h
      simp only [distSq, q, sub_self,zero_add]
      norm_num
      rcases h with hm|hn
      · nlinarith only [unit_period hL hm,sq_nonneg ((n:ℝ)*L)]
      · nlinarith only [unit_period hL hn,sq_nonneg ((m:ℝ)*L)]
    · exact dist b hb m n
    · have d := dist a ha (-m) (-n)
      simp only [distSq,q,Int.cast_neg] at d ⊢
      linarith only [d]
    · exact p.apart a ha b hb m n h

theorem Periodic.extend (p : Periodic L s) (hL : 2 ≤ L) :
    ∃ t : Finset Disk, s ⊆ t ∧ Periodic L t ∧ Saturated L t := by
  let P := fun n : ℕ => ∃ t : Finset Disk, s ⊆ t ∧ Periodic L t ∧ t.card = n
  have spec : P s.card := ⟨s, Subset.rfl, p, rfl⟩
  obtain ⟨t,sub,per,card⟩ := Nat.findGreatest_spec p.card_bound spec
  refine ⟨t,sub,per,?_⟩
  by_contra hole
  obtain ⟨a,ha,hp⟩ := per.extend_once hL hole
  have h : P (insert a t).card := ⟨insert a t,sub.trans (subset_insert a t),hp,rfl⟩
  have hh := Nat.le_findGreatest hp.card_bound h
  rw [card_insert_of_notMem ha] at hh
  omega

/-- Exact interface separating the handwritten geometric/combinatorial part
from the finite sum. The data have faces and edges numbered from zero.
The hypotheses include all local inequalities still needing certification. -/
structure LocalData (L : ℝ) (s : Finset Disk) where
  nt : ℕ
  ne : ℕ
  area : Fin nt → ℝ
  base : Fin nt → ℝ
  bad : Fin nt → ℝ
  gap : Fin ne → ℝ
  actual : Fin nt → s → ℝ
  tight : Fin nt → s → ℝ
  share : Fin nt → s → ℝ
  transfer : s → s → ℝ
  fee : Fin nt → Fin ne → ℝ
  height : Fin nt → Fin ne → ℝ
  eta : Fin ne → ℝ
  down : Fin nt → s → Fin ne → ℝ
  up : Fin nt → s → Fin ne → ℝ
  total : (∑ t, area t) = L^2
  full : ∀ v, (∑ t, actual t v) = 2*π
  bad_nonneg : ∀ t, 0 ≤ bad t
  gap_nonneg : ∀ e, 0 ≤ gap e
  price : ∀ e, 0 ≤ eta e
  signed : ∀ e, 0 ≤ ∑ t, height t e
  geom : ∀ t, base t + (∑ e, (fee t e + eta e * height t e)) ≤
    excess optimum area (fun a : s => a.val.r) actual t
  parts : ∀ t, (∑ v, share t v) ≤ base t - (1/10000) * bad t
  anti : ∀ v w, transfer v w = -transfer w v
  nonneg : ∀ t v e, 0 ≤ down t v e ∧ 0 ≤ up t v e
  low : ∀ t v, tight t v - actual t v ≤ ∑ e, down t v e
  high : ∀ t v, actual t v - tight t v ≤ ∑ e, up t v e
  zero : ∀ v, defect tight v = 0 → 0 ≤ initial share transfer v
  edge : ∀ e, (∑ v, payment (initial share transfer v) (defect tight v)
          (change tight down up v e)) ≤ (∑ t, fee t e) - (1/10000) * gap e

theorem LocalData.bound (d : LocalData L s) :
    weight s ≤ optimum * L^2 ∧ (weight s = optimum * L^2 →
      (∀ t, d.bad t = 0) ∧ (∀ e, d.gap e = 0)) := by
  have h := local_to_global optimum (1/10000) d.area d.base d.bad
    (fun a : s => a.val.r) d.actual d.tight d.share d.transfer d.fee d.height
    d.eta d.gap d.down d.up d.full d.price d.signed d.geom d.parts d.anti
    d.nonneg d.low d.high d.zero d.edge
  rw [d.total, Finset.sum_coe_sort s (fun a : Disk => a.r^2)] at h
  exact consequences optimum (1/10000) (L^2) (weight s) d.bad d.gap
    (by norm_num) d.bad_nonneg d.gap_nonneg h

/-- The outstanding existence premise in the formal development. -/
def HasLocalData : Prop :=
  ∀ L : ℝ, 40 < L → ∀ s : Finset Disk, Periodic L s → Saturated L s → Nonempty (LocalData L s)

/-- Equivalent entry point when the torus bound is proved by another reduction. -/
def SaturatedUpper : Prop :=
  ∀ L : ℝ, 40 < L → ∀ s : Finset Disk, Periodic L s → Saturated L s →
    weight s ≤ optimum * L^2

lemma HasLocalData.toUpper (cert : HasLocalData) : SaturatedUpper := by
  intro L hL t per sat
  obtain ⟨d⟩ := cert L hL t per sat
  exact d.bound.1

theorem SaturatedUpper.finite (cert : SaturatedUpper) (hL : 40 < L) (p : Fits L s) :
    weight s ≤ optimum * L^2 := by
  obtain ⟨t,sub,per,sat⟩ := (p.periodic (by linarith)).extend (by linarith)
  apply le_trans _ (cert L hL t per sat)
  exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
    (fun a _ _ => sq_nonneg a.r)) Real.pi_pos.le

theorem finite_upper (cert : HasLocalData) (hL : 40 < L) (p : Fits L s) :
    weight s ≤ optimum * L^2 := cert.toUpper.finite hL p

end Disk123
