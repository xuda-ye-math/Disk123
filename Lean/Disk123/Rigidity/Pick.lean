import Disk123.Rigidity.Defect

/-!
Find a translate of a given disk whose star has arbitrarily low
defect, with no new disks in it. The argument needs limsup only.
-/
noncomputable section
open Real Finset MeasureTheory Filter Topology Disk123.Table
open scoped Classical
namespace Disk123.Rigidity
variable {P : Set Disk} {B L ε : ℝ}

lemma large_patch (d : density P = 7*π/24) (b : 30 ≤ B) (p : 0 < ε) :
    ∃ L : ℝ, 12*B < L ∧
      60000000*(optimum*(L+12)^2 - volume.real (square 0 L ∩ covered P)) <
        ε * (Copies.N B L:ℝ)^2 := by
  let k := ε / (60000000*(6*B)^2)
  have bp : 0 < B := by linarith
  have kp : 0 < k := by unfold k; positivity
  by_contra! q
  have u : ∀ᶠ L : ℝ in atTop, fraction P 0 L ≤ optimum*(L+12)^2/L^2 - k := by
    filter_upwards [eventually_gt_atTop (12*B)] with L h
    have z : 0 < L := by linarith
    have a := pow_le_pow_left₀ z.le (Copies.scales b h).2.2 2
    have x : 60000000*k*L^2 ≤ ε*(Copies.N B L:ℝ)^2 := by
      apply (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 60000000*k)).trans_eq
      unfold k
      field_simp
    rw [fraction,le_sub_iff_add_le,← le_sub_iff_add_le',← sub_div,le_div_iff₀ (by positivity)]
    linarith only [x,q L h]
  have t := (limit_shift 12).sub_const k
  have c : IsCoboundedUnder (· ≤ ·) atTop (fraction P 0) :=
    isCoboundedUnder_le_of_eventually_le _ (x := 0) (Eventually.of_forall fun _ =>
      div_nonneg measureReal_nonneg (sq_nonneg _))
  have a : density P ≤ optimum-k :=
    (limsup_le_limsup u c t.isBoundedUnder_le).trans_eq t.limsup_eq
  rw [d] at a
  unfold optimum at a
  linarith only [a,kp]

def deep (L : ℝ) (a : Disk) := 12 < a.x ∧ a.x < L-12 ∧ 12 < a.y ∧ a.y < L-12

lemma inside {a : Disk} (h : deep L a) (g : IsPacking P) (x : a ∈ P) :
    move 0 a ∈ Ratio.block g 0 L := by
  obtain ⟨u,v,w,z⟩ := h
  apply mem_image.mpr
  refine ⟨a,(g.finite_near 0 L).mem_toFinset.mpr ⟨x,?_⟩,rfl⟩
  simp only [Complex.zero_re,Complex.zero_im]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma cheap {V X : Type} [Fintype V] [Fintype X] (f : V → ℝ) (h : ∀ v, 0 ≤ f v)
    (i : X → V) (g : Function.Injective i) (q : (∑ v, f v) < ε*(Fintype.card X)) :
    ∃ x, f (i x) < ε := by
  by_contra! p
  have e : ε*(Fintype.card X) ≤ ∑ v, f v := by
    calc
      _ = ∑ _x : X, ε := by rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
      _ ≤ ∑ x, f (i x) := sum_le_sum fun x _ => p x
      _ = ∑ v ∈ univ.image i, f v := (sum_image g.injOn).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => h v)
  exact q.not_ge e

theorem pick (l : Power.LongArea) (e : Power.EdgeLaw) (g : IsPacking P)
    (per : (areas P).Nonempty) (d : density P = 7*π/24)
    {a : Disk} (aP : a ∈ P) (p : 0 < ε) :
    ∃ (m : Patch P) (w : m.s → ℝ) (h : m.chart.Regular w)
        (v : Vector2) (i : m.s), Translation P v ∧ deep m.L (slide v a) ∧
        i.val = move 0 (slide v a) ∧ burden h.atlas m.extra i < ε := by
  obtain ⟨B,u,q⟩ := Copies.close a per
  obtain ⟨L,x,j⟩ := large_patch d u p
  have r : 40 < L := by linarith
  obtain ⟨s,sub,sper,full⟩ := ((g.near_fits 0 L).periodic (by linarith)).extend (by linarith)
  let m : Patch P := ⟨g,L,r,s,sub,sper,full⟩
  obtain ⟨w,h⟩ := m.chart.toFrame.regular_exists
  let K := Fin (Copies.N B L) × Fin (Copies.N B L)
  let c (i : Fin (Copies.N B L)) : ℝ := 3*B*(i.val+1)
  choose v tr fx fy using fun t : K => q (c t.1) (c t.2)
  have ok (t : K) : deep L (slide (v t) a) :=
    ⟨(Copies.coordinate u x _ (fx t)).1,(Copies.coordinate u x _ (fx t)).2,
     Copies.coordinate u x _ (fy t)⟩
  let ix (t : K) : m.s :=
    ⟨_,m.sub (inside (ok t) g ((tr t).1 a aP))⟩
  have inj : Function.Injective ix := by
    intro t y f
    have r : slide (v t) a = slide (v y) a :=
      (move_injective 0) (congrArg Subtype.val f)
    have l₁ := fx t
    have l₂ := fy t
    rw [r] at l₁ l₂
    exact Prod.ext (Fin.ext (Copies.separate u l₁ (fx y))) (Fin.ext (Copies.separate u l₂ (fy y)))
  have cost : (∑ i, burden h.atlas m.extra i) < ε*(Fintype.card K) := by
    apply (Patch.loss h l e).trans_lt
    simpa [K,m,pow_two] using j
  obtain ⟨t,f⟩ := cheap _ (burden_pos m.nonneg) ix inj cost
  exact ⟨m,w,h,v t,ix t,tr t,ok t,rfl,f⟩
end Disk123.Rigidity
