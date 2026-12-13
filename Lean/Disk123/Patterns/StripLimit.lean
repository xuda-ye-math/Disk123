import Disk123.Patterns.Strips

/-! All two-sided sequences of shifts realize the same density.
The two estimates are uniform over translations of the square and
do not use the upper bound for other packings. -/
noncomputable section
namespace Disk123.Rows
open Real MeasureTheory Filter Metric Topology Finset
open scoped Classical
variable (u : Rows) (c : ℂ)

def startRow := ⌈(5*c.im+15)/24⌉
def startCol (n : ℤ) := ⌈(5*c.re+31-u.origin n)/50⌉
def place (v : Index) : Disk :=
  let n := startRow c + (v.1.2:ℤ)
  u.disk (u.startCol c n + (v.1.1:ℤ)) n v.2

def grid (r : ℕ) : Finset Index := (range (12*r) ×ˢ range (25*r)) ×ˢ univ
def block (r : ℕ) := (grid r).image (u.place c)

lemma injective : Function.Injective (u.place c) := by
  rintro ⟨⟨a,b⟩,k⟩ ⟨⟨d,e⟩,l⟩ h
  dsimp only [place] at h
  obtain ⟨q,t,w⟩ := u.distinct h
  have r : b=e := by omega
  subst e
  have s : a=d := by omega
  rw [w,s]

theorem block_weight (n : ℕ) : weight (u.block c n) = optimum*(120*(n:ℝ))^2 := by
  unfold weight block grid
  rw [sum_image (u.injective c).injOn, sum_product]
  simp only [place,disk,cell_weight,sum_const,card_product,card_range,nsmul_eq_mul]
  push_cast
  unfold optimum
  ring

variable {r : ℕ} {L : ℝ} {v : Index} {a : Disk}
lemma inside_pattern (h : a ∈ u.block c r) : a ∈ u.pattern := by
  obtain ⟨z,_,rfl⟩ := mem_image.mp h
  exact ⟨_,_,_,rfl⟩

lemma rows_start : 5*c.im+15 ≤ 24*(startRow c:ℝ) ∧
    24*(startRow c:ℝ) < 5*c.im+39 := by
  unfold startRow
  constructor
  · linarith [Int.le_ceil ((5*c.im+15)/24)]
  · linarith [Int.ceil_lt_add_one ((5*c.im+15)/24)]

lemma cols_start (n : ℤ) :
    5*c.re+31 ≤ 50*(u.startCol c n:ℝ)+u.origin n ∧
    50*(u.startCol c n:ℝ)+u.origin n < 5*c.re+81 := by
  unfold startCol
  constructor
  · linarith [Int.le_ceil ((5*c.re+31-u.origin n)/50)]
  · linarith [Int.ceil_lt_add_one ((5*c.re+31-u.origin n)/50)]

lemma inside_square (h : a ∈ u.block c r) (hl : 120*(r:ℝ)+20 ≤ L) :
    diskSet a ⊆ square c L := by
  obtain ⟨⟨⟨x,y⟩,k⟩,m,rfl⟩ := mem_image.mp h
  simp only [grid,mem_product,mem_range,mem_univ,and_true] at m
  have ix : (x:ℝ)+1 ≤ 12*(r:ℝ) := by exact_mod_cast m.1
  have iy : (y:ℝ)+1 ≤ 25*(r:ℝ) := by exact_mod_cast m.2
  let n := startRow c + (y:ℤ)
  have a : -16 ≤ (u.offset n k:ℝ) := by exact_mod_cast (u.offset_range n k).1
  have b : (u.offset n k:ℝ) ≤ 25 := by exact_mod_cast (u.offset_range n k).2
  have d : 0 ≤ (height k:ℝ) := by exact_mod_cast (height_range k).1
  have e : (height k:ℝ) ≤ 12 := by exact_mod_cast (height_range k).2
  have rx : (kindR k:ℝ) ≤ 3 := radius_le (size_bounds k).2.2.2.2.2.2
  obtain ⟨p,q⟩ := rows_start c
  obtain ⟨j,l⟩ := u.cols_start c n
  intro z hz
  have f := point_bounds hz
  dsimp only [place,disk,X,Y] at f
  push_cast at f
  change c.re ≤ _ ∧ _ ≤ c.re+L ∧ c.im ≤ _ ∧ _ ≤ c.im+L
  have px := Nat.cast_nonneg (α:=ℝ) x
  have py := Nat.cast_nonneg (α:=ℝ) y
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

lemma lower_coverage (hl : 120*(r:ℝ)+20 ≤ L) :
    weight (u.block c r) ≤ volume.real (square c L ∩ covered u.pattern) := by
  let f := fun d => ball (center d) d.r
  have hsub : (⋃ d ∈ u.block c r, f d) ⊆ square c L ∩ covered u.pattern := by
    intro z hz
    obtain ⟨a,t,m⟩ := Set.mem_iUnion₂.mp hz
    have h : z ∈ diskSet a := ball_subset_closedBall m
    exact ⟨u.inside_square c t hl h,Set.mem_iUnion₂.mpr ⟨a,u.inside_pattern c t,h⟩⟩
  have h : Set.PairwiseDisjoint (↑(u.block c r)) f := fun _ ha _ hb ne =>
    u.packing.disjoint (u.inside_pattern c ha) (u.inside_pattern c hb) ne
  have e := measureReal_biUnion_finset (μ := volume) h
    (fun _ _ => measurableSet_ball) (fun _ _ => measure_ball_lt_top.ne)
  have q : 0 ≤ L := le_trans (by positivity) hl
  have fin := measure_ne_top_of_subset (μ := volume)
    ((Set.inter_subset_left (t := covered u.pattern)).trans (square_subset c q)) measure_closedBall_lt_top.ne
  refine le_trans (le_of_eq ?_) (measureReal_mono hsub fin)
  rw [e,weight,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun d hd =>
    (ball_area d (u.packing.size d (u.inside_pattern c hd))).symm)

def larger := (⟨c.re-20,c.im-20⟩ : ℂ)
lemma includes (hl : L+24 ≤ 120*(r:ℝ)) :
    square c L ∩ covered u.pattern ⊆ ⋃ d ∈ u.block (larger c) r, diskSet d := by
  rintro z ⟨⟨x,X',y,Y'⟩,hz⟩
  obtain ⟨d,⟨m,n,k,rfl⟩,h⟩ := Set.mem_iUnion₂.mp hz
  have r0 : (kindR k:ℝ) ≤ 3 := radius_le (size_bounds k).2.2.2.2.2.2
  have a : -16 ≤ (u.offset n k:ℝ) := by exact_mod_cast (u.offset_range n k).1
  have b : (u.offset n k:ℝ) ≤ 25 := by exact_mod_cast (u.offset_range n k).2
  have d0 : 0 ≤ (height k:ℝ) := by exact_mod_cast (height_range k).1
  have e : (height k:ℝ) ≤ 12 := by exact_mod_cast (height_range k).2
  have v := point_bounds h
  dsimp only [disk,X,Y] at v
  push_cast at v
  have p := (rows_start (larger c)).1
  have q := (u.cols_start (larger c) n).1
  simp only [larger] at p q
  have gc : u.startCol (larger c) n ≤ m := by
    apply Int.ceil_le.mpr
    dsimp only [larger]; linarith
  have gr : startRow (larger c) ≤ n := by
    apply Int.ceil_le.mpr
    dsimp only [larger]; linarith
  have hc : m-u.startCol (larger c) n < 12*(r:ℤ) := by
    have b : (m:ℝ)-u.startCol (larger c) n < 12*(r:ℝ) := by dsimp [larger]; linarith
    exact_mod_cast b
  have hr : n-startRow (larger c) < 25*(r:ℤ) := by
    have b : (n:ℝ)-startRow (larger c) < 25*(r:ℝ) := by dsimp [larger]; linarith
    exact_mod_cast b
  refine Set.mem_iUnion₂.mpr ⟨_,?_,h⟩
  refine mem_image.mpr ⟨(((m-u.startCol (larger c) n).toNat,(n-startRow (larger c)).toNat),k),?_,?_⟩
  · simp only [grid,mem_product,mem_range,mem_univ,and_true]
    omega
  · simp only [place,Int.toNat_of_nonneg (sub_nonneg.mpr gr),Int.toNat_of_nonneg (sub_nonneg.mpr gc),
      add_sub_cancel]

lemma upper_coverage (hl : L+24 ≤ 120*(r:ℝ)) :
    volume.real (square c L ∩ covered u.pattern) ≤ weight (u.block (larger c) r) := by
  calc
    _ ≤ volume.real (⋃ d ∈ u.block (larger c) r, diskSet d) := by
      refine measureReal_mono (u.includes c hl) ?_
      exact measure_biUnion_ne_top (f := diskSet) (u.block (larger c) r).finite_toSet
        (fun _ _ => measure_closedBall_lt_top.ne)
    _ ≤ ∑ d ∈ u.block (larger c) r, volume.real (diskSet d) := measureReal_biUnion_finset_le _ _
    _ = _ := by
      rw [weight,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun d hd =>
        disk_area d (u.packing.size d (u.inside_pattern (larger c) hd)))

theorem lower (hl : 140 ≤ L) :
    optimum*(L-140)^2 ≤ volume.real (square c L ∩ covered u.pattern) := by
  let n := ⌊(L-20)/120⌋₊
  have low : L-140 ≤ 120*(n:ℝ) := by unfold n; linarith [Nat.lt_floor_add_one ((L-20)/120)]
  have high : 120*(n:ℝ)+20 ≤ L := by
    unfold n; linarith [Nat.floor_le (show 0 ≤ (L-20)/120 by linarith)]
  have g := u.lower_coverage c high
  rw [block_weight] at g
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) low 2)
    (by unfold optimum; positivity)) g

theorem upper (hl : 0 ≤ L) :
    volume.real (square c L ∩ covered u.pattern) ≤ optimum*(L+144)^2 := by
  let n := ⌊(L+24)/120⌋₊+1
  have low : L+24 ≤ 120*(n:ℝ) := by
    unfold n; push_cast; linarith [Nat.lt_floor_add_one ((L+24)/120)]
  have high : 120*(n:ℝ) ≤ L+144 := by
    unfold n; push_cast; linarith [Nat.floor_le (show 0 ≤ (L+24)/120 by positivity)]
  have g := u.upper_coverage c low
  rw [block_weight] at g
  exact g.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) high 2)
    (by unfold optimum; positivity))

theorem tendsto (loc : ℝ → ℂ) :
    Tendsto (fun L => fraction u.pattern (loc L) L) atTop (𝓝 (7*π/24)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (limit_shift (-140)) (limit_shift 144) ?_ ?_
  · filter_upwards [eventually_ge_atTop (140:ℝ)] with l hl
    simpa only [fraction,sub_eq_add_neg] using
      div_le_div_of_nonneg_right (u.lower (loc l) hl) (sq_nonneg l)
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with l hl
    exact div_le_div_of_nonneg_right (u.upper (loc l) hl) (sq_nonneg l)

theorem exact_density : density u.pattern = 7*π/24 := (u.tendsto (fun _ => 0)).limsup_eq
end Disk123.Rows
