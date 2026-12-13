import Disk123.Patterns.Uniform
import Certified.Binary

/-!
The lower endpoint for the pair {1,3} in the article. The equilateral
lattice has spacing a = 1 + 3√5. We use scaled coordinates (2x, 2√3 y).
In these coordinates the periods are (2a,0) and (a,3a), and the three
small centers in the upper triangle are (a,a-4), (a-2,a+2), (a+2,a+2).
Their negatives give the other three small disks in a lattice cell.
-/
namespace BinaryExample
open Disk123 Real MeasureTheory Metric Filter Topology
open scoped Classical
noncomputable section

def a := 1 + 3*√5
def H := 3*a/(2*√3)
def rate := 30*π/(√3*a^2)

lemma anum : 7 ≤ a ∧ a ≤ 8 ∧ a^2 = 2*a+44 := by
  have h := sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have p := sqrt_nonneg (5:ℝ)
  unfold a
  refine ⟨?_,?_,?_⟩ <;> nlinarith

lemma hnum : 5 ≤ H ∧ H ≤ 8 := by
  have s := sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have t := sqrt_nonneg (3:ℝ)
  have u : 3/2 ≤ √(3:ℝ) := by nlinarith
  have v : √(3:ℝ) ≤ 2 := by nlinarith
  rw [H,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith [anum.1,anum.2.1]

abbrev K := Fin 7
def R (i : K) : ℤ := if i=0 then 3 else 1
def U (i : K) : ℤ := if i=0 then 0 else if i.val≤3 then 1 else -1
def V (i : K) : ℤ := if i=2 ∨ i=6 then -2 else if i=3 ∨ i=5 then 2 else 0
def W (i : K) : ℤ := if i=1 then -4 else if i=4 then 4 else 2*U i

def X (i : K) := (U i:ℝ)*a + V i
def Y (i : K) := (U i:ℝ)*a + W i
def disk (m n : ℤ) (i : K) : Disk :=
  ⟨((2*m+n:ℤ)*a + X i)/2, (3*(n:ℝ)*a + Y i)/(2*√3), R i⟩
def P := {d : Disk | ∃ m n i, disk m n i = d}

lemma ranges (i : K) : -10 ≤ X i ∧ X i ≤ 10 ∧ -10 ≤ Y i ∧ Y i ≤ 10 ∧
    1 ≤ (R i:ℝ) ∧ (R i:ℝ) ≤ 3 ∧ ((R i:ℝ) = 1 ∨ (R i:ℝ) = 3) := by
  fin_cases i <;> norm_num [X,Y,U,V,W,R] <;>
    repeat' first | constructor | linarith [anum.1,anum.2.1]

/-- Replace a² by 2a+44 in twelve times the squared separation margin. -/
def margin (p q v w r s : ℤ) :=
  let t := 3*p^2+v^2
  (2*t+6*p*q+2*v*w)*s + (44*t+3*q^2+w^2-12*r^2)

def interval (p q v w r : ℤ) : Prop :=
  0 ≤ margin p q v w r 7 ∧ 0 ≤ margin p q v w r 8

instance (p q v w r : ℤ) : Decidable (interval p q v w r) := by
  unfold interval
  infer_instance

lemma margin_ok {p q v w r : ℤ} (h : interval p q v w r) :
    12*(r:ℝ)^2 ≤ 3*((p:ℝ)*a+q)^2 + ((v:ℝ)*a+w)^2 := by
  have e (s : ℤ) : (margin p q v w r s:ℝ) =
      (2*(3*(p:ℝ)^2+v^2)+6*p*q+2*v*w)*s +
      (44*(3*(p:ℝ)^2+v^2)+3*q^2+w^2-12*r^2) := by
    unfold margin
    push_cast
    rfl
  have l := Int.cast_nonneg (R:=ℝ) h.1
  have u := Int.cast_nonneg (R:=ℝ) h.2
  rw [e] at l u
  push_cast at l u
  have mix := add_nonneg (mul_nonneg (sub_nonneg.mpr anum.2.1) l)
    (mul_nonneg (sub_nonneg.mpr anum.1) u)
  linarith only [mix,congrArg ((3*(p:ℝ)^2+v^2)*·) anum.2.2]

def check (m n : ℤ) (i j : K) :=
  m=0 ∧ n=0 ∧ i=j ∨
  interval (2*m+n+U i-U j) (V i-V j) (3*n+U i-U j) (W i-W j) (R i+R j)

instance (m n : ℤ) (i j : K) : Decidable (check m n i j) := by
  unfold check
  infer_instance

set_option maxHeartbeats 0 in
lemma neighbors : ∀ x : Fin 5, ∀ y : Fin 3, ∀ i j : K, check (x.val-2) (y.val-1) i j := by
  decide +kernel

lemma local_check {m n : ℤ} {i j : K} (hm : -2 ≤ m ∧ m ≤ 2) (hn : -1 ≤ n ∧ n ≤ 1)
    (ne : ¬(m = 0 ∧ n = 0 ∧ i=j)) :
    12 * ((R i:ℝ)+R j)^2 ≤
      3*(((2*m+n:ℤ):ℝ)*a+X i-X j)^2 + (3*(n:ℝ)*a+Y i-Y j)^2 := by
  let x : Fin 5 := ⟨(m+2).toNat,by omega⟩
  let y : Fin 3 := ⟨(n+1).toNat,by omega⟩
  have c := neighbors x y i j
  rw [show (x.val:ℤ)-2=m by dsimp [x]; omega,show (y.val:ℤ)-1=n by dsimp [y]; omega] at c
  have h := margin_ok (c.resolve_left ne)
  unfold X Y
  push_cast at h ⊢
  linarith only [h]


lemma scaled (m n : ℤ) (i j : K) (ne : ¬(m = 0 ∧ n = 0 ∧ i=j)) :
    12 * ((R i:ℝ)+R j)^2 ≤
      3*(((2*m+n:ℤ):ℝ)*a+X i-X j)^2 + (3*(n:ℝ)*a+Y i-Y j)^2 := by
  obtain ⟨x,X',y,Y',r,r',_⟩ := ranges i
  obtain ⟨z,Z,w,W',s,s',_⟩ := ranges j
  have d : 12 * ((R i:ℝ)+R j)^2 ≤ 432 := by
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ (R i:ℝ)+R j)
      (by linarith : (R i:ℝ)+R j ≤ 6) 2]
  have pos : 0 ≤ a := by linarith [anum.1]
  by_cases hn : -1 ≤ n ∧ n ≤ 1
  · by_cases hm : -2 ≤ m ∧ m ≤ 2
    · exact local_check hm hn ne
    let p := 2*m+n
    have st : 15 ≤ |(p:ℝ)*a+X i-X j| := by
      rcases (show 5 ≤ p ∨ p ≤ -5 by dsimp [p]; omega) with t | t
      · apply le_trans _ (le_abs_self _)
        have u : (5:ℝ) ≤ p := by exact_mod_cast t
        linarith only [x,Z,anum.1,mul_le_mul_of_nonneg_right u pos]
      · apply le_trans _ (neg_le_abs _)
        have u : (p:ℝ) ≤ -5 := by exact_mod_cast t
        linarith only [X',z,anum.1,mul_le_mul_of_nonneg_right u pos]
    have q := pow_le_pow_left₀ (by norm_num) st 2
    rw [sq_abs] at q
    dsimp [p] at q
    linarith only [d,q,sq_nonneg (3*(n:ℝ)*a+Y i-Y j)]
  · have st : 22 ≤ |3*(n:ℝ)*a+Y i-Y j| := by
      rcases (show 2 ≤ n ∨ n ≤ -2 by omega) with t | t
      · apply le_trans _ (le_abs_self _)
        have u : (2:ℝ) ≤ n := by exact_mod_cast t
        linarith only [y,W',anum.1,mul_le_mul_of_nonneg_right u pos]
      · apply le_trans _ (neg_le_abs _)
        have u : (n:ℝ) ≤ -2 := by exact_mod_cast t
        linarith only [Y',w,anum.1,mul_le_mul_of_nonneg_right u pos]
    have q := pow_le_pow_left₀ (by norm_num) st 2
    rw [sq_abs] at q
    linarith only [d,q,sq_nonneg (((2*m+n:ℤ):ℝ)*a+X i-X j)]

lemma apart {m n p q : ℤ} {i j : K} (ne : ¬ (m=p ∧ n=q ∧ i=j)) :
    ((R i:ℝ)+R j)^2 ≤ distSq (disk m n i) (disk p q j) 0 0 := by
  let x := (((2*(m-p)+(n-q):ℤ):ℝ)*a+X i-X j)
  let y := 3*((n-q:ℤ):ℝ)*a+Y i-Y j
  have e : 12*distSq (disk m n i) (disk p q j) 0 0 = 3*x^2+y^2 := by
    unfold distSq x y disk
    dsimp
    push_cast
    simp only [← sub_div,add_zero,div_pow,mul_pow,sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    ring
  have s := scaled (m-p) (n-q) i j (by simpa [sub_eq_zero] using ne)
  linarith only [s,e]

theorem packing : IsPacking P := by
  constructor
  · rintro _ ⟨m,n,i,rfl⟩
    rcases (ranges i).2.2.2.2.2.2 with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  rintro _ ⟨m,n,i,rfl⟩ _ ⟨p,q,j,rfl⟩ ne
  exact apart (by rintro ⟨rfl,rfl,rfl⟩; exact ne rfl)

lemma step (p q : ℤ) : Carries P (((2*p+q:ℤ):ℝ)*a/2,(q:ℝ)*H) := by
  rintro _ ⟨m,n,i,rfl⟩
  refine ⟨m+p,n+q,i,?_⟩
  simp only [slide,disk,H,Disk.mk.injEq]
  push_cast
  exact ⟨by ring,by ring,trivial⟩

lemma periods : (areas P).Nonempty := by
  have x : Translation P (a,0) := by
    constructor
    · simpa using step 1 0
    · simpa [neg_div] using step (-1) 0
  have y : Translation P (a/2,H) := by
    constructor
    · simpa using step 0 1
    · simpa [neg_div] using step 0 (-1)
  have p : 0 < a := by linarith [anum.1]
  have q : 0 < H := by linarith [hnum.1]
  exact ⟨a*H,mul_pos p q,_,_,x,y,by simp [det2,abs_of_pos (mul_pos p q)]⟩


/-- Remove the integral horizontal shift so the same bounds work on every row. -/
def put (m n : ℤ) (i : K) := disk (m-n/2) n i

lemma put_bounds {m n : ℤ} {i : K} {z : ℂ} (hz : z ∈ diskSet (put m n i)) :
    (m:ℝ)*a-12 ≤ z.re ∧ z.re ≤ (m:ℝ)*a+12 ∧
    (n:ℝ)*H-12 ≤ z.im ∧ z.im ≤ (n:ℝ)*H+12 := by
  have p : 0 < a := by linarith [anum.1]
  have l : 2*(m:ℝ) ≤ ((2*(m-n/2)+n:ℤ):ℝ) := by
    exact_mod_cast (show 2*m ≤ 2*(m-n/2)+n by omega)
  have u : ((2*(m-n/2)+n:ℤ):ℝ) ≤ 2*(m:ℝ)+1 := by
    exact_mod_cast (show 2*(m-n/2)+n ≤ 2*m+1 by omega)
  obtain ⟨x,X',y,Y',_,r,_⟩ := ranges i
  have q := mul_le_mul_of_nonneg_right l p.le
  have t := mul_le_mul_of_nonneg_right u p.le
  have v : 1 ≤ √(3:ℝ) := by
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),sqrt_nonneg (3:ℝ)]
  have w : -5 ≤ Y i/(2*√3) ∧ Y i/(2*√3) ≤ 5 := by
    rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    constructor <;> linarith
  have o : (put m n i).y = (n:ℝ)*H + Y i/(2*√3) := by
    simp only [put,disk,H]
    ring
  have b := point_bounds hz
  rw [o] at b
  dsimp only [put,disk] at b
  refine ⟨?_,?_,?_,?_⟩ <;> linarith [anum.2.1]

open Finset
abbrev Slot := (ℕ × ℕ) × K
def atSlot (d : ℤ) (j : Slot) := put (d+j.1.1) (d+j.1.2) j.2
def block (d : ℤ) (x y : ℕ) : Finset Disk :=
  ((range x ×ˢ range y) ×ˢ (univ : Finset K)).image (atSlot d)

lemma slot_inj (d : ℤ) : Function.Injective (atSlot d) := by
  rintro ⟨⟨m,n⟩,i⟩ ⟨⟨p,q⟩,j⟩ h
  dsimp only [atSlot,put] at h
  have eq : d+(m:ℤ)-(d+n)/2 = d+(p:ℤ)-(d+q)/2 ∧ d+(n:ℤ)=d+q ∧ i=j := by
    by_contra ne
    have b := apart ne
    rw [h] at b
    simp only [distSq,sub_self,add_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true] at b
    nlinarith [(ranges i).2.2.2.2.1,(ranges j).2.2.2.2.1]
  rw [show n=q by omega,show m=p by omega,eq.2.2]

lemma block_area (d : ℤ) (x y : ℕ) :
    volume.real (⋃ b ∈ block d x y, diskSet b) = 15*π*x*y := by
  have mem (b) (h : b ∈ block d x y) : b ∈ P := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact ⟨_,_,_,rfl⟩
  have sum : (∑ i : K, (R i : ℝ)^2) = 15 := by
    norm_num [K,Fin.sum_univ_succ,R]
  rw [measureReal_biUnion_finset₀ (fun b hb c hc ne =>
    packing.ae_disjoint (mem _ hb) (mem _ hc) ne)
    (fun _ _ => measurableSet_closedBall.nullMeasurableSet)
    (fun _ _ => measure_closedBall_lt_top.ne)]
  calc
    _ = ∑ b ∈ block d x y, π*b.r^2 :=
      sum_congr rfl fun b hb => disk_area _ (packing.size _ (mem b hb))
    _ = _ := by
      rw [← mul_sum,block,sum_image (slot_inj d).injOn, sum_product]
      simp only [atSlot,put,disk,sum,sum_const,card_product,card_range,nsmul_eq_mul]
      push_cast
      ring


variable {L b : ℝ}

lemma inside_slot (h : 5 ≤ b) (k : b ≤ 8) {m : ℕ} (t : m < ⌊(L-40)/b⌋₊)
    (z : ℝ) (low : ((3+(m:ℤ):ℤ):ℝ)*b-12 ≤ z)
    (high : z ≤ ((3+(m:ℤ):ℤ):ℝ)*b+12) : 0 ≤ z ∧ z ≤ L := by
  have q : (m:ℝ) < (L-40)/b := (Nat.cast_lt.mpr t).trans_le (Nat.floor_le (by
    by_contra! e
    rw [Nat.floor_of_nonpos e.le] at t
    omega))
  have t' := (lt_div_iff₀ (by linarith : 0 < b)).mp q
  push_cast at low high
  constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (by linarith : 0 ≤ b)]

lemma contains_slot (h : 5 ≤ b) (k : b ≤ 8) {m : ℤ} {z : ℝ} (lz : 0 ≤ z) (uz : z ≤ L)
    (low : (m:ℝ)*b-12 ≤ z) (high : z ≤ (m:ℝ)*b+12) :
    -3 ≤ m ∧ (m+3).toNat < ⌊(L+50)/b⌋₊ := by
  have p : 0 < b := by linarith
  have g : -3 ≤ m := by
    by_contra! v
    have u : (m:ℝ) ≤ -4 := by exact_mod_cast (show m ≤ -4 by omega)
    linarith [mul_le_mul_of_nonneg_right u p.le]
  refine ⟨g,?_⟩
  apply Nat.le_floor
  rw [le_div_iff₀ p]
  rw [Nat.cast_succ, ← Int.cast_natCast,Int.toNat_of_nonneg (show 0 ≤ m+3 by omega)]
  push_cast
  linarith

lemma lower (l : 50 ≤ L) :
    15*π*(⌊(L-40)/a⌋₊:ℝ)*⌊(L-40)/H⌋₊ ≤ volume.real (square 0 L ∩ covered P) := by
  rw [← block_area 3]
  refine measureReal_mono ?_ (measure_ne_top_of_subset (Set.inter_subset_left.trans
    (square_subset 0 (by linarith : 0 ≤ L))) measure_closedBall_lt_top.ne)
  intro z hz
  obtain ⟨d,h,t⟩ := Set.mem_iUnion₂.mp hz
  obtain ⟨⟨⟨x,y⟩,i⟩,m,rfl⟩ := mem_image.mp h
  simp only [mem_product,mem_range,mem_univ,and_true] at m
  obtain ⟨x₁,x₂,y₁,y₂⟩ := put_bounds (m := 3+x) (n := 3+y) (i:=i) t
  obtain ⟨a₁,a₂⟩ := inside_slot (by linarith [anum.1]) anum.2.1 m.1 z.re x₁ x₂
  obtain ⟨b₁,b₂⟩ := inside_slot hnum.1 hnum.2 m.2 z.im y₁ y₂
  refine ⟨?_,Set.mem_iUnion₂.mpr ⟨_,⟨_,_,_,rfl⟩,t⟩⟩
  simpa [square] using (show 0 ≤ z.re ∧ z.re ≤ L ∧ 0 ≤ z.im ∧ z.im ≤ L from ⟨a₁,a₂,b₁,b₂⟩)

lemma upper (L : ℝ) :
    volume.real (square 0 L ∩ covered P) ≤ 15*π*(⌊(L+50)/a⌋₊:ℝ)*⌊(L+50)/H⌋₊ := by
  rw [← block_area (-3)]
  refine measureReal_mono ?_ (measure_biUnion_ne_top (f:=diskSet)
    (Finset.finite_toSet _) (fun _ _ => measure_closedBall_lt_top.ne))
  rintro z ⟨hz,t⟩
  simp only [square,Set.mem_ofPred_eq,Complex.zero_re,Complex.zero_im,zero_add] at hz
  obtain ⟨_,⟨m,n,i,rfl⟩,v⟩ := Set.mem_iUnion₂.mp t
  let p := m+n/2
  have e : put p n i = disk m n i := by simp [put,p]
  rw [← e] at v
  obtain ⟨x,X',y,Y'⟩ := put_bounds v
  obtain ⟨g,k⟩ := contains_slot (by linarith [anum.1]) anum.2.1 hz.1 hz.2.1 x X'
  obtain ⟨j,w⟩ := contains_slot hnum.1 hnum.2 hz.2.2.1 hz.2.2.2 y Y'
  refine Set.mem_iUnion₂.mpr ⟨_,mem_image.mpr
    ⟨(((p+3).toNat,(n+3).toNat),i),?_,?_⟩,v⟩
  · exact mem_product.mpr ⟨mem_product.mpr ⟨mem_range.mpr k,mem_range.mpr w⟩,mem_univ _⟩
  · simp only [atSlot,Int.toNat_of_nonneg (show 0 ≤ p+3 by omega),
      Int.toNat_of_nonneg (show 0 ≤ n+3 by omega)]
    congr 1 <;> omega

lemma floor_le (h : 5 ≤ b) (l : 50 ≤ L) :
    (⌊(L+50)/b⌋₊:ℝ) ≤ (L+50)/b :=
  Nat.floor_le (div_nonneg (by linarith) (by linarith))

lemma le_floor (h : 5 ≤ b) (k : b ≤ 8) (L : ℝ) :
    (L-50)/b ≤ (⌊(L-40)/b⌋₊:ℝ) := by
  have p : 0 < b := by linarith
  have t := (div_lt_iff₀ p).mp (Nat.lt_floor_add_one ((L-40)/b))
  rw [div_le_iff₀ p]
  linarith

lemma rate_eq (t : ℝ) : rate * t^2 = 15*π*(t/a)*(t/H) := by
  have p : 0 < a := by linarith [anum.1]
  unfold rate H
  field_simp
  ring_nf
  nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]


lemma squeeze (l : 50 ≤ L) :
    rate*(L-50)^2 ≤ volume.real (square 0 L ∩ covered P) ∧
    volume.real (square 0 L ∩ covered P) ≤ rate*(L+50)^2 := by
  rw [rate_eq, rate_eq]
  have q : 5 ≤ a := by linarith [anum.1]
  have p : 0 ≤ (L-50)/H := div_nonneg (by linarith) (by linarith [hnum.1])
  have w : 0 ≤ (L-50)/a := div_nonneg (by linarith) (by linarith)
  have b : 0 ≤ (L+50)/a := div_nonneg (by linarith) (by linarith)
  constructor
  · exact (mul_le_mul (mul_le_mul_of_nonneg_left (le_floor q anum.2.1 L) (by positivity))
      (le_floor hnum.1 hnum.2 L) p (by positivity)).trans (lower l)
  · exact (upper L).trans (mul_le_mul (mul_le_mul_of_nonneg_left (floor_le q l)
      (by positivity)) (floor_le hnum.1 l) (by positivity) (by positivity))

lemma tendsto_side (b : ℝ) :
    Tendsto (fun L : ℝ => rate * (L+b)^2 / L^2) atTop (𝓝 rate) := by
  have h : Tendsto (fun L : ℝ => 1+b/L) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add
      ((tendsto_const_nhds (x:=b)).div_atTop tendsto_id)
  have v := (h.pow 2).const_mul rate
  rw [one_pow,mul_one] at v
  refine v.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L l
  field_simp

theorem exact_density : density P = rate := by
  have t : Tendsto (fraction P 0) atTop (𝓝 rate) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_side (-50)) (tendsto_side 50)
    · filter_upwards [eventually_ge_atTop (50:ℝ)] with L l
      simpa only [fraction,sub_eq_add_neg] using
        div_le_div_of_nonneg_right (squeeze l).1 (sq_nonneg L)
    · filter_upwards [eventually_ge_atTop (50:ℝ)] with L l
      exact div_le_div_of_nonneg_right (squeeze l).2 (sq_nonneg L)
  exact t.limsup_eq

/-- The same packing attains the lower endpoint in both moving window shapes. -/
theorem construction :
    ∃ Q : Set Disk, IsPacking Q ∧ Disk.r '' Q = ({1,3} : Set ℝ) ∧ (areas Q).Nonempty ∧
    ∀ c : ℝ → ℂ,
      Tendsto (fun L => fraction Q (c L) L) atTop (𝓝 (30*π/(√3*(1+3*√5)^2))) ∧
      Tendsto (fun L => roundFraction Q (c L) L) atTop (𝓝 (30*π/(√3*(1+3*√5)^2))) := by
  refine ⟨P,packing,?_,periods,?_⟩
  · ext r
    constructor
    · rintro ⟨_,⟨m,n,i,rfl⟩,rfl⟩
      exact (ranges i).2.2.2.2.2.2
    · rintro (h|h)
      · exact ⟨_,⟨0,0,1,rfl⟩,by change r = 1 at h; norm_num [disk,R,h]⟩
      · exact ⟨_,⟨0,0,0,rfl⟩,by change r = 3 at h; norm_num [disk,R,h]⟩
  · intro c
    have l := PeriodLimit.squares packing periods c
    have r := PeriodLimit.balls packing periods c
    rw [exact_density] at l r
    exact ⟨l,r⟩

theorem strict_interval : rate < Certified.ceiling13 ∧ Certified.ceiling13 < optimum := by
  refine ⟨?_,Certified.ceiling13_lt⟩
  have e : a^2 = 2*a+44 := anum.2.2
  have l : 7707/1000 ≤ a := by
    nlinarith [anum.1]
  have s : 1732/1000 ≤ √(3:ℝ) := by
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),sqrt_nonneg (3:ℝ)]
  have d : 1029/10 ≤ √3 * a^2 := by
    nlinarith [mul_le_mul s (show 59414/1000 ≤ a^2 by linarith) (by norm_num) (by positivity)]
  have t : 0 < a := by linarith
  unfold rate Certified.ceiling13 optimum
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left d (sq_nonneg π),pi_pos,
    mul_le_mul_of_nonneg_right Real.pi_gt_d2.le pi_pos.le]

#print axioms construction
#print axioms strict_interval
end
end BinaryExample
