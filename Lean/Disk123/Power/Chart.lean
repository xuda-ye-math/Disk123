import Disk123.Power.Coordinates

/-!
Periodic displacements. Every vector of norm less than 20 has at most one
lift between a given ordered pair of sites. We only reduce modulo periods
in this file and in the final area argument.
-/
noncomputable section
open Real Set
namespace Disk123.Power

def shift (L : ℝ) (m n : ℤ) : Point := ((m:ℝ)*L,(n:ℝ)*L)
def congr (L : ℝ) (x y : Point) : Prop := ∃ m n : ℤ, x = y + shift L m n

variable {L : ℝ} {x y u v : Point}

lemma congr.refl (L : ℝ) (x : Point) : congr L x x :=
  ⟨0,0,by simp [shift,Prod.mk_zero_zero]⟩

lemma congr.symm (p : congr L x y) : congr L y x := by
  obtain ⟨m,n,rfl⟩ := p
  refine ⟨-m,-n,?_⟩
  ext <;> simp [shift]

lemma congr.add (p : congr L x y) (q : congr L u v) : congr L (x+u) (y+v) := by
  obtain ⟨m,n,rfl⟩ := p
  obtain ⟨a,b,rfl⟩ := q
  refine ⟨m+a,n+b,?_⟩
  ext <;> simp [shift] <;> ring

lemma congr.sub (p : congr L x y) (q : congr L u v) : congr L (x-u) (y-v) := by
  obtain ⟨m,n,rfl⟩ := p
  obtain ⟨a,b,rfl⟩ := q
  refine ⟨m-a,n-b,?_⟩
  ext <;> simp [shift] <;> ring

lemma congr.trans (p : congr L x y) (q : congr L y u) : congr L x u := by
  obtain ⟨m,n,rfl⟩ := p
  obtain ⟨a,b,rfl⟩ := q
  refine ⟨m+a,n+b,?_⟩
  ext <;> simp [shift] <;> ring

def centerCoord (L t : ℝ) := t - (⌊t/L + 1/2⌋:ℤ)*L
def wrap (L : ℝ) (x : Point) : Point := (centerCoord L x.1,centerCoord L x.2)
lemma wrap_congr (L : ℝ) (x : Point) : congr L (wrap L x) x := by
  refine ⟨-⌊x.1/L+1/2⌋,-⌊x.2/L+1/2⌋,?_⟩
  ext <;> simp [wrap,centerCoord,shift] <;> ring

lemma center_eq {x y : ℝ} (p : 40 < L) (n : ℤ) (h : x = y + n*L)
    (s : -20 < x ∧ x < 20) : centerCoord L y = x := by
  have lp : 0 < L := by linarith
  have e : ⌊y/L + 1/2⌋ = -n := by
    rw [Int.floor_eq_iff]
    push_cast
    constructor
    · rw [← sub_le_iff_le_add,(le_div_iff₀ lp)]
      linarith [s.1]
    · rw [← lt_sub_iff_add_lt,(div_lt_iff₀ lp)]
      linarith [s.2]
  unfold centerCoord
  rw [e,Int.cast_neg]
  linarith

theorem wrap_eq (p : 40 < L) (h : congr L x y) (s : Q x < 400) : wrap L y = x := by
  obtain ⟨m,n,e⟩ := h
  have t := coord (a:=20) (by norm_num; exact s) (by norm_num)
  exact point_eq (center_eq p m (congrArg Prod.fst e) t.1)
    (center_eq p n (congrArg Prod.snd e) t.2)

structure Chart (L : ℝ) (V : Type) extends Frame V where
  large : 40 < L
  pos : V → Point
  inbox : ∀ i, (0 ≤ (pos i).1 ∧ (pos i).1 < L) ∧ (0 ≤ (pos i).2 ∧ (pos i).2 < L)
  diff : ∀ i j, d i j = wrap L (pos j-pos i)

namespace Chart
variable {V : Type} (m : Chart L V)
lemma displacement (i j : V) : congr L (m.d i j) (m.pos j - m.pos i) :=
  m.diff i j ▸ wrap_congr _ _

lemma identify (i j : V) (h : congr L x (m.pos j - m.pos i)) (s : Q x < 400) :
    m.d i j = x :=
  (m.diff i j).trans (wrap_eq m.large h s)
end Chart

lemma rem_coord {L : ℝ} (p : 0 < L) (t : ℝ) :
    0 ≤ t - (⌊t/L⌋:ℤ)*L ∧ t - (⌊t/L⌋:ℤ)*L < L := by
  constructor
  · exact sub_nonneg.mpr ((le_div_iff₀ p).mp (Int.floor_le _))
  · have a := (div_lt_iff₀ p).mp (Int.lt_floor_add_one (t/L))
    linarith

def basePoint (a : Disk) : Point := (a.x,a.y)

theorem covered {s : Finset Disk} (h : Saturated L s) (p : 40 < L) (a : Point) :
    ∃ j : s, ∃ w, congr L w (basePoint j) ∧ Q (a-w) < (j.val.r+1)^2 := by
  have g := rem_coord (show 0 < L by linarith) a.1
  have k := rem_coord (show 0 < L by linarith) a.2
  obtain ⟨j,hj,m,n,e⟩ := h _ _ g.1 g.2 k.1 k.2
  let w := basePoint j + shift L (⌊a.1/L⌋-m) (⌊a.2/L⌋-n)
  refine ⟨⟨j,hj⟩,w,⟨_,_,rfl⟩,?_⟩
  simp only [distSq] at e
  simp only [w,basePoint,shift,Q_eq,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,Int.cast_sub]
  linarith only [e]

def chart {s : Finset Disk} (p : 40 < L) (ok : Periodic L s) (full : Saturated L s) : Chart L s where
  r i := i.val.r
  allowed i := (ok.inside i i.property).1
  d i j := wrap L (basePoint j - basePoint i)
  self i := by rw [sub_self]; exact wrap_eq p (congr.refl L 0) (by norm_num)
  rev i j hij := by
    have h := (congr.refl L 0).sub (wrap_congr L (basePoint j - basePoint i))
    rw [zero_sub,zero_sub,neg_sub (basePoint j)] at h
    apply wrap_eq p h
    rw [Q_neg]
    linarith
  path i j k hij hjk := by
    have h := (wrap_congr L (basePoint j - basePoint i)).add (wrap_congr L (basePoint k - basePoint j))
    rw [add_comm (basePoint j - basePoint i),sub_add_sub_cancel] at h
    apply wrap_eq p h
    linarith [Q_add (wrap L (basePoint j - basePoint i)) (wrap L (basePoint k - basePoint j))]
  apart i j ne := by
    obtain ⟨a,b,e⟩ := wrap_congr L (basePoint j-basePoint i)
    rw [e]
    have t := ok.apart j j.property i i.property a b (Or.inl (by
      intro h; exact ne (Subtype.ext h.symm)))
    rw [add_comm i.val.r]
    simpa only [basePoint,shift,Q_eq,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,distSq] using t
  cover i x hx := by
    obtain ⟨j,w,hw,hh⟩ := covered full p (basePoint i + x)
    have h : congr L (w-basePoint i) (basePoint j-basePoint i) :=
      hw.sub (congr.refl _ _)
    have ht : Q (x-(w-basePoint i)) < (j.val.r+1)^2 := by
      rw [show x-(w-basePoint i) = basePoint i + x - w by abel]
      exact hh
    have hr : (j.val.r+1)^2 ≤ 16 := by
      rcases (ok.inside j j.property).1 with h|h|h <;> rw [h] <;> norm_num
    refine ⟨j,?_⟩
    have hq : Q (w-basePoint i) < 400 := by
      have a := Q_add x (-(x-(w-basePoint i)))
      rw [Q_neg,show x + -(x-(w-basePoint i)) = w-basePoint i by abel] at a
      linarith
    rw [wrap_eq p h hq]
    exact ht
  large := p
  pos i := basePoint i
  inbox i :=
    let h := (ok.inside i i.property).2
    ⟨⟨h.1,h.2.1⟩,h.2.2⟩
  diff _ _ := rfl

end Disk123.Power
