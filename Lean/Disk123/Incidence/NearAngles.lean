import Disk123.Fans.Allocation

/-!
Small-gap upper bound, independent of both external certificates.
These rational angle intervals will be used at centers of radius 1 and 2.
-/
noncomputable section
open Real Set
namespace Disk123.Near

def δ : ℝ := 1 / 1000
def short (a : ℝ) := a ∈ Icc (0:ℝ) δ

lemma short.range {a : ℝ} (h : short a) : a ∈ Ico (0:ℝ) 2 :=
  ⟨h.1,h.2.trans_lt (by norm_num [δ])⟩

variable {x y z u v w : ℝ}

def cosineLo (x y z : ℝ) := (x^2+z^2-(y+δ)^2)/(2*x*z)

def cosineHi (x y z : ℝ) :=
  cosine x y z + (2*(1-cosine x y z)*(x+z)*δ+4*δ^2)/(2*x*z)

lemma lower_cos (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (c₁ : 0 ≤ x-cosineLo x y z*z) (c₂ : 0 ≤ z-cosineLo x y z*x)
    (c₃ : cosineLo x y z ≤ 1) (a : short u) (b : short v) (c : short w) :
    cosineLo x y z ≤ cosine (x+u) (y+v) (z+w) := by
  have hu := a.1
  have hv := b.1
  have hw := c.1
  have e : cosineLo x y z * (2*x*z) = x^2+z^2-(y+δ)^2 := by
    unfold cosineLo
    field_simp
  have e' : (y+v)^2 ≤ (y+δ)^2 := pow_le_pow_left₀ (by positivity) (by linarith [b.2]) 2
  unfold cosine
  rw [le_div_iff₀ (by positivity)]
  linarith only [e,e',mul_nonneg c₁ hu,mul_nonneg c₂ hw,sq_nonneg (u-w),
    mul_nonneg (sub_nonneg.mpr c₃) (mul_nonneg hu hw)]

lemma upper_cos (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (c₁ : 0 ≤ x-cosine x y z*z) (c₂ : 0 ≤ z-cosine x y z*x)
    (c₃ : -1 ≤ cosine x y z) (c₄ : cosine x y z ≤ 1)
    (a : short u) (b : short v) (c : short w) :
    cosine (x+u) (y+v) (z+w) ≤ cosineHi x y z := by
  have hu := a.1
  have hv := b.1
  have hw := c.1
  have hd : 0 ≤ δ := by norm_num [δ]
  let q := cosine x y z
  let r := (2*(1-q)*(x+z)*δ+4*δ^2)/(2*x*z)
  have e : q*(2*x*z) = x^2+z^2-y^2 := by unfold q cosine; field_simp
  have e' : r*(2*x*z) = 2*(1-q)*(x+z)*δ+4*δ^2 := by unfold r; field_simp
  have hq : 0 ≤ 1-q := sub_nonneg.mpr c₄
  have hq' : 0 ≤ 1+q := by unfold q; linarith only [c₃]
  have hr : 0 ≤ r := by unfold r; positivity
  have h1 : (x-q*z)*u ≤ (x-q*z)*δ := mul_le_mul_of_nonneg_left a.2 c₁
  have h2 : (z-q*x)*w ≤ (z-q*x)*δ := mul_le_mul_of_nonneg_left c.2 c₂
  have h3 : (u+w)^2 ≤ (2*δ)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [a.2,c.2]) 2
  have h4 : y^2 ≤ (y+v)^2 := by gcongr; linarith
  have h5 : r*(2*x*z) ≤ r*(2*(x+u)*(z+w)) := by gcongr <;> linarith
  change ((x+u)^2+(z+w)^2-(y+v)^2)/(2*(x+u)*(z+w)) ≤ q+r
  rw [div_le_iff₀ (by positivity)]
  linarith only [e,e',h1,h2,h3,h4,h5,mul_nonneg hq' (mul_nonneg hu hw)]

/-- Bounds in units of 1/20000 radian. -/
def low (i j k : ℝ) :=
  if i = 1 then pairRow (j*k) 20932 24607 26350 29177 31404 33911
  else pairRow (j*k) 13588 16816 18540 20938 23179 25734

def high (i j k : ℝ) :=
  if i = 1 then pairRow (j*k) 20956 24630 26373 29199 31425 33931
  else pairRow (j*k) 13601 16829 18553 20950 23192 25746

def Band (i j k : ℝ) : Prop :=
  ∀ u v w : ℝ, short u → short v → short w →
    20000 * ang (i+j+u) (j+k+v) (i+k+w) ∈ Icc (low i j k) (high i j k)

lemma Band.rev {i j k : ℝ} (h : Band i j k) : Band i k j := by
  intro u v w a b c
  rw [ang_rev,add_comm k j]
  simpa only [low,high,mul_comm k j] using h w v u c b a

lemma band_intro {i j k : ℝ}
    (hgeom : let x := i+j; let y := j+k; let z := i+k
      0 < x ∧ 0 < y ∧ 0 < z ∧ 0 ≤ x-cosineLo x y z*z ∧ 0 ≤ z-cosineLo x y z*x ∧
      cosineLo x y z ≤ 1 ∧ 0 ≤ x-cosine x y z*z ∧ 0 ≤ z-cosine x y z*x ∧
      -1 ≤ cosine x y z ∧ cosine x y z ≤ 1)
    (hl : low i j k / 20000 ≤ arccos (cosineHi (i+j) (j+k) (i+k)))
    (hu : arccos (cosineLo (i+j) (j+k) (i+k)) ≤ high i j k / 20000) :
    Band i j k := by
  intro u v w a b c
  obtain ⟨hx,hy,hz,r,s,t,e,f,g,h⟩ := hgeom
  have A := hl.trans (arccos_le_arccos (upper_cos hx hy hz e f g h a b c))
  have B := (arccos_le_arccos (lower_cos hx hy hz r s t a b c)).trans hu
  unfold ang
  constructor <;> linarith only [A,B]

local macro "prove_band" : tactic => `(tactic| (
  apply band_intro
  · norm_num [cosineLo,cosine,δ]
  · apply Taylor.lower 3 <;> norm_num [Taylor.C,Nat.factorial,cosineHi,cosine,δ,low,pairRow]
    linarith [pi_gt_d2]
  · apply Taylor.upper 3 <;> norm_num [Taylor.C,Nat.factorial,cosineLo,δ,high,pairRow]
    linarith [pi_gt_d2] ))

lemma band111 : Band 1 1 1 := by prove_band
lemma band112 : Band 1 1 2 := by prove_band
lemma band113 : Band 1 1 3 := by prove_band
lemma band122 : Band 1 2 2 := by prove_band
lemma band123 : Band 1 2 3 := by prove_band
lemma band133 : Band 1 3 3 := by prove_band
lemma band211 : Band 2 1 1 := by prove_band
lemma band212 : Band 2 1 2 := by prove_band
lemma band213 : Band 2 1 3 := by prove_band
lemma band222 : Band 2 2 2 := by prove_band
lemma band223 : Band 2 2 3 := by prove_band
lemma band233 : Band 2 3 3 := by prove_band

theorem bands {i j k : ℝ} (hi : i = 1 ∨ i = 2) (hj : radius j) (hk : radius k) :
    Band i j k := by
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> rcases hk with rfl|rfl|rfl
  · exact band111
  · exact band112
  · exact band113
  · exact band112.rev
  · exact band122
  · exact band123
  · exact band113.rev
  · exact band123.rev
  · exact band133
  · exact band211
  · exact band212
  · exact band213
  · exact band212.rev
  · exact band222
  · exact band223
  · exact band213.rev
  · exact band223.rev
  · exact band233

end Disk123.Near
