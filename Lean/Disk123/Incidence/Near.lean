import Disk123.Incidence.NearCounts
import Disk123.Incidence.NearEnergy
import Disk123.Incidence.Corners

/-!
An upper bound for arbitrary finite closed lists of triangles with gaps at
most 1/1000. It uses no FM construction, edge profiles or neighborhood
certificate. The only assumptions concern the radii, lengths and angle sums.
-/
noncomputable section
open Finset Real
open scoped Classical
namespace Disk123.Near
variable {V E T U : Type} [Fintype T]

def amount (i j k : ℝ) :=
  if i = 1 then pairRow (j*k) 0 0 (-1) 0 0 (-1)
  else if i = 2 then pairRow (j*k) 0 0 X₀ 0 0 (-2*X₀)
  else 0

lemma amount_bound {i j k : ℝ} (hi : radius i) (hj : radius j) (hk : radius k) :
    amount i j k + amount j k i + amount k i j + (1/10000)*other i j k ≤ base i j k := by
  have h := check_allocation hi hj hk
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    rcases hk with rfl|rfl|rfl <;>
    norm_num [amount,allocation,pairRow,other] at h ⊢ <;> linarith only [h]

variable (s : Finset U) (j k : U → ℝ)

def tally (a : ℝ) : ℕ := (s.filter (fun v => j v*k v = a)).card

lemma weighted (h : ∀ v ∈ s, radius (j v) ∧ radius (k v)) (a b c d e f : ℝ) :
    (∑ v ∈ s, pairRow (j v*k v) a b c d e f) =
      a*tally s j k 1 + b*tally s j k 2 + c*tally s j k 3 + d*tally s j k 4 +
      e*tally s j k 6 + f*tally s j k 9 := by
  have aux (y t : ℝ) :
      (∑ v ∈ s, if j v*k v = t then y else 0) = y*tally s j k t := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rfl
  simp only [← aux,← sum_add_distrib]
  apply sum_congr rfl
  intro v hv
  obtain ⟨a',b'⟩ := h v hv
  rcases a' with ha|ha|ha <;> rcases b' with hb|hb|hb <;> norm_num [pairRow,ha,hb]

theorem vertex {i : ℝ} (hi : radius i) (θ : U → ℝ)
    (h : ∀ v ∈ s, radius (j v) ∧ radius (k v))
    (sum : (∑ v ∈ s, θ v) = 2*π)
    (angles : i = 1 ∨ i = 2 → ∀ v ∈ s, 20000 * θ v ∈ Set.Icc (low i (j v) (k v))
      (high i (j v) (k v))) :
    (∑ v ∈ s, amount i (j v) (k v)) = 0 := by
  rcases hi with hi|hi
  · subst i
    have l := sum_le_sum (s:=s) (fun v hv => (angles (.inl rfl) v hv).1)
    have u := sum_le_sum (s:=s) (fun v hv => (angles (.inl rfl) v hv).2)
    simp only [low,high,ite_true,weighted s j k h,← Finset.mul_sum,sum] at l u
    have hc := counts₁ (tally s j k 1) (tally s j k 2) (tally s j k 3) (tally s j k 4)
      (tally s j k 6) (tally s j k 9) (by linarith only [l]) (by linarith only [u])
    simp [amount,weighted s j k h,hc.1,hc.2]
  rcases hi with hi|hi
  · subst i
    have l := sum_le_sum (s:=s) (fun v hv => (angles (.inr rfl) v hv).1)
    have u := sum_le_sum (s:=s) (fun v hv => (angles (.inr rfl) v hv).2)
    have h21 : (2:ℝ) ≠ 1 := by norm_num
    simp only [low,high,h21,ite_false,weighted s j k h,← Finset.mul_sum,sum] at l u
    have hc := counts₂ (tally s j k 1) (tally s j k 2) (tally s j k 3) (tally s j k 4)
      (tally s j k 6) (tally s j k 9) (by linarith only [l]) (by linarith only [u])
    simp [amount,h21,weighted s j k h,hc]
    ring
  · subst i; norm_num [amount]


variable (faces : T → Face V E) (r : V → ℝ) (g : E → ℝ)

def corner (z : T × Fin 3) : Face V E :=
  let f := faces z.1
  if z.2 = 0 then f else if z.2 = 1 then f.next else f.next.next

def around (v : V) := (univ : Finset (T × Fin 3)).filter (fun z => (corner faces z).a = v)

lemma sum_corners (v : V) (p : Face V E → ℝ) :
    (∑ t, (faces t).vertexSum p v) = ∑ z ∈ around faces v, p (corner faces z) := by
  simp only [around,sum_filter,Fintype.sum_prod_type,Fin.sum_univ_succ,Face.vertexSum,atIndex]
  apply sum_congr rfl
  intro t _
  norm_num [corner,eq_comm,Face.next,add_assoc]

def atVertex (f : Face V E) := amount (r f.a) (r f.b) (r f.c)
def penalty (f : Face V E) :=
  (1/10000)*other (r f.a) (r f.b) (r f.c) + (g f.x+g f.y+g f.z)/200

variable {faces r g}

lemma zero_sum (hr : ∀ v, radius (r v)) (hg : ∀ e, short (g e))
    (full : ∀ v, (∑ t, (faces t).vertexSum (fun f => f.angle r g) v) = 2*π)
    (v : V) : (∑ t, (faces t).vertexSum (atVertex r) v) = 0 := by
  let j := fun z => r (corner faces z).b
  let k := fun z => r (corner faces z).c
  let θ := fun z => (corner faces z).angle r g
  have sa : (∑ z ∈ around faces v, θ z) = 2*π := by
    have h := full v
    rw [sum_corners] at h
    exact h
  have ar : ∀ z ∈ around faces v, (corner faces z).a = v :=
    fun z hz => (mem_filter.mp hz).2
  rw [sum_corners]
  refine Eq.trans ?_ (vertex (around faces v) j k (hr v) θ (fun _ _ => ⟨hr _,hr _⟩) sa ?_)
  · apply sum_congr rfl
    intro z hz
    unfold atVertex
    rw [ar z hz]
  · intro hv z hz
    have h := bands hv (hr (corner faces z).b) (hr (corner faces z).c)
    unfold θ
    rw [Face.angle_eq,ar z hz]
    exact h _ _ _ (hg _) (hg _) (hg _)

lemma face_estimate (hr : ∀ v, radius (r v)) (hg : ∀ e, short (g e))
    (f : Face V E) :
    f.total (atVertex r) + penalty r g f ≤ f.faceEnergy r g := by
  have h := amount_bound (hr f.a) (hr f.b) (hr f.c)
  have a := area_gain (hr f.a) (hr f.b) (hr f.c) (hg f.x) (hg f.y) (hg f.z)
  unfold Face.faceEnergy Face.len Face.total atVertex penalty
  simp only [Face.next,add_comm (r f.c) (r f.a)]
  linarith only [a,h]

variable [Fintype V]

theorem triangle_bound (faces : T → Face V E) (r : V → ℝ) (g : E → ℝ)
    (hr : ∀ v, radius (r v)) (hg : ∀ e, short (g e))
    (full : ∀ v, (∑ t, (faces t).vertexSum (fun f => f.angle r g) v) = 2*π) :
    π * (∑ v, r v ^ 2) + (∑ t, penalty r g (faces t)) ≤
      (7 * π / 24) * (∑ t, (faces t).faceArea r g) := by
  have hh := sum_le_sum (s:=univ) (fun t _ => face_estimate hr hg (faces t))
  have h₁ : (∑ t, (faces t).total (atVertex r)) = 0 := by
    simp only [← Face.sum_vertexSum]
    rw [sum_comm]
    exact sum_eq_zero (fun v _ => zero_sum hr hg full v)
  have h₂ := total_excess optimum (fun t => (faces t).faceArea r g) r
    (fun t => (faces t).vertexSum (fun f => f.angle r g)) full
  simp only [sum_add_distrib,h₁,zero_add,Face.sector] at hh
  unfold excess at h₂
  rw [h₂] at hh
  unfold optimum at hh
  linarith only [hh]

theorem short_mesh_bound (faces : T → Face V E) (r : V → ℝ) (g : E → ℝ)
    (hr : ∀ v, radius (r v)) (hg : ∀ e, g e ∈ Set.Icc (0:ℝ) (1/1000))
    (full : ∀ v, (∑ t, (faces t).vertexSum (fun f => f.angle r g) v) = 2*π) :
    π * (∑ v, r v ^ 2) ≤ (7 * π / 24) * (∑ t, (faces t).faceArea r g) := by
  have p : 0 ≤ ∑ t, penalty r g (faces t) := by
    apply sum_nonneg
    intro t _
    unfold penalty other
    have x := (hg (faces t).x).1
    have y := (hg (faces t).y).1
    have z := (hg (faces t).z).1
    split <;> positivity
  exact (le_add_of_nonneg_right p).trans (triangle_bound faces r g hr hg full)

end Disk123.Near
