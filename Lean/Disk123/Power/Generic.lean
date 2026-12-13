import Disk123.Power.Cell
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! Resolve power ties by a small perturbation of the weights alone.
All the faces selected at the perturbed weights remain valid, possibly
with additional ties, at the original weights. -/
noncomputable section
open Real Set Filter Topology
open scoped Classical
namespace Disk123.Power.Frame

variable {V : Type} (m : Frame V)

/-- A sufficient perturbation condition. This concerns even inactive tie points. -/
def Generic (w : V → ℝ) : Prop :=
  ∀ i j k l, l ≠ i → l ≠ j → l ≠ k → ¬ m.Tie w i l (m.tiePoint w i j k)

/-- Only selected faces have to exclude a fourth minimizer. -/
def Simple (w : V → ℝ) : Prop :=
  ∀ i j k l, m.Face w i j k → l ≠ i → l ≠ j → l ≠ k →
    ¬ m.Tie w i l (m.tiePoint w i j k)

/-- The geometric condition, stated at a common minimum in a power cell. -/
def NoFour (w : V → ℝ) : Prop :=
  ∀ i j k l p, i ≠ j → i ≠ k → j ≠ k → l ≠ i → l ≠ j → l ≠ k →
    m.powerCell w i p → m.Tie w i j p → m.Tie w i k p → ¬ m.Tie w i l p

lemma NoFour.simple {m : Frame V} {w : V → ℝ} (h : m.NoFour w) : m.Simple w := by
  intro i j k l f a b c
  obtain ⟨u,s,t⟩ := f.ok
  exact h i j k l _ f.distinct.1 f.distinct.2.1 f.distinct.2.2 a b c u s t

def Stable (w : V → ℝ) : Prop := ∀ i j k, m.Face w i j k → m.Face m.weight i j k

structure Regular (w : V → ℝ) : Prop extends m.Admissible w where
  simple : m.Simple w
  stable : m.Stable w

def offset (i : V) := m.weight i+1/2

def slope (i j k l : V) (w : V → ℝ) := 2 * dot (m.tiePoint w i j k) (m.d i l)
lemma continuous_height (i l : V) : Continuous (fun w => m.height w i l) := by
  unfold height
  fun_prop

lemma continuous_slope (i j k l : V) : Continuous (m.slope i j k l) := by
  unfold slope tiePoint joint dot height
  dsimp only
  fun_prop

lemma offset_height (i l : V) : m.height m.offset i l = m.height m.weight i l := by
  unfold height offset
  ring

lemma offset_slope (i j k l : V) :
    m.slope i j k l m.offset = m.slope i j k l m.weight := by
  simp only [slope,tiePoint,offset_height]

lemma open_dense (i j k l : V) :
    let T := {w | l ≠ i → l ≠ j → l ≠ k → ¬m.Tie w i l (m.tiePoint w i j k)}
    IsOpen T ∧ Dense T := by
  by_cases a : l = i
  · simp [a]
  by_cases b : l = j
  · simp [b]
  by_cases c : l = k
  · simp [c]
  dsimp only
  simp only [ne_eq,a,b,c,not_false_eq_true,true_implies]
  change IsOpen {w | m.slope i j k l w ≠ m.height w i l} ∧ _
  refine ⟨isOpen_ne_fun (m.continuous_slope i j k l) (m.continuous_height i l),?_⟩
  intro w
  rw [mem_closure_iff]
  intro U ho hw
  by_cases e : m.slope i j k l w = m.height w i l
  · let f := fun x : ℝ => Function.update w l x
    have hf : Continuous f := (continuous_update (A:=fun _ : V => ℝ) l).comp
      ((continuous_const (y:=w)).prodMk continuous_id)
    have ht : ∀ᶠ x in 𝓝 (w l), f x ∈ U :=
      (ho.preimage hf).mem_nhds (by simpa [f] using hw)
    obtain ⟨x,hx,hn⟩ :=
      ((eventually_nhdsWithin_of_eventually_nhds ht).and
        (eventually_mem_nhdsWithin (a:=w l) (s:={w l}ᶜ))).exists
    refine ⟨f x,hx,?_⟩
    change m.slope i j k l (f x) ≠ m.height (f x) i l
    have h : m.slope i j k l (f x) = m.slope i j k l w := by
      simp only [slope,tiePoint,height,f,Function.update_of_ne (Ne.symm a),
        Function.update_of_ne (Ne.symm b),Function.update_of_ne (Ne.symm c)]
    rw [h,e]
    simp only [height,f,Function.update_of_ne (Ne.symm a),Function.update_self]
    intro z
    exact hn (show x = w l by linarith)
  exact ⟨w,hw,e⟩

lemma dense_generic [Fintype V] : Dense {w | m.Generic w} := by
  let U := fun i j k l =>
    {w | l ≠ i → l ≠ j → l ≠ k → ¬m.Tie w i l (m.tiePoint w i j k)}
  have a (i j k : V) : IsOpen (⋂ l, U i j k l) ∧ Dense (⋂ l, U i j k l) := by
    have o (l : V) : IsOpen (U i j k l) := (m.open_dense i j k l).1
    exact ⟨isOpen_iInter_of_finite o,dense_iInter_of_isOpen o (fun l => (m.open_dense i j k l).2)⟩
  have b (i j : V) : IsOpen (⋂ k, ⋂ l, U i j k l) ∧ Dense (⋂ k, ⋂ l, U i j k l) :=
    ⟨isOpen_iInter_of_finite (fun k => (a i j k).1),
      dense_iInter_of_isOpen (fun k => (a i j k).1) (fun k => (a i j k).2)⟩
  have c (i : V) : IsOpen (⋂ j, ⋂ k, ⋂ l, U i j k l) ∧ Dense (⋂ j, ⋂ k, ⋂ l, U i j k l) :=
    ⟨isOpen_iInter_of_finite (fun j => (b i j).1),
      dense_iInter_of_isOpen (fun j => (b i j).1) (fun j => (b i j).2)⟩
  have e : {w | m.Generic w} = ⋂ i, ⋂ j, ⋂ k, ⋂ l, U i j k l := by ext; simp [Generic,U]
  rw [e]
  exact dense_iInter_of_isOpen (fun i => (c i).1) (fun i => (c i).2)

lemma left_valid (i j k l : V) : ∀ᶠ w in 𝓝 m.offset,
    m.slope i j k l w ≤ m.height w i l →
    m.slope i j k l m.weight ≤ m.height m.weight i l := by
  by_cases h : m.slope i j k l m.weight ≤ m.height m.weight i l
  · exact Eventually.of_forall (fun _ _ => h)
  have p := (m.continuous_height i l).continuousAt.eventually_lt
    (m.continuous_slope i j k l).continuousAt
    (x₀ := m.offset) (by simp only [offset_height,offset_slope]; exact lt_of_not_ge h)
  exact p.mono (fun _ h u => False.elim (not_lt_of_ge u h))

lemma stable_near [Fintype V] : ∀ᶠ w in 𝓝 m.offset, m.Stable w := by
  unfold Stable
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
  have a := eventually_all.mpr (m.left_valid i j k)
  apply a.mono
  intro w g f
  have p := f.1
  have b := f.ok
  refine ⟨p,m.tiePoint m.weight i j k,fun l => g l (b.1 l),?_⟩
  unfold Tie tiePoint joint dot
  dsimp only
  constructor <;> field_simp <;> unfold cut <;> ring

lemma interior_near [Fintype V] :
    ∀ᶠ w in 𝓝 m.offset, m.Admissible w ∧ ∀ i, m.weight i < w i := by
  have a : ∀ᶠ w in 𝓝 m.offset, ∀ i, m.weight i < w i :=
    eventually_all.mpr fun i => continuousAt_const.eventually_lt
      (continuous_apply i).continuousAt (by unfold offset; linarith)
  have b : ∀ᶠ w in 𝓝 m.offset, ∀ i, w i < m.weight i+1 :=
    eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually_lt
      continuousAt_const (by unfold offset; linarith)
  exact (a.and b).mono (fun _ h => ⟨⟨fun i => (h.1 i).le,h.2⟩,h.1⟩)

lemma admissible_near [Fintype V] : ∀ᶠ w in 𝓝 m.offset, m.Admissible w :=
  m.interior_near.mono fun _ h => h.1

/-- The chosen increments can all be strictly between zero and one. -/
theorem regular_exists_strict [Fintype V] :
    ∃ w, m.Regular w ∧ ∀ i, 0 < w i - m.weight i ∧ w i - m.weight i < 1 := by
  obtain ⟨w,hw,⟨ha,hp⟩,hs⟩ := m.dense_generic.inter_nhds_nonempty
    (m.interior_near.and m.stable_near)
  refine ⟨w,⟨ha,fun i j k l _ => hw i j k l,hs⟩,fun i => ⟨sub_pos.mpr (hp i),?_⟩⟩
  linarith only [ha.upper i]

theorem regular_exists [Fintype V] : ∃ w, m.Regular w := by
  obtain ⟨w,h,_⟩ := m.regular_exists_strict
  exact ⟨w,h⟩

end Disk123.Power.Frame
