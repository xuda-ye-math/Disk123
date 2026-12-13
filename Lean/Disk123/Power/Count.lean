import Disk123.Power.Overlap

/-! Area on the periodic square by counting translated open triangles.
A fixed interior point lies under at most three rooted copies. -/
noncomputable section
open Real Set Finset MeasureTheory Disk123.Table
open scoped Classical ENNReal
namespace Disk123.Power

abbrev Deck := ℤ × ℤ
def move (L : ℝ) (n : Deck) := shift L n.1 n.2
def piece (L : ℝ) (T : Set Point) (n : Deck) :=
  tile L ∩ (fun p => p + -move L n) ⁻¹' T

variable {L : ℝ}

lemma move_inj (p : 40 < L) : Function.Injective (move L) := by
  intro x y e
  have a := congrArg Prod.fst e
  have b := congrArg Prod.snd e
  have u : L ≠ 0 := by linarith
  exact Prod.ext (Int.cast_injective (α:=ℝ) (mul_right_cancel₀ u a))
    (Int.cast_injective (α:=ℝ) (mul_right_cancel₀ u b))

lemma periodic_area (p : 40 < L) (T : Set Point) :
    volume T ≤ ∑' n : Deck, volume (piece L T n) := by
  let F (n : Deck) := (fun q => q + move L n) ⁻¹' piece L T n
  have a : T ⊆ ⋃ n, F n := by
    intro q hq
    let n : Deck := (-⌊q.1/L⌋,-⌊q.2/L⌋)
    apply mem_iUnion.mpr
    refine ⟨n,?_,?_⟩
    · change q + move L n ∈ tile L
      have b := rem_coord (show 0 < L by linarith) q.1
      have c := rem_coord (show 0 < L by linarith) q.2
      simp only [tile,move,n,shift,Set.mem_prod,Set.mem_Ico,Prod.fst_add,Prod.snd_add,Int.cast_neg]
      constructor <;> constructor <;> linarith
    · change q + move L n + -move L n ∈ T
      simpa using hq
  refine (measure_mono a).trans ((measure_iUnion_le F).trans ?_)
  apply ENNReal.tsum_le_tsum
  intro n
  unfold F
  exact (measure_preimage_add_right volume _ _).le

lemma measures_le {A : Type} [Countable A] (S : A → Set Point)
    (h : ∀ a, MeasurableSet (S a)) (sub : ∀ a, S a ⊆ tile L)
    (count : ∀ x, {a | x ∈ S a}.Finite ∧ {a | x ∈ S a}.ncard ≤ 3) :
    (∑' a, volume (S a)) ≤ 3 * volume (tile L) := by
  let f (a : A) := (S a).indicator (1 : Point → ℝ≥0∞)
  have fm (a) : Measurable (f a) := measurable_const.indicator (h a)
  have e (a) : volume (S a) = ∫⁻ x, f a x := (lintegral_indicator_one (h a)).symm
  have t : MeasurableSet (tile L) := measurableSet_Ico.prod measurableSet_Ico
  let g := (tile L).indicator (1 : Point → ℝ≥0∞)
  have gh : Measurable g := measurable_const.indicator t
  have l : volume (tile L) = ∫⁻ x, g x := (lintegral_indicator_one t).symm
  simp_rw [e]
  rw [← lintegral_tsum (fun a => (fm a).aemeasurable),l,← lintegral_const_mul _ gh]
  refine lintegral_mono fun x => ?_
  obtain ⟨a,b⟩ := count x
  have d (i : A) (hi : i ∉ a.toFinset) : f i x = 0 :=
    Set.indicator_of_notMem (by simpa using hi) _
  rw [tsum_eq_sum d]
  by_cases q : x ∈ tile L
  · rw [show g x = 1 from Set.indicator_of_mem q _,mul_one]
    have z (i : A) (hi : i ∈ a.toFinset) : f i x = 1 :=
      Set.indicator_of_mem (by simpa using hi) _
    rw [sum_congr rfl z,sum_const,nsmul_eq_mul,mul_one]
    rw [Set.ncard_eq_toFinset_card _ a] at b
    exact (Nat.cast_le.mpr b).trans (by norm_num)
  · have z (i : A) (_ : i ∈ a.toFinset) : f i x = 0 :=
      Set.indicator_of_notMem (fun r => q (sub i r)) _
    rw [sum_eq_zero z]
    exact bot_le

namespace Chart
variable {V : Type} [Fintype V] (m : Chart L V) {w : V → ℝ}
variable (h : m.toFrame.Regular w)

def region (d : Dart (m.n w)) := triSet (m.pos d.1) (m.d d.1 (h.ray d)) (m.d d.1 (h.third d))
def pieces (q : Dart (m.n w) × Deck) := piece L (m.region h q.1) q.2
def loc (q : Dart (m.n w) × Deck) := m.pos q.1.1 + move L q.2

lemma mem_piece {x : Point} {d : Dart (m.n w) × Deck} (a : x ∈ m.pieces h d) :
    x ∈ triSet (m.loc d) (m.d d.1.1 (h.ray d.1)) (m.d d.1.1 (h.third d.1)) := by
  have b := a.2
  change x + -move L d.2 + -m.pos d.1.1 ∈ (lin _ _ '' unitTri) at b
  unfold triSet
  rw [Set.mem_preimage,loc,neg_add_rev,← add_assoc]
  exact b

lemma loc_congr (q : Dart (m.n w) × Deck) : congr L (m.loc q) (m.pos q.1.1) :=
  ⟨q.2.1,q.2.2,rfl⟩

lemma overlap {x : Point} {d e : Dart (m.n w) × Deck}
    (a : x ∈ m.pieces h d) (b : x ∈ m.pieces h e) :
    (d.1.1 = e.1.1 ∨ d.1.1 = h.ray e.1 ∨ d.1.1 = h.third e.1) ∧
      (d.1.1 = e.1.1 → d = e) := by
  have u := m.mem_piece h a
  have v := m.mem_piece h b
  have f := h.face d.1
  have g := h.face e.1
  have s := compare_at h f g (m.loc_congr d) (m.loc_congr e) u
  have t := compare_at h g f (m.loc_congr e) (m.loc_congr d) v
  obtain ⟨⟨m0,q⟩,m1,m2⟩ := s.2 t.1
  refine ⟨m0,fun r => ?_⟩
  have ml := q r
  unfold loc at ml
  rw [r] at ml
  have k := move_inj m.large (add_left_cancel ml)
  refine Prod.ext (h.eq_dart r ?_) k
  rcases m1 with y|y|y
  · exact (f.distinct.1 (r.trans y.symm)).elim
  · exact y
  rcases m2 with z|z|z
  · exact (f.distinct.2.1 (r.trans z.symm)).elim
  · have fx := f.1
    rw [r,y,z,cut_swap] at fx
    linarith [g.1]
  · exact (f.distinct.2.2 (y.trans z.symm)).elim

theorem count (x : Point) :
    {d | x ∈ m.pieces h d}.Finite ∧ {d | x ∈ m.pieces h d}.ncard ≤ 3 := by
  let T := {d | x ∈ m.pieces h d}
  rcases T.eq_empty_or_nonempty with a|⟨e,he⟩
  · change T.Finite ∧ T.ncard ≤ 3
    simp [a]
  let S : Set V := {e.1.1,h.ray e.1,h.third e.1}
  have f : MapsTo (fun d => d.1.1) T S := fun _ h' => (m.overlap h h' he).1
  have g : InjOn (fun d => d.1.1) T := fun _ a _ b => (m.overlap h a b).2
  refine ⟨Set.Finite.of_injOn f g (Set.toFinite _),
    (Set.ncard_le_ncard_of_injOn _ f g).trans ?_⟩
  unfold S
  exact (ncard_insert_le _ _).trans (Nat.add_le_add_right
    ((ncard_insert_le _ _).trans (by simp)) _)

end Chart
end Disk123.Power
