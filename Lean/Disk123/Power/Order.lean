import Disk123.Power.Angles

/-! Sort all outgoing edges by polar angle. A face necessarily contains
two successive entries of this order, including the end-to-start step. -/
noncomputable section
open Real Set Finset
open scoped Classical
namespace Disk123.Power

def between (a b c : ℝ) :=
  if a < b then (a ≤ c ∧ c ≤ b) else (a ≤ c ∨ c ≤ b)

namespace Frame
variable {V : Type} {m : Frame V} {w : V → ℝ} {i j k l : V}

lemma Face.not_between (h : m.Regular w) (f : m.Face w i j k)
    (p : m.Active w i l) (ne : l ≠ j) (ne' : l ≠ k) :
    ¬ between (dir (m.d i j)) (dir (m.d i k)) (dir (m.d i l)) := by
  have a := f.outside h p ne ne' (t:=dir (m.d i l)) rfl (by
    unfold arc
    split
    · congr 1; ring
    · rw [show dir (m.d i j)+(dir (m.d i k)-dir (m.d i j)+2*π)-dir (m.d i l) =
          dir (m.d i k)-dir (m.d i l)+2*π by ring,sin_add_two_pi])
  unfold between
  split
  next s =>
    rw [arc,ite_eq_left s] at a
    intro g
    exact a ⟨g.1,by linarith [g.2]⟩
  next s =>
    have b := f.outside h p ne ne' (t:=dir (m.d i l)+2*π)
      (by rw [add_sub_right_comm,sin_add_two_pi])
      (by rw [arc,ite_eq_right s]; congr 1; ring)
    rw [arc,ite_eq_right s] at a b
    rintro (g|g)
    · exact a ⟨g,by linarith [(dir_range (m.d i k)).1,(dir_range (m.d i l)).2]⟩
    · exact b ⟨by linarith [(dir_range (m.d i j)).2,(dir_range (m.d i l)).1],by linarith⟩

lemma Face.different (h : m.Admissible w) (f : m.Face w i j k) :
    dir (m.d i j) ≠ dir (m.d i k) := by
  intro e
  have q := f.1
  rw [cut_dir (h.length f.distinct.1) (h.length f.distinct.2.1),e,sub_self] at q
  simp at q

abbrev Neighbor (m : Frame V) (w : V → ℝ) (i : V) := {j : V // m.Active w i j}
def bearing (m : Frame V) (w : V → ℝ) (i : V) (j : m.Neighbor w i) := dir (m.d i j)

variable [Fintype V]

lemma Regular.bearing_inj (h : m.Regular w) (i : V) :
    Function.Injective (m.bearing w i) := by
  intro j l e
  apply Subtype.ext
  obtain ⟨k,f⟩ := j.property.face h.toAdmissible
  change dir (m.d i j) = dir (m.d i l) at e
  have ne : l.val ≠ k := by
    intro eq
    rw [eq] at e
    exact f.different h.toAdmissible e
  by_contra q
  apply f.not_between h l.property (Ne.symm q) ne
  rw [← e]
  unfold between
  split <;> simp_all only [le_refl,true_or,true_and]
  order

def n (m : Frame V) (w : V → ℝ) (i : V) := Fintype.card (m.Neighbor w i)

lemma Regular.positive (h : m.Regular w) (i : V) : 0 < m.n w i := by
  obtain ⟨j,e⟩ := active_exists h.toAdmissible i
  exact Fintype.card_pos_iff.mpr ⟨⟨j,e⟩⟩

def Regular.sort (h : m.Regular w) (i : V) : Fin (m.n w i) ≃ m.Neighbor w i :=
  letI := LinearOrder.lift' (m.bearing w i) (h.bearing_inj i)
  (Fintype.orderIsoFinOfCardEq _ rfl).toEquiv

lemma Regular.sorted (h : m.Regular w) (i : V) :
    StrictMono (fun a => dir (m.d i (h.sort i a))) := by
  let _ := LinearOrder.lift' (m.bearing w i) (h.bearing_inj i)
  exact (Fintype.orderIsoFinOfCardEq (m.Neighbor w i) (k:=m.n w i) rfl).strictMono

end Frame

lemma next_index {n : ℕ} {f : Fin n → ℝ} (hf : StrictMono f)
    {i j : Fin n} (ne : i ≠ j) (gap : ∀ k, k ≠ i → k ≠ j → ¬between (f i) (f j) (f k)) :
    finRotate n i = j := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    by_cases b : i.val < n
    · rw [show finRotate (n+1) i = ⟨i.val+1,by omega⟩ by exact finRotate_of_lt b]
      let t : Fin (n+1) := ⟨i.val+1,by omega⟩
      have t_eq : t.val = i.val+1 := rfl
      have it : i < t := by omega
      change t = j
      by_contra h
      apply gap t it.ne' h
      unfold between
      split
      next e =>
        have ij := hf.lt_iff_lt.mp e
        exact ⟨(hf it).le,hf.monotone (by omega)⟩
      next => exact Or.inl (hf it).le
    · have e : i = Fin.last n := Fin.ext (by simp; omega)
      subst i
      rw [finRotate_last]
      have ji : j < Fin.last n := lt_of_le_of_ne (Fin.le_last j) ne.symm
      have ji' := hf ji
      by_contra h
      have z := Fin.zero_le j
      apply gap 0 (z.trans_lt ji).ne h
      rw [between,ite_eq_right (not_lt_of_ge ji'.le)]
      exact Or.inr (hf.monotone z)

namespace Frame
variable {V : Type} [Fintype V] {m : Frame V} {w : V → ℝ}

lemma Regular.isNext (h : m.Regular w) (i : V) (a b : Fin (m.n w i))
    (f : m.Face w i (h.sort i a) (h.sort i b)) :
    finRotate (m.n w i) a = b := by
  apply next_index (h.sorted i)
  · rintro rfl; exact f.distinct.2.2 rfl
  intro c ca cb
  exact f.not_between h (h.sort i c).property
    (fun e => ca ((h.sort i).injective (Subtype.ext e)))
    (fun e => cb ((h.sort i).injective (Subtype.ext e)))

theorem Regular.adjacent (h : m.Regular w) (i : V) (a : Fin (m.n w i)) :
    m.Face w i (h.sort i a) (h.sort i (finRotate (m.n w i) a)) := by
  obtain ⟨k,f⟩ := (h.sort i a).property.face h.toAdmissible
  let b := (h.sort i).symm ⟨k,f.other⟩
  have g : m.Face w i (h.sort i a) (h.sort i b) := by
    rw [show h.sort i b = ⟨k,f.other⟩ from (h.sort i).apply_symm_apply _]
    exact f
  rw [h.isNext i a b g]
  exact g

end Frame
end Disk123.Power
