import Disk123.Power.Height
import Disk123.Angles.Floors

/-! A complete combinatorial atlas with signed heights and full angular
sums, built from any finite frame. The area bound is handled separately. -/
noncomputable section
open Real Set Finset Disk123.Table
open scoped Classical
namespace Disk123.Power

def letter (i : ℝ) : Letter := if i=1 then 0 else if i=2 then 1 else 2
lemma rad_letter {i : ℝ} (h : radius i) : R (letter i) = i := by
  rcases h with rfl|rfl|rfl <;> norm_num [letter,R]

namespace Frame.Regular
variable {V : Type} [Fintype V] {m : Frame V} {w : V → ℝ} (h : m.Regular w)

lemma trueFace (d : Dart (m.n w)) : m.Face m.weight d.1 (h.ray d) (h.third d) :=
  h.stable _ _ _ (h.face d)

lemma reversed (d : Dart (m.n w)) : m.d (h.ray d) d.1 = -m.d d.1 (h.ray d) :=
  m.rev _ _ ((h.trueFace d).ok.2.1.close (h.trueFace d).ok.1 m.good)

def delta (d : Dart (m.n w)) := len (m.d d.1 (h.ray d)) - (m.r d.1 + m.r (h.ray d))
def signed (d : Dart (m.n w)) :=
  cut (m.d d.1 (h.ray d)) (m.tiePoint m.weight d.1 (h.ray d) (h.third d)) / len (m.d d.1 (h.ray d))

abbrev atlas : Atlas V where
  n := m.n w
  enough := h.enough
  letter i := letter (m.r i)
  A := h.J
  opposite := h.flip_flip
  triangle := h.phi3
  gap := h.delta
  lengths d := by
    obtain ⟨a,b⟩ := (h.trueFace d).edge.len_bounds
    exact ⟨sub_nonneg.mpr a,by unfold delta; linarith only [b]⟩
  same d := by
    change h.delta (h.flip d) = h.delta d
    unfold delta
    rw [h.flip_ray,show (h.flip d).1 = h.ray d by rfl,h.reversed,len_neg,add_comm (m.r _)]
  height := h.signed
  signed d := by
    have v := h.trueFace (h.flip d)
    rw [h.flip_ray,show (h.flip d).1 = h.ray d by rfl] at v
    change 0 ≤ h.signed d + h.signed (h.flip d)
    unfold signed
    rw [h.flip_ray,show (h.flip d).1 = h.ray d by rfl]
    exact (h.trueFace d).opposite v

lemma radii (i : V) : R (h.atlas.letter i) = m.r i := rad_letter (m.allowed i)

lemma side (d : Dart (m.n w)) :
    (h.atlas.cell d).side = len (m.d d.1 (h.ray d)) := by
  change R (h.atlas.letter d.1) + R (h.atlas.letter (h.ray d)) + h.delta d = _
  rw [h.radii,h.radii,delta]
  ring

lemma second (d : Dart (m.n w)) : (h.atlas.cell d).turn.side =
    len (m.d d.1 (h.third d) - m.d d.1 (h.ray d)) := by
  rw [← Atlas.cell_turn,h.side]
  change len (m.d (h.phi d).1 (h.ray (h.phi d))) = _
  rw [(h.triple _).1,(h.triple _).2.1,(h.trueFace d).path m.good]

lemma last (d : Dart (m.n w)) : (h.atlas.cell d).turn.turn.side = len (m.d d.1 (h.third d)) := by
  rw [← Atlas.cell_turn,← Atlas.cell_turn,h.side]
  change len (m.d (h.phi (h.phi d)).1 (h.ray (h.phi (h.phi d)))) = _
  have f := h.trueFace d
  rw [(h.triple _).1,(h.triple _).2.1,(h.triple _).2.1,(h.triple _).2.2,
    m.rev _ _ (f.ok.2.2.close f.ok.1 m.good),len_neg]

lemma area_eq (d : Dart (m.n w)) :
    (h.atlas.cell d).A = cut (m.d d.1 (h.ray d)) (m.d d.1 (h.third d))/2 := by
  rw [Cell.A,h.side,h.second,h.last]
  exact area_cut (h.trueFace d).1

lemma angle_eq (d : Dart (m.n w)) :
    (h.atlas.cell d).angle = arc (m.d d.1 (h.ray d)) (m.d d.1 (h.third d)) := by
  rw [Cell.angle,h.side,h.second,h.last]
  have f := h.trueFace d
  exact arc_eq (m.good.length f.distinct.1) (m.good.length f.distinct.2.1) f.1

theorem angle_sum (i : V) :
    ∑ a, (h.atlas.cell ⟨i,a⟩).angle = 2*π := by
  simp only [h.angle_eq]
  exact h.full i

lemma satisfies (d : Dart (m.n w)) : validSide (h.atlas.cell d) := by
  have f := h.trueFace d
  obtain ⟨a,b,c⟩ := f.ok
  unfold validSide Cell.A
  rw [h.side,h.second,h.last]
  change condition _ _ _ (R (h.atlas.letter d.1)) (R (h.atlas.letter (h.ray d)))
    (R (h.atlas.letter (h.third d))) (h.signed d) _
  rw [h.radii,h.radii,h.radii]
  exact condition_of_ties f.1 (m.good.length f.distinct.1) b c (a.close m.good)

theorem valid_cell (d : Dart (m.n w)) : valid (h.atlas.cell d) := by
  unfold valid
  rw [← Atlas.cell_turn,← Atlas.cell_turn]
  exact ⟨h.satisfies _,h.satisfies _,h.satisfies _⟩

end Frame.Regular

lemma gram_identity (X Y Z a b c : ℝ) :
    (4*X*Z-(X+Z-Y)^2)*(4*X*a-(X+a-b)^2) -
      (2*X*(Z+a-c)-(X+a-b)*(X+Z-Y))^2 = 4*X*Gram.det a b c X Y Z := by
  dsimp only [Gram.det]
  ring

lemma positive_det {x y z i j k H : ℝ} (c : condition x y z i j k H (area x y z)) (t : Tri x y z) :
    0 ≤ Gram.det ((i+1)^2) ((j+1)^2) ((k+1)^2) (x^2) (y^2) (z^2) := by
  obtain ⟨e,h⟩ := c
  have xp := t.xpos
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 4*x^2)
  rw [← gram_identity,← e,show 4*x^2*z^2-(x^2+z^2-y^2)^2 = 16*(area x y z)^2 by
      rw [t.area_sq,rad]; ring]
  have u := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 16*(area x y z)^2)
  linarith only [u]

theorem angle_lower (t : Cell) (g : t.gaps) (u : validSide t) : t.lower ≤ t.angle := by
  have b := disks_box (size t.i) (size t.j) (size t.k) g.1 g.2.1 g.2.2
  have a : Tri t.side t.turn.side t.turn.turn.side := by
    unfold Cell.side
    rw [edgeLen_swap t.turn.turn.i t.turn.turn.j]
    exact b.tri _ ⟨b.hx,le_rfl⟩ _ ⟨b.hy,le_rfl⟩ _ ⟨b.hz,le_rfl⟩
  have d := positive_det u a
  have hx : t.side ∈ Icc (R t.i+R t.j) (R t.i+R t.j+2) :=
    ⟨le_add_of_nonneg_right g.1.1,add_le_add le_rfl g.1.2.le⟩
  have hy : (R t.j+R t.k)^2 ≤ t.turn.side^2 :=
    pow_le_pow_left₀ (by linarith [radius_ge (size t.j),radius_ge (size t.k)])
      (le_add_of_nonneg_right g.2.1.1) 2
  have hz : t.turn.turn.side ∈ Icc (R t.i+R t.k) (R t.i+R t.k+2) := by
    rw [add_comm (R t.i) (R t.k)]
    exact ⟨le_add_of_nonneg_right g.2.2.1,add_le_add le_rfl g.2.2.2.le⟩
  exact Gram.from_nonneg t.i t.j t.k hx hy hz ⟨zero_le_one,le_rfl⟩ d

end Disk123.Power
