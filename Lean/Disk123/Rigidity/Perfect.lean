import Disk123.Rigidity.LocalPatch

/-!
Rigidity of every marked incidence in an optimal doubly periodic
packing. Every directed contact has a tight 123 or 233 on the left.
-/
noncomputable section
open Real Disk123.Power Disk123.Table
open scoped Classical
namespace Disk123.Rigidity

variable {P : Set Disk} {a b c : Disk} {v : Vector2} {ε : ℝ}

lemma exact_corner (s : Threshold P a ε) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (x : Q (basePoint b-basePoint a) < 100) (y : Q (basePoint c-basePoint a) < 100)
    (u : 0 < cut (basePoint b-basePoint a) (basePoint c-basePoint a))
    (t : Table.Cell) (g : t.gaps) (f : Ratio.faceDefect t < ε)
    (i : R t.i = a.r) (j : R t.j = b.r) (k : R t.k = c.r)
    (l : t.side = len (basePoint b-basePoint a))
    (m : t.turn.side = len (basePoint c-basePoint b))
    (n : t.turn.turn.side = len (basePoint c-basePoint a)) : Corner a b c := by
  have A : a ∈ box P a := inbox ha (by rw [sub_self,Q_zero];norm_num)
  have B := inbox hb x
  have C := inbox hc y
  have p : distanceGap a b = t.a := by
    rw [distanceGap,← l,Cell.side,edgeLen,i,j];ring
  have q : distanceGap b c = t.b := by
    rw [distanceGap,← m];dsimp only [Cell.side,Cell.turn,edgeLen];rw [j,k];ring
  have r : distanceGap a c = t.c := by
    rw [distanceGap,← n];dsimp only [Cell.side,Cell.turn,edgeLen];rw [i,k];ring
  have ir := (Ratio.small g (f.trans_le s.1)).1
  rw [Cell.irregular,i,j,k] at ir
  unfold Ratio.faceDefect at f
  refine ⟨s.2 _ A _ B (p.symm ▸ g.1.1) ?_,s.2 _ B _ C (q.symm ▸ g.2.1.1) ?_,
    s.2 _ A _ C (r.symm ▸ g.2.2.1) ?_,u,ir⟩ <;>
    linarith only [p,q,r,g.1.1,g.2.1.1,g.2.2.1,Ratio.irpos t,f]

namespace Patch
variable {p : Patch P} {w : p.s → ℝ} {i : p.s} {h : p.chart.Regular w}

lemma corner (ha : a ∈ P) (s : Threshold P a ε) (hv : Translation P v)
    (dp : deep p.L (slide v a)) (e : i.val = move 0 (slide v a))
    (b : burden h.atlas p.extra i < ε) (z : Fin (p.chart.n w i)) :
    let d : Dart (p.chart.n w) := ⟨i,z⟩
    p.orig v (h.ray d) ∈ P ∧ p.orig v (h.third d) ∈ P ∧
      Corner a (p.orig v (h.ray d)) (p.orig v (h.third d)) := by
  let d : Dart (p.chart.n w) := ⟨i,z⟩
  have t := h.trueFace d
  have x := t.ok.2.1.close t.ok.1 p.chart.good
  have y := t.ok.2.2.close t.ok.1 p.chart.good
  have u := lifted (i:=i) (j:=h.ray d) dp e x
  have k := lifted (i:=i) (j:=h.third d) dp e y
  have r₁ := light p.nonneg b z
  have r₂ := light p.nonneg b (finRotate (p.chart.n w i) z)
  have hj : p.orig v (h.ray d) ∈ P := original hv (r₁.2.trans_le s.1)
  have hk : p.orig v (h.third d) ∈ P := original hv (r₂.2.trans_le s.1)
  have f : p.orig v i = a := by rw [orig,e,undo]
  refine ⟨hj,hk,exact_corner s ha hj hk ?_ ?_ ?_ (h.atlas.cell d) (h.atlas.gaps d)
    r₁.1 ?_ ?_ ?_ ?_ ?_ ?_⟩
  · rw [← u];exact x
  · rw [← k];exact y
  · rw [← u,← k];exact t.1
  · have e₁ := congrArg Disk.r f
    exact (h.radii i).trans e₁
  · exact h.radii (h.ray d)
  · exact h.radii (h.third d)
  · rw [← u];exact h.side d
  · have f := h.second d
    change (h.atlas.cell d).turn.side = len (p.chart.d i (h.third d)-p.chart.d i (h.ray d)) at f
    rw [u,k,sub_sub_sub_cancel_right] at f
    exact f
  · rw [← k];exact h.last d

lemma includes (ha : a ∈ P) (hb : b ∈ P) (g : touch a b) (hv : Translation P v)
    (dp : deep p.L (slide v a)) (e : i.val = move 0 (slide v a))
    (h : p.chart.Regular w) :
    ∃ z : Fin (p.chart.n w i), p.orig v (h.ray ⟨i,z⟩) = b := by
  have sm := bound_touch p.pack ha hb g
  have bmem : move 0 (slide v b) ∈ Ratio.block p.pack 0 p.L := by
    obtain ⟨⟨x,X⟩,y,Y⟩ := coord (x:=basePoint b-basePoint a) (a:=10)
      (by norm_num;exact sm) (by norm_num)
    obtain ⟨u,t,j,k⟩ := dp
    refine Finset.mem_image.mpr ⟨_,(p.pack.finite_near 0 p.L).mem_toFinset.mpr ⟨hv.1 _ hb,?_⟩,rfl⟩
    simp only [basePoint,Prod.fst_sub,Prod.snd_sub,slide,Complex.zero_re,Complex.zero_im]
      at x X y Y u t j k ⊢
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  let j : p.s := ⟨_,p.sub bmem⟩
  have ja : p.orig v j = b := undo _ _
  have f : p.chart.d i j = basePoint b-basePoint a := by
    apply p.chart.identify _ _ _ (by linarith)
    have eq : basePoint b-basePoint a = p.chart.pos j-p.chart.pos i := by
      have u : p.orig v i = a := by rw [orig,e,undo]
      rw [← ja,← u]
      exact decode_diff _ _ _
    rw [eq]
    exact Power.congr.refl _ _
  have q : p.chart.Active w i j := by
    apply h.toAdmissible.tangent
    change Q (p.chart.d i j) = (i.val.r + j.val.r)^2
    rw [f,e]
    exact g
  refine ⟨(h.sort i).symm ⟨j,q⟩,?_⟩
  simp only [Power.Frame.Regular.ray,Equiv.apply_symm_apply]
  exact ja

end Patch

def Perfect (P : Set Disk) : Prop :=
  ∀ a ∈ P, (∃ b ∈ P, ∃ c ∈ P, Corner a b c) ∧
    ∀ b ∈ P, touch a b → ∃ c ∈ P, Corner a b c

theorem perfect (l : Power.LongArea) (e : Power.EdgeLaw) (g : IsPacking P)
    (per : (areas P).Nonempty) (d : density P = 7*π/24) : Perfect P := by
  intro a ha
  obtain ⟨ε,p,q⟩ := threshold g a
  obtain ⟨m,w,h,v,i,hv,dp,eq,b⟩ := pick l e g per d ha p
  have f := Patch.corner ha q hv dp eq b
  constructor
  · obtain ⟨x,y,z⟩ := f ⟨0,h.positive i⟩
    exact ⟨_,x,_,y,z⟩
  · intro u hu t
    obtain ⟨z,rfl⟩ := Patch.includes ha hu t hv dp eq h
    exact ⟨_,(f z).2⟩
end Disk123.Rigidity
