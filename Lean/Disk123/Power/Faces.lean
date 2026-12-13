import Disk123.Power.Generic

/-!
Every active boundary ray is followed by a unique neighboring ray.
This is obtained by a finite minimum on a straight line in a power cell.
There are no active directions between two consecutive ones.
-/
noncomputable section
open Real Set Finset
open scoped Classical
namespace Disk123.Power.Frame

variable {V : Type} {m : Frame V} {w : V → ℝ} {i j k l : V} {p : Point}

lemma positive (h : m.Admissible w) (i : V) {v : Point} (ne : v ≠ 0) :
    ∃ j, 0 < dot v (m.d i j) := by
  by_contra! no
  have a := Q_nonzero ne
  let t := 5/√(Q v)
  have b : 0 ≤ t := by unfold t; positivity
  have e : Q (t • v) = 25 := by
    unfold t
    rw [Q_scale,div_pow,Real.sq_sqrt a.le]
    field_simp
    norm_num
  have c : m.powerCell w i (t • v) := by
    intro j
    have z := h.center i j
    rw [zero_dot] at z
    rw [dot_smul]
    exact le_trans (mul_le_mul_of_nonneg_left (mul_nonpos_of_nonneg_of_nonpos b (no j))
      (by norm_num : (0:ℝ) ≤ 2)) z
  linarith only [e,c.close h,h.limit i]

lemma reach [Fintype V] (h : m.Admissible w) (u : m.powerCell w i p)
    {v : Point} (ne : v ≠ 0) :
    ∃ (k : V) (t : ℝ), 0 < dot v (m.d i k) ∧
      m.powerCell w i (p+t • v) ∧ m.Tie w i k (p+t • v) := by
  let D (j : V) := 2*dot v (m.d i j)
  let a (j : V) := m.height w i j - 2*dot p (m.d i j)
  let S := Finset.univ.filter (fun j => 0 < D j)
  have se : S.Nonempty := by
    obtain ⟨j,jp⟩ := positive h i ne
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,mul_pos (by norm_num) jp⟩⟩
  obtain ⟨k,km,kmin⟩ := S.exists_min_image (fun j => a j / D j) se
  have kp := (mem_filter.mp km).2
  let t := a k/D k
  have tp : 0 ≤ t := div_nonneg (sub_nonneg.mpr (u k)) kp.le
  refine ⟨k,t,pos_of_mul_pos_right kp (by norm_num : (0:ℝ) ≤ 2),?_,?_⟩
  · intro j
    have q : t*D j ≤ a j := by
      by_cases b : 0 < D j
      · exact (le_div_iff₀ b).mp (kmin j (mem_filter.mpr ⟨mem_univ _,b⟩))
      · exact (mul_nonpos_of_nonneg_of_nonpos tp (le_of_not_gt b)).trans (sub_nonneg.mpr (u j))
    rw [dot_add,dot_smul]
    unfold D a at q
    linarith only [q]
  · have q : t*D k = a k := div_mul_cancel₀ _ kp.ne'
    unfold Tie
    rw [dot_add,dot_smul]
    unfold D a at q
    linarith only [q]

theorem active_exists [Fintype V] (h : m.Admissible w) (i : V) : ∃ j, m.Active w i j := by
  obtain ⟨k,t,p,a,b⟩ := reach h (h.center i) (v:=((1,0):Point)) (by simp)
  refine ⟨k,?_,_,a,b⟩
  intro e
  simp [e,m.self] at p

theorem Active.face [Fintype V] (a : m.Active w i j) (h : m.Admissible w) :
    ∃ k, m.Face w i j k := by
  obtain ⟨ne,p,u,r⟩ := a
  have nn : turn (m.d i j) ≠ 0 := by
    intro n
    have z : m.d i j = 0 := by
      have f := congrArg Prod.fst n
      have g := congrArg Prod.snd n
      exact point_eq g (by simpa [turn] using f)
    unfold Tie at r
    rw [z,dot_zero,mul_zero] at r
    exact (h.separated ne).ne r
  obtain ⟨k,t,b,c,d⟩ := reach h u nn
  rw [turn_dot] at b
  refine ⟨k,b,_,c,?_,d⟩
  unfold Tie at r ⊢
  simpa only [dot_add,dot_smul,turn_dot,cut_self,mul_zero,add_zero] using r

lemma Face.excludes (f : m.Face w i j k) (h : m.Simple w)
    (a : m.Active w i l) (b : 0 ≤ cut (m.d i j) (m.d i l))
    (c : 0 ≤ cut (m.d i l) (m.d i k)) : l = j ∨ l = k := by
  by_contra! ne
  obtain ⟨ni,p,u,v⟩ := a
  let q := m.tiePoint w i j k
  obtain ⟨g,x,y⟩ := f.ok
  have strict : 2 * dot q (m.d i l) < m.height w i l :=
    lt_of_le_of_ne (g l) (h _ _ _ _ f ni.symm ne.1 ne.2)
  have s1 : dot (p-q) (m.d i j) ≤ 0 := by
    rw [dot_sub]; unfold Tie at x; unfold q; linarith only [x,u j]
  have s2 : dot (p-q) (m.d i k) ≤ 0 := by
    rw [dot_sub]; unfold Tie at y; unfold q; linarith only [y,u k]
  have s3 : 0 < dot (p-q) (m.d i l) := by
    rw [dot_sub]; unfold Tie at v; linarith only [strict,v]
  have m1 := mul_pos f.1 s3
  rw [relation] at m1
  exact (not_lt_of_ge (add_nonpos (mul_nonpos_of_nonneg_of_nonpos c s1)
    (mul_nonpos_of_nonneg_of_nonpos b s2))) m1

theorem Face.unique (h : m.Simple w) (f : m.Face w i j k) (g : m.Face w i j l) : k = l := by
  rcases le_total 0 (cut (m.d i k) (m.d i l)) with e|e
  · exact (g.excludes h f.other f.1.le e).resolve_left f.distinct.2.2.symm
  rw [cut_swap] at e
  exact ((f.excludes h g.other g.1.le (by linarith)).resolve_left g.distinct.2.2.symm).symm

/-- The face formulation excludes every four-way minimum, including a
putative tie of four collinear centers. -/
theorem Simple.no_four [Fintype V] (s : m.Simple w) (h : m.Admissible w) :
    m.NoFour w := by
  intro i j k l p ij ik jk li lj lk u v t z
  rcases lt_trichotomy 0 (cut (m.d i j) (m.d i k)) with a|a|a
  · have f : m.Face w i j k := ⟨a,p,u,v,t⟩
    have e : p = m.tiePoint w i j k := solve a v t
    exact s i j k l f li lj lk (e ▸ z)
  · have hj : 0 < dot p (m.d i j) := by
      unfold Tie at v
      linarith only [v,h.separated ij]
    have hk : 0 < dot p (m.d i k) := by
      unfold Tie at t
      linarith only [t,h.separated ik]
    have aj : m.Active w i j := ⟨ij,p,u,v⟩
    have ak : m.Active w i k := ⟨ik,p,u,t⟩
    obtain ⟨b,f⟩ := aj.face h
    have r := mul_pos f.1 hk
    rw [relation,← a,zero_mul,add_zero] at r
    have pos : 0 < cut (m.d i k) (m.d i b) := pos_of_mul_pos_left r hj.le
    have e := (f.excludes s ak a.le pos.le).resolve_left jk.symm
    rw [e,cut_self] at pos
    exact (lt_irrefl _ pos)
  · have b : 0 < cut (m.d i k) (m.d i j) := by rw [cut_swap]; linarith
    have f : m.Face w i k j := ⟨b,p,u,t,v⟩
    have e : p = m.tiePoint w i k j := solve b t v
    exact s i k j l f li lk lj (e ▸ z)

/-- The exact hypotheses on the diagram. The lower increment may even be zero. -/
theorem regular_iff [Fintype V] :
    m.Regular w ↔ m.Admissible w ∧ m.NoFour w ∧ m.Stable w :=
  ⟨fun h => ⟨h.toAdmissible,h.simple.no_four h.toAdmissible,h.stable⟩,
   fun ⟨h,n,s⟩ => ⟨h,n.simple,s⟩⟩

end Disk123.Power.Frame
