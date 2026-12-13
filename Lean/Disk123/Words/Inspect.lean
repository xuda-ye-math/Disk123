import Disk123.Words.Charge

/-! On a narrow enough interval for the total tight angle, negative cost
forces a definite sign of the angle defect. This avoids testing equality
of transcendental numbers. -/
noncomputable section
namespace Disk123.Word
open Real Disk123.Table Disk123.Fixed
variable {i : Letter} {w : Seed} {e c u f : Letter} {v : V}

lemma separated {l h : ℤ} (p : Admissible i v) (k : v.cost < 0)
    (hl : d l ≤ v.angle) (hh : v.angle ≤ d h) (wh : h-l ≤ 25) :
    let neg := decide (circle+1 < l)
    let gap := if neg then l-(circle+1) else circle-h
    (neg = true ↔ 2*π < v.angle) ∧ 0 < gap ∧ d gap ≤ |2*π-v.angle| := by
  have close : 1/10000000 < |2*π-v.angle| := lt_of_not_ge (fun q => k.not_ge (p.near q))
  have un : d h - d l ≤ 25 / 1000000000000 := by
    rw [← d_sub]; exact (d_le.mpr wh).trans (by norm_num [d])
  have cp := circle_lo
  have cq := circle_hi
  have wd : d (circle+1) - d circle = 1 / 1000000000000 := by norm_num [circle,d]
  by_cases h' : 2*π < v.angle
  · rw [abs_of_neg (sub_neg.mpr h')] at close ⊢
    have large : circle+1 < l := by
      by_contra! q
      linarith only [close,hh,un,cp,wd,d_le.mpr q]
    simp only [large,decide_true,ite_true,h',iff_self,true_and,d_sub]
    exact ⟨by omega,by linarith only [hl,cq]⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr (not_lt.mp h'))] at close ⊢
    have small : h < circle := by
      by_contra! q
      linarith only [close,hl,un,cq,wd,d_le.mpr q]
    have other : ¬circle+1 < l := not_lt.mpr (d_le.mp (hl.trans ((not_lt.mp h').trans cq)))
    simp only [other,decide_false,Bool.false_eq_true,ite_false,h',iff_self,true_and,d_sub]
    exact ⟨by omega,by linarith only [hh,cp]⟩

def lead (w : Seed) (e c u f : Letter) :=
  arc w.i w.s w.l e c + arc w.i w.t1 w.b c u + arc w.i w.t2 w.o u f

lemma lead_cover (w : Seed) (e c u f : Letter) :
    Covers (front (graph w.i) w).summary e f (lead w e c u f) := by
  simp only [front,read_graph]
  exact ((edge_cover _ _ _ _ _).mul (edge_cover _ _ _ _ _)).mul (edge_cover _ _ _ _ _)

lemma lead_width (w : Seed) :
    (front (graph w.i) w).summary.hi - (front (graph w.i) w).summary.lo = 3 := by
  simp only [front,read_graph,Data.mul,Data.edge]
  omega

lemma lead_cost {m : Data} (x : Covers m f e v) (w : Seed) (c u : Letter) :
    d (actual (front (graph w.i) w) m.m e c u f) ≤ (lead w e c u f+v).cost := by
  simp only [actual,front,read_graph,Data.edge,Mat.at_make,d_add,lead,cost_add]
  exact add_le_add (add_le_add (add_le_add (toll_le _) (toll_le _)) (toll_le _)) x.cost

lemma closed_cost {m : Data} (x : Covers m f e v) (w : Seed) (c u : Letter) :
    d (Mat.closed (front (graph w.i) w).summary.m m.m) ≤ (lead w e c u f+v).cost := by
  refine (d_le.mpr (Mat.closed_le _ _ e f)).trans ?_
  rw [d_add]; exact add_le_add (lead_cover w e c u f).cost x.cost

theorem inspect_pays {m : Data} (x : Covers m f e v) (width : m.hi-m.lo ≤ 22)
    (ok : Admissible w.i (lead w e c u f+v)) :
    Pays (inspect (front (graph w.i) w) m) w e c u f (lead w e c u f+v) := by
  let a := front (graph w.i) w
  let l := a.summary.lo + m.lo
  let h := a.summary.hi + m.hi
  let neg := decide (circle+1 < l)
  let gap := if neg then l-(circle+1) else circle-h
  have cv := (lead_cover w e c u f).mul x
  have sl : h-l ≤ 25 := by
    have h3 : a.summary.hi-a.summary.lo = 3 := lead_width w
    unfold h l; omega
  by_cases q : Wants w.i (lead w e c u f+v)
  · obtain ⟨n,g,y⟩ := separated (l:=l) (h:=h) ok q.1 cv.lo cv.hi sl
    have j := q.required g (closed_cost x w c u) y n
    have ex := ok.check (l:=l) (a:=a.summary.fl+m.fl) cv.lo cv.fl
    have t : inspect a m = collect a m.m neg gap := by
      simp only [inspect,← show l=a.summary.lo+m.lo from rfl,← show h=a.summary.hi+m.hi from rfl,
        ← show neg=decide (circle+1 < l) from rfl,← show gap=(if neg then l-(circle+1) else circle-h) from rfl,
        show exclude a.w.i l (a.summary.fl+m.fl) = false from ex,Bool.not_false,show decide (0 < gap) = true from decide_eq_true g,
        Bool.true_and,show needed a.w.i neg gap (Mat.closed a.summary.m m.m) = true from j,ite_true]
    rw [show front (graph w.i) w = a by rfl,t]
    exact (register_pays q g (lead_cost x w c u) y n).transfer (collect_includes a m.m neg gap e c u f)
  · exact automatic q
end Disk123.Word
