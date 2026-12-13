import Disk123.Incidence.Corners

/-!
A more concrete reduction than HasLocalData: a usable witness has actual
triangles sharing vertices and edges. All the incident sums are filled in
here. This file has three kinds of hypotheses: a mesh, face tests, and
neighborhood tests. None are added as Lean axioms.
-/
noncomputable section
open Real Finset
open scoped Classical
namespace Disk123

def vertexR {s : Finset Disk} (v : s) := v.val.r

structure Mesh (L : ℝ) (s : Finset Disk) where
  nt : ℕ
  ne : ℕ
  face : Fin nt → Face s (Fin ne)
  first : Fin ne → s
  last : Fin ne → s
  gap : Fin ne → ℝ
  height : Fin nt → Fin ne → ℝ
  signed : ∀ e, 0 ≤ ∑ t, height t e
  lengths : ∀ e, gap e ∈ Set.Ico (0:ℝ) 2
  total : (∑ t, (face t).faceArea vertexR gap) = L^2
  full : ∀ v, (∑ t, (face t).vertexSum (fun f => f.angle vertexR gap) v) = 2*π

namespace Mesh
variable {L : ℝ} {s : Finset Disk} (M : Mesh L s) (C : Charges)

def actual (t : Fin M.nt) := (M.face t).vertexSum (fun f => f.angle vertexR M.gap)
def tight (t : Fin M.nt) := (M.face t).vertexSum (fun f => f.tightAngle vertexR)
def share (t : Fin M.nt) := (M.face t).vertexSum (fun f => f.part vertexR)
def quota (t : Fin M.nt) := (M.face t).edgeSum (fun f => f.fee vertexR M.gap C)
def eta (e : Fin M.ne) := C.eta (vertexR (M.first e)) (vertexR (M.last e)) (M.gap e)
def bad (t : Fin M.nt) :=
  other (vertexR (M.face t).a) (vertexR (M.face t).b) (vertexR (M.face t).c)
def down (t : Fin M.nt) (v : s) (e : Fin M.ne) :=
  (M.face t).vertexSum (fun f => f.down vertexR M.gap e) v
def up (t : Fin M.nt) (v : s) (e : Fin M.ne) :=
  (M.face t).vertexSum (fun f => f.up vertexR M.gap e) v

/-- Orienting each edge once suffices. Its transfer contributes opposite
amounts to the two endpoints. -/
def transfer (W : Fin M.ne → ℝ) (v w : s) :=
  ∑ e, ((if v = M.first e ∧ w = M.last e then W e else 0) -
         (if w = M.first e ∧ v = M.last e then W e else 0))

lemma cancel (W : Fin M.ne → ℝ) (v w : s) :
    M.transfer W v w = -M.transfer W w v := by simp [transfer,neg_sub]

/-- The face estimates and angle floors. The theorem check_allocation handles the shares. -/
structure FaceChecks : Prop where
  price : ∀ e, 0 ≤ M.eta C e
  geometry : ∀ t, (M.face t).baseEnergy vertexR +
      (∑ e, (M.quota C t e + M.eta C e * M.height t e)) ≤
      (M.face t).faceEnergy vertexR M.gap
  angles : ∀ t, (M.face t).all (fun f => f.floorA vertexR ≤ f.angle vertexR M.gap)

/-- The zero-defect test and edge budgets. Nonincident pairs have zero demand. -/
structure FanChecks (W : Fin M.ne → ℝ) : Prop where
  zero : ∀ v, defect M.tight v = 0 → 0 ≤ initial M.share (M.transfer W) v
  edge : ∀ e, (∑ v, payment (initial M.share (M.transfer W) v)
    (defect M.tight v) (change M.tight M.down M.up v e)) ≤
    (∑ t, M.quota C t e) - (1/10000)*M.gap e

variable {M C}

lemma incident_angle (rs : ∀ v : s, radius (vertexR v)) (fc : M.FaceChecks C)
    (t : Fin M.nt) (v : s) :
    M.tight t v - M.actual t v ≤ ∑ e, M.down t v e ∧
    M.actual t v - M.tight t v ≤ ∑ e, M.up t v e := by
  have a := (M.face t).local_angle rs M.lengths (fc.angles t)
  have b := (M.face t).next.local_angle rs M.lengths ((M.face t).rotate (fc.angles t))
  have c := (M.face t).next.next.local_angle rs M.lengths
    ((M.face t).next.rotate ((M.face t).rotate (fc.angles t)))
  unfold tight actual down up
  constructor
  · rw [Face.vertex_sub,Face.vertex_interchange]
    exact Face.vertex_mono _ ⟨a.1,b.1,c.1⟩ v
  · rw [Face.vertex_sub,Face.vertex_interchange]
    exact Face.vertex_mono _ ⟨a.2,b.2,c.2⟩ v

def toData (rs : ∀ v : s, radius (vertexR v)) {W : Fin M.ne → ℝ}
    (fc : M.FaceChecks C) (nc : M.FanChecks C W) : LocalData L s where
  nt := M.nt
  ne := M.ne
  area t := (M.face t).faceArea vertexR M.gap
  base t := (M.face t).baseEnergy vertexR
  bad := M.bad
  gap := M.gap
  actual := M.actual
  tight := M.tight
  share := M.share
  transfer := M.transfer W
  fee := M.quota C
  height := M.height
  eta := M.eta C
  down := M.down
  up := M.up
  total := M.total
  full := M.full
  bad_nonneg := by intro t; unfold bad other; split <;> norm_num
  gap_nonneg e := (M.lengths e).1
  price := fc.price
  signed := M.signed
  geom := by
    intro t
    have g := fc.geometry t
    rw [Face.sector] at g
    exact g
  parts := by
    intro t
    unfold share
    rw [Face.sum_vertexSum]
    exact check_allocation (rs (M.face t).a) (rs (M.face t).b) (rs (M.face t).c)
  anti := M.cancel W
  nonneg := by
    intro t v e
    have a := (M.face t).nonneg rs M.lengths e
    have b := (M.face t).next.nonneg rs M.lengths e
    have c := (M.face t).next.next.nonneg rs M.lengths e
    exact ⟨Face.vertex_nn _ ⟨a.1,b.1,c.1⟩ v,Face.vertex_nn _ ⟨a.2,b.2,c.2⟩ v⟩
  low t v := (incident_angle rs fc t v).1
  high t v := (incident_angle rs fc t v).2
  zero := nc.zero
  edge := nc.edge

end Mesh

/-- Only the data explicitly required by the reduction are recorded.
This abstract reduction leaves the choice of faces and heights to the construction. -/
def CertifiedMeshes (C : Charges) : Prop :=
  ∀ L : ℝ, 40 < L → ∀ s : Finset Disk, Periodic L s → Saturated L s →
    ∃ M : Mesh L s, M.FaceChecks C ∧ ∃ W, M.FanChecks C W

theorem mesh_reduction {C : Charges} (h : CertifiedMeshes C) : HasLocalData := by
  intro L hL s p hp
  obtain ⟨M,fc,W,nc⟩ := h L hL s p hp
  exact ⟨Mesh.toData (fun v => (p.inside v.val v.property).1) fc nc⟩

theorem maximum_of_mesh_checks {C : Charges} (h : CertifiedMeshes C) :
    IsGreatest {δ | ∃ P : Set Disk, IsPacking P ∧ density P = δ} (7 * π / 24) :=
  plane_maximum (mesh_reduction h)

end Disk123
