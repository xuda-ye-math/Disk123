import Disk123.Plane.Coverage
import Disk123.Fans.Allocation

/-!
An explicit interface from a finite oriented triangle mesh to LocalData.
This is useful for checking the bookkeeping of the four roles at each edge.
It does NOT certify the two large interval computations or construct the mesh.
-/
noncomputable section
open Real Set Finset
open scoped Classical
namespace Disk123

variable {V E : Type}

/-- A single contribution to a vertex or edge, extended by zero. -/
def atIndex (v : V) (amount : ℝ) (u : V) : ℝ := if u = v then amount else 0

lemma sum_atIndex [Fintype V] (v : V) (amount : ℝ) :
    (∑ u, atIndex v amount u) = amount := by simp [atIndex]

lemma sum_mul_atIndex [Fintype V] (f : V → ℝ) (v : V) (a : ℝ) :
    (∑ u, f u * atIndex v a u) = f v * a := by simp [atIndex, mul_ite]

lemma atIndex_nn (v : V) {amount : ℝ} (ha : 0 ≤ amount) (u : V) :
    0 ≤ atIndex v amount u := by unfold atIndex; split <;> linarith

/-- Face vertices are a,b,c. The edges opposite them are x,y,z. -/
structure Face (V E : Type) where
  a : V
  b : V
  c : V
  x : E
  y : E
  z : E

structure Charges where
  f : ℝ → ℝ → ℝ → ℝ → ℝ
  eta : ℝ → ℝ → ℝ → ℝ

namespace Face
variable (t : Face V E) (r : V → ℝ) (h : E → ℝ) (C : Charges)

def next : Face V E := ⟨t.b,t.c,t.a,t.y,t.z,t.x⟩
@[simp] lemma next_three : t.next.next.next = t := rfl

def all (p : Face V E → Prop) := p t ∧ p t.next ∧ p t.next.next
lemma rotate {p : Face V E → Prop} (q : t.all p) : t.next.all p := ⟨q.2.1,q.2.2,q.1⟩
def vertexSum (f : Face V E → ℝ) (v : V) :=
  atIndex t.a (f t) v + atIndex t.b (f t.next) v + atIndex t.c (f t.next.next) v
def edgeSum (f : Face V E → ℝ) (e : E) :=
  atIndex t.x (f t) e + atIndex t.y (f t.next) e + atIndex t.z (f t.next.next) e
def total (f : Face V E → ℝ) := f t + f t.next + f t.next.next
lemma sum_vertexSum [Fintype V] (f : Face V E → ℝ) :
    (∑ v, t.vertexSum f v) = t.total f := by
  simp [vertexSum,total,sum_add_distrib,sum_atIndex]
lemma sum_edgeSum [Fintype E] (f : Face V E → ℝ) :
    (∑ e, t.edgeSum f e) = t.total f := by
  simp [edgeSum,total,sum_add_distrib,sum_atIndex]

lemma vertex_sub (f g : Face V E → ℝ) (v : V) :
    t.vertexSum f v - t.vertexSum g v = t.vertexSum (fun u => f u - g u) v := by
  unfold vertexSum atIndex
  split_ifs <;> ring

lemma vertex_mono {f g : Face V E → ℝ} (p : t.all (fun u => f u ≤ g u)) (v : V) :
    t.vertexSum f v ≤ t.vertexSum g v := by
  obtain ⟨a,b,c⟩ := p
  unfold vertexSum atIndex
  split_ifs <;> linarith

lemma vertex_nn {f : Face V E → ℝ} (p : t.all (fun u => 0 ≤ f u)) (v : V) :
    0 ≤ t.vertexSum f v := by
  obtain ⟨a,b,c⟩ := p
  exact add_nonneg (add_nonneg (atIndex_nn _ a _) (atIndex_nn _ b _)) (atIndex_nn _ c _)

lemma vertex_interchange [Fintype E] (f : Face V E → E → ℝ) (v : V) :
    (∑ e, t.vertexSum (fun u => f u e) v) = t.vertexSum (fun u => ∑ e, f u e) v := by
  unfold vertexSum atIndex
  split_ifs <;> simp [sum_add_distrib]

def len := r t.b + r t.c + h t.x
def angle := ang (t.next.next.len r h) (t.len r h) (t.next.len r h)
def tightAngle := ang (r t.a+r t.b) (r t.b+r t.c) (r t.a+r t.c)
def faceArea := area (t.len r h) (t.next.len r h) (t.next.next.len r h)
def faceEnergy :=
  energy optimum (r t.a) (r t.b) (r t.c) (t.len r h) (t.next.len r h) (t.next.next.len r h)
def baseEnergy :=
  energy optimum (r t.a) (r t.b) (r t.c) (r t.b+r t.c) (r t.a+r t.c) (r t.a+r t.b)
def floorA := angleFloor (r t.a) (r t.b) (r t.c)
def cap := π - t.next.floorA r - t.next.next.floorA r
def part := allocation (r t.a) (r t.b) (r t.c)
def fee := C.f (r t.b) (r t.c) (r t.a) (h t.x)

lemma angle_eq :
    t.angle r h = ang (r t.a+r t.b+h t.z) (r t.b+r t.c+h t.x) (r t.a+r t.c+h t.y) := by
  simp only [angle,len,next,add_comm (r t.c) (r t.a)]

lemma sector [Fintype V] :
    t.faceEnergy r h = optimum * t.faceArea r h -
      (∑ v, r v ^ 2 * t.vertexSum (fun u => u.angle r h) v)/2 := by
  unfold faceEnergy energy faceArea vertexSum
  simp only [mul_add,sum_add_distrib,sum_mul_atIndex (fun v => r v ^ 2)]
  unfold angle
  rw [next_three,ang_rev (t.next.next.len r h) (t.len r h),
    ang_rev (t.next.len r h) (t.next.next.len r h)]

variable {r h}
lemma angle_sum (hr : ∀ v, radius (r v)) (hh : ∀ e, h e ∈ Ico (0:ℝ) 2) :
    t.angle r h + t.next.angle r h + t.next.next.angle r h = π := by
  have box := disks_box (hr t.a) (hr t.b) (hr t.c) (hh t.z) (hh t.x) (hh t.y)
  have tri : Tri (t.next.next.len r h) (t.len r h) (t.next.len r h) := by
    have h' := box.tri _ ⟨box.hx,le_rfl⟩ _ ⟨box.hy,le_rfl⟩ _ ⟨box.hz,le_rfl⟩
    simpa only [len,next,add_comm (r t.c) (r t.a)] using h'
  have hs := tri.angle_sum
  unfold angle
  simp only [next_three]
  rw [ang_rev (t.next.len r h) (t.next.next.len r h)]
  rw [ang_rev (t.len r h) (t.next.len r h)]
  linarith only [hs]

variable (r h)
def down (e : E) :=
  let x := r t.a + r t.b
  let y := r t.b + r t.c
  let z := r t.a + r t.c
  atIndex t.z (loss x y z (x+h t.z) (t.floorA r)) e +
  atIndex t.y (loss z y x (z+h t.y) (t.floorA r)) e
def up (e : E) :=
  let x := r t.a + r t.b
  let y := r t.b + r t.c
  let z := r t.a + r t.c
  atIndex t.x (max 0 (opposite x y z (y+h t.x) (t.cap r))) e +
  atIndex t.z (surplus x y z (x+h t.z)) e +
  atIndex t.y (surplus z y x (z+h t.y)) e

variable {r h}
lemma nonneg (hr : ∀ v, radius (r v)) (hh : ∀ e, h e ∈ Ico (0:ℝ) 2) (e : E) :
    0 ≤ t.down r h e ∧ 0 ≤ t.up r h e := by
  have b := disks_box (hr t.a) (hr t.b) (hr t.c) (hh t.z) (hh t.x) (hh t.y)
  constructor
  · exact add_nonneg (atIndex_nn _ (le_max_left _ _) _) (atIndex_nn _ (le_max_left _ _) _)
  · exact add_nonneg (add_nonneg (atIndex_nn _ (le_max_left _ _) _)
      (atIndex_nn _ (surplus_nonneg b.tight b.hx) _))
      (atIndex_nn _ (surplus_nonneg b.tight.rev b.hz) _)

lemma local_angle [Fintype E] (hr : ∀ v, radius (r v)) (hh : ∀ e, h e ∈ Ico (0:ℝ) 2)
    (hc : t.all (fun u => u.floorA r ≤ u.angle r h)) :
    t.tightAngle r - t.angle r h ≤ ∑ e, t.down r h e ∧
    t.angle r h - t.tightAngle r ≤ ∑ e, t.up r h e := by
  have hi : t.angle r h ≤ t.cap r := by
    unfold cap
    linarith only [hc.2.1,hc.2.2,t.angle_sum hr hh]
  have ha := angular_bounds (hr t.a) (hr t.b) (hr t.c) (hh t.z) (hh t.x) (hh t.y)
    (lo := t.floorA r) (hi := t.cap r)
    (by rw [← t.angle_eq r h]; exact ⟨hc.1,hi⟩)
  simp only [tightAngle,angle_eq,down,up,sum_add_distrib,sum_atIndex]
  exact ⟨ha.1,ha.2.trans (add_le_add (add_le_add (le_max_right _ _) le_rfl) le_rfl)⟩

end Face
end Disk123
