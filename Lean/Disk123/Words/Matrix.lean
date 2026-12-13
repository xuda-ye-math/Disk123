import Disk123.Words.Units

/-! A transition reads four consecutive neighbours and appends one.
A three-by-three min-plus matrix retains the boundary values of the
other label on the first and last edge of a path. -/
namespace Disk123.Word
open Disk123.Table

namespace Three
variable {α : Type}
@[simp] theorem at_mk (f : Letter → α) (i : Letter) : (mk' f).get i = f i := by
  fin_cases i <;> rfl
end Three

namespace Mat

@[simp] lemma at_make (f : Letter → Letter → ℤ) (i j) : atPos (make f) i j = f i j := by
  simp [make,atPos]

lemma le_sum (u v : Mat) (i j k : Letter) :
    atPos (times u v) i k ≤ atPos u i j + atPos v j k := by
  rw [times,at_make]
  fin_cases j
  · exact min_le_left _ _
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (min_le_right _ _)

lemma closed_le (u v : Mat) (i j : Letter) :
    closed u v ≤ atPos u i j + atPos v j i := by
  refine le_trans (b:=atPos (times u v) i i) ?_ (le_sum u v i j i)
  rw [times,at_make]
  fin_cases i
  · exact min_le_left _ _
  · exact le_trans (min_le_right _ _) (min_le_left _ _)
  · exact le_trans (min_le_right _ _) (min_le_right _ _)
end Mat

@[simp] lemma fetch_grid {α : Type} (f : Four → α) (s : Four) : fetch (grid f) s = f s := by
  simp [fetch,grid]

@[simp] lemma read_graph (i : Letter) (s : Four) (b : Letter) :
    readArc (graph i) s b = Data.edge i s b := by simp [readArc,graph]

/-- The three exact contributions, accumulated in the real numbers. -/
@[ext] structure V where
  angle : ℝ
  floor : ℝ
  cost : ℝ

noncomputable section
instance : Add V := ⟨fun u v => ⟨u.angle+v.angle,u.floor+v.floor,u.cost+v.cost⟩⟩
instance : Zero V := ⟨⟨0,0,0⟩⟩

@[simp] lemma angle_add (u v : V) : (u+v).angle = u.angle+v.angle := rfl
@[simp] lemma cost_add (u v : V) : (u+v).cost = u.cost+v.cost := rfl
@[simp] lemma floor_add (u v : V) : (u+v).floor = u.floor+v.floor := rfl
@[simp] lemma V_zero (u : V) : u+0 = u := by ext <;> simp [show (0 : V).angle = 0 by rfl,show (0 : V).floor = 0 by rfl,show (0 : V).cost = 0 by rfl]
@[simp] lemma zero_V (u : V) : 0+u = u := by ext <;> simp [show (0 : V).angle = 0 by rfl,show (0 : V).floor = 0 by rfl,show (0 : V).cost = 0 by rfl]
lemma V_assoc (u v w : V) : (u+v)+w = u+(v+w) := by
  cases u; cases v; cases w
  change V.mk ((_+_)+_) ((_+_)+_) ((_+_)+_) = V.mk (_+(_+_)) (_+(_+_)) (_+(_+_))
  simp only [add_assoc]

def arc (i : Letter) (s : Four) (b c e : Letter) : V :=
  ⟨θ i s.k s.j,angleFloor (R i) (R s.k) (R s.j),
    allocation (R i) (R s.k) (R s.j) + W (s.patch i b c e)⟩

structure Covers (x : Data) (c e : Letter) (v : V) : Prop where
  lo : d x.lo ≤ v.angle
  hi : v.angle ≤ d x.hi
  fl : d x.fl ≤ v.floor
  cost : d (Mat.atPos x.m c e) ≤ v.cost

lemma unit_cover (c : Letter) : Covers Data.unit c c 0 := by
  constructor <;> simp [Data.unit,Mat.unit] <;> exact le_rfl
lemma edge_cover (i : Letter) (s : Four) (b c e : Letter) :
    Covers (Data.edge i s b) c e (arc i s b c e) := by
  refine ⟨(angle_bounds _ _ _).1,(angle_bounds _ _ _).2,(floor_eq _ _ _).le,?_⟩
  dsimp only [Data.edge,arc]
  rw [Mat.at_make]
  exact toll_le _

lemma Covers.mul {x y : Data} {a b c : Letter} {u v : V}
    (p : Covers x a b u) (q : Covers y b c v) : Covers (x.mul y) a c (u+v) := by
  constructor
  · rw [Data.mul,angle_add]; dsimp only; rw [d_add]; exact add_le_add p.lo q.lo
  · rw [Data.mul,angle_add]; dsimp only; rw [d_add]; exact add_le_add p.hi q.hi
  · rw [Data.mul,floor_add]; dsimp only; rw [d_add]; exact add_le_add p.fl q.fl
  · refine (d_le.mpr (Mat.le_sum x.m y.m a b c)).trans ?_
    rw [d_add]; exact add_le_add p.cost q.cost
end
end Disk123.Word
