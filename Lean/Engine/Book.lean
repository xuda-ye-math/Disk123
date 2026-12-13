import Engine.Matrix

/-! Pareto fronts of claims, indexed by the shared states. Actions only
add claims, as formalized by the invariant-preserving property Gain. -/
namespace Disk123.Word
open Disk123.Table
structure Bid where
  cap : Int
  rate : Int
  deriving Repr

def keep (x : Bid) : List Bid → List Bid
  | [] => [x]
  | y::ys =>
    if x.cap ≤ y.cap ∧ x.rate ≤ y.rate then y::ys
    else if y.cap ≤ x.cap ∧ y.rate ≤ x.rate then keep x ys
    else y::keep x ys

abbrev Tag := Letter × Letter
def idx (x : Tag) := 3*x.1.val + x.2.val
def row (a b : Tag) := 9*idx a + idx b
def downKey (t : Patch) :=
  ((state t.i t.j t.k t.l t.a*3+t.b.val)*3+t.c.val)*3+t.d.val
def upKey (t : Patch) := 6561 + downKey t
def opKey (t : Patch) := 13122 + (state t.i t.k t.j t.l t.b)*3+t.d.val

def N : Nat := 13851*82
def slot (k s : Nat) := (82*k+s)%N
structure Book where
  data : Array (List Bid)
  size : data.size = N

namespace Book
def empty : Book := ⟨Array.replicate N [],by simp⟩
def read (b : Book) (k s : Nat) :=
  b.data[slot k s]'(by rw [b.size]; exact Nat.mod_lt _ (by decide : 0 < N))
def write (b : Book) (k s : Nat) (x : Bid) : Book :=
  ⟨b.data.modify (slot k s) (keep x),by rw [Array.size_modify,b.size]⟩

def put (b : Book) (k s : Nat) (x : Bid) := (b.write k s x).write k 81 x

end Book

def Gain (u v : Book) :=
  ∀ P : Book → Prop, (∀ b k s x, P b → P (b.put k s x)) → P u → P v

theorem Gain.trans {u v w : Book} (a : Gain u v) (b : Gain v w) : Gain u w :=
  fun p g h => b p g (a p g h)

/-- An action adds bounds without removing any that have already been proved. -/
structure Action where
  run : Book → Book
  grows : ∀ b, Gain b (run b)

namespace Action
def skip : Action := ⟨id,fun _ _ _ h => h⟩
def save (k s : Nat) (x : Bid) : Action :=
  ⟨fun b => b.put k s x,fun b _ g h => g b k s x h⟩
def seq (u v : Action) : Action :=
  ⟨fun b => v.run (u.run b),fun b => (u.grows b).trans (v.grows _)⟩
@[noinline] def delay (f : Unit → Action) : Action :=
  ⟨fun b => (f ()).run b,fun b => (f ()).grows b⟩
def all (f : Letter → Action) : Action :=
  seq (delay fun _ => f 0) (seq (delay fun _ => f 1) (delay fun _ => f 2))

end Action

end Disk123.Word
