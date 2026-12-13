import Engine.Fixed

/-! Angle units, three-by-three min-plus matrices and the transition graph.
The proofs about these definitions are in Disk123.Words.Units and Disk123.Words.Matrix. -/
namespace Disk123.Word
open Disk123.Table Disk123.Fixed
def Q : Int := 1000000000000
def pairAt (p : Nat) (a b c e f g : Int) :=
  if p=1 then a else if p=2 then b else if p=3 then c else if p=4 then e else if p=6 then f else g

def turn (i j k : Letter) :=
  let p := pair j k
  if i.val=0 then pairAt p 1047197551196 1230959417340 1318116071652 1459455312453 1570796326794 1696124157962
  else if i.val=1 then pairAt p 679673818908 841068670567 927295218001 1047197551196 1159279480727 1287002217586
  else pairAt p 505360510284 643501108793 722734247813 823033692134 927295218001 1047197551196

def floorQ (i j k : Letter) :=
  let p := pair j k
  (if i.val=0 then pairAt p 520 520 520 870 960 1130
  else if i.val=1 then pairAt p 335 335 335 720 760 960
  else pairAt p 250 250 250 580 630 840) * 1000000000

def share (i j k : Letter) :=
  let p := pair j k
  if i.val=0 then pairAt p 538 (-1232) (-1852) (-1530) (-4971) (-8942) * 10000000
  else if i.val=1 then pairAt p 25890000000 9490000000 4603554810 21660000000 2980000000 23692890374
  else pairAt p (-653) 715 475 5114 2611 4627 * 10000000

def toll (p : Patch) := share p.i p.j p.l + ((raw p:Int)-10000)*10000000

def circle : Int := 6283185307179
def cutoff (i : Letter) : Int := if i.val=1 then 7*Q else 4*Q
def limit (i : Letter) : Int := if i.val=0 then 0 else if i.val=1 then 10626549 else 13111062

structure Three (α : Type) where
  x : α
  y : α
  z : α
  deriving Repr

namespace Three
variable {α : Type}
@[inline] def mk' (f : Letter → α) : Three α := ⟨f 0,f 1,f 2⟩
@[inline] def get (v : Three α) (i : Letter) : α :=
  if i.val=0 then v.x else if i.val=1 then v.y else v.z
end Three
abbrev Mat := Three (Three Int)
namespace Mat

@[inline] def make (f : Letter → Letter → Int) : Mat :=
  Three.mk' (fun i => Three.mk' (f i))
@[inline] def atPos (v : Mat) (i j : Letter) := (v.get i).get j
def unit : Mat := make fun i j => if i=j then 0 else 100000000000000
def times (u v : Mat) : Mat :=
  make fun i j =>
    min (atPos u i 0 + atPos v 0 j)
      (min (atPos u i 1 + atPos v 1 j) (atPos u i 2 + atPos v 2 j))

def closed (u v : Mat) : Int :=
  let h i := min (atPos u i 0 + atPos v 0 i)
    (min (atPos u i 1 + atPos v 1 i) (atPos u i 2 + atPos v 2 i))
  min (h 0) (min (h 1) (h 2))

end Mat
structure Four where
  p : Letter
  a : Letter
  k : Letter
  j : Letter
  deriving Repr, DecidableEq

def Four.next (s : Four) (l : Letter) : Four := ⟨s.a,s.k,s.j,l⟩
def Four.patch (s : Four) (i b c e : Letter) : Patch :=
  ⟨i,s.k,s.a,s.j,s.p,b,c,e⟩

abbrev Grid (α : Type) := Three (Three (Three (Three α)))
def grid {α : Type} (f : Four → α) : Grid α :=
  Three.mk' fun p => Three.mk' fun a => Three.mk' fun k => Three.mk' fun j => f ⟨p,a,k,j⟩
@[inline] def fetch {α : Type} (v : Grid α) (s : Four) : α :=
  (((v.get s.p).get s.a).get s.k).get s.j
structure Data where
  lo : Int
  hi : Int
  fl : Int
  m : Mat
  deriving Repr

namespace Data
def unit : Data := ⟨0,0,0,Mat.unit⟩
def mul (u v : Data) : Data := ⟨u.lo+v.lo,u.hi+v.hi,u.fl+v.fl,Mat.times u.m v.m⟩
def edge (i : Letter) (s : Four) (b : Letter) : Data :=
  let z := turn i s.k s.j
  ⟨z,z+1,floorQ i s.k s.j,Mat.make (fun c e => toll (s.patch i b c e))⟩
end Data

def graph (i : Letter) : Grid (Three Data) := grid (fun s => Three.mk' (Data.edge i s))
abbrev Graph := Grid (Three Data)
@[inline] def readArc (g : Graph) (s : Four) (b : Letter) := (fetch g s).get b

end Disk123.Word
