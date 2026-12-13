import Certified.Triangles.Guide

/-!
The proof objects storing large trees are cut into independent chunks.
A chunk checks a subtree by definitional reduction. A join is valid
only for the two halves of precisely the same region.
-/
namespace Disk123.Guided
open Disk123.Fixed Disk123.Table

inductive Cover (u : Int) : Region → Prop where
 | leaf (v : Region) (n p : Nat) (ok : tree u n v p = 1) : Cover u v
 | node (v : Region) (l : Cover u (v.branch v.a.left)) (r : Cover u (v.branch v.a.right)) :
     Cover u v

def box (i j k : Letter) (a b c d e f : Nat) : Region :=
  ⟨i,j,k,⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩

end Disk123.Guided
