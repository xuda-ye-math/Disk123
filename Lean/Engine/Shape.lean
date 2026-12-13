import Engine.Fixed

/-! Numerical expressions on triangle boxes. -/
namespace Disk123.Fixed
open Disk123.Table Disk123.Power
def segment (x : Int) := (x / 5000000).toNat
def topRange (f : Nat → Int) (i : Nat) : Nat → Int
  | 0 => f i
  | n+1 => max (f (i+n+1)) (topRange f i n)
structure Line where
  f : Nat
  y : Nat
  H : Int
  g : Int
  a : B
  deriving Repr

namespace Line
variable (s : Line)
def atNode (n : Nat) : Int :=
  (((entry s.f n:Int)*S + (entry s.y n:Int)*s.H)*S -
    100000*s.g*(5000000*n - s.a.l))

def peak (n : Nat) : Int :=
  let p := s.atNode n
  let d := s.atNode (n+1) - p
  p*S + max ((max 0 (20*s.a.l - n*S))*d) ((min S (20*s.a.u - n*S))*d)

def total := topRange s.peak (segment s.a.l) (segment s.a.u - segment s.a.l)

def denom : Int := 100000*S*S
def bill := -(-s.total/denom)

end Line

def radB (i : Letter) := B.num (i.val+1)
def opt : B := ⟨91629785,91629786⟩
def double : B := B.num 2
def half : B := B.point 50000000
def quart : B := B.point 25000000
def fourA (x y z : B) := ((x+y+z)*(y+z-x)*(z+x-y)*(x+y-z)).sqrt
def cosBox (x y z : B) : B :=
  let d := double*x*z
  if 0 < d.l then (x*x+z*z-y*y)/d else ⟨-S,S⟩
def energyBox (k i j : Letter) (x y z : B) :=
  let t := radB k
  let u := radB i
  let v := radB j
  opt*(fourA x y z*quart) -
    (t*t*(cosBox y x z).acos + u*u*(cosBox x y z).acos + v*v*(cosBox x z y).acos)*half
def tight (i j k : Letter) := energyBox k i j (radB i + radB j) (radB j + radB k) (radB i + radB k)
def scaledNum (D p q s x y z : B) :=
  let X := x*x
  let Y := y*y
  let Z := z*z
  X*(D*(Y+Z-X)+(p+q-double*s))+(p-q)*(Y-Z)
def w (i : Letter) := B.num ((i.val+2)^2)
def moment (i j k : Letter) (x y z : B) := scaledNum (B.num 1) (w i) (w j) (w k) x y z
def cap (i j : Letter) (x : B) :=
  let u := radB i+radB j+double
  let v := radB i-radB j
  (u*u-x*x)*(x*x-v*v)

end Disk123.Fixed
