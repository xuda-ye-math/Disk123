import Engine.Labels

/-! Fixed-point arithmetic with scale 10^8. For the enclosure proofs
see Disk123.Enclosures.Arithmetic and Disk123.Enclosures.Cosine. -/
namespace Disk123.Fixed
def S : Int := 100000000
def root (a : Int) : Int := (a*S).toNat.sqrt
structure B where
  l : Int
  u : Int
  deriving Repr

namespace B
def point (n : Int) : B := ⟨n,n⟩
def num (n : Nat) : B := point (n*S)
def pi : B := ⟨314159265,314159266⟩
def join (a b : B) : B := ⟨min a.l b.l, max a.u b.u⟩
def meet (a b : B) : B := ⟨max a.l b.l, min a.u b.u⟩
instance : Add B := ⟨fun a b => ⟨a.l+b.l, a.u+b.u⟩⟩
instance : Sub B := ⟨fun a b => ⟨a.l-b.u, a.u-b.l⟩⟩
instance : Neg B := ⟨fun a => ⟨-a.u,-a.l⟩⟩
def prod (a b : B) : B :=
  let p := a.l*b.l
  let q := a.l*b.u
  let s := a.u*b.l
  let t := a.u*b.u
  ⟨min (min p q) (min s t)/S,- (-(max (max p q) (max s t))/S)⟩
instance : Mul B := ⟨prod⟩
def quot (a b : B) : B :=
  ⟨min (a.l*S/b.l) (a.l*S/b.u), - min (-a.u*S/b.l) (-a.u*S/b.u)⟩
instance : Div B := ⟨quot⟩
def sqrt (a : B) : B := ⟨root a.l,root a.u+1⟩

end B

def polynomial (b : Int) :=
  let t := b*b
  (2092278988800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 - t *
    (104613949440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 - t *
    (871782912000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 - t *
    (2905943040000000000000000000000000000000000000000000000000000000000000000000000000000000000 - t *
    (5189184000000000000000000000000000000000000000000000000000000000000000000 - t *
    (5765760000000000000000000000000000000000000000000000000 - t *
    (4368000000000000000000000000000000000 - t *
    (2400000000000000000 - t *
    1))))))))
def unitCos : Int := 20922789888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def bisect (q : Int) : Nat → Int → Int → Int
 | 0, _, b => b
 | n+1, a, b =>
    let m := (a+b)/2
    if polynomial m ≤ q then bisect q n a m else bisect q n m b

def upper (q : Int) : Int := bisect (q * unitCos) 26 0 314159266

namespace B
def acos (a : B) : B := ⟨pi.l - upper (-a.u),upper a.l⟩
end B

end Disk123.Fixed
