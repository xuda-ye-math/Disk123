import Engine.Edge
import Certified.Fans.Pool

/-!
The read-only menu is an arbitrary list of nonnegative (cap, rate)
pairs for each slot of the mutable book. The two proofs about it are
independent: it covers every write, and it fits the budget. No facts
about the compression format or the origin of its bits are assumed.
-/
namespace Disk123.Catalog
open Disk123.Word Disk123.Table Disk123.Fan

def code (j : Nat) : Nat :=
  let k := j / 82
  let group := (keys (k / 512) >>> (13 * (k % 512))) % 8192
  (links (group / 4) >>> (22 * (82 * (group % 4) + j % 82))) % 4194304
def word (c : Nat) :=
  let p := c / 16
  values (p / 128) >>> (56 * (p % 128))
def bids : Nat → Nat → List Bid
  | 0, _ => []
  | n+1, w => Bid.mk (w % 134217728 : Nat) ((w >>> 27) % 536870912 : Nat) ::
      bids n (w >>> 56)

def menu (j : Nat) : List Bid :=
  let c := code j
  bids (c % 16) (word c)
def atSlot (k s : Nat) := menu (slot k s)
def sufficient (x : Bid) (l : List Bid) : Bool :=
  l.any fun y => Nat.ble x.cap.toNat y.cap.toNat && Nat.ble x.rate.toNat y.rate.toNat
def fits (k s : Nat) (x : Bid) :=
  sufficient x (atSlot k 81) && sufficient x (atSlot k s)

def logOK (w : Seed) (neg : Bool) (gap cost : Int) (e c u f : Letter) : Bool :=
  if needed w.i neg gap cost then
    let t := w.patch c u
    let b := quoted gap cost
    let r := row (w.left e) (w.right f)
    if neg then fits (downKey t) r b
    else fits (upKey t) r b && fits (opKey t) (row (w.before c) (w.after f)) b
  else true

def storeOK (a : Front) (m : Mat) (neg : Bool) (gap : Int) : Bool :=
  all3 fun e => all3 fun c => all3 fun u => all3 fun f =>
    logOK a.w neg gap (actual a m e c u f) e c u f

def inspectOK (a : Front) (m : Data) : Bool :=
  let l := a.summary.lo + m.lo
  let h := a.summary.hi + m.hi
  let neg := decide (circle+1 < l)
  let gap := if neg then l-(circle+1) else circle-h
  if !exclude a.w.i l (a.summary.fl + m.fl) && decide (0 < gap) &&
      needed a.w.i neg gap (Mat.closed a.summary.m m.m) then
    storeOK a m.m neg gap
  else true

def briefOK (g : Graph) (a : Front) (n : Nat) : Bool :=
  if dest a.w.s n a.w.t3 = a.w.s then inspectOK a (pad g a.w.s n a.w.t3)
  else true

end Disk123.Catalog
