import Engine

/-! Generate the two independent input files for the kernel checks.
The verifier works with arbitrary proposals for both files. -/

open Disk123.Word Disk123.Fan Disk123.Table
def grab (L : IO.FS.Handle) (book : Book) (w : Core) (n : Nat) :
    Nat → Int → Int → List Four → IO Unit
  | 0, _, _, _ => throw (IO.userError "failed")
  | k+1, a, b, ts => do
    let v := limits w n a b
    let id := (((w.i.val*3+w.j.val)*3+w.k.val)*3+w.l.val)
    let mut u := ""
    let mut fails := []
    let mut easy : Nat := 0
    for s in ts do
      let t := w.patch s
      let c := costs book v t
      if c.x 81+c.y 81+c.z 81+c.t 81 > v.price then
        if joint c v.price then
          u := u ++ " " ++ toString ((downKey t)%81)
        else fails := s::fails
      else easy := easy + (1 <<< (downKey t % 81))
    L.putStrLn s!"{id} {n} {a} {b} {v.x.down} {v.x.up} {v.y.down} {v.y.up} {v.z} {v.t} {v.price} {easy}{u}"
    if !fails.isEmpty then
       let m := (a+b)/2
       grab L book w n k a m fails
       grab L book w n k m b fails

@[noinline] def dump (path : String) (book : Book) : IO Unit := do
  let f ← IO.FS.Handle.mk (path++"/bids.txt") .write
  let g ← IO.FS.Handle.mk (path++"/limits.txt") .write
  for k in [:13851] do
    for j in [:82] do
      for x in book.read k j do
        f.putStrLn s!"{k} {j} {x.cap} {x.rate}"
  f.flush
  (← IO.getStderr).putStrLn "bids ready"
  for i in ([0,1,2] : List Letter) do
    for j in ([0,1,2] : List Letter) do
      for k in ([0,1,2] : List Letter) do
        for l in ([0,1,2] : List Letter) do
          let w := Core.mk i j k l
          for n in List.range 40 do
            grab g book w n 17 (5000000*n) (5000000*((n:Int)+1)) quads
  g.flush

def main (args : List String) : IO Unit := do
  match args with
  | [path] =>
    IO.FS.createDirAll path
    dump path (everything.run Book.empty)
  | _ => throw (IO.userError "expected output directory")
