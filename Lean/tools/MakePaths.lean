import Engine.Edge

/-! Optional generator of lower bounds used to shorten kernel evaluation.
Each of the 162 rows is checked by Bellman inequalities later. -/
open Disk123.Word Disk123.Fan Disk123.Table

@[noinline] def encode (v : Grid Int) : IO Nat := do
  let mut value := 0
  for s in quads.reverse do
    let x := fetch v s
    if x < 0 || 4398046511104 ≤ x then
      throw (IO.userError "weight outside 42-bit field")
    value := (value <<< 42) + x.toNat
  return value

def main (args : List String) : IO Unit := do
  let file ← match args with
    | [path] => IO.FS.Handle.mk path .write
    | _ => throw (IO.userError "expected output file")
  for i in ([1,2] : List Letter) do
    let g := graph i
    for s in quads do
      let v := relax g i (grid (pad g s 4)) 18
      file.putStrLn (toString (← encode v))
  file.flush
