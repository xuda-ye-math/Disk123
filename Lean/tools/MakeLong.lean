import Certified.Triangles.Guide
/-! Rebuild first-order subdivision hints. This executable can be
discarded after the certificate is made. Each hint is checked again
by kernel reduction in the generated proofs. -/
open Disk123.Guided Disk123.Fixed Disk123.Table

def tips (v : Region) : Nat :=
  let x := v.lower
  let y := v.turn.lower
  let z := v.turn.turn.lower
  (upper (cosBox y x z).l).toNat +
    ((upper (cosBox x y z).l).toNat <<< 29) +
    ((upper (cosBox x z y).l).toNat <<< 58)

def pack (u : Int) : Nat → Region → String → String
  | 0, _, _ => panic! "need more bisections"
  | n+1, v, s =>
    if discarded v then s ++ "-\n"
    else
      let p := tips v
      if good u v p then s ++ toString p ++ "\n"
      else
        let s := pack u n (v.branch v.a.left) (s ++ "+\n")
        pack u n (v.branch v.a.right) s

def main (args : List String) : IO Unit := do
  let target ← match args with
    | [path] => pure path
    | _ => throw (IO.userError "expected output directory")
  IO.FS.createDirAll target
  for (i,j,k) in ([(1,1,1),(1,1,2),(1,2,2),(2,2,2),(0,0,0),(0,0,1),
                   (0,0,2),(0,1,1),(0,2,2),(0,1,2),(0,2,1)] : List (Letter × Letter × Letter)) do
    let key := s!"{i.val+1}{j.val+1}{k.val+1}"
    let base := (tight i j k).u
    let data := pack base 52 ⟨i,j,k,whole,whole,whole⟩ (toString base ++ "\n")
    IO.FS.writeFile (target ++ "/" ++ key ++ ".txt") data
    (← IO.getStderr).putStrLn s!"{key} vertices {data.splitOn "\n" |>.length |>.sub 2}"
