import Certified

/-!
Run `lake env lean tests/Correspondence.lean` in the Lean directory after building Certified.

Read the table in `docs/correspondence.md` at test time. Each Lean link must point
to the named declaration on the given line in an imported module. Follow the terms
of every linked declaration, including definitions and auxiliary lemmas outside
the public theorems. This checks where the links lead and what the proofs depend
on. Mathematical comparisons are separate, including those in `Independent.lean`.

The test needs only the Lean tree. It checks the format and uniqueness of the
written proof references in the table. Checking the source Markdown anchors
themselves requires the sibling Pseudo-Proofs tree.
-/
open Lean
namespace CorrespondenceAudit

private def reference (cell : String) : IO String := do
  let [label, rest] := cell.splitOn "](../../Pseudo-Proofs/" |
    throw (IO.userError s!"invalid written proof reference {cell}")
  let [path, key] := (rest.dropSuffix ")").toString.splitOn ".md#" |
    throw (IO.userError s!"missing written proof anchor {cell}")
  let [sectionName, kind, symbol] := key.splitOn "::" |
    throw (IO.userError s!"invalid written proof anchor {cell}")
  unless rest.endsWith ")" && path == sectionName && !kind.isEmpty && label == "[" ++ symbol do
    throw (IO.userError s!"inconsistent written proof reference {cell}")
  return key

/-- The links use the last module component followed by the declaration
name as it appears in the source, possibly with a local namespace prefix. -/
private def resolve (env : Environment) (link : String) : IO Name := do
  let [label, dest] := link.splitOn "`](../" |
    throw (IO.userError s!"invalid Lean link {link}")
  let [stem, line] := (dest.dropSuffix ")").toString.splitOn ".lean#L" |
    throw (IO.userError s!"missing Lean source location {link}")
  let some n := line.toNat? | throw (IO.userError s!"invalid line number {link}")
  unless dest.endsWith ")" && n > 0 && (stem.splitOn "/").all (fun part =>
      !part.isEmpty && part.toList.all fun c => c.isAlphanum || c == '_') do
    throw (IO.userError s!"invalid Lean source location {link}")
  let mod := (stem.replace "/" ".").toName
  let some j := env.header.moduleNames.idxOf? mod |
    throw (IO.userError s!"module missing from Certified {mod}")
  let lines ← IO.FS.lines (stem ++ ".lean")
  let some decl := lines[n - 1]? | throw (IO.userError s!"line out of range {link}")
  let keywords := ["def", "abbrev", "theorem", "lemma", "structure", "inductive", "class"]
  let _ :: id :: _ := ((decl.splitOn " ").filter (· != "")).dropWhile (!keywords.contains ·) |
    throw (IO.userError s!"no declaration at {link}")
  unless label == "[`" ++ mod.getString! ++ "." ++ id do
    throw (IO.userError s!"wrong declaration at {link}, found {id}")
  let hits := env.header.moduleData[j]!.constants.filter fun c => id.toName.isSuffixOf c.name
  let #[entry] := hits |
    throw (IO.userError s!"expected one declaration for {link}, found {hits.size}")
  return entry.name

private def roots (env : Environment) : IO (Array Name) := do
  let ker := env.checked.get
  let mut refs : Std.HashSet String := {}
  let mut names : Std.HashSet Name := {}
  let mut links := 0
  let mut count := 0
  for row in ← IO.FS.lines "docs/correspondence.md" do
    unless row.startsWith "| [" do continue
    let ["", pp, lean, _, ""] := row.splitOn "|" |
      throw (IO.userError s!"invalid correspondence row {row}")
    let key ← reference pp.trimAscii.toString
    if refs.contains key then throw (IO.userError s!"duplicate correspondence row {key}")
    refs := refs.insert key
    for link in lean.trimAscii.toString.splitOn ", " do
      let name ← resolve env link
      links := links + 1
      if names.contains name then continue
      names := names.insert name
      if (ker.find? name).any (·.isTheorem) then count := count + 1
  let report := s!"{refs.size} rows, {links} Lean links, {names.size} declarations, {count} theorems."
  unless refs.size = 109 && links = 295 && names.size = 287 && count = 204 do
    throw (IO.userError s!"unexpected correspondence counts, found {report}")
  IO.println s!"PASS {report}"
  return names.toArray

private def checkClosure (env : Environment) (roots : Array Name) : IO Unit := do
  let ker := env.checked.get
  let mut todo := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut modules : Std.HashSet Name := {}
  let mut idx := 0
  while idx < todo.size do
    let n := todo[idx]!
    idx := idx + 1
    if seen.contains n then continue
    seen := seen.insert n
    let some c := ker.find? n | throw (IO.userError s!"missing declaration {n}")
    -- Require every dependency to be eligible for kernel replay.
    if c.isPartial then throw (IO.userError s!"partial declaration {n}")
    if c.isUnsafe then throw (IO.userError s!"unsafe declaration {n}")
    if let some j := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[j.toNat]!
      if (`Computed).isPrefixOf m then throw (IO.userError s!"unexpected dependency on {m}")
      modules := modules.insert m
    if let .axiomInfo _ := c then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw (IO.userError s!"unexpected assumption {n}")
      axioms := axioms.insert n
    for q in c.getUsedConstantsAsSet do
      unless seen.contains q do todo := todo.push q
  let plans := modules.toList.filter ((`Plans).isPrefixOf ·)
  for m in [`Plans.Long, `Plans.Words, `Plans.Bands] do
    unless modules.contains m do throw (IO.userError s!"missing proof module {m}")
  unless plans.length = 521 do
    throw (IO.userError s!"unexpected proof plan count {plans.length}")
  unless axioms.size = 3 do throw (IO.userError s!"unexpected axiom set {axioms.toList}")
  IO.println s!"PASS {seen.size} reachable declarations, {plans.length} proof-plan modules."
  IO.println "Only propext, Classical.choice and Quot.sound. No dependency on Computed."

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do
    if (`Computed).isPrefixOf m then throwError "unexpected import {m}"
  checkClosure env (← roots env)

end CorrespondenceAudit
