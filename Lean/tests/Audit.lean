import Certified

/-!
Run `lake env lean tests/Audit.lean` after `lake build Certified`.
The test below reads declaration bodies directly from the checked
environment, without using the cached result of `#print axioms`.
It is an additional diagnostic, never imported by the theorem.
-/
open Lean
open Real Filter Metric MeasureTheory

/-- Freeze the public statement using only standard mathematical objects. -/
example :
    IsGreatest {δ : ℝ | ∃ P : Set (ℂ × ℝ),
      (∀ d ∈ P, d.2 ∈ ({1,2,3} : Set ℝ)) ∧
      P.PairwiseDisjoint (fun d => interior (closedBall d.1 d.2)) ∧
      limsup (fun R : ℝ => volume.real
        (closedBall (0:ℂ) R ∩ (⋃ d ∈ P, closedBall d.1 d.2)) / (π*R^2)) atTop = δ}
        (7*π/24) :=
  Disk123.Certified.euclidean

namespace Disk123Audit

private def expected : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

private def checkClosure (env : Environment) (roots : Array Name) : IO Unit := do
  let ker := env.checked.get
  let mut queue := roots
  let mut seen : Std.HashSet Name := {}
  let mut mods : Std.HashSet Name := {}
  let mut axs : Std.HashSet Name := {}
  for c in roots do
    unless (ker.find? c).any (·.isTheorem) do
      throw (IO.userError s!"not a theorem: {c}")
  let mut i := 0
  while i < queue.size do
    let c := queue[i]!
    i := i + 1
    if seen.contains c then continue
    seen := seen.insert c
    let some k := ker.find? c | throw (IO.userError s!"missing declaration: {c}")
    -- Kernel.Environment.replay skips declarations with either of these flags.
    if k.isPartial then throw (IO.userError s!"partial declaration: {c}")
    if k.isUnsafe then throw (IO.userError s!"unsafe declaration: {c}")
    if let some j := env.getModuleIdxFor? c then
      let m := env.header.moduleNames[j.toNat]!
      if (`Computed).isPrefixOf m then throw (IO.userError s!"unexpected fast path: {m}")
      mods := mods.insert m
    if let .axiomInfo _ := k then
      unless expected.contains c do throw (IO.userError s!"unexpected assumption: {c}")
      axs := axs.insert c
    for d in k.getUsedConstantsAsSet do
      unless seen.contains d do queue := queue.push d
  for m in [`Plans.Long, `Plans.Words, `Plans.Bands] do
    unless mods.contains m do throw (IO.userError s!"missing proof: {m}")
  let planCount := mods.fold (fun n m => if (`Plans).isPrefixOf m then n+1 else n) (0:Nat)
  unless planCount = 521 do throw (IO.userError s!"unexpected proof plan count: {planCount}")
  for c in expected do
    unless axs.contains c do throw (IO.userError s!"expected assumption not found: {c}")
  IO.println s!"PASS {roots.size} theorem(s), {seen.size} reachable declarations, {planCount} proof-plan modules."
  IO.println "Only propext, Classical.choice and Quot.sound. No dependency on Computed."

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames do
    if (`Computed).isPrefixOf m then throwError "unexpected fast-path import: {m}"
  checkClosure env #[`Disk123.Certified.euclidean]
  checkClosure env #[
    `Disk123.Certified.maximum, `Disk123.Certified.interior_maximum, `Disk123.Certified.upper,
    `Disk123.Certified.stability, `Disk123.Certified.window, `Disk123.Certified.moving,
    `Disk123.Certified.round, `Disk123.Certified.frequencies, `Disk123.Certified.perfect,
    `Disk123.Certified.classification, `Disk123.Certified.periodic_iff, `Disk123.Certified.bounds,
    `Disk123.Certified.criterion, `Disk123.Certified.along, `Disk123.Certified.separated_maximum,
    `Disk123.Certified.separated_periodic_lt, `Disk123.Certified.area_list, `Disk123.Certified.least_spectrum,
    `Disk123.Trim.choices_exist, `Disk123.Spread.spectrum, `Disk123.Spread.limit,
    `Disk123.Certified.strict_limit, `Disk123.Rows.seam_optimal, `Disk123.Rows.infinitely_many]
  checkClosure env #[
    `Disk123.Certified.periodic_bound, `Disk123.Certified.periodic_balance,
    `Disk123.Certified.perfect_rows, `Disk123.Certified.periodic_signs,
    `Disk123.Certified.area_recenter, `Disk123.Certified.translated_bounds,
    `Disk123.Certified.window_sharp, `Disk123.Certified.moving_maximum,
    `Disk123.Certified.moving_limit, `Disk123.Certified.round_limit_maximum,
    `Disk123.Certified.row_limits, `Disk123.Certified.strict_both,
    `Disk123.Certified.round_frequencies, `Disk123.Certified.row_counts,
    `Disk123.Rows.realize, `Disk123.Rows.step_sign,
    `Disk123.Rows.unit_offset, `Disk123.Rows.period_sign,
    `Disk123.Ratio.exact_counts, `Disk123.Ratio.incidence_bounds,
    `Disk123.Round.uniform_upper, `Disk123.Round.uniform_limit, `Disk123.Certified.bounded_separation,
    `Disk123.IsPacking.ae_disjoint, `Disk123.IsPacking.finite_meeting,
    `Disk123.IsPacking.window_area, `Disk123.Trim.discarded_bound,
    `Disk123.Periodic.packing, `Disk123.Periodic.fundamental_area,
    `Disk123.Certified.trim_loss,
    `Disk123.IsPacking.delete_area, `Disk123.IsPacking.delete_limit,
    `Disk123.IsPacking.delete_not_rows, `Disk123.Certified.missing_disk,
    `Disk123.Certified.ceiling13_lt, `Disk123.Certified.no_two_period,
    `Disk123.Certified.no_two_window, `Disk123.Certified.no_two,
    `Disk123.PeriodLimit.bounds, `Disk123.PeriodLimit.squares, `Disk123.PeriodLimit.balls,
    `Disk123.Power.Frame.regular_iff, `Disk123.Power.Frame.regular_exists_strict,
    `Disk123.Certified.periodic_windows, `Disk123.Certified.periodic_upper_iff]
end Disk123Audit
