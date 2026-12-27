import Lean.Replay

/-!
Kernel replay driver adapted from Threshold_RC1/lean/Replay.lean.
The proof modules are replayed over a dependency-only base.
-/
open Lean

private def project : Array Name :=
  #[`Core, `Gain, `Loss, `Ranks, `Grid, `Clouds, `FilterRanks, `Binomial, `Pivot, `Partial, `Strict, `Weighted, `LogarithmicBound]

private def mustHave : Array Name :=
  #[`Erasure.gain_partial, `Erasure.gain_full, `Erasure.avoid_edges, `Erasure.multiplicity_rank, `Erasure.choose_grid, `Erasure.labels, `Erasure.dimensions, `Erasure.delta_eq, `Erasure.loss_budget, `Erasure.recurrence, `Erasure.binomial_growth, `Erasure.graded_bound, `Erasure.graded_columns, `Erasure.pivot, `Erasure.partial_loss, `Erasure.partial_recurrence, `Erasure.graded_partial, `Erasure.strict_binomial, `Erasure.strict_partial, `Erasure.size_test, `Erasure.isolating_frame, `Erasure.graded_literal, `Erasure.scan_isolated, `Erasure.unique_weight, `Erasure.weighted_literal, `Erasure.graded_log_count, `Erasure.signed_log_count, `Erasure.universal_unique]

private def sameThm (a b : ConstantInfo) : Bool :=
  match a, b with
  | .thmInfo x, .thmInfo y =>
    x.name == y.name && x.levelParams == y.levelParams && x.type == y.type && x.value == y.value
  | _, _ => false

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut imports : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut thms := 0
  let mut duplicates := 0
  for mod in project do
    let (data, _) ← readModuleData (← findOLean mod)
    if data.isModule then
      throw <| IO.userError s!"unexpected split module {mod}"
    for dep in data.imports do
      unless project.contains dep.module do
        unless dep.module == `Init || dep.module.getRoot == `Mathlib do
          throw <| IO.userError s!"unexpected dependency {dep.module}"
        unless imports.any (fun i => i.module == dep.module) do
          imports := imports.push dep
    if data.constants.isEmpty then
      throw <| IO.userError s!"empty module {mod}"
    IO.println s!"{mod}: {data.constants.size} declarations"
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial || ci.isAxiom then
        throw <| IO.userError s!"unsafe, partial or axiom declaration {ci.name}"
      if ci.getUsedConstantsAsSet.contains `sorryAx then
        throw <| IO.userError s!"sorryAx in {ci.name}"
      if decls.contains ci.name then
        -- Lean emits some equation theorems separately in multiple modules.
        unless sameThm decls[ci.name]! ci do
          throw <| IO.userError s!"unmatched duplicate {ci.name}"
        duplicates := duplicates + 1
        IO.println s!"repeated identical equation theorem: {ci.name}"
        continue
      if let .thmInfo _ := ci then thms := thms + 1
      decls := decls.insert ci.name ci
  for name in mustHave do
    unless decls[name]?.any (fun c => match c with | .thmInfo _ => true | _ => false) do
      throw <| IO.userError s!"project theorem not found {name}"
  IO.println s!"Direct dependency imports: {imports.map (·.module)}"
  let base ← importModules imports {} (trustLevel := 0) (loadExts := false)
  for mod in project do
    if base.header.moduleNames.contains mod then
      throw <| IO.userError s!"project leaked into base {mod}"
  for (n, _) in decls do
    if base.contains n then
      throw <| IO.userError s!"already in base {n}"
  IO.println s!"Base has {base.header.moduleNames.size} modules. No project declarations."
  let checked ← base.replay decls
  for (n, _) in decls do
    unless checked.contains n do
      throw <| IO.userError s!"replay omitted {n}"
  IO.println s!"Merged {duplicates} duplicate theorem entries after comparing names, levels, types and proofs."
  IO.println s!"Kernel replay PASS: {project.size} modules, {decls.size} declarations, {thms} theorem declarations."
