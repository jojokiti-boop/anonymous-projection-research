import Least25
import Design25
import Completion25

open Lean
open Lean.Elab.Command
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let mut ax : Lean.CollectAxioms.State := {}
  let mut seen : NameSet := {}
  let mut nt := 0
  for mod in (← IO.FS.readFile "modules.txt").splitOn "\n" do
    if mod.isEmpty then continue
    let (data, _) ← readModuleData (← findOLean mod.toName)
    for ci in data.constants do
      if seen.contains ci.name then continue
      seen := seen.insert ci.name
      let some val := env.checked.get.find? ci.name | throwError "unavailable {ci.name}"
      unless val.type == ci.type do throwError "type difference {ci.name}"
      ax := ((Lean.CollectAxioms.collect ci.name).run env |>.run ax).2
      if let .thmInfo _ := ci then nt := nt + 1
  let actual := ax.axioms.toList.mergeSort Name.quickLt
  unless actual == [`propext,`Classical.choice,`Quot.sound].mergeSort Name.quickLt do
    throwError "unexpected aggregate axioms {actual}"
  IO.println s!"All scoped declarations: {seen.size}  Theorem types: {nt}  Aggregate axiom set: {actual}"
