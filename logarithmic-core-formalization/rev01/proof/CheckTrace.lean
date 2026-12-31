import Seal
import Certify
import Lean.Util.FoldConsts

/- Audit metadata only. Collect project-level references in imported elaborated types and values. -/
open Lean
set_option maxHeartbeats 2400000
run_cmd do
  let env ← getEnv
  let roots := [``F6.Geo.separate_rank, ``F6.Geo.separate_strict,
                ``F6.Geo.separate_dyadic, ``F6.Geo.separate_certified]
  let mut todo := roots
  let mut seen : NameSet := {}
  for _ in [:5000] do
    match todo with
    | [] => break
    | n :: tail =>
      todo := tail
      if seen.contains n then continue
      seen := seen.insert n
      let some info := env.find? n | throwError "missing constant {n}"
      for d in info.getUsedConstantsAsSet do
        if (d.toString.startsWith "F6.") || (d.toString.splitOn ".F6.").length > 1 then
          IO.println s!"F6EDGE {n} {d}"
          if !seen.contains d then todo := d :: todo
  if !todo.isEmpty then throwError "trace limit"
  IO.println s!"F6COUNT {seen.size}"
