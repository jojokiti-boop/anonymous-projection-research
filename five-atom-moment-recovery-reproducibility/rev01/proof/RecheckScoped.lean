import Lean.Replay

/- Scoped replay driver adapted from original F25 Recheck.lean; source proof modules are unchanged. -/
open Lean

private def project : Array Name :=
  #[`GaleTarget, `Gale, `SecondTarget, `Second, `GaleParityTarget, `GaleParity, `SkewTarget, `IncTarget, `Skew, `Inc, `Tangent22Target, `Fields23Target, `Grass23Target, `Param22, `Motion23Target, `Tangent22, `Odd21Target, `Odd21, `Image22Target, `Image22, `ChartTarget, `JetTarget, `Chart, `Jet, `Track22Target, `Merge22Target, `Track22, `Merge22, `PolyRank22Target, `ChartPair22Target, `Profile22Target, `ChartPair22, `PolyRank22, `Profile22, `Apply22Target, `Generic23Target, `Real23Target, `Flags23Target, `Transfer23Target, `Propagate22Target, `Propagate22, `Pairs23Target, `Image23Target, `OpenTarget, `Open, `BridgeTarget, `Bridge, `Frame21Target, `Frame21, `WeightsTarget, `Weights, `ReportsTarget, `Reports, `Mass20Target, `Mass20, `Split20Target, `Split20, `Generic20Target, `Generic20, `Array21Target, `Array21, `Opposite23Target, `Twin23Target, `Lower20Target, `Lower20, `Center21Target, `Center21, `Reduction23Target, `Small23Target, `Match23Target, `Finish23Target, `Balance22Target, `Differential23Target, `Exact23Target, `Etale23, `Fields23, `Rank23Target, `Rank23, `Grass23, `Free23Target, `Free23, `Differential23, `Pivot23Target, `Pivot23, `Solver23Target, `Solver23, `Extend23Target, `Extend23, `Real23, `Exact23, `Onto23, `Flags23, `Transfer23, `Pairs23, `Generic23, `Image23, `Detect23Target, `Detect23, `Opposite23, `Twin23, `Reduction23, `Match23, `Small23, `Finish23, `Conic21Target, `Conic21, `One22Target, `One22, `Base24, `Ternary24Target, `Finish24Target, `Line24Target, `LineRank24Target, `RadBound24Target, `RadBound24, `LineRank24, `Short24, `SpanRank24Target, `SpanRank24, `Gram24, `Regroup24Target, `Regroup24, `Graph24, `Count24Target, `Count24, `Param24Target, `Param24, `MarkFrame24Target, `MarkFrame24, `Flow24Target, `Flow24, `Ternary24, `End24Target, `End24, `Close33, `Radical24Target, `Radical24, `End43Target, `Plane24Target, `Plane24, `End43, `Close43, `Finish24, `Line24, `Base25, `Finish25Target, `Least25Target, `Transfer25Target, `Data25Target, `Symmetry25Target, `Orth25, `Transfer25, `Side25, `Local25Target, `Cap25, `Symmetry25, `Data25, `Flag25Target, `Flag25, `PairPlane25Target, `ProjPlane25, `CostPlane25, `PairPlane25, `Ruling25Target, `Ruling25, `Upper25Target, `ThreeCost25Target, `ThreeCost25, `Outside25Target, `Outside25, `Upper25, `Finish25, `Least25, `FifthNorm25Target, `FifthRoots25Target, `Pivot25Target, `Rows25Target, `Design25Target, `Rows25, `FifthNorm25, `FifthRoots25, `Pivot25, `Design25, `Quad25Target, `Reflect25Target, `Completion25Target, `Reflect25, `Quad25, `Sqrt25, `Completion25]

private def mustHave : Array Name :=
  #[`F18.menuClaim, `F18.fiveMenuClaim, `F18.witnessClaim, `F18.pencilClaim, `F18.liftClaim, `F18.cokernelClaim, `F18.galeClaim, `F18.parityClaim, `F19.secondClaim, `F19.chartAtClaim, `F19.chartClaim, `F19.jetClaim, `F19.skewClaim, `F19.incClaim, `F19.openClaim, `F19.openFourClaim, `F19.galeFourClaim, `F19.reportsClaim, `F19.paddedClaim, `F20.tripleClaim, `F20.lowerClaim, `F20.approxClaim, `F20.rationalMenuClaim, `F20.rationalFiveClaim, `F20.splitClaim, `F20.strictFiveClaim, `F20.genericClaim, `F20.transferClaim, `F21.centerClaim, `F21.independentClaim, `F21.thresholdBridgeClaim, `F21.frameChoiceClaim, `F21.frameRankClaim, `F21.frameExclusionClaim, `F21.sparkArrayClaim, `F21.galeSparkClaim, `F21.galeArrayClaim, `F21.arrayExclusionClaim, `F21.tensorRankClaim, `F21.conicClaim, `F21.oddClaim, `F22.imageRankClaim, `F22.complementaryGaleClaim, `F22.tangentClaim, `F22.tangentMaxClaim, `F22.trackClaim, `F22.mergeClaim, `F22.galeMergeClaim, `F22.oneFrameClaim, `F22.oneCommonClaim, `F22.oneGaleClaim, `F22.chartPairClaim, `F22.polyRankClaim, `F22.readRankClaim, `F22.profileClaim, `F22.propagateClaim, `F22.pairGenericClaim, `F22.reversePairClaim, `F23.prescribeClaim, `F23.fieldClaim, `F23.rankClaim, `F23.pivotClaim, `F23.actionClaim, `F23.exactClaim, `F23.grassClaim, `F23.extendClaim, `F23.freeClaim, `F23.detectClaim, `F23.genericClaim, `F23.solverClaim, `F23.ontoClaim, `F23.differentialClaim, `F23.realClaim, `F23.redundantClaim, `F23.flagsClaim, `F23.transferClaim, `F23.pairsClaim, `F23.imageClaim, `F23.chartClaim, `F23.oppositeClaim, `F23.twinClaim, `F23.reductionClaim, `F23.smallClaim, `F23.matchClaim, `F23.finishClaim, `F24.flowClaim, `F24.traceClaim, `F24.nullPairClaim, `F24.paramClaim, `F24.countClaim, `F24.eightClaim, `F24.regroupClaim, `F24.graphClaim, `F24.markFrameClaim, `F24.ternaryClaim, `F24.gramClaim, `F24.endClaim, `F24.close33Claim, `F24.radicalClaim, `F24.planeStrictClaim, `F24.planeClaim, `F24.radBoundClaim, `F24.end43Claim, `F24.close43Claim, `F24.reduceClaim, `F24.finishClaim, `F24.lineRankClaim, `F24.slotBoundClaim, `F24.spanRankClaim, `F24.shortRankClaim, `F24.hasPlaneClaim, `F24.reducePlaneClaim, `F24.finishPlaneClaim, `F25.fifthNormClaim, `F25.squareTowerClaim, `F25.quadClaim, `F25.threeCostClaim, `F25.fifthRootsClaim, `F25.flagClaim, `F25.projectClaim, `F25.outsideClaim, `F25.reflectClaim, `F25.rulingClaim, `F25.transportClaim, `F25.completionClaim, `F25.onePlaneClaim, `F25.meetPlaneClaim, `F25.pairPlaneClaim, `F25.pivotDegreeClaim, `F25.pivotClaim, `F25.upperClaim, `F25.rowsClaim, `F25.rowChartsClaim, `F25.localClaim, `F25.symmetryClaim, `F25.dataClaim, `F25.designMinorClaim, `F25.planeClaim, `F25.terminalClaim, `F25.finishClaim, `F25.leastClaim]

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
    if data.constants.isEmpty && mod != `Checks then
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
  for (n,c) in #[(`F18.menuClaim, `F18.MenuClaim), (`F18.fiveMenuClaim, `F18.FiveMenuClaim), (`F18.witnessClaim, `F18.WitnessClaim), (`F18.pencilClaim, `F18.PencilClaim), (`F18.liftClaim, `F18.LiftClaim), (`F18.cokernelClaim, `F18.CokernelClaim), (`F18.galeClaim, `F18.GaleClaim), (`F18.parityClaim, `F18.ParityClaim), (`F19.secondClaim, `F19.SecondClaim), (`F19.chartAtClaim, `F19.ChartAtClaim), (`F19.chartClaim, `F19.ChartClaim), (`F19.jetClaim, `F19.JetClaim), (`F19.skewClaim, `F19.SkewClaim), (`F19.incClaim, `F19.IncClaim), (`F19.openClaim, `F19.OpenClaim), (`F19.openFourClaim, `F19.OpenFourClaim), (`F19.galeFourClaim, `F19.GaleFourClaim), (`F19.reportsClaim, `F19.ReportsClaim), (`F19.paddedClaim, `F19.PaddedClaim), (`F20.tripleClaim, `F20.TripleClaim), (`F20.lowerClaim, `F20.LowerClaim), (`F20.approxClaim, `F20.ApproxClaim), (`F20.rationalMenuClaim, `F20.RationalMenuClaim), (`F20.rationalFiveClaim, `F20.RationalFiveClaim), (`F20.splitClaim, `F20.SplitClaim), (`F20.strictFiveClaim, `F20.StrictFiveClaim), (`F20.genericClaim, `F20.GenericClaim), (`F20.transferClaim, `F20.TransferClaim), (`F21.centerClaim, `F21.CenterClaim), (`F21.independentClaim, `F21.IndependentClaim), (`F21.thresholdBridgeClaim, `F21.ThresholdBridgeClaim), (`F21.frameChoiceClaim, `F21.FrameChoiceClaim), (`F21.frameRankClaim, `F21.FrameRankClaim), (`F21.frameExclusionClaim, `F21.FrameExclusionClaim), (`F21.sparkArrayClaim, `F21.SparkArrayClaim), (`F21.galeSparkClaim, `F21.GaleSparkClaim), (`F21.galeArrayClaim, `F21.GaleArrayClaim), (`F21.arrayExclusionClaim, `F21.ArrayExclusionClaim), (`F21.tensorRankClaim, `F21.TensorRankClaim), (`F21.conicClaim, `F21.ConicClaim), (`F21.oddClaim, `F21.OddClaim), (`F22.imageRankClaim, `F22.ImageRankClaim), (`F22.complementaryGaleClaim, `F22.ComplementaryGaleClaim), (`F22.tangentClaim, `F22.TangentClaim), (`F22.tangentMaxClaim, `F22.TangentMaxClaim), (`F22.trackClaim, `F22.TrackClaim), (`F22.mergeClaim, `F22.MergeClaim), (`F22.galeMergeClaim, `F22.GaleMergeClaim), (`F22.oneFrameClaim, `F22.OneFrameClaim), (`F22.oneCommonClaim, `F22.OneCommonClaim), (`F22.oneGaleClaim, `F22.OneGaleClaim), (`F22.chartPairClaim, `F22.ChartPairClaim), (`F22.polyRankClaim, `F22.PolyRankClaim), (`F22.readRankClaim, `F22.ReadRankClaim), (`F22.profileClaim, `F22.ProfileClaim), (`F22.propagateClaim, `F22.PropagateClaim), (`F22.pairGenericClaim, `F22.PairGenericClaim), (`F22.reversePairClaim, `F22.ReversePairClaim), (`F23.prescribeClaim, `F23.PrescribeClaim), (`F23.fieldClaim, `F23.FieldClaim), (`F23.rankClaim, `F23.RankClaim), (`F23.pivotClaim, `F23.PivotClaim), (`F23.actionClaim, `F23.ActionClaim), (`F23.exactClaim, `F23.ExactClaim), (`F23.grassClaim, `F23.GrassClaim), (`F23.extendClaim, `F23.ExtendClaim), (`F23.freeClaim, `F23.FreeClaim), (`F23.detectClaim, `F23.DetectClaim), (`F23.genericClaim, `F23.GenericClaim), (`F23.solverClaim, `F23.SolverClaim), (`F23.ontoClaim, `F23.OntoClaim), (`F23.differentialClaim, `F23.DifferentialClaim), (`F23.realClaim, `F23.RealClaim), (`F23.redundantClaim, `F23.RedundantClaim), (`F23.flagsClaim, `F23.FlagsClaim), (`F23.transferClaim, `F23.TransferClaim), (`F23.pairsClaim, `F23.PairsClaim), (`F23.imageClaim, `F23.ImageClaim), (`F23.chartClaim, `F23.ChartClaim), (`F23.oppositeClaim, `F23.OppositeClaim), (`F23.twinClaim, `F23.TwinClaim), (`F23.reductionClaim, `F23.ReductionClaim), (`F23.smallClaim, `F23.SmallClaim), (`F23.matchClaim, `F23.MatchClaim), (`F23.finishClaim, `F23.FinishClaim), (`F24.flowClaim, `F24.FlowClaim), (`F24.traceClaim, `F24.TraceClaim), (`F24.nullPairClaim, `F24.NullPairClaim), (`F24.paramClaim, `F24.ParamClaim), (`F24.countClaim, `F24.CountClaim), (`F24.eightClaim, `F24.EightClaim), (`F24.regroupClaim, `F24.RegroupClaim), (`F24.graphClaim, `F24.GraphClaim), (`F24.markFrameClaim, `F24.MarkFrameClaim), (`F24.ternaryClaim, `F24.TernaryClaim), (`F24.gramClaim, `F24.GramClaim), (`F24.endClaim, `F24.EndClaim), (`F24.close33Claim, `F24.Close33Claim), (`F24.radicalClaim, `F24.RadicalClaim), (`F24.planeStrictClaim, `F24.PlaneStrictClaim), (`F24.planeClaim, `F24.PlaneClaim), (`F24.radBoundClaim, `F24.RadBoundClaim), (`F24.end43Claim, `F24.End43Claim), (`F24.close43Claim, `F24.Close43Claim), (`F24.reduceClaim, `F24.ReduceClaim), (`F24.finishClaim, `F24.FinishClaim), (`F24.lineRankClaim, `F24.LineRankClaim), (`F24.slotBoundClaim, `F24.SlotBoundClaim), (`F24.spanRankClaim, `F24.SpanRankClaim), (`F24.shortRankClaim, `F24.ShortRankClaim), (`F24.hasPlaneClaim, `F24.HasPlaneClaim), (`F24.reducePlaneClaim, `F24.ReducePlaneClaim), (`F24.finishPlaneClaim, `F24.FinishPlaneClaim), (`F25.fifthNormClaim, `F25.FifthNormClaim), (`F25.squareTowerClaim, `F25.SquareTowerClaim), (`F25.quadClaim, `F25.QuadClaim), (`F25.threeCostClaim, `F25.ThreeCostClaim), (`F25.fifthRootsClaim, `F25.FifthRootsClaim), (`F25.flagClaim, `F25.FlagClaim), (`F25.projectClaim, `F25.ProjectClaim), (`F25.outsideClaim, `F25.OutsideClaim), (`F25.reflectClaim, `F25.ReflectClaim), (`F25.rulingClaim, `F25.RulingClaim), (`F25.transportClaim, `F25.TransportClaim), (`F25.completionClaim, `F25.CompletionClaim), (`F25.onePlaneClaim, `F25.OnePlaneClaim), (`F25.meetPlaneClaim, `F25.MeetPlaneClaim), (`F25.pairPlaneClaim, `F25.PairPlaneClaim), (`F25.pivotDegreeClaim, `F25.PivotDegreeClaim), (`F25.pivotClaim, `F25.PivotClaim), (`F25.upperClaim, `F25.UpperClaim), (`F25.rowsClaim, `F25.RowsClaim), (`F25.rowChartsClaim, `F25.RowChartsClaim), (`F25.localClaim, `F25.LocalClaim), (`F25.symmetryClaim, `F25.SymmetryClaim), (`F25.dataClaim, `F25.DataClaim), (`F25.designMinorClaim, `F25.DesignMinorClaim), (`F25.planeClaim, `F25.PlaneClaim), (`F25.terminalClaim, `F25.TerminalClaim), (`F25.finishClaim, `F25.FinishClaim), (`F25.leastClaim, `F25.LeastClaim)] do
    unless decls[n]!.type == mkConst c do
      throw <| IO.userError s!"exact claim mismatch {n}"
    IO.println s!"Literal type equality PASS: {n} : {c}"
  for mod in project do
    let (data, _) ← readModuleData (← findOLean mod)
    for ci in data.constants do
      if let .thmInfo info := ci then
        let refs := (ci.getUsedConstantsAsSet.toList.filter decls.contains).mergeSort Name.quickLt
        IO.println s!"Project dependencies: {info.name} <- {refs}"
  for (n, _) in decls do
    unless checked.contains n do
      throw <| IO.userError s!"replay omitted {n}"
  IO.println s!"Merged {duplicates} duplicate theorem entries after comparing names, levels, types and proofs."
  IO.println s!"Kernel replay PASS: {project.size} modules, {decls.size} declarations, {thms} theorem declarations."
