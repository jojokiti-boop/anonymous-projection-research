import Review29
example : Eight24.SeparatesThrough Eight29.fixed 7 := Eight29.small
example : EightD24.AllFail 8 30 := Eight29.thirty
example : ¬ Eight25.ReducedTest Eight29.fixed 30 := Eight29.rejected30
example (h : Eight25.ReducedTest (Eight25.rows 51 29) 29) :
    Eight24.SeparatesThrough (Eight26.proposed 29) 29 := Eight29.upperIf h
example (h : Eight25.ReducedTest Eight29.fixed 29) :
    EightD24.LeastRows 8 29 := Eight29.intervalIf h 29 (by decide) (by decide)
example (h : Eight25.ReducedTest Eight29.fixed 28) (last : Eight29.Layer) :
    Eight24.SeparatesThrough Eight29.fixed 29 :=
  Eight29.upperIf (Eight29.splitTest.mpr ⟨h,last⟩)
