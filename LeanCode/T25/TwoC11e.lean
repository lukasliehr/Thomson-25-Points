module

public import T25.TwoC11

/-! Certificate for S11 (four marks). -/

public section
namespace T25.Two

theorem four_side21 : ((four.cases.drop 2).all (side2Ok four)) = true := by decide +kernel

end T25.Two
