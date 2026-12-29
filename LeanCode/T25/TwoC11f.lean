module

public import T25.TwoC11

/-! Certificate for S11 (four marks). -/

public section
namespace T25.Two

theorem four_cross0 : ((four.cases.take 2).all (crossOk four)) = true := by decide +kernel

end T25.Two
