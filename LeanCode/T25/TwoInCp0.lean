module

public import T25.TwoInCp0a

/-! Certificate for S15. -/

public section
namespace T25.Two

theorem inn_p0 : innP0.ok inn.pOk 800 830 560 838 = true := by
  simp only [innP0, Tree.ok, inn_p0_0, inn_p0_1, inn_p0_2, inn_p0_3, Bool.and_self]
  try decide

end T25.Two
