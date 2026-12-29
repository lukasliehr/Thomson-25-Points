module

public import T25.TwoInCp1a

/-! Certificate for S15. -/

public section
namespace T25.Two

theorem inn_p1 : innP1.ok inn.pOk 830 861 560 838 = true := by
  simp only [innP1, Tree.ok, inn_p1_0, inn_p1_1, inn_p1_2, inn_p1_3, Bool.and_self]
  try decide

end T25.Two
