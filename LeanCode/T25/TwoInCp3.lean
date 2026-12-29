module

public import T25.TwoInCp3a

/-! Certificate for S15. -/

public section
namespace T25.Two

theorem inn_p3 : innP3.ok inn.pOk 891 922 560 838 = true := by
  simp only [innP3, Tree.ok, inn_p3_0, inn_p3_1, inn_p3_2, inn_p3_3, Bool.and_self]
  try decide

end T25.Two
