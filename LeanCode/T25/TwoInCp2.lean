module

public import T25.TwoInCp2a

/-! Certificate for S15. -/

public section
namespace T25.Two

theorem inn_p2 : innP2.ok inn.pOk 861 891 560 838 = true := by
  simp only [innP2, Tree.ok, inn_p2_0, inn_p2_1, inn_p2_2, inn_p2_3, Bool.and_self]
  try decide

end T25.Two
