module

public import T25.TwoInCn3a
public import T25.TwoInCn3b

/-! Certificate for S15. -/

public section
namespace T25.Two

theorem inn_n3 : innN3.ok inn.nOk 861 922 800 922 = true := by
  simp only [innN3, Tree.ok, inn_n3_0, inn_n3_1, inn_n3_2, inn_n3_3, Bool.and_self]
  try decide

end T25.Two
