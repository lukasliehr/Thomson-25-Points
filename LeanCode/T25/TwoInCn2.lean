module

public import T25.TwoInCn2a
public import T25.TwoInCn2b

/-! Certificate for S15. -/

public section
namespace T25.Two

theorem inn_n2 : innN2.ok inn.nOk 830 861 800 922 = true := by
  simp only [innN2, Tree.ok, inn_n2_0, inn_n2_1, inn_n2_2, Bool.and_self]
  try decide

end T25.Two
