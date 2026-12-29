module

public import T25.TwoInCn0a
public import T25.TwoInCn0b
public import T25.TwoInCn0c

/-! Certificate for S15. -/

public section
namespace T25.Two

theorem inn_n0 : innN0.ok inn.nOk 800 815 800 922 = true := by
  simp only [innN0, Tree.ok, inn_n0_0, inn_n0_1, inn_n0_2, inn_n0_3, inn_n0_4, Bool.and_self]
  try decide

end T25.Two
