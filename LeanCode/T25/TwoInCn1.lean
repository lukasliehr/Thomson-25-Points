module

public import T25.TwoInCn1a
public import T25.TwoInCn1b

/-! Certificate for S15. -/

public section
namespace T25.Two

theorem inn_n1 : innN1.ok inn.nOk 815 830 800 922 = true := by
  simp only [innN1, Tree.ok, inn_n1_0, inn_n1_1, inn_n1_2, inn_n1_3, Bool.and_self]
  try decide

end T25.Two
