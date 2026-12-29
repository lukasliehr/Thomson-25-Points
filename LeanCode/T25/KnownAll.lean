import T25.RefPairs
import T25.TwoS07
import T25.TwoS15
import T25.Basics

/-! All facts of `Known`, without hypotheses. -/
namespace T25

theorem known : Known :=
  have h7 : S07 := Two.s07 Ref.exists_below
  known_of h7 (Two.s15 h7 (Two.s19 h7))

end T25
#print axioms T25.known
