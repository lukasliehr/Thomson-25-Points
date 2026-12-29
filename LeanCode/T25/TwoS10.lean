import T25.TwoCap
import T25.TwoC06

namespace T25.Two

theorem s10 : S10 := by
  intro Y hY hU
  have h := cap_of_check C06 hY hU
  norm_num [capData] at h ⊢
  exact h

end T25.Two
