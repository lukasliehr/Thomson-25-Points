module
public meta import Lean.Elab.Tactic
public meta section
open Lean Meta Elab Tactic in
/-- `rfl` without a check by the elaborator; the kernel checks the equality -/
elab "krfl" : tactic => do
  let g ← getMainGoal
  let some (α, a, _) := (← instantiateMVars (← g.getType)).eq? | throwError "no equation"
  g.assign (mkApp2 (mkConst ``Eq.refl [← getLevel α]) α a)
end
