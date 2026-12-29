import T25.GenXRun
import T25.GenWUnit

/-! # Units and roots for the faster checker -/

noncomputable section
namespace T25.GenX
open T25.Gen T25.GenW CAP

/-- **A unit whose ends are closed is closed.** `D`, `F`: the dictionaries of the unit -/
theorem unit_shut {C : GenW.Cls} {D F w b : ℕ} {hs : List ℕ} {E : List End} {J : List ℕ → ℕ → Bool} {L : List ℕ}
    (h : (runsX C D F (hook J E) L (.cons w b hs .nil)).done = true) (hE : Closes.All C J E) : Closes C J w b hs :=
  fun _ _ _ X K no S => runsX_sound X K (hook_ok X no (hE.ok X K no)) h (Or.inl S)

end T25.GenX
#print axioms T25.GenX.unit_shut
