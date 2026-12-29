import T25.NearRow0
import T25.NearRow1
import T25.NearRow2
import T25.NearRow3
/-! # Impossible rows of the final list. -/
noncomputable section
namespace T25.Gen.Cnear
/-- **Row `k` of FL25 is impossible** if its hull is. -/
theorem out_of (h07 : Known) {k : ℕ} (hk : k < 248) (h : NoHull (hullAt HB0 k)) : T25.Out (FL25.getD k 0) := by
  rcases Nat.lt_or_ge k 62 with a | a
  · exact out0 h07 k (Nat.zero_le _) a h
  rcases Nat.lt_or_ge k 124 with b | b
  · exact out1 h07 k a b h
  rcases Nat.lt_or_ge k 186 with c | c
  · exact out2 h07 k b c h
  · exact out3 h07 k c hk h
/-- the form for the list of a library of certificates -/
theorem valley_of (h07 : Known) {L : List ℕ} (h : ∀ k ∈ L, NoHull (hullAt HB0 k)) (b : (L.all fun k => Nat.blt k 248) = true) (TT : List Tab.K.Tb) : ∀ k ∈ L, Tab.Valley TT (FL25.getD k 0) := fun k hk =>
  Tab.valley_of_out (out_of h07 (Nat.blt_eq.mp (List.all_eq_true.mp b k hk)) (h k hk))
end T25.Gen.Cnear
end
#print axioms T25.Gen.Cnear.valley_of
