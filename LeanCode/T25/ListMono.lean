import T25.OneTabCov

/-! # A list of tables with larger bounds

Leaves and search trees that were proved for a list of tables stay valid for every list with the same tables (at least these) and larger bounds. So a larger radius of the balls does not touch finished modules. -/
namespace T25.Tab
open T25.One T25.One.K T25.Tab.K T25.Cov T25.Cov.K CaseGeometry

/-- `TT'` contains the tables of `TT`, in the same places, with bounds that are not smaller. -/
def Wider (TT TT' : List Tb) : Prop :=
  TT.length ≤ TT'.length ∧ ∀ k < TT.length, (TT'.getD k t00).r = (TT.getD k t00).r ∧ (TT.getD k t00).b ≤ (TT'.getD k t00).b

theorem Near.wider {TT TT' : List Tb} (h : Wider TT TT') {Y : Config} (n : Near TT Y) : Near TT' Y := by
  obtain ⟨k, hk, ρ, d⟩ := n
  obtain ⟨e, b⟩ := h.2 k hk
  refine ⟨k, hk.trans_le h.1, ρ, ?_⟩
  have et : ∀ i j : Label, tv TT' k i j = tv TT k i j := fun i j => by unfold tv; rw [e]
  have eb : bv TT k ≤ bv TT' k := by unfold bv; gcongr
  simpa only [et] using d.trans_le eb

theorem NearAt.wider {TT TT' : List Tb} (h : Wider TT TT') {R : RW} {st : ℕ} (n : NearAt TT R st) : NearAt TT' R st :=
  fun Y hY A σ f c => (n Y hY A σ f c).wider h

theorem Valley.wider {TT TT' : List Tb} (h : Wider TT TT') {r : ℕ} (n : Valley TT r) : Valley TT' r :=
  fun Y hY A hA => (n Y hY A hA).wider h
end T25.Tab
#print axioms T25.Tab.Valley.wider
#print axioms T25.Tab.NearAt.wider
