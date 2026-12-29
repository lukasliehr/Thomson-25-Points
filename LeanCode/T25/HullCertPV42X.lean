import T25.HullCertPO1X
import T25.GenCopnT
import T25.LnCv42H
import T25.HullCertPFree
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
/-! # The hulls of class Cv42 that have an own certificate -/
namespace T25.HC1.PV42
open T25.HC1
/-- the same hull in two lists -/
theorem mv {A B a b : ℕ} (e : Gen.hullAt A a = Gen.hullAt B b) (h : Gen.NoHull (Gen.hullAt B b)) : ∀ k ∈ [a], Gen.NoHull (Gen.hullAt A k) := fun k hk => by
  obtain rfl := List.mem_singleton.mp hk; exact e ▸ h
def Lv42_33 : List Nat := [93] ++ ([148])
theorem allv42_33 (h07 : Known) : ∀ k ∈ Lv42_33, Gen.NoHull (Gen.hullAt T25.Ln.Cv42.HTr33 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 1) (by decide +kernel) (PO1.allopn_0 h07 1 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 0) (by decide +kernel) (PO1.allopn_0 h07 0 (by decide +kernel))))
end T25.HC1.PV42
#print axioms T25.HC1.PV42.allv42_33
