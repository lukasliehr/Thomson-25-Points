import T25.NearRow
import T25.HullCertPN2X
/-! # Rows of FL25 that no minimizer has, part N2 (single certificates). -/
namespace T25.Gen.Cnear
theorem valleyN2 (h07 : Known) (TT : List Tab.K.Tb) : ∀ k ∈ HC1.PN2.Lnear_0, Tab.Valley TT (FL25.getD k 0) := valley_of h07 (HC1.PN2.allnear_0 h07) (by decide) TT
end T25.Gen.Cnear
#print axioms T25.Gen.Cnear.valleyN2
