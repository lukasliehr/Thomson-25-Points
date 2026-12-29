import T25.HullCertPO1X
import T25.GenCopnT
import T25.LnCv43H
import T25.HullCertPFree
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
/-! # The hulls of class Cv43 that have an own certificate -/
namespace T25.HC1.PV43
open T25.HC1
/-- the same hull in two lists -/
theorem mv {A B a b : ℕ} (e : Gen.hullAt A a = Gen.hullAt B b) (h : Gen.NoHull (Gen.hullAt B b)) : ∀ k ∈ [a], Gen.NoHull (Gen.hullAt A k) := fun k hk => by
  obtain rfl := List.mem_singleton.mp hk; exact e ▸ h
def Lv43_16 : List Nat := [35] ++ ([196])
theorem allv43_16 (h07 : Known) : ∀ k ∈ Lv43_16, Gen.NoHull (Gen.hullAt T25.Ln.Cv43.HTr16 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 2) (by decide +kernel) (PO1.allopn_0 h07 2 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 3) (by decide +kernel) (PO1.allopn_0 h07 3 (by decide +kernel))))
def Lv43_17 : List Nat := [69]
theorem allv43_17 (h07 : Known) : ∀ k ∈ Lv43_17, Gen.NoHull (Gen.hullAt T25.Ln.Cv43.HTr17 k) :=
  (mv (B := Gen.Copn.HB0) (b := 4) (by decide +kernel) (PO1.allopn_0 h07 4 (by decide +kernel)))
def Lv43_21 : List Nat := [121] ++ ([200])
theorem allv43_21 (h07 : Known) : ∀ k ∈ Lv43_21, Gen.NoHull (Gen.hullAt T25.Ln.Cv43.HTr21 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 5) (by decide +kernel) (PO1.allopn_0 h07 5 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 6) (by decide +kernel) (PO1.allopn_0 h07 6 (by decide +kernel))))
def Lv43_24 : List Nat := [143] ++ ([152])
theorem allv43_24 (h07 : Known) : ∀ k ∈ Lv43_24, Gen.NoHull (Gen.hullAt T25.Ln.Cv43.HTr24 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 7) (by decide +kernel) (PO1.allopn_0 h07 7 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 8) (by decide +kernel) (PO1.allopn_0 h07 8 (by decide +kernel))))
def Lv43_27 : List Nat := [236]
theorem allv43_27 (h07 : Known) : ∀ k ∈ Lv43_27, Gen.NoHull (Gen.hullAt T25.Ln.Cv43.HTr27 k) :=
  (mv (B := Gen.Copn.HB0) (b := 9) (by decide +kernel) (PO1.allopn_0 h07 9 (by decide +kernel)))
def Lv43_28 : List Nat := [39] ++ ([112])
theorem allv43_28 (h07 : Known) : ∀ k ∈ Lv43_28, Gen.NoHull (Gen.hullAt T25.Ln.Cv43.HTr28 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 10) (by decide +kernel) (PO1.allopn_0 h07 10 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 11) (by decide +kernel) (PO1.allopn_0 h07 11 (by decide +kernel))))
def Lv43_29 : List Nat := [102]
theorem allv43_29 (h07 : Known) : ∀ k ∈ Lv43_29, Gen.NoHull (Gen.hullAt T25.Ln.Cv43.HTr29 k) :=
  (mv (B := Gen.Copn.HB0) (b := 12) (by decide +kernel) (PO1.allopn_0 h07 12 (by decide +kernel)))
def Lv43_30 : List Nat := [17] ++ ([24] ++ ([61] ++ ([67])))
theorem allv43_30 (h07 : Known) : ∀ k ∈ Lv43_30, Gen.NoHull (Gen.hullAt T25.Ln.Cv43.HTr30 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 13) (by decide +kernel) (PO1.allopn_0 h07 13 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 14) (by decide +kernel) (PO1.allopn_0 h07 14 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 15) (by decide +kernel) (PO1.allopn_0 h07 15 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 16) (by decide +kernel) (PO1.allopn_0 h07 16 (by decide +kernel))))))
def Lv43_33 : List Nat := [158]
theorem allv43_33 (h07 : Known) : ∀ k ∈ Lv43_33, Gen.NoHull (Gen.hullAt T25.Ln.Cv43.HTr33 k) :=
  (mv (B := Gen.Copn.HB0) (b := 17) (by decide +kernel) (PO1.allopn_0 h07 17 (by decide +kernel)))
def Lv43_34 : List Nat := [133] ++ ([183] ++ ([189]))
theorem allv43_34 (h07 : Known) : ∀ k ∈ Lv43_34, Gen.NoHull (Gen.hullAt T25.Ln.Cv43.HTr34 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 18) (by decide +kernel) (PO1.allopn_0 h07 18 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 19) (by decide +kernel) (PO1.allopn_0 h07 19 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 20) (by decide +kernel) (PO1.allopn_0 h07 20 (by decide +kernel)))))
def Lv43_35 : List Nat := [127]
theorem allv43_35 (h07 : Known) : ∀ k ∈ Lv43_35, Gen.NoHull (Gen.hullAt T25.Ln.Cv43.HTr35 k) :=
  (mv (B := Gen.Copn.HB0) (b := 21) (by decide +kernel) (PO1.allopn_0 h07 21 (by decide +kernel)))
def Lv43_36 : List Nat := [92]
theorem allv43_36 (h07 : Known) : ∀ k ∈ Lv43_36, Gen.NoHull (Gen.hullAt T25.Ln.Cv43.HTr36 k) :=
  (mv (B := Gen.Copn.HB0) (b := 22) (by decide +kernel) (PO1.allopn_0 h07 22 (by decide +kernel)))
end T25.HC1.PV43
#print axioms T25.HC1.PV43.allv43_16
