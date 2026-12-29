import T25.HullCertPO2X
import T25.GenCopnT
import T25.LnCv13H
import T25.HullCertPFree
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section
/-! # The hulls of class Cv13 that have an own certificate -/
namespace T25.HC1.PV13
open T25.HC1
/-- the same hull in two lists -/
theorem mv {A B a b : ℕ} (e : Gen.hullAt A a = Gen.hullAt B b) (h : Gen.NoHull (Gen.hullAt B b)) : ∀ k ∈ [a], Gen.NoHull (Gen.hullAt A k) := fun k hk => by
  obtain rfl := List.mem_singleton.mp hk; exact e ▸ h
def Lv13_0 : List Nat := [75] ++ ([100] ++ ([106] ++ ([232])))
theorem allv13_0 (h07 : Known) : ∀ k ∈ Lv13_0, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr0 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 235) (by decide +kernel) (PO2.allopn_0 h07 235 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 236) (by decide +kernel) (PO2.allopn_0 h07 236 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 237) (by decide +kernel) (PO2.allopn_0 h07 237 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 238) (by decide +kernel) (PO2.allopn_0 h07 238 (by decide +kernel))))))
def Lv13_1 : List Nat := [85] ++ ([95] ++ ([97] ++ ([98] ++ ([100] ++ ([104] ++ ([107] ++ ([126])))))))
theorem allv13_1 (h07 : Known) : ∀ k ∈ Lv13_1, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr1 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 239) (by decide +kernel) (PO2.allopn_0 h07 239 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 240) (by decide +kernel) (PO2.allopn_0 h07 240 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 241) (by decide +kernel) (PO2.allopn_0 h07 241 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 242) (by decide +kernel) (PO2.allopn_0 h07 242 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 243) (by decide +kernel) (PO2.allopn_0 h07 243 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 244) (by decide +kernel) (PO2.allopn_0 h07 244 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 245) (by decide +kernel) (PO2.allopn_0 h07 245 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 246) (by decide +kernel) (PO2.allopn_0 h07 246 (by decide +kernel))))))))))
def Lv13_5 : List Nat := [70] ++ ([92] ++ ([162]))
theorem allv13_5 (h07 : Known) : ∀ k ∈ Lv13_5, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr5 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 247) (by decide +kernel) (PO2.allopn_0 h07 247 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 248) (by decide +kernel) (PO2.allopn_0 h07 248 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 249) (by decide +kernel) (PO2.allopn_0 h07 249 (by decide +kernel)))))
def Lv13_6 : List Nat := [128] ++ ([231] ++ ([238]))
theorem allv13_6 (h07 : Known) : ∀ k ∈ Lv13_6, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr6 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 250) (by decide +kernel) (PO2.allopn_0 h07 250 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 251) (by decide +kernel) (PO2.allopn_0 h07 251 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 252) (by decide +kernel) (PO2.allopn_0 h07 252 (by decide +kernel)))))
def Lv13_7 : List Nat := [21] ++ ([28] ++ ([105] ++ ([123] ++ ([173] ++ ([197] ++ ([203]))))))
theorem allv13_7 (h07 : Known) : ∀ k ∈ Lv13_7, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr7 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 253) (by decide +kernel) (PO2.allopn_0 h07 253 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 254) (by decide +kernel) (PO2.allopn_0 h07 254 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 255) (by decide +kernel) (PO2.allopn_0 h07 255 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 0) (by decide +kernel) (PO2.allopn_1 h07 0 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 1) (by decide +kernel) (PO2.allopn_1 h07 1 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 2) (by decide +kernel) (PO2.allopn_1 h07 2 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 3) (by decide +kernel) (PO2.allopn_1 h07 3 (by decide +kernel)))))))))
def Lv13_8 : List Nat := [42] ++ ([58] ++ ([174] ++ ([187] ++ ([208] ++ ([219])))))
theorem allv13_8 (h07 : Known) : ∀ k ∈ Lv13_8, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr8 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 4) (by decide +kernel) (PO2.allopn_1 h07 4 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 5) (by decide +kernel) (PO2.allopn_1 h07 5 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 6) (by decide +kernel) (PO2.allopn_1 h07 6 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 7) (by decide +kernel) (PO2.allopn_1 h07 7 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 8) (by decide +kernel) (PO2.allopn_1 h07 8 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 9) (by decide +kernel) (PO2.allopn_1 h07 9 (by decide +kernel))))))))
def Lv13_9 : List Nat := [0] ++ ([15] ++ ([47] ++ ([64] ++ ([71] ++ ([186] ++ ([215] ++ ([239] ++ ([245] ++ ([249])))))))))
theorem allv13_9 (h07 : Known) : ∀ k ∈ Lv13_9, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr9 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 10) (by decide +kernel) (PO2.allopn_1 h07 10 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 11) (by decide +kernel) (PO2.allopn_1 h07 11 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 12) (by decide +kernel) (PO2.allopn_1 h07 12 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 13) (by decide +kernel) (PO2.allopn_1 h07 13 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 14) (by decide +kernel) (PO2.allopn_1 h07 14 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 15) (by decide +kernel) (PO2.allopn_1 h07 15 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 16) (by decide +kernel) (PO2.allopn_1 h07 16 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 17) (by decide +kernel) (PO2.allopn_1 h07 17 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 18) (by decide +kernel) (PO2.allopn_1 h07 18 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 19) (by decide +kernel) (PO2.allopn_1 h07 19 (by decide +kernel))))))))))))
def Lv13_10 : List Nat := [52] ++ ([62] ++ ([98]))
theorem allv13_10 (h07 : Known) : ∀ k ∈ Lv13_10, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr10 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 20) (by decide +kernel) (PO2.allopn_1 h07 20 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 21) (by decide +kernel) (PO2.allopn_1 h07 21 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 22) (by decide +kernel) (PO2.allopn_1 h07 22 (by decide +kernel)))))
def Lv13_11 : List Nat := [63] ++ ([104] ++ ([141] ++ ([166])))
theorem allv13_11 (h07 : Known) : ∀ k ∈ Lv13_11, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr11 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 23) (by decide +kernel) (PO2.allopn_1 h07 23 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 24) (by decide +kernel) (PO2.allopn_1 h07 24 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 25) (by decide +kernel) (PO2.allopn_1 h07 25 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 26) (by decide +kernel) (PO2.allopn_1 h07 26 (by decide +kernel))))))
def Lv13_12 : List Nat := [8] ++ ([144] ++ ([170]))
theorem allv13_12 (h07 : Known) : ∀ k ∈ Lv13_12, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr12 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 27) (by decide +kernel) (PO2.allopn_1 h07 27 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 28) (by decide +kernel) (PO2.allopn_1 h07 28 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 29) (by decide +kernel) (PO2.allopn_1 h07 29 (by decide +kernel)))))
def Lv13_13 : List Nat := [140] ++ ([228])
theorem allv13_13 (h07 : Known) : ∀ k ∈ Lv13_13, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr13 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 30) (by decide +kernel) (PO2.allopn_1 h07 30 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 31) (by decide +kernel) (PO2.allopn_1 h07 31 (by decide +kernel))))
def Lv13_14 : List Nat := [53] ++ ([62] ++ ([68] ++ ([195])))
theorem allv13_14 (h07 : Known) : ∀ k ∈ Lv13_14, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr14 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 32) (by decide +kernel) (PO2.allopn_1 h07 32 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 33) (by decide +kernel) (PO2.allopn_1 h07 33 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 34) (by decide +kernel) (PO2.allopn_1 h07 34 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 35) (by decide +kernel) (PO2.allopn_1 h07 35 (by decide +kernel))))))
def Lv13_15 : List Nat := [196] ++ ([202] ++ ([251]))
theorem allv13_15 (h07 : Known) : ∀ k ∈ Lv13_15, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr15 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 36) (by decide +kernel) (PO2.allopn_1 h07 36 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 37) (by decide +kernel) (PO2.allopn_1 h07 37 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 38) (by decide +kernel) (PO2.allopn_1 h07 38 (by decide +kernel)))))
def Lv13_16 : List Nat := [11] ++ ([75])
theorem allv13_16 (h07 : Known) : ∀ k ∈ Lv13_16, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr16 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 39) (by decide +kernel) (PO2.allopn_1 h07 39 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 40) (by decide +kernel) (PO2.allopn_1 h07 40 (by decide +kernel))))
def Lv13_18 : List Nat := [2]
theorem allv13_18 (h07 : Known) : ∀ k ∈ Lv13_18, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr18 k) :=
  (mv (B := Gen.Copn.HB1) (b := 41) (by decide +kernel) (PO2.allopn_1 h07 41 (by decide +kernel)))
def Lv13_23 : List Nat := [205]
theorem allv13_23 (h07 : Known) : ∀ k ∈ Lv13_23, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr23 k) :=
  (mv (B := Gen.Copn.HB1) (b := 42) (by decide +kernel) (PO2.allopn_1 h07 42 (by decide +kernel)))
def Lv13_24 : List Nat := [68] ++ ([106] ++ ([172] ++ ([250] ++ ([255]))))
theorem allv13_24 (h07 : Known) : ∀ k ∈ Lv13_24, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr24 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 43) (by decide +kernel) (PO2.allopn_1 h07 43 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 44) (by decide +kernel) (PO2.allopn_1 h07 44 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 45) (by decide +kernel) (PO2.allopn_1 h07 45 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 46) (by decide +kernel) (PO2.allopn_1 h07 46 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 47) (by decide +kernel) (PO2.allopn_1 h07 47 (by decide +kernel)))))))
def Lv13_25 : List Nat := [7] ++ ([44] ++ ([54] ++ ([77] ++ ([171] ++ ([199] ++ ([241] ++ ([253])))))))
theorem allv13_25 (h07 : Known) : ∀ k ∈ Lv13_25, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr25 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 48) (by decide +kernel) (PO2.allopn_1 h07 48 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 49) (by decide +kernel) (PO2.allopn_1 h07 49 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 50) (by decide +kernel) (PO2.allopn_1 h07 50 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 51) (by decide +kernel) (PO2.allopn_1 h07 51 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 52) (by decide +kernel) (PO2.allopn_1 h07 52 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 53) (by decide +kernel) (PO2.allopn_1 h07 53 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 54) (by decide +kernel) (PO2.allopn_1 h07 54 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 55) (by decide +kernel) (PO2.allopn_1 h07 55 (by decide +kernel))))))))))
def Lv13_26 : List Nat := [92] ++ ([219])
theorem allv13_26 (h07 : Known) : ∀ k ∈ Lv13_26, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr26 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 56) (by decide +kernel) (PO2.allopn_1 h07 56 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 57) (by decide +kernel) (PO2.allopn_1 h07 57 (by decide +kernel))))
def Lv13_27 : List Nat := [30] ++ ([222])
theorem allv13_27 (h07 : Known) : ∀ k ∈ Lv13_27, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr27 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 58) (by decide +kernel) (PO2.allopn_1 h07 58 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 59) (by decide +kernel) (PO2.allopn_1 h07 59 (by decide +kernel))))
def Lv13_28 : List Nat := [43] ++ ([70] ++ ([144] ++ ([182])))
theorem allv13_28 (h07 : Known) : ∀ k ∈ Lv13_28, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr28 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 60) (by decide +kernel) (PO2.allopn_1 h07 60 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 61) (by decide +kernel) (PO2.allopn_1 h07 61 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 62) (by decide +kernel) (PO2.allopn_1 h07 62 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 63) (by decide +kernel) (PO2.allopn_1 h07 63 (by decide +kernel))))))
def Lv13_29 : List Nat := [7] ++ ([10] ++ ([106] ++ ([125] ++ ([211] ++ ([212] ++ ([223] ++ ([240])))))))
theorem allv13_29 (h07 : Known) : ∀ k ∈ Lv13_29, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr29 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 64) (by decide +kernel) (PO2.allopn_1 h07 64 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 65) (by decide +kernel) (PO2.allopn_1 h07 65 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 66) (by decide +kernel) (PO2.allopn_1 h07 66 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 67) (by decide +kernel) (PO2.allopn_1 h07 67 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 68) (by decide +kernel) (PO2.allopn_1 h07 68 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 69) (by decide +kernel) (PO2.allopn_1 h07 69 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 70) (by decide +kernel) (PO2.allopn_1 h07 70 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 71) (by decide +kernel) (PO2.allopn_1 h07 71 (by decide +kernel))))))))))
def Lv13_30 : List Nat := [34] ++ ([227])
theorem allv13_30 (h07 : Known) : ∀ k ∈ Lv13_30, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr30 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 72) (by decide +kernel) (PO2.allopn_1 h07 72 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 73) (by decide +kernel) (PO2.allopn_1 h07 73 (by decide +kernel))))
def Lv13_31 : List Nat := [186] ++ ([233])
theorem allv13_31 (h07 : Known) : ∀ k ∈ Lv13_31, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr31 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 74) (by decide +kernel) (PO2.allopn_1 h07 74 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 75) (by decide +kernel) (PO2.allopn_1 h07 75 (by decide +kernel))))
def Lv13_32 : List Nat := [2] ++ ([31] ++ ([130]))
theorem allv13_32 (h07 : Known) : ∀ k ∈ Lv13_32, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr32 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 76) (by decide +kernel) (PO2.allopn_1 h07 76 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 77) (by decide +kernel) (PO2.allopn_1 h07 77 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 78) (by decide +kernel) (PO2.allopn_1 h07 78 (by decide +kernel)))))
def Lv13_33 : List Nat := [17] ++ ([38] ++ ([106] ++ ([153] ++ ([236]))))
theorem allv13_33 (h07 : Known) : ∀ k ∈ Lv13_33, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr33 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 79) (by decide +kernel) (PO2.allopn_1 h07 79 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 80) (by decide +kernel) (PO2.allopn_1 h07 80 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 81) (by decide +kernel) (PO2.allopn_1 h07 81 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 82) (by decide +kernel) (PO2.allopn_1 h07 82 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 83) (by decide +kernel) (PO2.allopn_1 h07 83 (by decide +kernel)))))))
def Lv13_34 : List Nat := [18] ++ ([129] ++ ([131] ++ ([134] ++ ([213] ++ ([215] ++ ([220] ++ ([254])))))))
theorem allv13_34 (h07 : Known) : ∀ k ∈ Lv13_34, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr34 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 84) (by decide +kernel) (PO2.allopn_1 h07 84 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 85) (by decide +kernel) (PO2.allopn_1 h07 85 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 86) (by decide +kernel) (PO2.allopn_1 h07 86 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 87) (by decide +kernel) (PO2.allopn_1 h07 87 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 88) (by decide +kernel) (PO2.allopn_1 h07 88 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 89) (by decide +kernel) (PO2.allopn_1 h07 89 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 90) (by decide +kernel) (PO2.allopn_1 h07 90 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 91) (by decide +kernel) (PO2.allopn_1 h07 91 (by decide +kernel))))))))))
def Lv13_35 : List Nat := [44]
theorem allv13_35 (h07 : Known) : ∀ k ∈ Lv13_35, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr35 k) :=
  (mv (B := Gen.Copn.HB1) (b := 92) (by decide +kernel) (PO2.allopn_1 h07 92 (by decide +kernel)))
def Lv13_36 : List Nat := [37] ++ ([65] ++ ([134] ++ ([237] ++ ([239]))))
theorem allv13_36 (h07 : Known) : ∀ k ∈ Lv13_36, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr36 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 93) (by decide +kernel) (PO2.allopn_1 h07 93 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 94) (by decide +kernel) (PO2.allopn_1 h07 94 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 95) (by decide +kernel) (PO2.allopn_1 h07 95 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 96) (by decide +kernel) (PO2.allopn_1 h07 96 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 97) (by decide +kernel) (PO2.allopn_1 h07 97 (by decide +kernel)))))))
def Lv13_37 : List Nat := [27]
theorem allv13_37 (h07 : Known) : ∀ k ∈ Lv13_37, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr37 k) :=
  (mv (B := Gen.Copn.HB1) (b := 98) (by decide +kernel) (PO2.allopn_1 h07 98 (by decide +kernel)))
def Lv13_38 : List Nat := [10]
theorem allv13_38 (h07 : Known) : ∀ k ∈ Lv13_38, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr38 k) :=
  (mv (B := Gen.Copn.HB1) (b := 99) (by decide +kernel) (PO2.allopn_1 h07 99 (by decide +kernel)))
def Lv13_40 : List Nat := [206]
theorem allv13_40 (h07 : Known) : ∀ k ∈ Lv13_40, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr40 k) :=
  (mv (B := Gen.Copn.HB1) (b := 100) (by decide +kernel) (PO2.allopn_1 h07 100 (by decide +kernel)))
def Lv13_41 : List Nat := [59] ++ ([198] ++ ([227]))
theorem allv13_41 (h07 : Known) : ∀ k ∈ Lv13_41, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr41 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 101) (by decide +kernel) (PO2.allopn_1 h07 101 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 102) (by decide +kernel) (PO2.allopn_1 h07 102 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 103) (by decide +kernel) (PO2.allopn_1 h07 103 (by decide +kernel)))))
def Lv13_42 : List Nat := [62] ++ ([109] ++ ([242]))
theorem allv13_42 (h07 : Known) : ∀ k ∈ Lv13_42, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr42 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 104) (by decide +kernel) (PO2.allopn_1 h07 104 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 105) (by decide +kernel) (PO2.allopn_1 h07 105 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 106) (by decide +kernel) (PO2.allopn_1 h07 106 (by decide +kernel)))))
def Lv13_43 : List Nat := [21] ++ ([142] ++ ([156]))
theorem allv13_43 (h07 : Known) : ∀ k ∈ Lv13_43, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr43 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 107) (by decide +kernel) (PO2.allopn_1 h07 107 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 108) (by decide +kernel) (PO2.allopn_1 h07 108 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 109) (by decide +kernel) (PO2.allopn_1 h07 109 (by decide +kernel)))))
def Lv13_44 : List Nat := [241]
theorem allv13_44 (h07 : Known) : ∀ k ∈ Lv13_44, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr44 k) :=
  (mv (B := Gen.Copn.HB1) (b := 110) (by decide +kernel) (PO2.allopn_1 h07 110 (by decide +kernel)))
def Lv13_45 : List Nat := [157] ++ ([220] ++ ([255]))
theorem allv13_45 (h07 : Known) : ∀ k ∈ Lv13_45, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr45 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 111) (by decide +kernel) (PO2.allopn_1 h07 111 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 112) (by decide +kernel) (PO2.allopn_1 h07 112 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 113) (by decide +kernel) (PO2.allopn_1 h07 113 (by decide +kernel)))))
def Lv13_46 : List Nat := [40] ++ ([240] ++ ([249]))
theorem allv13_46 (h07 : Known) : ∀ k ∈ Lv13_46, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr46 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 114) (by decide +kernel) (PO2.allopn_1 h07 114 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 115) (by decide +kernel) (PO2.allopn_1 h07 115 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 116) (by decide +kernel) (PO2.allopn_1 h07 116 (by decide +kernel)))))
def Lv13_48 : List Nat := [47] ++ ([168] ++ ([247]))
theorem allv13_48 (h07 : Known) : ∀ k ∈ Lv13_48, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr48 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 117) (by decide +kernel) (PO2.allopn_1 h07 117 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 118) (by decide +kernel) (PO2.allopn_1 h07 118 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 119) (by decide +kernel) (PO2.allopn_1 h07 119 (by decide +kernel)))))
def Lv13_49 : List Nat := [10] ++ ([146] ++ ([199]))
theorem allv13_49 (h07 : Known) : ∀ k ∈ Lv13_49, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr49 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 120) (by decide +kernel) (PO2.allopn_1 h07 120 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 121) (by decide +kernel) (PO2.allopn_1 h07 121 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 122) (by decide +kernel) (PO2.allopn_1 h07 122 (by decide +kernel)))))
def Lv13_50 : List Nat := [49] ++ ([55] ++ ([66] ++ ([73] ++ ([124] ++ ([169] ++ ([179] ++ ([205] ++ ([243]))))))))
theorem allv13_50 (h07 : Known) : ∀ k ∈ Lv13_50, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr50 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 123) (by decide +kernel) (PO2.allopn_1 h07 123 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 124) (by decide +kernel) (PO2.allopn_1 h07 124 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 125) (by decide +kernel) (PO2.allopn_1 h07 125 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 126) (by decide +kernel) (PO2.allopn_1 h07 126 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 127) (by decide +kernel) (PO2.allopn_1 h07 127 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 128) (by decide +kernel) (PO2.allopn_1 h07 128 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 129) (by decide +kernel) (PO2.allopn_1 h07 129 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 130) (by decide +kernel) (PO2.allopn_1 h07 130 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 131) (by decide +kernel) (PO2.allopn_1 h07 131 (by decide +kernel)))))))))))
def Lv13_51 : List Nat := [130] ++ ([133] ++ ([162] ++ ([172] ++ ([234]))))
theorem allv13_51 (h07 : Known) : ∀ k ∈ Lv13_51, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr51 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 132) (by decide +kernel) (PO2.allopn_1 h07 132 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 133) (by decide +kernel) (PO2.allopn_1 h07 133 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 134) (by decide +kernel) (PO2.allopn_1 h07 134 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 135) (by decide +kernel) (PO2.allopn_1 h07 135 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 136) (by decide +kernel) (PO2.allopn_1 h07 136 (by decide +kernel)))))))
def Lv13_52 : List Nat := [22] ++ ([154] ++ ([174] ++ ([221] ++ ([233] ++ ([252])))))
theorem allv13_52 (h07 : Known) : ∀ k ∈ Lv13_52, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr52 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 137) (by decide +kernel) (PO2.allopn_1 h07 137 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 138) (by decide +kernel) (PO2.allopn_1 h07 138 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 139) (by decide +kernel) (PO2.allopn_1 h07 139 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 140) (by decide +kernel) (PO2.allopn_1 h07 140 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 141) (by decide +kernel) (PO2.allopn_1 h07 141 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 142) (by decide +kernel) (PO2.allopn_1 h07 142 (by decide +kernel))))))))
def Lv13_53 : List Nat := [88] ++ ([113] ++ ([207]))
theorem allv13_53 (h07 : Known) : ∀ k ∈ Lv13_53, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr53 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 143) (by decide +kernel) (PO2.allopn_1 h07 143 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 144) (by decide +kernel) (PO2.allopn_1 h07 144 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 145) (by decide +kernel) (PO2.allopn_1 h07 145 (by decide +kernel)))))
def Lv13_54 : List Nat := [26] ++ ([27] ++ ([50] ++ ([63] ++ ([66] ++ ([80] ++ ([93] ++ ([198])))))))
theorem allv13_54 (h07 : Known) : ∀ k ∈ Lv13_54, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr54 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 146) (by decide +kernel) (PO2.allopn_1 h07 146 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 147) (by decide +kernel) (PO2.allopn_1 h07 147 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 148) (by decide +kernel) (PO2.allopn_1 h07 148 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 149) (by decide +kernel) (PO2.allopn_1 h07 149 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 150) (by decide +kernel) (PO2.allopn_1 h07 150 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 151) (by decide +kernel) (PO2.allopn_1 h07 151 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 152) (by decide +kernel) (PO2.allopn_1 h07 152 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 153) (by decide +kernel) (PO2.allopn_1 h07 153 (by decide +kernel))))))))))
def Lv13_67 : List Nat := [10] ++ ([18])
theorem allv13_67 (h07 : Known) : ∀ k ∈ Lv13_67, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr67 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 154) (by decide +kernel) (PO2.allopn_1 h07 154 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 155) (by decide +kernel) (PO2.allopn_1 h07 155 (by decide +kernel))))
def Lv13_68 : List Nat := [44] ++ ([70] ++ ([80] ++ ([177])))
theorem allv13_68 (h07 : Known) : ∀ k ∈ Lv13_68, Gen.NoHull (Gen.hullAt T25.Ln.Cv13.HTr68 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 156) (by decide +kernel) (PO2.allopn_1 h07 156 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 157) (by decide +kernel) (PO2.allopn_1 h07 157 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 158) (by decide +kernel) (PO2.allopn_1 h07 158 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 159) (by decide +kernel) (PO2.allopn_1 h07 159 (by decide +kernel))))))
end T25.HC1.PV13
#print axioms T25.HC1.PV13.allv13_0
