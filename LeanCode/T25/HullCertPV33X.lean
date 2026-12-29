import T25.HullCertPO1X
import T25.GenCopnT
import T25.LnCv33H
import T25.HullCertPFree
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section
/-! # The hulls of class Cv33 that have an own certificate -/
namespace T25.HC1.PV33
open T25.HC1
/-- the same hull in two lists -/
theorem mv {A B a b : ℕ} (e : Gen.hullAt A a = Gen.hullAt B b) (h : Gen.NoHull (Gen.hullAt B b)) : ∀ k ∈ [a], Gen.NoHull (Gen.hullAt A k) := fun k hk => by
  obtain rfl := List.mem_singleton.mp hk; exact e ▸ h
def Lv33_0 : List Nat := [230] ++ ([236])
theorem allv33_0 (h07 : Known) : ∀ k ∈ Lv33_0, Gen.NoHull (Gen.hullAt T25.Ln.Cv33.HTr0 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 23) (by decide +kernel) (PO1.allopn_0 h07 23 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 24) (by decide +kernel) (PO1.allopn_0 h07 24 (by decide +kernel))))
def Lv33_4 : List Nat := [223]
theorem allv33_4 (h07 : Known) : ∀ k ∈ Lv33_4, Gen.NoHull (Gen.hullAt T25.Ln.Cv33.HTr4 k) :=
  (mv (B := Gen.Copn.HB0) (b := 25) (by decide +kernel) (PO1.allopn_0 h07 25 (by decide +kernel)))
def Lv33_14 : List Nat := [13] ++ ([18] ++ ([27] ++ ([55] ++ ([58] ++ ([92] ++ ([155] ++ ([196] ++ ([205] ++ ([254])))))))))
theorem allv33_14 (h07 : Known) : ∀ k ∈ Lv33_14, Gen.NoHull (Gen.hullAt T25.Ln.Cv33.HTr14 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 26) (by decide +kernel) (PO1.allopn_0 h07 26 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 27) (by decide +kernel) (PO1.allopn_0 h07 27 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 28) (by decide +kernel) (PO1.allopn_0 h07 28 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 29) (by decide +kernel) (PO1.allopn_0 h07 29 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 30) (by decide +kernel) (PO1.allopn_0 h07 30 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 31) (by decide +kernel) (PO1.allopn_0 h07 31 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 32) (by decide +kernel) (PO1.allopn_0 h07 32 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 33) (by decide +kernel) (PO1.allopn_0 h07 33 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 34) (by decide +kernel) (PO1.allopn_0 h07 34 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 35) (by decide +kernel) (PO1.allopn_0 h07 35 (by decide +kernel))))))))))))
def Lv33_15 : List Nat := [11] ++ ([16] ++ ([80] ++ ([106])))
theorem allv33_15 (h07 : Known) : ∀ k ∈ Lv33_15, Gen.NoHull (Gen.hullAt T25.Ln.Cv33.HTr15 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 36) (by decide +kernel) (PO1.allopn_0 h07 36 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 37) (by decide +kernel) (PO1.allopn_0 h07 37 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 38) (by decide +kernel) (PO1.allopn_0 h07 38 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 39) (by decide +kernel) (PO1.allopn_0 h07 39 (by decide +kernel))))))
def Lv33_16 : List Nat := [138]
theorem allv33_16 (h07 : Known) : ∀ k ∈ Lv33_16, Gen.NoHull (Gen.hullAt T25.Ln.Cv33.HTr16 k) :=
  (mv (B := Gen.Copn.HB0) (b := 40) (by decide +kernel) (PO1.allopn_0 h07 40 (by decide +kernel)))
def Lv33_17 : List Nat := [182]
theorem allv33_17 (h07 : Known) : ∀ k ∈ Lv33_17, Gen.NoHull (Gen.hullAt T25.Ln.Cv33.HTr17 k) :=
  (mv (B := Gen.Copn.HB0) (b := 41) (by decide +kernel) (PO1.allopn_0 h07 41 (by decide +kernel)))
def Lv33_23 : List Nat := [198] ++ ([217])
theorem allv33_23 (h07 : Known) : ∀ k ∈ Lv33_23, Gen.NoHull (Gen.hullAt T25.Ln.Cv33.HTr23 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 42) (by decide +kernel) (PO1.allopn_0 h07 42 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 43) (by decide +kernel) (PO1.allopn_0 h07 43 (by decide +kernel))))
def Lv33_25 : List Nat := [142]
theorem allv33_25 (h07 : Known) : ∀ k ∈ Lv33_25, Gen.NoHull (Gen.hullAt T25.Ln.Cv33.HTr25 k) :=
  (mv (B := Gen.Copn.HB0) (b := 44) (by decide +kernel) (PO1.allopn_0 h07 44 (by decide +kernel)))
def Lv33_26 : List Nat := [147] ++ ([225] ++ ([254] ++ ([255])))
theorem allv33_26 (h07 : Known) : ∀ k ∈ Lv33_26, Gen.NoHull (Gen.hullAt T25.Ln.Cv33.HTr26 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 45) (by decide +kernel) (PO1.allopn_0 h07 45 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 46) (by decide +kernel) (PO1.allopn_0 h07 46 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 47) (by decide +kernel) (PO1.allopn_0 h07 47 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 48) (by decide +kernel) (PO1.allopn_0 h07 48 (by decide +kernel))))))
def Lv33_27 : List Nat := [50]
theorem allv33_27 (h07 : Known) : ∀ k ∈ Lv33_27, Gen.NoHull (Gen.hullAt T25.Ln.Cv33.HTr27 k) :=
  (mv (B := Gen.Copn.HB0) (b := 49) (by decide +kernel) (PO1.allopn_0 h07 49 (by decide +kernel)))
def Lv33_28 : List Nat := [252]
theorem allv33_28 (h07 : Known) : ∀ k ∈ Lv33_28, Gen.NoHull (Gen.hullAt T25.Ln.Cv33.HTr28 k) :=
  (mv (B := Gen.Copn.HB0) (b := 50) (by decide +kernel) (PO1.allopn_0 h07 50 (by decide +kernel)))
def Lv33_29 : List Nat := [77]
theorem allv33_29 (h07 : Known) : ∀ k ∈ Lv33_29, Gen.NoHull (Gen.hullAt T25.Ln.Cv33.HTr29 k) :=
  (mv (B := Gen.Copn.HB0) (b := 51) (by decide +kernel) (PO1.allopn_0 h07 51 (by decide +kernel)))
def Lv33_30 : List Nat := [165]
theorem allv33_30 (h07 : Known) : ∀ k ∈ Lv33_30, Gen.NoHull (Gen.hullAt T25.Ln.Cv33.HTr30 k) :=
  (mv (B := Gen.Copn.HB0) (b := 52) (by decide +kernel) (PO1.allopn_0 h07 52 (by decide +kernel)))
def Lv33_31 : List Nat := [157]
theorem allv33_31 (h07 : Known) : ∀ k ∈ Lv33_31, Gen.NoHull (Gen.hullAt T25.Ln.Cv33.HTr31 k) :=
  (mv (B := Gen.Copn.HB0) (b := 53) (by decide +kernel) (PO1.allopn_0 h07 53 (by decide +kernel)))
def Lv33_35 : List Nat := [59] ++ ([74] ++ ([106] ++ ([109] ++ ([115] ++ ([142] ++ ([207] ++ ([221] ++ ([222] ++ ([234] ++ ([235]))))))))))
theorem allv33_35 (h07 : Known) : ∀ k ∈ Lv33_35, Gen.NoHull (Gen.hullAt T25.Ln.Cv33.HTr35 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 54) (by decide +kernel) (PO1.allopn_0 h07 54 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 55) (by decide +kernel) (PO1.allopn_0 h07 55 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 56) (by decide +kernel) (PO1.allopn_0 h07 56 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 57) (by decide +kernel) (PO1.allopn_0 h07 57 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 58) (by decide +kernel) (PO1.allopn_0 h07 58 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 59) (by decide +kernel) (PO1.allopn_0 h07 59 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 60) (by decide +kernel) (PO1.allopn_0 h07 60 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 61) (by decide +kernel) (PO1.allopn_0 h07 61 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 62) (by decide +kernel) (PO1.allopn_0 h07 62 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 63) (by decide +kernel) (PO1.allopn_0 h07 63 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 64) (by decide +kernel) (PO1.allopn_0 h07 64 (by decide +kernel)))))))))))))
def Lv33_36 : List Nat := [70] ++ ([103] ++ ([149] ++ ([150] ++ ([165] ++ ([200] ++ ([201] ++ ([206] ++ ([233] ++ ([235])))))))))
theorem allv33_36 (h07 : Known) : ∀ k ∈ Lv33_36, Gen.NoHull (Gen.hullAt T25.Ln.Cv33.HTr36 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 65) (by decide +kernel) (PO1.allopn_0 h07 65 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 66) (by decide +kernel) (PO1.allopn_0 h07 66 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 67) (by decide +kernel) (PO1.allopn_0 h07 67 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 68) (by decide +kernel) (PO1.allopn_0 h07 68 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 69) (by decide +kernel) (PO1.allopn_0 h07 69 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 70) (by decide +kernel) (PO1.allopn_0 h07 70 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 71) (by decide +kernel) (PO1.allopn_0 h07 71 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 72) (by decide +kernel) (PO1.allopn_0 h07 72 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 73) (by decide +kernel) (PO1.allopn_0 h07 73 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 74) (by decide +kernel) (PO1.allopn_0 h07 74 (by decide +kernel))))))))))))
def Lv33_37 : List Nat := [29] ++ ([95] ++ ([114] ++ ([148] ++ ([157] ++ ([176])))))
theorem allv33_37 (h07 : Known) : ∀ k ∈ Lv33_37, Gen.NoHull (Gen.hullAt T25.Ln.Cv33.HTr37 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 75) (by decide +kernel) (PO1.allopn_0 h07 75 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 76) (by decide +kernel) (PO1.allopn_0 h07 76 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 77) (by decide +kernel) (PO1.allopn_0 h07 77 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 78) (by decide +kernel) (PO1.allopn_0 h07 78 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 79) (by decide +kernel) (PO1.allopn_0 h07 79 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 80) (by decide +kernel) (PO1.allopn_0 h07 80 (by decide +kernel))))))))
def Lv33_38 : List Nat := [33] ++ ([118] ++ ([201] ++ ([204])))
theorem allv33_38 (h07 : Known) : ∀ k ∈ Lv33_38, Gen.NoHull (Gen.hullAt T25.Ln.Cv33.HTr38 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 81) (by decide +kernel) (PO1.allopn_0 h07 81 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 82) (by decide +kernel) (PO1.allopn_0 h07 82 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 83) (by decide +kernel) (PO1.allopn_0 h07 83 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 84) (by decide +kernel) (PO1.allopn_0 h07 84 (by decide +kernel))))))
def Lv33_41 : List Nat := [20] ++ ([32] ++ ([49] ++ ([68] ++ ([120] ++ ([151] ++ ([164] ++ ([198])))))))
theorem allv33_41 (h07 : Known) : ∀ k ∈ Lv33_41, Gen.NoHull (Gen.hullAt T25.Ln.Cv33.HTr41 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 85) (by decide +kernel) (PO1.allopn_0 h07 85 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 86) (by decide +kernel) (PO1.allopn_0 h07 86 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 87) (by decide +kernel) (PO1.allopn_0 h07 87 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 88) (by decide +kernel) (PO1.allopn_0 h07 88 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 89) (by decide +kernel) (PO1.allopn_0 h07 89 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 90) (by decide +kernel) (PO1.allopn_0 h07 90 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 91) (by decide +kernel) (PO1.allopn_0 h07 91 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 92) (by decide +kernel) (PO1.allopn_0 h07 92 (by decide +kernel))))))))))
def Lv33_43 : List Nat := [7]
theorem allv33_43 (h07 : Known) : ∀ k ∈ Lv33_43, Gen.NoHull (Gen.hullAt T25.Ln.Cv33.HTr43 k) :=
  (mv (B := Gen.Copn.HB0) (b := 93) (by decide +kernel) (PO1.allopn_0 h07 93 (by decide +kernel)))
def Lv33_45 : List Nat := [134]
theorem allv33_45 (h07 : Known) : ∀ k ∈ Lv33_45, Gen.NoHull (Gen.hullAt T25.Ln.Cv33.HTr45 k) :=
  (mv (B := Gen.Copn.HB0) (b := 94) (by decide +kernel) (PO1.allopn_0 h07 94 (by decide +kernel)))
def Lv33_46 : List Nat := [59] ++ ([168])
theorem allv33_46 (h07 : Known) : ∀ k ∈ Lv33_46, Gen.NoHull (Gen.hullAt T25.Ln.Cv33.HTr46 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 95) (by decide +kernel) (PO1.allopn_0 h07 95 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 96) (by decide +kernel) (PO1.allopn_0 h07 96 (by decide +kernel))))
def Lv33_48 : List Nat := [180]
theorem allv33_48 (h07 : Known) : ∀ k ∈ Lv33_48, Gen.NoHull (Gen.hullAt T25.Ln.Cv33.HTr48 k) :=
  (mv (B := Gen.Copn.HB0) (b := 97) (by decide +kernel) (PO1.allopn_0 h07 97 (by decide +kernel)))
def Lv33_49 : List Nat := [125] ++ ([150] ++ ([210] ++ ([218])))
theorem allv33_49 (h07 : Known) : ∀ k ∈ Lv33_49, Gen.NoHull (Gen.hullAt T25.Ln.Cv33.HTr49 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 98) (by decide +kernel) (PO1.allopn_0 h07 98 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 99) (by decide +kernel) (PO1.allopn_0 h07 99 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 100) (by decide +kernel) (PO1.allopn_0 h07 100 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 101) (by decide +kernel) (PO1.allopn_0 h07 101 (by decide +kernel))))))
def Lv33_50 : List Nat := [50]
theorem allv33_50 (h07 : Known) : ∀ k ∈ Lv33_50, Gen.NoHull (Gen.hullAt T25.Ln.Cv33.HTr50 k) :=
  (mv (B := Gen.Copn.HB0) (b := 102) (by decide +kernel) (PO1.allopn_0 h07 102 (by decide +kernel)))
end T25.HC1.PV33
#print axioms T25.HC1.PV33.allv33_0
