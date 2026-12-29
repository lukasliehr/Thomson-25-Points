import T25.HullCertPO2X
import T25.GenCopnT
import T25.LnCv32H
import T25.HullCertPFree
set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
/-! # The hulls of class Cv32 that have an own certificate -/
namespace T25.HC1.PV32
open T25.HC1
/-- the same hull in two lists -/
theorem mv {A B a b : ℕ} (e : Gen.hullAt A a = Gen.hullAt B b) (h : Gen.NoHull (Gen.hullAt B b)) : ∀ k ∈ [a], Gen.NoHull (Gen.hullAt A k) := fun k hk => by
  obtain rfl := List.mem_singleton.mp hk; exact e ▸ h
def Lv32_1 : List Nat := [92] ++ ([105])
theorem allv32_1 (h07 : Known) : ∀ k ∈ Lv32_1, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr1 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 165) (by decide +kernel) (PO2.allopn_0 h07 165 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 174) (by decide +kernel) (PO2.allopn_0 h07 174 (by decide +kernel))))
def Lv32_2 : List Nat := [112] ++ ([179])
theorem allv32_2 (h07 : Known) : ∀ k ∈ Lv32_2, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr2 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 128) (by decide +kernel) (PO2.allopn_0 h07 128 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 127) (by decide +kernel) (PO2.allopn_0 h07 127 (by decide +kernel))))
def Lv32_4 : List Nat := [3] ++ ([190])
theorem allv32_4 (h07 : Known) : ∀ k ∈ Lv32_4, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr4 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 103) (by decide +kernel) (PO2.allopn_0 h07 103 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 136) (by decide +kernel) (PO2.allopn_0 h07 136 (by decide +kernel))))
def Lv32_11 : List Nat := [74]
theorem allv32_11 (h07 : Known) : ∀ k ∈ Lv32_11, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr11 k) :=
  (mv (B := Gen.Copn.HB0) (b := 137) (by decide +kernel) (PO2.allopn_0 h07 137 (by decide +kernel)))
def Lv32_12 : List Nat := [49]
theorem allv32_12 (h07 : Known) : ∀ k ∈ Lv32_12, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr12 k) :=
  (mv (B := Gen.Copn.HB0) (b := 138) (by decide +kernel) (PO2.allopn_0 h07 138 (by decide +kernel)))
def Lv32_13 : List Nat := [105] ++ ([123] ++ ([148] ++ ([157] ++ ([181]))))
theorem allv32_13 (h07 : Known) : ∀ k ∈ Lv32_13, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr13 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 117) (by decide +kernel) (PO2.allopn_0 h07 117 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 115) (by decide +kernel) (PO2.allopn_0 h07 115 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 181) (by decide +kernel) (PO2.allopn_0 h07 181 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 104) (by decide +kernel) (PO2.allopn_0 h07 104 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 113) (by decide +kernel) (PO2.allopn_0 h07 113 (by decide +kernel)))))))
def Lv32_14 : List Nat := [40] ++ ([148] ++ ([241]))
theorem allv32_14 (h07 : Known) : ∀ k ∈ Lv32_14, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr14 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 114) (by decide +kernel) (PO2.allopn_0 h07 114 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 186) (by decide +kernel) (PO2.allopn_0 h07 186 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 116) (by decide +kernel) (PO2.allopn_0 h07 116 (by decide +kernel)))))
def Lv32_15 : List Nat := [40] ++ ([128] ++ ([184] ++ ([219] ++ ([229] ++ ([240])))))
theorem allv32_15 (h07 : Known) : ∀ k ∈ Lv32_15, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr15 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 190) (by decide +kernel) (PO2.allopn_0 h07 190 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 201) (by decide +kernel) (PO2.allopn_0 h07 201 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 197) (by decide +kernel) (PO2.allopn_0 h07 197 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 194) (by decide +kernel) (PO2.allopn_0 h07 194 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 198) (by decide +kernel) (PO2.allopn_0 h07 198 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 187) (by decide +kernel) (PO2.allopn_0 h07 187 (by decide +kernel))))))))
def Lv32_17 : List Nat := [26] ++ ([77])
theorem allv32_17 (h07 : Known) : ∀ k ∈ Lv32_17, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr17 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 119) (by decide +kernel) (PO2.allopn_0 h07 119 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 200) (by decide +kernel) (PO2.allopn_0 h07 200 (by decide +kernel))))
def Lv32_18 : List Nat := [47] ++ ([68] ++ ([230] ++ ([250])))
theorem allv32_18 (h07 : Known) : ∀ k ∈ Lv32_18, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr18 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 118) (by decide +kernel) (PO2.allopn_0 h07 118 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 199) (by decide +kernel) (PO2.allopn_0 h07 199 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 191) (by decide +kernel) (PO2.allopn_0 h07 191 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 192) (by decide +kernel) (PO2.allopn_0 h07 192 (by decide +kernel))))))
def Lv32_19 : List Nat := [59] ++ ([141])
theorem allv32_19 (h07 : Known) : ∀ k ∈ Lv32_19, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr19 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 193) (by decide +kernel) (PO2.allopn_0 h07 193 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 196) (by decide +kernel) (PO2.allopn_0 h07 196 (by decide +kernel))))
def Lv32_20 : List Nat := [20]
theorem allv32_20 (h07 : Known) : ∀ k ∈ Lv32_20, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr20 k) :=
  (mv (B := Gen.Copn.HB0) (b := 195) (by decide +kernel) (PO2.allopn_0 h07 195 (by decide +kernel)))
def Lv32_21 : List Nat := [6]
theorem allv32_21 (h07 : Known) : ∀ k ∈ Lv32_21, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr21 k) :=
  (mv (B := Gen.Copn.HB0) (b := 134) (by decide +kernel) (PO2.allopn_0 h07 134 (by decide +kernel)))
def Lv32_22 : List Nat := [128]
theorem allv32_22 (h07 : Known) : ∀ k ∈ Lv32_22, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr22 k) :=
  (mv (B := Gen.Copn.HB0) (b := 129) (by decide +kernel) (PO2.allopn_0 h07 129 (by decide +kernel)))
def Lv32_23 : List Nat := [50] ++ ([162] ++ ([181] ++ ([185])))
theorem allv32_23 (h07 : Known) : ∀ k ∈ Lv32_23, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr23 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 132) (by decide +kernel) (PO2.allopn_0 h07 132 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 131) (by decide +kernel) (PO2.allopn_0 h07 131 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 166) (by decide +kernel) (PO2.allopn_0 h07 166 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 133) (by decide +kernel) (PO2.allopn_0 h07 133 (by decide +kernel))))))
def Lv32_24 : List Nat := [75] ++ ([171] ++ ([204]))
theorem allv32_24 (h07 : Known) : ∀ k ∈ Lv32_24, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr24 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 153) (by decide +kernel) (PO2.allopn_0 h07 153 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 130) (by decide +kernel) (PO2.allopn_0 h07 130 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 120) (by decide +kernel) (PO2.allopn_0 h07 120 (by decide +kernel)))))
def Lv32_25 : List Nat := [217]
theorem allv32_25 (h07 : Known) : ∀ k ∈ Lv32_25, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr25 k) :=
  (mv (B := Gen.Copn.HB0) (b := 183) (by decide +kernel) (PO2.allopn_0 h07 183 (by decide +kernel)))
def Lv32_27 : List Nat := [186]
theorem allv32_27 (h07 : Known) : ∀ k ∈ Lv32_27, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr27 k) :=
  (mv (B := Gen.Copn.HB0) (b := 182) (by decide +kernel) (PO2.allopn_0 h07 182 (by decide +kernel)))
def Lv32_28 : List Nat := [87] ++ ([98])
theorem allv32_28 (h07 : Known) : ∀ k ∈ Lv32_28, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr28 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 184) (by decide +kernel) (PO2.allopn_0 h07 184 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 135) (by decide +kernel) (PO2.allopn_0 h07 135 (by decide +kernel))))
def Lv32_32 : List Nat := [184]
theorem allv32_32 (h07 : Known) : ∀ k ∈ Lv32_32, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr32 k) :=
  (mv (B := Gen.Copn.HB0) (b := 189) (by decide +kernel) (PO2.allopn_0 h07 189 (by decide +kernel)))
def Lv32_33 : List Nat := [14] ++ ([72] ++ ([142]))
theorem allv32_33 (h07 : Known) : ∀ k ∈ Lv32_33, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr33 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 124) (by decide +kernel) (PO2.allopn_0 h07 124 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 126) (by decide +kernel) (PO2.allopn_0 h07 126 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 125) (by decide +kernel) (PO2.allopn_0 h07 125 (by decide +kernel)))))
def Lv32_34 : List Nat := [45]
theorem allv32_34 (h07 : Known) : ∀ k ∈ Lv32_34, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr34 k) :=
  (mv (B := Gen.Copn.HB0) (b := 185) (by decide +kernel) (PO2.allopn_0 h07 185 (by decide +kernel)))
def Lv32_36 : List Nat := [177]
theorem allv32_36 (h07 : Known) : ∀ k ∈ Lv32_36, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr36 k) :=
  (mv (B := Gen.Copn.HB0) (b := 188) (by decide +kernel) (PO2.allopn_0 h07 188 (by decide +kernel)))
def Lv32_38 : List Nat := [142]
theorem allv32_38 (h07 : Known) : ∀ k ∈ Lv32_38, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr38 k) :=
  (mv (B := Gen.Copn.HB0) (b := 122) (by decide +kernel) (PO2.allopn_0 h07 122 (by decide +kernel)))
def Lv32_39 : List Nat := [9] ++ ([20])
theorem allv32_39 (h07 : Known) : ∀ k ∈ Lv32_39, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr39 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 121) (by decide +kernel) (PO2.allopn_0 h07 121 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 123) (by decide +kernel) (PO2.allopn_0 h07 123 (by decide +kernel))))
def Lv32_51 : List Nat := [16] ++ ([65] ++ ([219]))
theorem allv32_51 (h07 : Known) : ∀ k ∈ Lv32_51, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr51 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 108) (by decide +kernel) (PO2.allopn_0 h07 108 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 110) (by decide +kernel) (PO2.allopn_0 h07 110 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 112) (by decide +kernel) (PO2.allopn_0 h07 112 (by decide +kernel)))))
def Lv32_52 : List Nat := [182] ++ ([255])
theorem allv32_52 (h07 : Known) : ∀ k ∈ Lv32_52, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr52 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 157) (by decide +kernel) (PO2.allopn_0 h07 157 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 106) (by decide +kernel) (PO2.allopn_0 h07 106 (by decide +kernel))))
def Lv32_54 : List Nat := [29] ++ ([80] ++ ([83] ++ ([210] ++ ([235] ++ ([255])))))
theorem allv32_54 (h07 : Known) : ∀ k ∈ Lv32_54, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr54 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 139) (by decide +kernel) (PO2.allopn_0 h07 139 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 107) (by decide +kernel) (PO2.allopn_0 h07 107 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 140) (by decide +kernel) (PO2.allopn_0 h07 140 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 105) (by decide +kernel) (PO2.allopn_0 h07 105 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 111) (by decide +kernel) (PO2.allopn_0 h07 111 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 109) (by decide +kernel) (PO2.allopn_0 h07 109 (by decide +kernel))))))))
def Lv32_55 : List Nat := [79]
theorem allv32_55 (h07 : Known) : ∀ k ∈ Lv32_55, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr55 k) :=
  (mv (B := Gen.Copn.HB0) (b := 180) (by decide +kernel) (PO2.allopn_0 h07 180 (by decide +kernel)))
def Lv32_56 : List Nat := [174]
theorem allv32_56 (h07 : Known) : ∀ k ∈ Lv32_56, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr56 k) :=
  (mv (B := Gen.Copn.HB0) (b := 160) (by decide +kernel) (PO2.allopn_0 h07 160 (by decide +kernel)))
def Lv32_58 : List Nat := [253]
theorem allv32_58 (h07 : Known) : ∀ k ∈ Lv32_58, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr58 k) :=
  (mv (B := Gen.Copn.HB0) (b := 177) (by decide +kernel) (PO2.allopn_0 h07 177 (by decide +kernel)))
def Lv32_59 : List Nat := [19] ++ ([20] ++ ([35] ++ ([38] ++ ([56] ++ ([60] ++ ([100]))))))
theorem allv32_59 (h07 : Known) : ∀ k ∈ Lv32_59, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr59 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 146) (by decide +kernel) (PO2.allopn_0 h07 146 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 143) (by decide +kernel) (PO2.allopn_0 h07 143 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 144) (by decide +kernel) (PO2.allopn_0 h07 144 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 151) (by decide +kernel) (PO2.allopn_0 h07 151 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 179) (by decide +kernel) (PO2.allopn_0 h07 179 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 167) (by decide +kernel) (PO2.allopn_0 h07 167 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 158) (by decide +kernel) (PO2.allopn_0 h07 158 (by decide +kernel)))))))))
def Lv32_60 : List Nat := [72] ++ ([76] ++ ([88] ++ ([94] ++ ([96] ++ ([128] ++ ([138] ++ ([142] ++ ([149] ++ ([156] ++ ([176] ++ ([182] ++ ([202] ++ ([204] ++ ([218] ++ ([222] ++ ([227]))))))))))))))))
theorem allv32_60 (h07 : Known) : ∀ k ∈ Lv32_60, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr60 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 169) (by decide +kernel) (PO2.allopn_0 h07 169 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 141) (by decide +kernel) (PO2.allopn_0 h07 141 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 175) (by decide +kernel) (PO2.allopn_0 h07 175 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 171) (by decide +kernel) (PO2.allopn_0 h07 171 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 155) (by decide +kernel) (PO2.allopn_0 h07 155 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 173) (by decide +kernel) (PO2.allopn_0 h07 173 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 149) (by decide +kernel) (PO2.allopn_0 h07 149 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 147) (by decide +kernel) (PO2.allopn_0 h07 147 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 162) (by decide +kernel) (PO2.allopn_0 h07 162 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 161) (by decide +kernel) (PO2.allopn_0 h07 161 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 142) (by decide +kernel) (PO2.allopn_0 h07 142 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 168) (by decide +kernel) (PO2.allopn_0 h07 168 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 164) (by decide +kernel) (PO2.allopn_0 h07 164 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 145) (by decide +kernel) (PO2.allopn_0 h07 145 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 154) (by decide +kernel) (PO2.allopn_0 h07 154 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 150) (by decide +kernel) (PO2.allopn_0 h07 150 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 148) (by decide +kernel) (PO2.allopn_0 h07 148 (by decide +kernel)))))))))))))))))))
def Lv32_61 : List Nat := [9] ++ ([14] ++ ([20] ++ ([24] ++ ([57] ++ ([85] ++ ([91] ++ ([128])))))))
theorem allv32_61 (h07 : Known) : ∀ k ∈ Lv32_61, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr61 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 178) (by decide +kernel) (PO2.allopn_0 h07 178 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 170) (by decide +kernel) (PO2.allopn_0 h07 170 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 172) (by decide +kernel) (PO2.allopn_0 h07 172 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 156) (by decide +kernel) (PO2.allopn_0 h07 156 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 159) (by decide +kernel) (PO2.allopn_0 h07 159 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 152) (by decide +kernel) (PO2.allopn_0 h07 152 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 163) (by decide +kernel) (PO2.allopn_0 h07 163 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 176) (by decide +kernel) (PO2.allopn_0 h07 176 (by decide +kernel))))))))))
def Lv32_65 : List Nat := [225]
theorem allv32_65 (h07 : Known) : ∀ k ∈ Lv32_65, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr65 k) :=
  (mv (B := Gen.Copn.HB0) (b := 224) (by decide +kernel) (PO2.allopn_0 h07 224 (by decide +kernel)))
def Lv32_83 : List Nat := [90]
theorem allv32_83 (h07 : Known) : ∀ k ∈ Lv32_83, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr83 k) :=
  (mv (B := Gen.Copn.HB0) (b := 228) (by decide +kernel) (PO2.allopn_0 h07 228 (by decide +kernel)))
def Lv32_85 : List Nat := [185] ++ ([209])
theorem allv32_85 (h07 : Known) : ∀ k ∈ Lv32_85, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr85 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 202) (by decide +kernel) (PO2.allopn_0 h07 202 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 229) (by decide +kernel) (PO2.allopn_0 h07 229 (by decide +kernel))))
def Lv32_88 : List Nat := [56]
theorem allv32_88 (h07 : Known) : ∀ k ∈ Lv32_88, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr88 k) :=
  (mv (B := Gen.Copn.HB0) (b := 230) (by decide +kernel) (PO2.allopn_0 h07 230 (by decide +kernel)))
def Lv32_90 : List Nat := [133]
theorem allv32_90 (h07 : Known) : ∀ k ∈ Lv32_90, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr90 k) :=
  (mv (B := Gen.Copn.HB0) (b := 205) (by decide +kernel) (PO2.allopn_0 h07 205 (by decide +kernel)))
def Lv32_91 : List Nat := [52] ++ ([58] ++ ([109]))
theorem allv32_91 (h07 : Known) : ∀ k ∈ Lv32_91, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr91 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 220) (by decide +kernel) (PO2.allopn_0 h07 220 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 219) (by decide +kernel) (PO2.allopn_0 h07 219 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 221) (by decide +kernel) (PO2.allopn_0 h07 221 (by decide +kernel)))))
def Lv32_92 : List Nat := [46] ++ ([69])
theorem allv32_92 (h07 : Known) : ∀ k ∈ Lv32_92, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr92 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 212) (by decide +kernel) (PO2.allopn_0 h07 212 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 206) (by decide +kernel) (PO2.allopn_0 h07 206 (by decide +kernel))))
def Lv32_93 : List Nat := [49]
theorem allv32_93 (h07 : Known) : ∀ k ∈ Lv32_93, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr93 k) :=
  (mv (B := Gen.Copn.HB0) (b := 213) (by decide +kernel) (PO2.allopn_0 h07 213 (by decide +kernel)))
def Lv32_97 : List Nat := [32] ++ ([58] ++ ([78] ++ ([81])))
theorem allv32_97 (h07 : Known) : ∀ k ∈ Lv32_97, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr97 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 207) (by decide +kernel) (PO2.allopn_0 h07 207 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 208) (by decide +kernel) (PO2.allopn_0 h07 208 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 215) (by decide +kernel) (PO2.allopn_0 h07 215 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 216) (by decide +kernel) (PO2.allopn_0 h07 216 (by decide +kernel))))))
def Lv32_99 : List Nat := [4]
theorem allv32_99 (h07 : Known) : ∀ k ∈ Lv32_99, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr99 k) :=
  (mv (B := Gen.Copn.HB0) (b := 214) (by decide +kernel) (PO2.allopn_0 h07 214 (by decide +kernel)))
def Lv32_100 : List Nat := [139] ++ ([140] ++ ([179]))
theorem allv32_100 (h07 : Known) : ∀ k ∈ Lv32_100, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr100 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 233) (by decide +kernel) (PO2.allopn_0 h07 233 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 234) (by decide +kernel) (PO2.allopn_0 h07 234 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 225) (by decide +kernel) (PO2.allopn_0 h07 225 (by decide +kernel)))))
def Lv32_101 : List Nat := [59]
theorem allv32_101 (h07 : Known) : ∀ k ∈ Lv32_101, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr101 k) :=
  (mv (B := Gen.Copn.HB0) (b := 226) (by decide +kernel) (PO2.allopn_0 h07 226 (by decide +kernel)))
def Lv32_109 : List Nat := [11] ++ ([47] ++ ([69] ++ ([88] ++ ([99] ++ ([114] ++ ([184] ++ ([185])))))))
theorem allv32_109 (h07 : Known) : ∀ k ∈ Lv32_109, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr109 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 222) (by decide +kernel) (PO2.allopn_0 h07 222 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 203) (by decide +kernel) (PO2.allopn_0 h07 203 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 218) (by decide +kernel) (PO2.allopn_0 h07 218 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 211) (by decide +kernel) (PO2.allopn_0 h07 211 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 227) (by decide +kernel) (PO2.allopn_0 h07 227 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 223) (by decide +kernel) (PO2.allopn_0 h07 223 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 232) (by decide +kernel) (PO2.allopn_0 h07 232 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 217) (by decide +kernel) (PO2.allopn_0 h07 217 (by decide +kernel))))))))))
def Lv32_111 : List Nat := [5] ++ ([125] ++ ([146]))
theorem allv32_111 (h07 : Known) : ∀ k ∈ Lv32_111, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr111 k) :=
  (nh_app (mv (B := Gen.Copn.HB0) (b := 231) (by decide +kernel) (PO2.allopn_0 h07 231 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB0) (b := 204) (by decide +kernel) (PO2.allopn_0 h07 204 (by decide +kernel))) (mv (B := Gen.Copn.HB0) (b := 210) (by decide +kernel) (PO2.allopn_0 h07 210 (by decide +kernel)))))
def Lv32_112 : List Nat := [234]
theorem allv32_112 (h07 : Known) : ∀ k ∈ Lv32_112, Gen.NoHull (Gen.hullAt T25.Ln.Cv32.HTr112 k) :=
  (mv (B := Gen.Copn.HB0) (b := 209) (by decide +kernel) (PO2.allopn_0 h07 209 (by decide +kernel)))
end T25.HC1.PV32
#print axioms T25.HC1.PV32.allv32_1
