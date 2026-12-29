import T25.HullCertPO2X
import T25.GenCopnT
import T25.LnCv23H
import T25.HullCertPFree
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option Elab.async false
noncomputable section
/-! # The hulls of class Cv23 that have an own certificate -/
namespace T25.HC1.PV23
open T25.HC1
/-- the same hull in two lists -/
theorem mv {A B a b : ℕ} (e : Gen.hullAt A a = Gen.hullAt B b) (h : Gen.NoHull (Gen.hullAt B b)) : ∀ k ∈ [a], Gen.NoHull (Gen.hullAt A k) := fun k hk => by
  obtain rfl := List.mem_singleton.mp hk; exact e ▸ h
def Lv23_0 : List Nat := [127] ++ ([128] ++ ([157]))
theorem allv23_0 (h07 : Known) : ∀ k ∈ Lv23_0, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr0 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 160) (by decide +kernel) (PO2.allopn_1 h07 160 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 161) (by decide +kernel) (PO2.allopn_1 h07 161 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 162) (by decide +kernel) (PO2.allopn_1 h07 162 (by decide +kernel)))))
def Lv23_3 : List Nat := [66] ++ ([142] ++ ([149] ++ ([252])))
theorem allv23_3 (h07 : Known) : ∀ k ∈ Lv23_3, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr3 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 163) (by decide +kernel) (PO2.allopn_1 h07 163 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 164) (by decide +kernel) (PO2.allopn_1 h07 164 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 165) (by decide +kernel) (PO2.allopn_1 h07 165 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 166) (by decide +kernel) (PO2.allopn_1 h07 166 (by decide +kernel))))))
def Lv23_5 : List Nat := [41] ++ ([60] ++ ([64] ++ ([94] ++ ([179] ++ ([210] ++ ([229]))))))
theorem allv23_5 (h07 : Known) : ∀ k ∈ Lv23_5, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr5 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 167) (by decide +kernel) (PO2.allopn_1 h07 167 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 168) (by decide +kernel) (PO2.allopn_1 h07 168 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 169) (by decide +kernel) (PO2.allopn_1 h07 169 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 170) (by decide +kernel) (PO2.allopn_1 h07 170 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 171) (by decide +kernel) (PO2.allopn_1 h07 171 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 172) (by decide +kernel) (PO2.allopn_1 h07 172 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 173) (by decide +kernel) (PO2.allopn_1 h07 173 (by decide +kernel)))))))))
def Lv23_6 : List Nat := [2] ++ ([48] ++ ([113] ++ ([145] ++ ([201]))))
theorem allv23_6 (h07 : Known) : ∀ k ∈ Lv23_6, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr6 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 174) (by decide +kernel) (PO2.allopn_1 h07 174 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 175) (by decide +kernel) (PO2.allopn_1 h07 175 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 176) (by decide +kernel) (PO2.allopn_1 h07 176 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 177) (by decide +kernel) (PO2.allopn_1 h07 177 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 178) (by decide +kernel) (PO2.allopn_1 h07 178 (by decide +kernel)))))))
def Lv23_7 : List Nat := [51] ++ ([52])
theorem allv23_7 (h07 : Known) : ∀ k ∈ Lv23_7, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr7 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 179) (by decide +kernel) (PO2.allopn_1 h07 179 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 180) (by decide +kernel) (PO2.allopn_1 h07 180 (by decide +kernel))))
def Lv23_8 : List Nat := [47] ++ ([79] ++ ([126] ++ ([217])))
theorem allv23_8 (h07 : Known) : ∀ k ∈ Lv23_8, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr8 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 181) (by decide +kernel) (PO2.allopn_1 h07 181 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 182) (by decide +kernel) (PO2.allopn_1 h07 182 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 183) (by decide +kernel) (PO2.allopn_1 h07 183 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 184) (by decide +kernel) (PO2.allopn_1 h07 184 (by decide +kernel))))))
def Lv23_13 : List Nat := [54] ++ ([60] ++ ([193]))
theorem allv23_13 (h07 : Known) : ∀ k ∈ Lv23_13, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr13 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 185) (by decide +kernel) (PO2.allopn_1 h07 185 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 186) (by decide +kernel) (PO2.allopn_1 h07 186 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 187) (by decide +kernel) (PO2.allopn_1 h07 187 (by decide +kernel)))))
def Lv23_14 : List Nat := [50] ++ ([168] ++ ([200] ++ ([211] ++ ([219]))))
theorem allv23_14 (h07 : Known) : ∀ k ∈ Lv23_14, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr14 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 188) (by decide +kernel) (PO2.allopn_1 h07 188 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 189) (by decide +kernel) (PO2.allopn_1 h07 189 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 190) (by decide +kernel) (PO2.allopn_1 h07 190 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 191) (by decide +kernel) (PO2.allopn_1 h07 191 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 192) (by decide +kernel) (PO2.allopn_1 h07 192 (by decide +kernel)))))))
def Lv23_15 : List Nat := [0] ++ ([8] ++ ([250]))
theorem allv23_15 (h07 : Known) : ∀ k ∈ Lv23_15, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr15 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 193) (by decide +kernel) (PO2.allopn_1 h07 193 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 194) (by decide +kernel) (PO2.allopn_1 h07 194 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 195) (by decide +kernel) (PO2.allopn_1 h07 195 (by decide +kernel)))))
def Lv23_16 : List Nat := [103] ++ ([106] ++ ([126]))
theorem allv23_16 (h07 : Known) : ∀ k ∈ Lv23_16, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr16 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 196) (by decide +kernel) (PO2.allopn_1 h07 196 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 197) (by decide +kernel) (PO2.allopn_1 h07 197 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 198) (by decide +kernel) (PO2.allopn_1 h07 198 (by decide +kernel)))))
def Lv23_20 : List Nat := [61] ++ ([213])
theorem allv23_20 (h07 : Known) : ∀ k ∈ Lv23_20, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr20 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 199) (by decide +kernel) (PO2.allopn_1 h07 199 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 200) (by decide +kernel) (PO2.allopn_1 h07 200 (by decide +kernel))))
def Lv23_21 : List Nat := [15] ++ ([163] ++ ([246] ++ ([253])))
theorem allv23_21 (h07 : Known) : ∀ k ∈ Lv23_21, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr21 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 201) (by decide +kernel) (PO2.allopn_1 h07 201 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 202) (by decide +kernel) (PO2.allopn_1 h07 202 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 203) (by decide +kernel) (PO2.allopn_1 h07 203 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 204) (by decide +kernel) (PO2.allopn_1 h07 204 (by decide +kernel))))))
def Lv23_22 : List Nat := [237]
theorem allv23_22 (h07 : Known) : ∀ k ∈ Lv23_22, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr22 k) :=
  (mv (B := Gen.Copn.HB1) (b := 205) (by decide +kernel) (PO2.allopn_1 h07 205 (by decide +kernel)))
def Lv23_23 : List Nat := [79]
theorem allv23_23 (h07 : Known) : ∀ k ∈ Lv23_23, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr23 k) :=
  (mv (B := Gen.Copn.HB1) (b := 206) (by decide +kernel) (PO2.allopn_1 h07 206 (by decide +kernel)))
def Lv23_24 : List Nat := [81] ++ ([90])
theorem allv23_24 (h07 : Known) : ∀ k ∈ Lv23_24, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr24 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 207) (by decide +kernel) (PO2.allopn_1 h07 207 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 208) (by decide +kernel) (PO2.allopn_1 h07 208 (by decide +kernel))))
def Lv23_27 : List Nat := [133] ++ ([134] ++ ([237]))
theorem allv23_27 (h07 : Known) : ∀ k ∈ Lv23_27, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr27 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 209) (by decide +kernel) (PO2.allopn_1 h07 209 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 210) (by decide +kernel) (PO2.allopn_1 h07 210 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 211) (by decide +kernel) (PO2.allopn_1 h07 211 (by decide +kernel)))))
def Lv23_28 : List Nat := [104] ++ ([110] ++ ([131] ++ ([139] ++ ([143]))))
theorem allv23_28 (h07 : Known) : ∀ k ∈ Lv23_28, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr28 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 212) (by decide +kernel) (PO2.allopn_1 h07 212 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 213) (by decide +kernel) (PO2.allopn_1 h07 213 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 214) (by decide +kernel) (PO2.allopn_1 h07 214 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 215) (by decide +kernel) (PO2.allopn_1 h07 215 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 216) (by decide +kernel) (PO2.allopn_1 h07 216 (by decide +kernel)))))))
def Lv23_29 : List Nat := [109] ++ ([156] ++ ([177] ++ ([233])))
theorem allv23_29 (h07 : Known) : ∀ k ∈ Lv23_29, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr29 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 217) (by decide +kernel) (PO2.allopn_1 h07 217 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 218) (by decide +kernel) (PO2.allopn_1 h07 218 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 219) (by decide +kernel) (PO2.allopn_1 h07 219 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 220) (by decide +kernel) (PO2.allopn_1 h07 220 (by decide +kernel))))))
def Lv23_30 : List Nat := [2] ++ ([84] ++ ([99] ++ ([191] ++ ([231]))))
theorem allv23_30 (h07 : Known) : ∀ k ∈ Lv23_30, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr30 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 221) (by decide +kernel) (PO2.allopn_1 h07 221 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 222) (by decide +kernel) (PO2.allopn_1 h07 222 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 223) (by decide +kernel) (PO2.allopn_1 h07 223 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 224) (by decide +kernel) (PO2.allopn_1 h07 224 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 225) (by decide +kernel) (PO2.allopn_1 h07 225 (by decide +kernel)))))))
def Lv23_31 : List Nat := [81] ++ ([104] ++ ([160] ++ ([246])))
theorem allv23_31 (h07 : Known) : ∀ k ∈ Lv23_31, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr31 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 226) (by decide +kernel) (PO2.allopn_1 h07 226 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 227) (by decide +kernel) (PO2.allopn_1 h07 227 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 228) (by decide +kernel) (PO2.allopn_1 h07 228 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 229) (by decide +kernel) (PO2.allopn_1 h07 229 (by decide +kernel))))))
def Lv23_32 : List Nat := [3] ++ ([49] ++ ([77] ++ ([89])))
theorem allv23_32 (h07 : Known) : ∀ k ∈ Lv23_32, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr32 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 230) (by decide +kernel) (PO2.allopn_1 h07 230 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 231) (by decide +kernel) (PO2.allopn_1 h07 231 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 232) (by decide +kernel) (PO2.allopn_1 h07 232 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 233) (by decide +kernel) (PO2.allopn_1 h07 233 (by decide +kernel))))))
def Lv23_34 : List Nat := [115] ++ ([238] ++ ([247]))
theorem allv23_34 (h07 : Known) : ∀ k ∈ Lv23_34, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr34 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 234) (by decide +kernel) (PO2.allopn_1 h07 234 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 235) (by decide +kernel) (PO2.allopn_1 h07 235 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 236) (by decide +kernel) (PO2.allopn_1 h07 236 (by decide +kernel)))))
def Lv23_35 : List Nat := [27] ++ ([79] ++ ([106] ++ ([122] ++ ([208] ++ ([210])))))
theorem allv23_35 (h07 : Known) : ∀ k ∈ Lv23_35, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr35 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 237) (by decide +kernel) (PO2.allopn_1 h07 237 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 238) (by decide +kernel) (PO2.allopn_1 h07 238 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 239) (by decide +kernel) (PO2.allopn_1 h07 239 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 240) (by decide +kernel) (PO2.allopn_1 h07 240 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 241) (by decide +kernel) (PO2.allopn_1 h07 241 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 242) (by decide +kernel) (PO2.allopn_1 h07 242 (by decide +kernel))))))))
def Lv23_36 : List Nat := [107] ++ ([152] ++ ([183] ++ ([208] ++ ([229] ++ ([248] ++ ([249]))))))
theorem allv23_36 (h07 : Known) : ∀ k ∈ Lv23_36, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr36 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 243) (by decide +kernel) (PO2.allopn_1 h07 243 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 244) (by decide +kernel) (PO2.allopn_1 h07 244 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 245) (by decide +kernel) (PO2.allopn_1 h07 245 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 246) (by decide +kernel) (PO2.allopn_1 h07 246 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 247) (by decide +kernel) (PO2.allopn_1 h07 247 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 248) (by decide +kernel) (PO2.allopn_1 h07 248 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 249) (by decide +kernel) (PO2.allopn_1 h07 249 (by decide +kernel)))))))))
def Lv23_37 : List Nat := [48] ++ ([185])
theorem allv23_37 (h07 : Known) : ∀ k ∈ Lv23_37, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr37 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 250) (by decide +kernel) (PO2.allopn_1 h07 250 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 251) (by decide +kernel) (PO2.allopn_1 h07 251 (by decide +kernel))))
def Lv23_38 : List Nat := [66] ++ ([162])
theorem allv23_38 (h07 : Known) : ∀ k ∈ Lv23_38, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr38 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 252) (by decide +kernel) (PO2.allopn_1 h07 252 (by decide +kernel))) (mv (B := Gen.Copn.HB1) (b := 253) (by decide +kernel) (PO2.allopn_1 h07 253 (by decide +kernel))))
def Lv23_39 : List Nat := [3] ++ ([76] ++ ([170]))
theorem allv23_39 (h07 : Known) : ∀ k ∈ Lv23_39, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr39 k) :=
  (nh_app (mv (B := Gen.Copn.HB1) (b := 254) (by decide +kernel) (PO2.allopn_1 h07 254 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB1) (b := 255) (by decide +kernel) (PO2.allopn_1 h07 255 (by decide +kernel))) (mv (B := Gen.Copn.HB2) (b := 0) (by decide +kernel) (PO2.allopn_2 h07 0 (by decide +kernel)))))
def Lv23_41 : List Nat := [139]
theorem allv23_41 (h07 : Known) : ∀ k ∈ Lv23_41, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr41 k) :=
  (mv (B := Gen.Copn.HB2) (b := 1) (by decide +kernel) (PO2.allopn_2 h07 1 (by decide +kernel)))
def Lv23_42 : List Nat := [57] ++ ([65] ++ ([140] ++ ([222] ++ ([237]))))
theorem allv23_42 (h07 : Known) : ∀ k ∈ Lv23_42, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr42 k) :=
  (nh_app (mv (B := Gen.Copn.HB2) (b := 2) (by decide +kernel) (PO2.allopn_2 h07 2 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 3) (by decide +kernel) (PO2.allopn_2 h07 3 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 4) (by decide +kernel) (PO2.allopn_2 h07 4 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 5) (by decide +kernel) (PO2.allopn_2 h07 5 (by decide +kernel))) (mv (B := Gen.Copn.HB2) (b := 6) (by decide +kernel) (PO2.allopn_2 h07 6 (by decide +kernel)))))))
def Lv23_43 : List Nat := [16] ++ ([89])
theorem allv23_43 (h07 : Known) : ∀ k ∈ Lv23_43, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr43 k) :=
  (nh_app (mv (B := Gen.Copn.HB2) (b := 7) (by decide +kernel) (PO2.allopn_2 h07 7 (by decide +kernel))) (mv (B := Gen.Copn.HB2) (b := 8) (by decide +kernel) (PO2.allopn_2 h07 8 (by decide +kernel))))
def Lv23_44 : List Nat := [32] ++ ([93])
theorem allv23_44 (h07 : Known) : ∀ k ∈ Lv23_44, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr44 k) :=
  (nh_app (mv (B := Gen.Copn.HB2) (b := 9) (by decide +kernel) (PO2.allopn_2 h07 9 (by decide +kernel))) (mv (B := Gen.Copn.HB2) (b := 10) (by decide +kernel) (PO2.allopn_2 h07 10 (by decide +kernel))))
def Lv23_50 : List Nat := [48] ++ ([135] ++ ([219] ++ ([225] ++ ([228]))))
theorem allv23_50 (h07 : Known) : ∀ k ∈ Lv23_50, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr50 k) :=
  (nh_app (mv (B := Gen.Copn.HB2) (b := 11) (by decide +kernel) (PO2.allopn_2 h07 11 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 12) (by decide +kernel) (PO2.allopn_2 h07 12 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 13) (by decide +kernel) (PO2.allopn_2 h07 13 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 14) (by decide +kernel) (PO2.allopn_2 h07 14 (by decide +kernel))) (mv (B := Gen.Copn.HB2) (b := 15) (by decide +kernel) (PO2.allopn_2 h07 15 (by decide +kernel)))))))
def Lv23_51 : List Nat := [32] ++ ([49])
theorem allv23_51 (h07 : Known) : ∀ k ∈ Lv23_51, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr51 k) :=
  (nh_app (mv (B := Gen.Copn.HB2) (b := 16) (by decide +kernel) (PO2.allopn_2 h07 16 (by decide +kernel))) (mv (B := Gen.Copn.HB2) (b := 17) (by decide +kernel) (PO2.allopn_2 h07 17 (by decide +kernel))))
def Lv23_53 : List Nat := [36] ++ ([239])
theorem allv23_53 (h07 : Known) : ∀ k ∈ Lv23_53, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr53 k) :=
  (nh_app (mv (B := Gen.Copn.HB2) (b := 18) (by decide +kernel) (PO2.allopn_2 h07 18 (by decide +kernel))) (mv (B := Gen.Copn.HB2) (b := 19) (by decide +kernel) (PO2.allopn_2 h07 19 (by decide +kernel))))
def Lv23_54 : List Nat := [105] ++ ([109] ++ ([157] ++ ([168])))
theorem allv23_54 (h07 : Known) : ∀ k ∈ Lv23_54, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr54 k) :=
  (nh_app (mv (B := Gen.Copn.HB2) (b := 20) (by decide +kernel) (PO2.allopn_2 h07 20 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 21) (by decide +kernel) (PO2.allopn_2 h07 21 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 22) (by decide +kernel) (PO2.allopn_2 h07 22 (by decide +kernel))) (mv (B := Gen.Copn.HB2) (b := 23) (by decide +kernel) (PO2.allopn_2 h07 23 (by decide +kernel))))))
def Lv23_55 : List Nat := [165] ++ ([227] ++ ([232]))
theorem allv23_55 (h07 : Known) : ∀ k ∈ Lv23_55, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr55 k) :=
  (nh_app (mv (B := Gen.Copn.HB2) (b := 24) (by decide +kernel) (PO2.allopn_2 h07 24 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 25) (by decide +kernel) (PO2.allopn_2 h07 25 (by decide +kernel))) (mv (B := Gen.Copn.HB2) (b := 26) (by decide +kernel) (PO2.allopn_2 h07 26 (by decide +kernel)))))
def Lv23_56 : List Nat := [30] ++ ([107] ++ ([222] ++ ([249])))
theorem allv23_56 (h07 : Known) : ∀ k ∈ Lv23_56, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr56 k) :=
  (nh_app (mv (B := Gen.Copn.HB2) (b := 27) (by decide +kernel) (PO2.allopn_2 h07 27 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 28) (by decide +kernel) (PO2.allopn_2 h07 28 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 29) (by decide +kernel) (PO2.allopn_2 h07 29 (by decide +kernel))) (mv (B := Gen.Copn.HB2) (b := 30) (by decide +kernel) (PO2.allopn_2 h07 30 (by decide +kernel))))))
def Lv23_57 : List Nat := [10] ++ ([43] ++ ([106]))
theorem allv23_57 (h07 : Known) : ∀ k ∈ Lv23_57, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr57 k) :=
  (nh_app (mv (B := Gen.Copn.HB2) (b := 31) (by decide +kernel) (PO2.allopn_2 h07 31 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 32) (by decide +kernel) (PO2.allopn_2 h07 32 (by decide +kernel))) (mv (B := Gen.Copn.HB2) (b := 33) (by decide +kernel) (PO2.allopn_2 h07 33 (by decide +kernel)))))
def Lv23_59 : List Nat := [44]
theorem allv23_59 (h07 : Known) : ∀ k ∈ Lv23_59, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr59 k) :=
  (mv (B := Gen.Copn.HB2) (b := 34) (by decide +kernel) (PO2.allopn_2 h07 34 (by decide +kernel)))
def Lv23_63 : List Nat := [106] ++ ([107] ++ ([121] ++ ([122] ++ ([227]))))
theorem allv23_63 (h07 : Known) : ∀ k ∈ Lv23_63, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr63 k) :=
  (nh_app (mv (B := Gen.Copn.HB2) (b := 35) (by decide +kernel) (PO2.allopn_2 h07 35 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 36) (by decide +kernel) (PO2.allopn_2 h07 36 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 37) (by decide +kernel) (PO2.allopn_2 h07 37 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 38) (by decide +kernel) (PO2.allopn_2 h07 38 (by decide +kernel))) (mv (B := Gen.Copn.HB2) (b := 39) (by decide +kernel) (PO2.allopn_2 h07 39 (by decide +kernel)))))))
def Lv23_64 : List Nat := [30] ++ ([186] ++ ([251]))
theorem allv23_64 (h07 : Known) : ∀ k ∈ Lv23_64, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr64 k) :=
  (nh_app (mv (B := Gen.Copn.HB2) (b := 40) (by decide +kernel) (PO2.allopn_2 h07 40 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 41) (by decide +kernel) (PO2.allopn_2 h07 41 (by decide +kernel))) (mv (B := Gen.Copn.HB2) (b := 42) (by decide +kernel) (PO2.allopn_2 h07 42 (by decide +kernel)))))
def Lv23_65 : List Nat := [35] ++ ([38] ++ ([50] ++ ([69] ++ ([143] ++ ([149])))))
theorem allv23_65 (h07 : Known) : ∀ k ∈ Lv23_65, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr65 k) :=
  (nh_app (mv (B := Gen.Copn.HB2) (b := 43) (by decide +kernel) (PO2.allopn_2 h07 43 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 44) (by decide +kernel) (PO2.allopn_2 h07 44 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 45) (by decide +kernel) (PO2.allopn_2 h07 45 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 46) (by decide +kernel) (PO2.allopn_2 h07 46 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 47) (by decide +kernel) (PO2.allopn_2 h07 47 (by decide +kernel))) (mv (B := Gen.Copn.HB2) (b := 48) (by decide +kernel) (PO2.allopn_2 h07 48 (by decide +kernel))))))))
def Lv23_67 : List Nat := [13] ++ ([109] ++ ([164]))
theorem allv23_67 (h07 : Known) : ∀ k ∈ Lv23_67, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr67 k) :=
  (nh_app (mv (B := Gen.Copn.HB2) (b := 49) (by decide +kernel) (PO2.allopn_2 h07 49 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 50) (by decide +kernel) (PO2.allopn_2 h07 50 (by decide +kernel))) (mv (B := Gen.Copn.HB2) (b := 51) (by decide +kernel) (PO2.allopn_2 h07 51 (by decide +kernel)))))
def Lv23_69 : List Nat := [35] ++ ([71] ++ ([96] ++ ([123] ++ ([161]))))
theorem allv23_69 (h07 : Known) : ∀ k ∈ Lv23_69, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr69 k) :=
  (nh_app (mv (B := Gen.Copn.HB2) (b := 52) (by decide +kernel) (PO2.allopn_2 h07 52 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 53) (by decide +kernel) (PO2.allopn_2 h07 53 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 54) (by decide +kernel) (PO2.allopn_2 h07 54 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 55) (by decide +kernel) (PO2.allopn_2 h07 55 (by decide +kernel))) (mv (B := Gen.Copn.HB2) (b := 56) (by decide +kernel) (PO2.allopn_2 h07 56 (by decide +kernel)))))))
def Lv23_70 : List Nat := [86]
theorem allv23_70 (h07 : Known) : ∀ k ∈ Lv23_70, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr70 k) :=
  (mv (B := Gen.Copn.HB2) (b := 57) (by decide +kernel) (PO2.allopn_2 h07 57 (by decide +kernel)))
def Lv23_75 : List Nat := [249]
theorem allv23_75 (h07 : Known) : ∀ k ∈ Lv23_75, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr75 k) :=
  (mv (B := Gen.Copn.HB2) (b := 58) (by decide +kernel) (PO2.allopn_2 h07 58 (by decide +kernel)))
def Lv23_76 : List Nat := [7] ++ ([175] ++ ([201]))
theorem allv23_76 (h07 : Known) : ∀ k ∈ Lv23_76, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr76 k) :=
  (nh_app (mv (B := Gen.Copn.HB2) (b := 59) (by decide +kernel) (PO2.allopn_2 h07 59 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 60) (by decide +kernel) (PO2.allopn_2 h07 60 (by decide +kernel))) (mv (B := Gen.Copn.HB2) (b := 61) (by decide +kernel) (PO2.allopn_2 h07 61 (by decide +kernel)))))
def Lv23_77 : List Nat := [184]
theorem allv23_77 (h07 : Known) : ∀ k ∈ Lv23_77, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr77 k) :=
  (mv (B := Gen.Copn.HB2) (b := 62) (by decide +kernel) (PO2.allopn_2 h07 62 (by decide +kernel)))
def Lv23_78 : List Nat := [106] ++ ([130] ++ ([189] ++ ([235])))
theorem allv23_78 (h07 : Known) : ∀ k ∈ Lv23_78, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr78 k) :=
  (nh_app (mv (B := Gen.Copn.HB2) (b := 63) (by decide +kernel) (PO2.allopn_2 h07 63 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 64) (by decide +kernel) (PO2.allopn_2 h07 64 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 65) (by decide +kernel) (PO2.allopn_2 h07 65 (by decide +kernel))) (mv (B := Gen.Copn.HB2) (b := 66) (by decide +kernel) (PO2.allopn_2 h07 66 (by decide +kernel))))))
def Lv23_79 : List Nat := [10] ++ ([52] ++ ([161]))
theorem allv23_79 (h07 : Known) : ∀ k ∈ Lv23_79, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr79 k) :=
  (nh_app (mv (B := Gen.Copn.HB2) (b := 67) (by decide +kernel) (PO2.allopn_2 h07 67 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 68) (by decide +kernel) (PO2.allopn_2 h07 68 (by decide +kernel))) (mv (B := Gen.Copn.HB2) (b := 69) (by decide +kernel) (PO2.allopn_2 h07 69 (by decide +kernel)))))
def Lv23_81 : List Nat := [121] ++ ([202] ++ ([219] ++ ([243] ++ ([247]))))
theorem allv23_81 (h07 : Known) : ∀ k ∈ Lv23_81, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr81 k) :=
  (nh_app (mv (B := Gen.Copn.HB2) (b := 70) (by decide +kernel) (PO2.allopn_2 h07 70 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 71) (by decide +kernel) (PO2.allopn_2 h07 71 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 72) (by decide +kernel) (PO2.allopn_2 h07 72 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 73) (by decide +kernel) (PO2.allopn_2 h07 73 (by decide +kernel))) (mv (B := Gen.Copn.HB2) (b := 74) (by decide +kernel) (PO2.allopn_2 h07 74 (by decide +kernel)))))))
def Lv23_82 : List Nat := [51] ++ ([94] ++ ([140]))
theorem allv23_82 (h07 : Known) : ∀ k ∈ Lv23_82, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr82 k) :=
  (nh_app (mv (B := Gen.Copn.HB2) (b := 75) (by decide +kernel) (PO2.allopn_2 h07 75 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 76) (by decide +kernel) (PO2.allopn_2 h07 76 (by decide +kernel))) (mv (B := Gen.Copn.HB2) (b := 77) (by decide +kernel) (PO2.allopn_2 h07 77 (by decide +kernel)))))
def Lv23_83 : List Nat := [52] ++ ([149])
theorem allv23_83 (h07 : Known) : ∀ k ∈ Lv23_83, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr83 k) :=
  (nh_app (mv (B := Gen.Copn.HB2) (b := 78) (by decide +kernel) (PO2.allopn_2 h07 78 (by decide +kernel))) (mv (B := Gen.Copn.HB2) (b := 79) (by decide +kernel) (PO2.allopn_2 h07 79 (by decide +kernel))))
def Lv23_84 : List Nat := [16] ++ ([56] ++ ([148]))
theorem allv23_84 (h07 : Known) : ∀ k ∈ Lv23_84, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr84 k) :=
  (nh_app (mv (B := Gen.Copn.HB2) (b := 80) (by decide +kernel) (PO2.allopn_2 h07 80 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 81) (by decide +kernel) (PO2.allopn_2 h07 81 (by decide +kernel))) (mv (B := Gen.Copn.HB2) (b := 82) (by decide +kernel) (PO2.allopn_2 h07 82 (by decide +kernel)))))
def Lv23_86 : List Nat := [15] ++ ([19] ++ ([103] ++ ([236] ++ ([243]))))
theorem allv23_86 (h07 : Known) : ∀ k ∈ Lv23_86, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr86 k) :=
  (nh_app (mv (B := Gen.Copn.HB2) (b := 83) (by decide +kernel) (PO2.allopn_2 h07 83 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 84) (by decide +kernel) (PO2.allopn_2 h07 84 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 85) (by decide +kernel) (PO2.allopn_2 h07 85 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 86) (by decide +kernel) (PO2.allopn_2 h07 86 (by decide +kernel))) (mv (B := Gen.Copn.HB2) (b := 87) (by decide +kernel) (PO2.allopn_2 h07 87 (by decide +kernel)))))))
def Lv23_90 : List Nat := [141]
theorem allv23_90 (h07 : Known) : ∀ k ∈ Lv23_90, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr90 k) :=
  (mv (B := Gen.Copn.HB2) (b := 88) (by decide +kernel) (PO2.allopn_2 h07 88 (by decide +kernel)))
def Lv23_94 : List Nat := [226]
theorem allv23_94 (h07 : Known) : ∀ k ∈ Lv23_94, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr94 k) :=
  (mv (B := Gen.Copn.HB2) (b := 89) (by decide +kernel) (PO2.allopn_2 h07 89 (by decide +kernel)))
def Lv23_96 : List Nat := [9]
theorem allv23_96 (h07 : Known) : ∀ k ∈ Lv23_96, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr96 k) :=
  (mv (B := Gen.Copn.HB2) (b := 90) (by decide +kernel) (PO2.allopn_2 h07 90 (by decide +kernel)))
def Lv23_98 : List Nat := [57] ++ ([73] ++ ([209]))
theorem allv23_98 (h07 : Known) : ∀ k ∈ Lv23_98, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr98 k) :=
  (nh_app (mv (B := Gen.Copn.HB2) (b := 91) (by decide +kernel) (PO2.allopn_2 h07 91 (by decide +kernel))) (nh_app (mv (B := Gen.Copn.HB2) (b := 92) (by decide +kernel) (PO2.allopn_2 h07 92 (by decide +kernel))) (mv (B := Gen.Copn.HB2) (b := 93) (by decide +kernel) (PO2.allopn_2 h07 93 (by decide +kernel)))))
def Lv23_99 : List Nat := [236]
theorem allv23_99 (h07 : Known) : ∀ k ∈ Lv23_99, Gen.NoHull (Gen.hullAt T25.Ln.Cv23.HTr99 k) :=
  (mv (B := Gen.Copn.HB2) (b := 94) (by decide +kernel) (PO2.allopn_2 h07 94 (by decide +kernel)))
end T25.HC1.PV23
#print axioms T25.HC1.PV23.allv23_0
