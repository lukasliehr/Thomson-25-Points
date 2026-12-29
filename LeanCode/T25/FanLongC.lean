module

public import T25.FanLongFa
public import T25.FanLongFb
public import T25.FanLongCa
public import T25.FanLongCb
public import T25.FanLongCc
public import T25.FanLongCd
public import T25.FanLongCe
public import T25.FanLongCf
public import T25.FanLongCg
public import T25.FanLongCh
public import T25.FanLongCi

/-! All cells of the certificate for S24c. -/

@[expose] public section
namespace T25.Long

def sl0 : Sl := ⟨944, 55443, 55821, [ce0, ce1, ce2, ce3, ce4, ce5, ce6, ce7, ce8, ce9, ce10, ce11, ce12, ce13, ce14, ce15, ce16, ce17, ce18, ce19, ce20]⟩

theorem sl0_ok : slOk da 940 sl0 = true := by
  simp only [slOk, sl0, cesOk, Ce.bx, Bool.and_eq_true]
  exact ⟨by decide, ce0_ok, ce1_ok, ce2_ok, ce3_ok, ce4_ok, ce5_ok, ce6_ok, ce7_ok, ce8_ok, ce9_ok, ce10_ok, ce11_ok, ce12_ok, ce13_ok, ce14_ok, ce15_ok, ce16_ok, ce17_ok, ce18_ok, ce19_ok, ce20_ok, by decide⟩

def sl1 : Sl := ⟨956, 54303, 55444, [ce21, ce22, ce23, ce24, ce25, ce26, ce27, ce28, ce29, ce30, ce31, ce32, ce33]⟩

theorem sl1_ok : slOk da 944 sl1 = true := by
  simp only [slOk, sl1, cesOk, Ce.bx, Bool.and_eq_true]
  exact ⟨by decide, ce21_ok, ce22_ok, ce23_ok, ce24_ok, ce25_ok, ce26_ok, ce27_ok, ce28_ok, ce29_ok, ce30_ok, ce31_ok, ce32_ok, ce33_ok, by decide⟩

def sl2 : Sl := ⟨976, 52371, 54304, [ce34, ce35, ce36, ce37, ce38, ce39, ce40, ce41]⟩

theorem sl2_ok : slOk da 956 sl2 = true := by
  simp only [slOk, sl2, cesOk, Ce.bx, Bool.and_eq_true]
  exact ⟨by decide, ce34_ok, ce35_ok, ce36_ok, ce37_ok, ce38_ok, ce39_ok, ce40_ok, ce41_ok, by decide⟩

def sl3 : Sl := ⟨1004, 49599, 52372, [ce42, ce43, ce44, ce45, ce46]⟩

theorem sl3_ok : slOk da 976 sl3 = true := by
  simp only [slOk, sl3, cesOk, Ce.bx, Bool.and_eq_true]
  exact ⟨by decide, ce42_ok, ce43_ok, ce44_ok, ce45_ok, ce46_ok, by decide⟩

def sl4 : Sl := ⟨1039, 46023, 49600, [ce47, ce48, ce49]⟩

theorem sl4_ok : slOk da 1004 sl4 = true := by
  simp only [slOk, sl4, cesOk, Ce.bx, Bool.and_eq_true]
  exact ⟨by decide, ce47_ok, ce48_ok, ce49_ok, by decide⟩

def sl5 : Sl := ⟨1083, 41355, 46024, [ce50, ce51]⟩

theorem sl5_ok : slOk da 1039 sl5 = true := by
  simp only [slOk, sl5, cesOk, Ce.bx, Bool.and_eq_true]
  exact ⟨by decide, ce50_ok, ce51_ok, by decide⟩

def sl6 : Sl := ⟨1135, 35588, 41356, [ce52, ce53]⟩

theorem sl6_ok : slOk da 1083 sl6 = true := by
  simp only [slOk, sl6, cesOk, Ce.bx, Bool.and_eq_true]
  exact ⟨by decide, ce52_ok, ce53_ok, by decide⟩

theorem all_ok : slsOk da 940 [sl0, sl1, sl2, sl3, sl4, sl5, sl6] = true := by
  simp only [slsOk, Bool.and_eq_true]
  exact ⟨sl0_ok, sl1_ok, sl2_ok, sl3_ok, sl4_ok, sl5_ok, sl6_ok, by decide⟩

end T25.Long
