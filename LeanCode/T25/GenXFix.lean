import T25.GenXStep

/-! # The choice of a degree with one possibility -/

noncomputable section
namespace T25.GenX
open T25.Gen T25.GenW CAP
open Hull27 Hull27.Atlas Finset
open scoped Classical

variable {T : Atlas} {s : ℕ → Label → ℕ} {v0 : Label} {C0 : Gen.Cls} {C : GenW.Cls} {V : View} {φ : ℕ → Label}
  {w b x t F d ro : ℕ} {hs : List ℕ} {Hs : List (List ℕ)} {r : Ag}

/-- the counters -/
def Ov (a c e f : ℕ) : ℕ := a + c * 256 ^ 29 + e * 256 ^ 30 + f * 256 ^ 31
def Mo (x o : ℕ) : ℕ := 255 * 256 ^ x + o + 256 ^ (832 + x) * (255 + 256 ^ 32 * 255)
def No (x o d ro : ℕ) : ℕ := o + 256 ^ (832 + x) * (d + 256 ^ 32 * ro)

theorem Ov_bytes : ∀ a ∈ [0, 255], ∀ c ∈ [0, 255], ∀ e ∈ [0, 255], ∀ f ∈ [0, 255], Ov a c e f ≤ 255 + 255 * 256 ^ 29 + 255 * 256 ^ 30 + 255 * 256 ^ 31 ∧
    byt (Ov a c e f) 0 = a ∧ byt (Ov a c e f) 29 = c ∧ byt (Ov a c e f) 30 = e ∧ byt (Ov a c e f) 31 = f ∧
    (∀ x < 32, 1 ≤ x → x ≤ 28 → byt (Ov a c e f) x = 0 ∧ byt (255 * 256 ^ x + Ov a c e f) x = 255) := by decide +kernel
theorem Ov_bad : ∀ a ∈ [0, 255], ∀ c ∈ [0, 255], ∀ e ∈ [0, 255], ∀ f ∈ [0, 255], ∀ x ∈ [0, 29, 30, 31], ∀ z < 256,
    Nat.land z (byt (255 * 256 ^ x + Ov a c e f) x) = byt (Ov a c e f) x → z = 0 := by decide +kernel

/-- **What the test says.** -/
theorem fix_eq (E : Enc w V) {a c e f : ℕ} (ha : a ∈ [0, 255]) (hc : c ∈ [0, 255]) (he : e ∈ [0, 255]) (hf : f ∈ [0, 255]) (h31 : x ≤ 31)
    (d1 : 192 ≤ d) (d2 : d < 256) (r2 : ro < 256) (h : Nat.land w (Mo x (Ov a c e f)) = No x (Ov a c e f) d ro) :
    1 ≤ x ∧ x ≤ V.n ∧ V.lab x = 0 ∧ d = 192 + 8 * V.kn x ∧ byt w (864 + x) = ro ∧ (a = 255 → byt w 0 = 255) ∧ (c = 255 → byt w 29 = 255) ∧
      (e = 255 → byt w 30 = 255) ∧ (f = 255 → byt w 31 = 255) := by
  obtain ⟨le, b0, b29, b30, b31, mid⟩ := Ov_bytes a ha c hc e he f hf
  have bad := Ov_bad a ha c hc e he f hf
  set o := Ov a c e f
  have o32 : o < 256 ^ 32 := lt_of_le_of_lt le (by norm_num)
  have o33 : 255 * 256 ^ x + o < 256 ^ 33 := by
    have : 255 * 256 ^ x ≤ 255 * 256 ^ 31 := Nat.mul_le_mul_left _ (p_le h31)
    calc _ ≤ 255 * 256 ^ 31 + (255 + 255 * 256 ^ 29 + 255 * 256 ^ 30 + 255 * 256 ^ 31) := Nat.add_le_add this le
      _ < _ := by norm_num
  have q := fun g h4 h7 => E.q g h4 h7
  have q28 := E.q28
  have mN : ∀ j < 32, byt (No x o d ro) j = byt o j := fun j hj => byt_lo (by omega)
  have mM : ∀ j < 32, byt (Mo x o) j = byt (255 * 256 ^ x + o) j := fun j hj => byt_lo (by omega)
  have low0 : byt w x = 0 := by
    have e1 := congrArg (byt · x) h
    replace e1 : byt (Nat.land w (Mo x o)) x = byt (No x o d ro) x := e1
    rw [byt_land, mN x (by omega), mM x (by omega)] at e1
    by_cases hx : 1 ≤ x ∧ x ≤ 28
    · obtain ⟨m1, m2⟩ := mid x (by omega) hx.1 hx.2
      rw [m1, m2, land255, Nat.mod_eq_of_lt (byt_lt _ _)] at e1; exact e1
    · exact bad x (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) _ (byt_lt _ _) e1
  have hx : 1 ≤ x ∧ x ≤ 28 := by
    constructor
    · by_contra k
      have := q 4 le_rfl (by norm_num); have := q28 4
      rw [show cnt 4 = 0 from rfl] at *; rw [show x = 0 by omega] at low0; omega
    · by_contra k
      obtain ⟨g, rfl⟩ : ∃ g, x = 24 + g := ⟨x - 24, by omega⟩
      have eq := q g (by omega) (by omega)
      have cg : cnt g = 24 + g := by have := cnt_or (h := g) (by omega) (by omega); omega
      rw [cg] at eq
      have := q28 g
      omega
  have kn : byt w (832 + x) = d := by
    have m1 : byt (Mo x o) (832 + x) = 255 := by
      have := byt_hi (B := 255 + 256 ^ 32 * 255) (o33.trans_le (p_le (show 33 ≤ 832 + x by omega))) 0
      rw [add_zero] at this; unfold Mo; rw [this, byt_lo (by omega)]; exact byt_id (by norm_num)
    have n1 : byt (No x o d ro) (832 + x) = d := by
      have := byt_hi (B := d + 256 ^ 32 * ro) (o32.trans_le (p_le (show 32 ≤ 832 + x by omega))) 0
      rw [add_zero] at this; unfold No; rw [this, byt_lo (by omega)]; exact byt_id d2
    rw [byt_mask h m1, n1]
  have rm : byt w (864 + x) = ro := by
    have m1 : byt (Mo x o) (832 + x + 32) = 255 := by
      unfold Mo; rw [byt_hi (o33.trans_le (p_le (show 33 ≤ 832 + x by omega))) 32]
      have := byt_hi (A := 255) (B := 255) (K := 32) (by norm_num) 0
      rw [add_zero] at this; rw [this]; exact byt_id (by norm_num)
    have n1 : byt (No x o d ro) (832 + x + 32) = ro := by
      unfold No; rw [byt_hi (o32.trans_le (p_le (show 32 ≤ 832 + x by omega))) 32]
      have := byt_hi (A := d) (B := ro) (K := 32) (d2.trans (by norm_num)) 0
      rw [add_zero] at this; rw [this]; exact byt_id r2
    rw [show 864 + x = 832 + x + 32 by omega, byt_mask h m1, n1]
  rw [E.kn x hx.1 hx.2] at kn
  have xn : x ≤ V.n := by by_contra k; rw [if_neg k] at kn; omega
  rw [if_pos xn] at kn
  refine ⟨hx.1, xn, ?_, kn.symm, rm, fun k => byt_full h ?_, fun k => byt_full h ?_, fun k => byt_full h ?_, fun k => byt_full h ?_⟩
  · rw [E.lab x hx.1 hx.2, Gen.code] at low0; by_contra k; rw [if_neg k] at low0; omega
  · rw [mN 0 (by norm_num), b0, k]
  · rw [mN 29 (by norm_num), b29, k]
  · rw [mN 30 (by norm_num), b30, k]
  · rw [mN 31 (by norm_num), b31, k]

/-! ## The entry -/

def xE (F t : ℕ) : ℕ := cdF F t / 8 % 32
def gE (F t : ℕ) : ℕ := Nat.shiftRight (cdF F t) 24 / 8 % 4
theorem xE_le : xE F t ≤ 31 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by norm_num))
theorem gE_le : gE F t ≤ 3 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by norm_num))
theorem XF_eq : XF F t = 8 * xE F t := land_248 _
theorem HF_eq : HF F t = 224 + 8 * gE F t := by unfold HF; rw [land_24]; rfl
theorem DF_b : 192 ≤ DF F t ∧ DF F t < 256 := by
  have : Nat.land (Nat.shiftRight (cdF F t) 8) 63 ≤ 63 := Nat.and_le_right
  unfold DF; show 192 ≤ 192 + _ ∧ 192 + _ < 256; omega
theorem RF_b : RF F t < 256 := by
  have : RF F t ≤ 255 := Nat.and_le_right
  omega
/-- a full byte if the degree `g` is possible and not the new one -/
def oE (F t g : ℕ) : ℕ := if DF F t ≤ 192 + 8 * g ∧ HF F t ≠ 192 + 8 * g then 255 else 0
theorem oE_mem (g : ℕ) : oE F t g ∈ [0, 255] := by unfold oE; split_ifs <;> simp
theorem oth_eq (g k : ℕ) : oth (DF F t) (HF F t) (192 + 8 * g) (8 * k) = oE F t g * 256 ^ k := by
  unfold oth oE
  rw [sel_eq, sel_eq, nble, nbeq, shl]
  simp only [decide_eq_true_eq]
  split_ifs <;> simp_all
theorem OF_eq : OF F t = Ov (oE F t 4) (oE F t 5) (oE F t 6) (oE F t 7) := by
  unfold OF Ov
  have h4 := oth_eq (F := F) (t := t) 4 0; have h5 := oth_eq (F := F) (t := t) 5 29; have h6 := oth_eq (F := F) (t := t) 6 30; have h7 := oth_eq (F := F) (t := t) 7 31
  norm_num at h4 h5 h6 h7
  rw [h4, h5, h6, h7]
  simp only [Nat.add_eq]; ring
theorem MF_eq : MF F t = Mo (xE F t) (OF F t) := by
  unfold MF Mo
  rw [XF_eq, shl _ (xE F t), show 6656 = 8 * 832 by norm_num, show 6912 = 8 * 864 by norm_num, shl 255, shl 255]
  simp only [Nat.add_eq]
  rw [show 864 = 832 + 32 by norm_num, pow_add 256 832 32, pow_add 256 832]; ring
theorem NF_eq : NF F t = No (xE F t) (OF F t) (DF F t) (RF F t) := by
  unfold NF No
  rw [XF_eq, shl _ (xE F t), show 6656 = 8 * 832 by norm_num, show 6912 = 8 * 864 by norm_num, shl (DF F t), shl (RF F t)]
  simp only [Nat.add_eq]
  rw [show 864 = 832 + 32 by norm_num, pow_add 256 832 32, pow_add 256 832]; ring

theorem fix_new (X : Ctx T z0 C0) (S : St T s v0 w b hs) (e : Nat.land w (MF F t) = NF F t) : St T s v0 (Nat.add w (KF F t)) b hs := by
  obtain ⟨V, φ, Hs, R, E, rfl, hz⟩ := S
  have m := oE_mem (F := F) (t := t)
  rw [MF_eq, NF_eq, OF_eq] at e
  obtain ⟨x1, xn, l0, hd, hr, c4, c5, c6, c7⟩ := fix_eq E (m 4) (m 5) (m 6) (m 7) xE_le DF_b.1 DF_b.2 RF_b e
  set x := xE F t
  have ix : V.id x := ⟨x1, xn⟩
  obtain ⟨d4, d7⟩ := X.reg (φ x)
  obtain ⟨q1, -⟩ := R.set X.ht X.reg ix l0
  have kle := R.kn_le X.ht ix
  have q28 := E.q28 (deg T (φ x))
  have hq := E.q _ d4 d7
  have hH : HF F t = 192 + 8 * deg T (φ x) := by
    by_contra k
    have o : oE F t (deg T (φ x)) = 255 := by unfold oE; rw [if_pos ⟨by omega, k⟩]
    have : byt w (cnt (deg T (φ x))) = 255 := by
      obtain h | h | h | h : deg T (φ x) = 4 ∨ deg T (φ x) = 5 ∨ deg T (φ x) = 6 ∨ deg T (φ x) = 7 := by omega
      all_goals rw [h] at o ⊢
      exacts [c4 o, c5 o, c6 o, c7 o]
    omega
  have k := opt_ok X hz R E ix l0 Ag.nil
  unfold opt at k
  rw [sel_eq] at k
  split_ifs at k with q
  · exact k.elim
  · have k := k.resolve_right fun h => h
    convert k using 1
    unfold KF asg
    rw [hH, hd, XF_eq]
    have mc : (@Bool.rec (fun _ => ℕ) (192 + 8 * deg T (φ x)) 0 (Nat.beq (192 + 8 * deg T (φ x)) 224) : ℕ) = 8 * cnt (deg T (φ x)) := by
      rw [sel_eq, nbeq]
      rcases cnt_or d4 d7 with ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [h', h]; rfl
      · rw [h', if_neg (by simp; omega)]; omega
    rw [mc, show Nat.land (Nat.shiftRight w (Nat.add 6912 (8 * x))) 255 = RF F t by rw [at_rm, by_eq, hr]]
    simp only [Nat.add_eq]; ring
end T25.GenX
