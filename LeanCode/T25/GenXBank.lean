import T25.GenXDec

/-! # Soundness of the bank of the faster checker -/

noncomputable section
namespace T25.GenX
open T25.Gen T25.GenW CAP
open Hull27 Hull27.Atlas Finset
open scoped Classical

variable {T : Atlas} {s : ℕ → Label → ℕ} {v0 : Label} {C0 : Gen.Cls} {C : GenW.Cls} {V : View} {φ : ℕ → Label} {G : ℕ → ℕ → List ℕ → Prop}
  {w b h i c D t e st N : ℕ} {hs : List ℕ} {Hs : List (List ℕ)} {r : Ag}

/-! ## The entry `t` of the dictionary -/

theorem land_24 (a : ℕ) : Nat.land a 24 = 8 * (a / 8 % 4) := by
  rw [show 24 = 3 * 2 ^ 3 by norm_num, land_mul, show 3 = 2 ^ 2 - 1 by norm_num, land_pow]; ring_nf
/-- the degree minus 4 -/
def eE (D t : ℕ) : ℕ := Nat.shiftRight (code D t) 8 / 8 % 4
def iE (D t : ℕ) : ℕ := code D t / 8 % 32
def sE (D t : ℕ) : ℕ := Nat.land (code D t) 3
def cE (D t : ℕ) : ℕ := Nat.shiftRight (code D t) 16
theorem eE_le : eE D t ≤ 3 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by norm_num))
theorem iE_le : iE D t ≤ 31 := Nat.lt_succ_iff.mp (Nat.mod_lt _ (by norm_num))
theorem sE_le : sE D t ≤ 3 := Nat.and_le_right
theorem LR_eq : LR D t = 224 + 8 * eE D t := by unfold LR; rw [land_24]; rfl
theorem VR_eq : VR D t = 8 * iE D t := land_248 _
theorem ROW_eq : ROW D t = rowP (4 + eE D t) (lt (cE D t)) (fun j => lt (cE D t) (j + 1)) + 2 ^ 512 * crP (4 + eE D t) (lt (cE D t)) := by
  unfold ROW; rw [LR_eq]; exact rowsH_eq _ _ eE_le
theorem rowP_lt {x y : ℕ → ℕ} (h7 : h ≤ 7) (hx : ∀ j, x j < 32) (hy : ∀ j, y j < 32) : rowP h x y < 2 ^ 512 := by
  unfold rowP
  calc _ ≤ ∑ _j ∈ range h, 65536 * 256 ^ 31 := sum_le_sum fun j _ => Nat.mul_le_mul (by have := hy j; omega) (p_le (by have := hx j; omega))
    _ = h * (65536 * 256 ^ 31) := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ 7 * (65536 * 256 ^ 31) := Nat.mul_le_mul_right _ h7
    _ < _ := by decide +kernel
theorem CR_eq : CR D t = crP (4 + eE D t) (lt (cE D t)) := by
  unfold CR
  show ROW D t >>> 512 = _
  rw [Nat.shiftRight_eq_div_pow, ROW_eq, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (rowP_lt (by have := eE_le (D := D) (t := t); omega) (fun _ => lt_le _ _) fun _ => lt_le _ _), zero_add]
theorem forceN_eq (a : ℕ) (f : ℕ → ℕ) : forceN a f = f a := rfl
theorem ST_eq : ST D t = STv (sE D t) := by unfold ST; rw [forceN_eq]; exact STs_eq _
theorem M_eq : MR D t = Mv (iE D t) (sE D t) := by
  unfold MR Mv
  rw [VR_eq, ST_eq, shl _ (iE D t), show Nat.mul 32 (8 * iE D t) = 8 * (32 * iE D t) by show 32 * _ = _; ring, shl low, show 7168 = 8 * 896 by norm_num, shl 255]
  simp only [Nat.add_eq]
theorem N_eq : NR D t = Nv (iE D t) (224 + 8 * eE D t) (Nat.land (Nat.shiftRight (ROW D t) 8) Y31) (Nat.land (ROW D t) SIX) (sE D t) := by
  unfold NR Nv
  rw [VR_eq, ST_eq, LR_eq, shl, show Nat.mul 32 (8 * iE D t) = 8 * (32 * iE D t) by show 32 * _ = _; ring, shl,
    show 8192 = 8 * 1024 by norm_num, shl _ 1024]
  simp only [Nat.add_eq]
theorem K_eq : KR D t = 1 * 256 ^ (896 + iE D t) := by unfold KR; rw [VR_eq, at_mk, shl]

/-- **What the test of a bank says**: `x j` are the neighbours of the vertex `i` in cyclic order. -/
theorem test_eq (E : Enc w V) (e : Nat.land w (MR D t) = NR D t) :
    1 ≤ iE D t ∧ iE D t ≤ V.n ∧ byt w (iE D t) = 224 + 8 * eE D t ∧ V.mark (iE D t) = 0 ∧
      (∀ j < 4 + eE D t, byt w (32 * iE D t + lt (cE D t) j) = 8 * lt (cE D t) (j + 1)) ∧ (∀ j < 4 + eE D t, lt (cE D t) j ≠ 0) ∧
      (Nat.land (Nat.shiftRight (ROW D t) 8) 1 = 0 ∨ Nat.land (Nat.shiftRight (ROW D t) 8) 1 = 1 ∧ ∃ j < 4 + eE D t, lt (cE D t) j = 1) ∧
      (sE D t % 2 = 0 → byt w 0 = 255) ∧ (sE D t < 2 → byt w 31 = 255) := by
  have e3 := eE_le (D := D) (t := t)
  rw [M_eq, N_eq] at e
  obtain ⟨h1, h2, six, lab, mk, row, s0, s1⟩ := mask_eq E iE_le (by omega) (by omega) (lt_of_le_of_lt Nat.and_le_right Y31_lt) e
  set x := lt (cE D t)
  have hx : ∀ j < 4 + eE D t, x j < 32 := fun j _ => lt_le _ _
  have hy : ∀ j < 4 + eE D t, x (j + 1) ≤ 31 := fun j _ => Nat.lt_succ_iff.mp (lt_le _ _)
  set P := rowP (4 + eE D t) x fun j => x (j + 1)
  have bP : ∀ b < 64, byt (ROW D t) b = byt P b := fun b hb => by rw [ROW_eq, p64]; exact byt_lo hb
  have k : ∀ b < 32, Nat.land (byt P b) (if b = 0 then 7 else 6) = 0 := fun b hb => by
    rw [← bP b (by omega), ← SIX_byt b hb, ← byt_land, six]; unfold byt; simp
  have k6 : ∀ b < 32, Nat.land (byt P b) 6 = 0 := fun b hb => by
    have := k b hb
    split_ifs at this with b0
    · have e : Nat.land (byt P b) 6 = Nat.land (Nat.land (byt P b) 7) 6 := by
        show _ &&& 6 = _ &&& 7 &&& 6
        rw [Nat.and_assoc]; rfl
      rw [e, this]; rfl
    · exact this
  obtain ⟨one, by0, byb⟩ := rowP_byte (by omega) hx hy k6
  have z0 : cntP (4 + eE D t) x 0 = 0 := by
    have := k 0 (by norm_num)
    rw [if_pos rfl, by0] at this
    have c1 := one 0 (by norm_num)
    have := land7 0 (by norm_num) _ (show cntP (4 + eE D t) x 0 < 8 by omega) (by rwa [mul_zero, zero_add])
    exact this
  have shr1 : ∀ b, byt (Nat.shiftRight (ROW D t) 8) b = byt (ROW D t) (b + 1) := fun b => by
    rw [show Nat.shiftRight (ROW D t) 8 = ROW D t / 256 ^ 1 from shr _ 1, byt_div, add_comm]
  have cnt31 : ∀ b < 32, cntP (4 + eE D t) x (b + 1) ≤ 1 := fun b hb => by
    rcases Nat.lt_or_ge (b + 1) 32 with h | h
    · exact one _ h
    · by_contra k
      obtain ⟨j, hj, e⟩ := cntP_ex (h := 4 + eE D t) (x := x) (b := b + 1) (by omega)
      have := hx j hj; omega
  refine ⟨h1, h2, lab, mk, fun j hj => ?_, fun j hj h0 => ?_, ?_, s0, s1⟩
  · have xj := hx j hj
    refine (row _ xj).trans ((byt_land _ _ _).trans ?_)
    rw [Y31_byt _ xj, shr1, bP _ (by omega), byb _ xj]
    have v := valP_eq (y := fun j => x (j + 1)) (one _ xj) hj rfl
    rw [v]
    exact land248' _ (lt_le _ _) _ (Nat.lt_succ_iff.mpr (cnt31 _ xj))
  · have := cntP_pos (h := 4 + eE D t) (x := x) hj h0; omega
  · have b1 : Nat.land (Nat.shiftRight (ROW D t) 8) 1 = cntP (4 + eE D t) x 1 := by
      have h := byb 0 (by norm_num)
      have c1 := one 1 (by norm_num)
      have e1 := shr1 0
      rw [zero_add, bP 1 (by norm_num)] at e1
      rw [zero_add] at h
      rw [h] at e1
      rw [show Nat.land (Nat.shiftRight (ROW D t) 8) 1 = Nat.shiftRight (ROW D t) 8 % 2 from Nat.and_two_pow_sub_one_eq_mod _ 1]
      unfold byt at e1
      rw [pow_zero, Nat.div_one] at e1
      omega
    rw [b1]
    have c1 := one 1 (by norm_num)
    rcases Nat.eq_zero_or_pos (cntP (4 + eE D t) x 1) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by omega, cntP_ex (by omega)⟩
end T25.GenX
