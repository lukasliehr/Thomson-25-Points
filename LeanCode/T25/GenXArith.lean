import T25.GenWStep
import T25.GenXKernel

/-! # Numbers of the faster checker: the row of a star and the number of a word -/

namespace T25.GenX
open T25.Gen T25.GenW CAP Finset

/-! ## Bytes of sums and of masks -/

theorem byt_lo {A B K j : ℕ} (h : j < K) : byt (A + 256 ^ K * B) j = byt A j := by
  obtain ⟨i, rfl⟩ : ∃ i, K = j + 1 + i := ⟨K - j - 1, by omega⟩
  unfold byt
  rw [show A + 256 ^ (j + 1 + i) * B = A + 256 ^ j * (256 * (256 ^ i * B)) by ring, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
theorem byt_hi {A B K : ℕ} (h : A < 256 ^ K) (j : ℕ) : byt (A + 256 ^ K * B) (K + j) = byt B j := by
  unfold byt
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h, zero_add]
theorem byt_small {A K j : ℕ} (h : A < 256 ^ K) (hj : K ≤ j) : byt A j = 0 := by
  unfold byt
  rw [Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by norm_num) hj))]
theorem byt_land (a b j : ℕ) : byt (Nat.land a b) j = Nat.land (byt a j) (byt b j) := by
  unfold byt
  rw [show (256 : ℕ) ^ j = 2 ^ (8 * j) from (pow8 j).symm, show (256 : ℕ) = 2 ^ 8 by norm_num]
  show (a &&& b) / _ % _ = (_ &&& _)
  rw [Nat.and_div_two_pow, Nat.and_mod_two_pow]
theorem byt_id {a : ℕ} (h : a < 256) : byt a 0 = a := by unfold byt; simp [Nat.mod_eq_of_lt h]
/-- a byte under a full byte of the mask -/
theorem byt_mask {w M N j : ℕ} (e : Nat.land w M = N) (h : byt M j = 255) : byt w j = byt N j := by
  rw [← e, byt_land, h, land255, Nat.mod_eq_of_lt (byt_lt _ _)]
/-- a full byte of the value -/
theorem byt_full {w M N j : ℕ} (e : Nat.land w M = N) (h : byt N j = 255) : byt w j = 255 := by
  rw [← e, byt_land] at h
  have : Nat.land (byt w j) (byt M j) ≤ byt w j := Nat.and_le_left
  have := byt_lt w j
  omega

/-! ## The row of a star

`P`: the sum over the letters `x j` with 1 at the byte `x j` and `8 (y j)` at the byte `x j + 1`. -/

section
variable {h : ℕ} {x y : ℕ → ℕ}

def rowP (h : ℕ) (x y : ℕ → ℕ) : ℕ := ∑ j ∈ range h, (256 * (8 * y j) + 1) * 256 ^ x j
def cntP (h : ℕ) (x : ℕ → ℕ) (b : ℕ) : ℕ := ∑ j ∈ range h, if x j = b then 1 else 0
def valP (h : ℕ) (x y : ℕ → ℕ) (b : ℕ) : ℕ := ∑ j ∈ range h, if x j = b then y j else 0

theorem rowP_eq {n : ℕ} (hx : ∀ j < h, x j < n) : rowP h x y = packSum 8 n fun b => cntP h x b + 2048 * valP h x y b := by
  unfold rowP cntP valP packSum
  have : ∀ b, (∑ j ∈ range h, (if x j = b then 1 else 0) + 2048 * ∑ j ∈ range h, if x j = b then y j else 0) * 2 ^ (8 * b) =
      ∑ j ∈ range h, if x j = b then (256 * (8 * y j) + 1) * 256 ^ x j else 0 := fun b => by
    rw [mul_sum, ← sum_add_distrib, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    split_ifs with e
    · rw [e, pow8]; ring
    · ring
  rw [sum_congr rfl fun b _ => this b, sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_ite_eq, if_pos (mem_range.mpr (hx j (mem_range.mp hj)))]

theorem cntP_le : cntP h x b ≤ h := by
  unfold cntP
  calc _ ≤ ∑ _j ∈ range h, 1 := sum_le_sum fun j _ => by split_ifs <;> omega
    _ = h := by simp
theorem valP_le (hy : ∀ j < h, y j ≤ 31) (c : cntP h x b ≤ 1) : valP h x y b ≤ 31 := by
  have : valP h x y b ≤ 31 * cntP h x b := by
    unfold valP cntP
    rw [mul_sum]
    exact sum_le_sum fun j hj => by have := hy j (mem_range.mp hj); split_ifs <;> omega
  omega
theorem valP_eq (c : cntP h x b ≤ 1) {j : ℕ} (hj : j < h) (e : x j = b) : valP h x y b = y j := by
  unfold valP
  unfold cntP at c
  refine (sum_eq_single_of_mem j (mem_range.mpr hj) fun i hi ij => if_neg fun k => ?_).trans (if_pos e)
  have h2 : (∑ m ∈ ({i, j} : Finset ℕ), if x m = b then 1 else 0) ≤ ∑ m ∈ range h, if x m = b then 1 else 0 :=
    sum_le_sum_of_subset fun m hm => by
      rcases mem_insert.mp hm with rfl | hm
      · exact hi
      · rw [mem_singleton.mp hm]; exact mem_range.mpr hj
  rw [sum_pair ij, if_pos k, if_pos e] at h2
  omega
theorem cntP_pos {j : ℕ} (hj : j < h) (e : x j = b) : 1 ≤ cntP h x b := by
  unfold cntP
  refine le_trans (le_of_eq (if_pos e).symm) (single_le_sum (f := fun j => if x j = b then 1 else 0) (fun _ _ => by positivity) (mem_range.mpr hj))
theorem cntP_ex (c : cntP h x b ≠ 0) : ∃ j < h, x j = b := by
  unfold cntP at c
  obtain ⟨j, hj, e⟩ := exists_ne_zero_of_sum_ne_zero c
  exact ⟨j, mem_range.mp hj, by by_contra k; exact e (if_neg k)⟩

theorem land6 : ∀ a < 32, ∀ f < 8, Nat.land (8 * a + f) 6 = 0 → f ≤ 1 := by decide
theorem land7 : ∀ a < 32, ∀ f < 8, Nat.land (8 * a + f) 7 = 0 → f = 0 := by decide
theorem land248' : ∀ a < 32, ∀ f < 2, Nat.land (8 * a + f) 248 = 8 * a := by decide

/-- If the bits 1, 2 of all bytes are 0, every letter occurs once, and the byte `b` of `P` is the number of letters `b` and 8 times the value of `b - 1`. -/
theorem rowP_byte (h7 : h ≤ 7) (hx : ∀ j < h, x j < 32) (hy : ∀ j < h, y j ≤ 31) (k6 : ∀ b < 32, Nat.land (byt (rowP h x y) b) 6 = 0) :
    (∀ b < 32, cntP h x b ≤ 1) ∧ byt (rowP h x y) 0 = cntP h x 0 ∧ ∀ b < 32, byt (rowP h x y) (b + 1) = 8 * valP h x y b + cntP h x (b + 1) := by
  have f7 : ∀ b, cntP h x b < 8 := fun b => lt_of_le_of_lt cntP_le (by omega)
  let G : ℕ → ℕ := fun b => if b = 0 then 0 else valP h x y (b - 1)
  let I : ℕ → Prop := fun b => ∃ lo < 256 ^ b, packSum 8 b (fun a => cntP h x a + 2048 * valP h x y a) = lo + 256 ^ b * (8 * G b)
  have g31 : ∀ b ≤ 32, (∀ a < b, cntP h x a ≤ 1) → G b ≤ 31 := fun b hb one => by
    show (if b = 0 then 0 else valP h x y (b - 1)) ≤ 31
    split_ifs with b0
    · omega
    · exact valP_le hy (one _ (by omega))
  have byte : ∀ b ≤ 32, (∀ a < b, cntP h x a ≤ 1) → I b → byt (rowP h x y) b = 8 * G b + cntP h x b := by
    intro b hb one ⟨lo, hlo, e⟩
    have gb := g31 b hb one
    have fb := f7 b
    rw [rowP_eq (n := 33) fun j hj => (hx j hj).trans (by norm_num), packSum_split 8 b 33 _ (by omega), e, pow8]
    obtain ⟨m, hm⟩ : ∃ m, 33 - b = m + 1 := ⟨32 - b, by omega⟩
    rw [hm, packSum_succ, zero_add, add_assoc, ← mul_add]
    have := byt_hi (B := 8 * G b + (cntP h x b + 2048 * valP h x y b + 2 ^ 8 * packSum 8 m fun j => cntP h x (j + 1 + b) + 2048 * valP h x y (j + 1 + b))) hlo 0
    rw [add_zero] at this
    rw [this]; unfold byt; simp only [pow_zero, Nat.div_one]; norm_num; omega
  have key : ∀ b ≤ 32, (∀ a < b, cntP h x a ≤ 1) ∧ I b := by
    intro b
    induction b with
    | zero => exact fun _ => ⟨fun a ha => absurd ha (by omega), 0, by norm_num, by simp [G]⟩
    | succ b ih =>
      intro hb
      obtain ⟨one, i⟩ := ih (by omega)
      have e := byte b (by omega) one i
      have gb := g31 b (by omega) one
      have fb := f7 b
      have k := k6 b (by omega)
      rw [e] at k
      have f1 := land6 _ (by omega) _ fb k
      have one' : ∀ a < b + 1, cntP h x a ≤ 1 := fun a ha => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h | rfl
        exacts [one a h, f1]
      refine ⟨one', ?_⟩
      obtain ⟨lo, hlo, e⟩ := i
      refine ⟨lo + 256 ^ b * (8 * G b + cntP h x b), ?_, ?_⟩
      · calc _ < 256 ^ b + 256 ^ b * 255 := Nat.add_lt_add_of_lt_of_le hlo (Nat.mul_le_mul_left _ (by omega))
          _ = 256 ^ (b + 1) := by ring
      · rw [show packSum 8 (b + 1) (fun a => cntP h x a + 2048 * valP h x y a) = packSum 8 b (fun a => cntP h x a + 2048 * valP h x y a) +
          (cntP h x b + 2048 * valP h x y b) * 2 ^ (8 * b) from sum_range_succ _ _, e, pow8]
        show _ = _ + 256 ^ (b + 1) * (8 * valP h x y b)
        ring
  obtain ⟨one, -⟩ := key 32 le_rfl
  have all : ∀ b ≤ 32, byt (rowP h x y) b = 8 * G b + cntP h x b := fun b hb => byte b hb (key b hb).1 (key b hb).2
  exact ⟨one, by rw [all 0 (by omega)]; simp [G], fun b hb => all (b + 1) (by omega)⟩
end
end T25.GenX
