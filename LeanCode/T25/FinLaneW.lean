import T25.FinLaneQ
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
/-! The test of finished hulls in lanes, part 4: the walk through the cliques. In every lane the requests belong to different cliques `x < y < z`. -/
namespace T25.Lane.Hl
open Finset
set_option linter.unusedVariables false
variable {k l : Nat}
/-! ## single lanes -/
theorem eq_zero_of_bits {x : Nat} (h : ∀ i, x.testBit i = false) : x = 0 := Nat.eq_of_testBit_eq fun i => by rw [h, Nat.zero_testBit]
theorem ln_eq_zero {X : Nat} (h : ∀ i, ¬(ln X l).testBit i = true) : ln X l = 0 := eq_zero_of_bits fun i => by simpa using h i
theorem lwb_cases {X : Nat} (h : Ok k X) (h' : Lo X) (l : Nat) : (ln X l = 0 ∧ ln (lwb (ones k) X) l = 0) ∨
    ∃ a, ln (lwb (ones k) X) l = 2 ^ a ∧ (ln X l).testBit a = true ∧ ∀ c, c < a → (ln X l).testBit c = false := by
  have B := bit_lwb h h' l
  by_cases h0 : ln X l = 0
  · left; refine ⟨h0, ln_eq_zero fun i hi => ?_⟩
    rw [B, h0, Nat.zero_testBit] at hi; exact absurd hi.1 (by decide)
  · right
    obtain ⟨i, hi⟩ : ∃ i, (ln X l).testBit i = true := by
      by_contra no; exact h0 (ln_eq_zero fun i hi => no ⟨i, hi⟩)
    classical
    have ex : ∃ i, (ln X l).testBit i = true := ⟨i, hi⟩
    refine ⟨Nat.find ex, ?_, Nat.find_spec ex, fun c hc => by simpa using Nat.find_min ex hc⟩
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_two_pow, Bool.eq_iff_iff, B, decide_eq_true_iff]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_trichotomy (Nat.find ex) j with g | g | g
      · have := h2 _ g; rw [Nat.find_spec ex] at this; exact absurd this (by decide)
      · exact g
      · exact absurd h1 (Nat.find_min ex g)
    · rintro rfl
      exact ⟨Nat.find_spec ex, fun c hc => by simpa using Nat.find_min ex hc⟩

theorem bit_sF {r : Nat → Nat} {Y a : Nat} (l b : Nat) : ∀ n, a + n ≤ 32 → ((ln (sF (ones k) r Y a n) l).testBit b = true ↔
    ∃ j, a ≤ j ∧ j < a + n ∧ l < 2 ^ k ∧ (ln Y l).testBit j = true ∧ (ln (r j) l).testBit b = true) := by
  intro n
  induction n with
  | zero => intro _; show (ln 0 l).testBit b = true ↔ _; rw [ln_zero, Nat.zero_testBit]; constructor; intro h; cases h; rintro ⟨j, h1, h2, -⟩; omega
  | succ n ih =>
    intro hn
    show (ln (Nat.lor (sF (ones k) r Y a n) (Nat.land (r (a + n)) (sp (ones k) (a + n) Y))) l).testBit b = true ↔ _
    rw [bit_lor, bit_land, Bool.or_eq_true, Bool.and_eq_true, ih (by omega)]
    constructor
    · rintro (⟨j, h1, h2, h3⟩ | ⟨h1, h2⟩)
      · exact ⟨j, h1, by omega, h3⟩
      · have h3 := (bit_sp k (a + n) Y l b (by omega) (bit_lt h1)).1 h2
        exact ⟨a + n, by omega, by omega, h3.1, h3.2, h1⟩
    · rintro ⟨j, h1, h2, h3, h4, h5⟩
      by_cases h : j = a + n
      · subst h; exact .inr ⟨h5, (bit_sp k (a + n) Y l b (by omega) (bit_lt h5)).2 ⟨h3, h4⟩⟩
      · exact .inl ⟨j, h1, by omega, h3, h4, h5⟩
theorem ok_sF {r : Nat → Nat} {Y a n : Nat} (hn : a + n ≤ 32) : Ok k (sF (ones k) r Y a n) := ok_of_ln fun l hl => ln_eq_zero fun i hi => by
  obtain ⟨j, -, -, h, -⟩ := (bit_sF l i n hn).1 hi; omega
theorem lo_sF {r : Nat → Nat} {Y a n : Nat} (hr : ∀ i, i < a + n → Lo (r i)) (hn : a + n ≤ 32) : Lo (sF (ones k) r Y a n) := lo_iff.2 fun l => by
  rw [← Bool.not_eq_true, bit_sF l 31 n hn]; rintro ⟨j, -, hj, -, -, h⟩
  rw [lo_iff.1 (hr j hj) l] at h; cases h
theorem ln_sF_one {r : Nat → Nat} {Y a n j : Nat} (hn : a + n ≤ 32) (hl : l < 2 ^ k) (h1 : a ≤ j) (h2 : j < a + n) (hY : ln Y l = 2 ^ j) : ln (sF (ones k) r Y a n) l = ln (r j) l := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [Bool.eq_iff_iff, bit_sF l b n hn]
  constructor
  · rintro ⟨i, -, -, -, h, h'⟩
    rw [hY, Nat.testBit_two_pow, decide_eq_true_iff] at h; subst h; exact h'
  · intro h; exact ⟨j, h1, h2, hl, by rw [hY, Nat.testBit_two_pow]; simp, h⟩
theorem ln_sF_zero {r : Nat → Nat} {Y a n : Nat} (hn : a + n ≤ 32) (hY : ln Y l = 0) : ln (sF (ones k) r Y a n) l = 0 := ln_eq_zero fun i hi => by
  obtain ⟨j, -, -, -, h, -⟩ := (bit_sF l i n hn).1 hi; rw [hY, Nat.zero_testBit] at h; cases h

/-! ## the key -/
/-- the key of three digits, in any order -/
def k3 (a b c : Nat) : Nat := 1 + min (min a b) (min (max a b) c) + 36 * max (min a b) (min (max a b) c) + 1296 * max (max a b) c
theorem srt_ok {P : Nat → Prop} {a b : Nat} {f : Nat → Nat → Nat} (oa : Ok k a) (ob : Ok k b) (la : Lo a) (lb : Lo b)
    (h : ∀ a' b', Ok k a' → Ok k b' → (∀ l, ln a' l = min (ln a l) (ln b l)) → (∀ l, ln b' l = max (ln a l) (ln b l)) → P (f a' b')) : P (srt (ones k) a b f) := by
  unfold srt
  dsimp only
  have e : ∀ l, ln (Nat.lor a (Nat.mul 2147483648 (ones k))) l = if l < 2 ^ k then 2 ^ 31 + ln a l else 0 := fun l => by
    rw [ln_lor, ln_const (by decide)]; split
    · rw [lor_def, Nat.lor_comm]; have := Nat.two_pow_add_eq_or_of_lt (la l) 1; rw [Nat.mul_one] at this; exact this.symm
    · rename_i hl; rw [ln_of_ok oa (Nat.not_lt.1 hl)]; rfl
  have d : ∀ l, ln (Nat.sub (Nat.lor a (Nat.mul 2147483648 (ones k))) b) l = if l < 2 ^ k then 2 ^ 31 + ln a l - ln b l else 0 := fun l => by
    have hb : ∀ l, ln b l ≤ ln (Nat.lor a (Nat.mul 2147483648 (ones k))) l := fun l => by
      rw [e]; split
      · have := lb l; omega
      · rename_i hl; rw [ln_of_ok ob (Nat.not_lt.1 hl)]
    rw [ln_sub hb, e]; split
    · rfl
    · rename_i hl; rw [ln_of_ok ob (Nat.not_lt.1 hl)]
  have c : ∀ l, ln (Nat.land (Nat.xor a b) (sp (ones k) 31 (Nat.sub (Nat.lor a (Nat.mul 2147483648 (ones k))) b))) l = if ln b l ≤ ln a l then Nat.xor (ln a l) (ln b l) else 0 := fun l => by
    rw [ln_land_mk (mk_sp k 31 _ (by decide)), ln_sp k 31 _ l (by decide), d, ln_xor]
    by_cases hl : l < 2 ^ k
    · have := la l; have := lb l
      rw [if_pos hl]
      by_cases g : ln b l ≤ ln a l
      · have : (2 ^ 31 + ln a l - ln b l).testBit 31 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq, show (2 ^ 31 + ln a l - ln b l) / 2 ^ 31 = 1 by omega]; rfl
        have q : l < 2 ^ k ∧ (2 ^ 31 + ln a l - ln b l).testBit 31 = true := ⟨hl, this⟩
        rw [if_pos q, if_neg (by decide), if_pos g]
      · have : ¬(2 ^ 31 + ln a l - ln b l).testBit 31 = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq, show (2 ^ 31 + ln a l - ln b l) / 2 ^ 31 = 0 by omega]; decide
        have q : ¬(l < 2 ^ k ∧ (2 ^ 31 + ln a l - ln b l).testBit 31 = true) := fun q => this q.2
        rw [if_neg q, if_pos rfl, if_neg g]
    · rw [ln_of_ok oa (Nat.not_lt.1 hl), ln_of_ok ob (Nat.not_lt.1 hl)]; simp [hl]
  have o := ok_landl (ok_xor oa ob) (sp (ones k) 31 (Nat.sub (Nat.lor a (Nat.mul 2147483648 (ones k))) b))
  refine h _ _ (ok_xor oa o) (ok_xor ob o) (fun l => ?_) fun l => ?_
  · rw [ln_xor, c]; split
    · rename_i g; rw [Nat.min_eq_right g, xor_def, xor_def, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    · rename_i g; rw [Nat.min_eq_left (by omega)]; exact Nat.xor_zero _
  · rw [ln_xor, c]; split
    · rename_i g; rw [Nat.max_eq_left g, xor_def, xor_def, Nat.xor_comm (ln a l), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    · rename_i g; rw [Nat.max_eq_right (by omega)]; exact Nat.xor_zero _
theorem key3_ok {a b c : Nat} (oa : Ok k a) (ob : Ok k b) (oc : Ok k c) (la : ∀ l, ln a l ≤ 35) (lb : ∀ l, ln b l ≤ 35) (lc : ∀ l, ln c l ≤ 35) :
    ∀ l, l < 2 ^ k → ln (key3 (ones k) a b c) l = k3 (ln a l) (ln b l) (ln c l) := by
  have lo {X : Nat} (h : ∀ l, ln X l ≤ 35) : Lo X := lo_of_le h (by decide)
  unfold key3
  refine srt_ok (P := fun X => ∀ l, l < 2 ^ k → ln X l = k3 (ln a l) (ln b l) (ln c l)) oa ob (lo la) (lo lb) fun a1 b1 oa1 ob1 ha1 hb1 => ?_
  have la1 : ∀ l, ln a1 l ≤ 35 := fun l => by rw [ha1]; have := la l; omega
  have lb1 : ∀ l, ln b1 l ≤ 35 := fun l => by rw [hb1]; have := la l; have := lb l; omega
  refine srt_ok (P := fun X => ∀ l, l < 2 ^ k → ln X l = k3 (ln a l) (ln b l) (ln c l)) ob1 oc (lo lb1) (lo lc) fun b2 c2 ob2 oc2 hb2 hc2 => ?_
  have lb2 : ∀ l, ln b2 l ≤ 35 := fun l => by rw [hb2]; have := lb1 l; omega
  have lc2 : ∀ l, ln c2 l ≤ 35 := fun l => by rw [hc2]; have := lb1 l; have := lc l; omega
  refine srt_ok (P := fun X => ∀ l, l < 2 ^ k → ln X l = k3 (ln a l) (ln b l) (ln c l)) oa1 ob2 (lo la1) (lo lb2) fun a3 b3 oa3 ob3 ha3 hb3 => ?_
  have la3 : ∀ l, ln a3 l ≤ 35 := fun l => by rw [ha3]; have := la1 l; omega
  have lb3 : ∀ l, ln b3 l ≤ 35 := fun l => by rw [hb3]; have := la1 l; have := lb2 l; omega
  have m1 : ∀ l, ln (Nat.mul 36 b3) l = 36 * ln b3 l := ln_mul fun l => by have := lb3 l; omega
  have m2 : ∀ l, ln (Nat.mul 1296 c2) l = 1296 * ln c2 l := ln_mul fun l => by have := lc2 l; omega
  have s1 : ∀ l, ln (Nat.add (Nat.mul 36 b3) (Nat.mul 1296 c2)) l = 36 * ln b3 l + 1296 * ln c2 l := fun l => by
    rw [ln_add fun l => by rw [m1, m2]; have := lb3 l; have := lc2 l; omega, m1, m2]
  have s0 : ∀ l, ln (Nat.add a3 (ones k)) l = ln a3 l + if l < 2 ^ k then 1 else 0 := fun l => by
    rw [ln_add fun l => by rw [ln_ones]; have := la3 l; split <;> omega, ln_ones]
  intro l hl
  rw [ln_add fun l => by rw [s0, s1]; have := la3 l; have := lb3 l; have := lc2 l; split <;> omega, s0, s1, if_pos hl, ha3, hb3, hb2, hc2, ha1, hb1]
  unfold k3; omega
/-- the bound for three digits -/
theorem k3_lt {a b c : Nat} (ha : a ≤ 35) (hb : b ≤ 35) (hc : c ≤ 35) : 0 < k3 a b c ∧ k3 a b c < 2 ^ 16 := by unfold k3; omega
open Classical in
/-- is there a vertex other than `x` in `A`, `B` and `C` ? -/
noncomputable def bh (A B C x : Nat) : Nat := if ∃ u, u ≠ x ∧ A.testBit u = true ∧ B.testBit u = true ∧ C.testBit u = true then 1 else 0
theorem bh_le (A B C x : Nat) : bh A B C x ≤ 1 := by unfold bh; split <;> decide
theorem ln_bh {X A B C x : Nat} (h : Ok k X) (h' : Lo X) (H : ∀ u, (ln X l).testBit u = true ↔ u ≠ x ∧ A.testBit u = true ∧ B.testBit u = true ∧ C.testBit u = true) :
    ln (fl (ones k) X) l = bh A B C x := by
  rw [ln_fl h h']; unfold bh
  by_cases q : ∃ u, u ≠ x ∧ A.testBit u = true ∧ B.testBit u = true ∧ C.testBit u = true
  · rw [if_pos q]
    obtain ⟨u, hu⟩ := q
    have := (H u).2 hu
    split
    · rename_i e; rw [e, Nat.zero_testBit] at this; cases this
    · rfl
  · rw [if_neg q]; split
    · rfl
    · rename_i e; exact absurd (ln_eq_zero fun i hi => q ⟨i, (H i).1 hi⟩) e
/-- the digit of a row, without the vertex behind -/
def dg (r : Nat) : Nat := (r >>> 24) &&& 60
theorem dg_four (r : Nat) : ∃ m, dg r = 4 * m := by
  refine ⟨(r >>> 26) &&& 15, ?_⟩
  unfold dg
  rw [Nat.shiftRight_add r 24 2]
  generalize r >>> 24 = y
  rw [show 4 * (y >>> 2 &&& 15) = (y >>> 2 &&& 15) <<< 2 by rw [Nat.shiftLeft_eq, Nat.mul_comm], Nat.shiftLeft_and_distrib]
  apply Nat.eq_of_testBit_eq; intro b
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hb : 2 ≤ b
  · rw [decide_eq_true hb, show 2 + (b - 2) = b by omega]; rfl
  · rw [show Nat.testBit 60 b = false by have : b = 0 ∨ b = 1 := by omega
                                         rcases this with rfl | rfl <;> rfl]
    rw [show Nat.testBit (15 <<< 2) b = false by have : b = 0 ∨ b = 1 := by omega
                                                 rcases this with rfl | rfl <;> rfl]; simp
theorem kO_ok {L u1 u0 : Nat} (oL : Ok k L) (h4 : ∀ l, ∃ m, ln L l = 4 * m) (h32 : ∀ l, ln L l ≤ 32) :
    Ok k (kO (ones k) L u1 u0) ∧ ∀ l, ln (kO (ones k) L u1 u0) l = ln L l + 2 * ln (fl (ones k) u1) l + ln (fl (ones k) u0) l := by
  have s : ∀ l, ln (Nat.shiftLeft (fl (ones k) u1) 1) l = ln (fl (ones k) u1) l <<< 1 := ln_shl (by decide) fun l => Nat.lt_of_le_of_lt (fl_le l) (by decide)
  have e : ∀ l, ln (kO (ones k) L u1 u0) l = ln L l + 2 * ln (fl (ones k) u1) l + ln (fl (ones k) u0) l := fun l => by
    unfold kO
    rw [ln_lor, ln_lor, s]
    obtain ⟨m, hm⟩ := h4 l
    have a := fl_le (k := k) (X := u1) l; have b := fl_le (k := k) (X := u0) l
    generalize ln (fl (ones k) u1) l = p at *; generalize ln (fl (ones k) u0) l = q at *
    have : Nat.lor (p <<< 1) q = 2 * p + q := by
      have : (p = 0 ∨ p = 1) ∧ (q = 0 ∨ q = 1) := by omega
      rcases this with ⟨rfl | rfl, rfl | rfl⟩ <;> rfl
    rw [this, hm, lor_def, ← Nat.two_pow_add_eq_or_of_lt (i := 2) (by omega)]; omega
  refine ⟨ok_of_ln fun l hl => ?_, e⟩
  rw [e, ln_of_ok oL hl, ln_of_ok (ok_fl k u1) hl, ln_of_ok (ok_fl k u0) hl]

/-! ## the data of the walk -/
/-- the key of the clique `x y z`; `q` = rows, `c1 c0` = colours of the vertices -/
noncomputable def KY (q : Nat → Nat) (c1 c0 x y z : Nat) : Nat :=
  k3 (dg (q x) + 2 * bh (q y) (q z) c1 x + bh (q y) (q z) c0 x) (dg (q y) + 2 * bh (q z) (q x) c1 y + bh (q z) (q x) c0 y) (dg (q z) + 2 * bh (q y) (q x) c1 z + bh (q y) (q x) c0 z)
/-- rows, labels and colours of a pool, for the least vertex `x` -/
structure Wd (k x : Nat) (Q : Nat → Nat) (N L C1 C0 a1 a0 b1 b0 : Nat) : Prop where
  hx : x ≤ 23
  Qo : ∀ y, y ≤ 25 → Ok k (Q y)
  Ql : ∀ y, y ≤ 25 → Lo (Q y)
  Qd : ∀ y l, y ≤ 25 → dg (ln (Q y) l) ≤ 32
  No : Ok k N
  Nb : ∀ l y, (ln N l).testBit y = true → x < y ∧ y ≤ 25
  Lo' : Ok k L
  Le : ∀ l, ln L l = dg (ln (Q x) l)
  c1 : ∀ l u, (ln C1 l).testBit u = true → u ≤ 25
  c0 : ∀ l u, (ln C0 l).testBit u = true → u ≤ 25
  a1o : Ok k a1
  a0o : Ok k a0
  b1o : Ok k b1
  b0o : Ok k b0
  ea1 : ∀ l u, (ln a1 l).testBit u = true ↔ u ≠ x ∧ (ln C1 l).testBit u = true
  ea0 : ∀ l u, (ln a0 l).testBit u = true ↔ u ≠ x ∧ (ln C0 l).testBit u = true
  eb1 : ∀ l u, (ln b1 l).testBit u = true ↔ (ln (Q x) l).testBit u = true ∧ (ln C1 l).testBit u = true
  eb0 : ∀ l u, (ln b0 l).testBit u = true ↔ (ln (Q x) l).testBit u = true ∧ (ln C0 l).testBit u = true
/-- rows of one lane -/
def rw' (Q : Nat → Nat) (l : Nat) : Nat → Nat := fun y => ln (Q y) l

variable {x : Nat} {Q : Nat → Nat} {N L C1 C0 a1 a0 b1 b0 : Nat}
theorem lo_of25 {X : Nat} (h : ∀ l u, (ln X l).testBit u = true → u ≤ 25) : Lo X := lo_iff.2 fun l => by
  rw [← Bool.not_eq_true]; intro q; have := h l 31 q; omega
theorem keyF_ok (H : Wd k x Q N L C1 C0 a1 a0 b1 b0) {y z Qy Qz : Nat} (yo : Ok k y) (zo : Ok k z) (yl : Lo y) (zl : Lo z)
    (yo' : Ok k Qy) (zo' : Ok k Qz) (yl' : Lo Qy) (zl' : Lo Qz) (yd : ∀ l, dg (ln Qy l) ≤ 32) (zd : ∀ l, dg (ln Qz l) ≤ 32) :
    W16 k (Nat.land (keyF (ones k) L a1 a0 b1 b0 y z Qy Qz) (nz (ones k) z)) ∧
    ∀ l i j, l < 2 ^ k → ln y l = 2 ^ i → ln z l = 2 ^ j → ln Qy l = ln (Q i) l → ln Qz l = ln (Q j) l →
      ln (Nat.land (keyF (ones k) L a1 a0 b1 b0 y z Qy Qz) (nz (ones k) z)) l = KY (rw' Q l) (ln C1 l) (ln C0 l) x i j := by
  have la1 : Lo a1 := lo_of25 fun l u h => H.c1 l u ((H.ea1 l u).1 h).2
  have la0 : Lo a0 := lo_of25 fun l u h => H.c0 l u ((H.ea0 l u).1 h).2
  have lb1 : Lo b1 := lo_of25 fun l u h => H.c1 l u ((H.eb1 l u).1 h).2
  have lb0 : Lo b0 := lo_of25 fun l u h => H.c0 l u ((H.eb0 l u).1 h).2
  have D : ∀ {R : Nat}, Ok k R → ∀ l, ln (Nat.land (Nat.shiftRight R 24) (Nat.mul 60 (ones k))) l = dg (ln R l) := fun {R} hR l => by
    rw [ln_shr (by decide) (by decide)]; split
    · rfl
    · rename_i hl; rw [ln_of_ok hR (Nat.not_lt.1 hl)]; rfl
  have Do : ∀ {R : Nat}, Ok k (Nat.land (Nat.shiftRight R 24) (Nat.mul 60 (ones k))) := ok_landr _ (ok_const (by decide) k)
  have k1 := kO_ok (u1 := Nat.land (Nat.land Qy Qz) a1) (u0 := Nat.land (Nat.land Qy Qz) a0) H.Lo' (fun l => by rw [H.Le]; exact dg_four _) fun l => by rw [H.Le]; exact H.Qd x l (by have := H.hx; omega)
  have k2 := kO_ok (u1 := dif (Nat.land Qz b1) y) (u0 := dif (Nat.land Qz b0) y) (Do (R := Qy)) (fun l => by rw [D yo']; exact dg_four _) fun l => by rw [D yo']; exact yd l
  have k3' := kO_ok (u1 := dif (Nat.land Qy b1) z) (u0 := dif (Nat.land Qy b0) z) (Do (R := Qz)) (fun l => by rw [D zo']; exact dg_four _) fun l => by rw [D zo']; exact zd l
  have t1 : ∀ l, ln (kO (ones k) L (Nat.land (Nat.land Qy Qz) a1) (Nat.land (Nat.land Qy Qz) a0)) l ≤ 35 := fun l => by
    rw [k1.2, H.Le]; have := H.Qd x l (by have := H.hx; omega); have := fl_le (k := k) (X := Nat.land (Nat.land Qy Qz) a1) l; have := fl_le (k := k) (X := Nat.land (Nat.land Qy Qz) a0) l; omega
  have t2 : ∀ l, ln (kO (ones k) (Nat.land (Nat.shiftRight Qy 24) (Nat.mul 60 (ones k))) (dif (Nat.land Qz b1) y) (dif (Nat.land Qz b0) y)) l ≤ 35 := fun l => by
    rw [k2.2, D yo']; have := yd l; have := fl_le (k := k) (X := dif (Nat.land Qz b1) y) l; have := fl_le (k := k) (X := dif (Nat.land Qz b0) y) l; omega
  have t3 : ∀ l, ln (kO (ones k) (Nat.land (Nat.shiftRight Qz 24) (Nat.mul 60 (ones k))) (dif (Nat.land Qy b1) z) (dif (Nat.land Qy b0) z)) l ≤ 35 := fun l => by
    rw [k3'.2, D zo']; have := zd l; have := fl_le (k := k) (X := dif (Nat.land Qy b1) z) l; have := fl_le (k := k) (X := dif (Nat.land Qy b0) z) l; omega
  have E := key3_ok k1.1 k2.1 k3'.1 t1 t2 t3
  unfold keyF
  dsimp only
  have okz : Ok k (Nat.land (key3 (ones k) (kO (ones k) L (Nat.land (Nat.land Qy Qz) a1) (Nat.land (Nat.land Qy Qz) a0)) (kO (ones k) (Nat.land (Nat.shiftRight Qy 24) (Nat.mul 60 (ones k))) (dif (Nat.land Qz b1) y) (dif (Nat.land Qz b0) y))
      (kO (ones k) (Nat.land (Nat.shiftRight Qz 24) (Nat.mul 60 (ones k))) (dif (Nat.land Qy b1) z) (dif (Nat.land Qy b0) z))) (nz (ones k) z)) := ok_landr _ (ok_nz k z)
  refine ⟨⟨okz, fun l => ?_⟩, ?_⟩
  · by_cases hl : l < 2 ^ k
    · rw [ln_land_mk (mk_nz k z), E l hl]; split
      · decide
      · exact (k3_lt (t1 l) (t2 l) (t3 l)).2
    · rw [ln_of_ok okz (Nat.not_lt.1 hl)]; decide
  · intro l i j hl hy hz hQy hQz
    rw [ln_land_mk (mk_nz k z), E l hl, ln_nz zo zl, hz, if_neg (Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos j)), if_neg (by decide), k1.2, k2.2, k3'.2, D yo', D zo', H.Le, hQy, hQz]
    unfold KY rw'
    have bj : ∀ u, (ln z l).testBit u = decide (j = u) := fun u => by rw [hz, Nat.testBit_two_pow]
    have bi : ∀ u, (ln y l).testBit u = decide (i = u) := fun u => by rw [hy, Nat.testBit_two_pow]
    rw [ln_bh (A := ln (Q i) l) (B := ln (Q j) l) (C := ln C1 l) (x := x) (ok_landr _ H.a1o) (lo_landr _ la1) fun u => by rw [bit_land, bit_land, hQy, hQz, Bool.and_eq_true, Bool.and_eq_true, H.ea1]; tauto]
    rw [ln_bh (A := ln (Q i) l) (B := ln (Q j) l) (C := ln C0 l) (x := x) (ok_landr _ H.a0o) (lo_landr _ la0) fun u => by rw [bit_land, bit_land, hQy, hQz, Bool.and_eq_true, Bool.and_eq_true, H.ea0]; tauto]
    rw [ln_bh (A := ln (Q j) l) (B := ln (Q x) l) (C := ln C1 l) (x := i) (ok_dif (ok_landr _ H.b1o) _) (lo_dif (lo_landr _ lb1) _) fun u => by
      rw [bit_dif, bit_land, hQz, bi, Bool.and_eq_true, Bool.and_eq_true, H.eb1, Bool.not_eq_true', decide_eq_false_iff_not]; tauto]
    rw [ln_bh (A := ln (Q j) l) (B := ln (Q x) l) (C := ln C0 l) (x := i) (ok_dif (ok_landr _ H.b0o) _) (lo_dif (lo_landr _ lb0) _) fun u => by
      rw [bit_dif, bit_land, hQz, bi, Bool.and_eq_true, Bool.and_eq_true, H.eb0, Bool.not_eq_true', decide_eq_false_iff_not]; tauto]
    rw [ln_bh (A := ln (Q i) l) (B := ln (Q x) l) (C := ln C1 l) (x := j) (ok_dif (ok_landr _ H.b1o) _) (lo_dif (lo_landr _ lb1) _) fun u => by
      rw [bit_dif, bit_land, hQy, bj, Bool.and_eq_true, Bool.and_eq_true, H.eb1, Bool.not_eq_true', decide_eq_false_iff_not]; tauto]
    rw [ln_bh (A := ln (Q i) l) (B := ln (Q x) l) (C := ln C0 l) (x := j) (ok_dif (ok_landr _ H.b0o) _) (lo_dif (lo_landr _ lb0) _) fun u => by
      rw [bit_dif, bit_land, hQy, bj, Bool.and_eq_true, Bool.and_eq_true, H.eb0, Bool.not_eq_true', decide_eq_false_iff_not]; tauto]

/-! ## one request -/
/-- the vertices up to the chosen one -/
theorem low_bits {y i : Nat} (hy : ∀ l, ln y l < 2 ^ 26) (hl : l < 2 ^ k) (e : ln y l = 2 ^ i) {b : Nat} (hb : b < 31) :
    (ln (Nat.sub (Nat.lor (Nat.shiftLeft y 1) (Nat.mul 2147483648 (ones k))) (ones k)) l).testBit b = true ↔ b ≤ i := by
  have s : ∀ l, ln (Nat.shiftLeft y 1) l = 2 * ln y l := fun l => by
    rw [ln_shl (by decide) fun l => Nat.lt_of_lt_of_le (hy l) (by decide), Nat.shiftLeft_eq, Nat.mul_comm]
  have m : ∀ l, l < 2 ^ k → ln (Nat.lor (Nat.shiftLeft y 1) (Nat.mul 2147483648 (ones k))) l = 2 ^ 31 + 2 * ln y l := fun l hl => by
    rw [ln_lor, ln_const (by decide), if_pos hl, s, lor_def, Nat.lor_comm]
    have := Nat.two_pow_add_eq_or_of_lt (show 2 * ln y l < 2 ^ 31 by have := hy l; omega) 1; rw [Nat.mul_one] at this; exact this.symm
  rw [ln_sub fun l => by
    rw [ln_ones]; split
    · rename_i h; rw [m l h]; omega
    · exact Nat.zero_le _, m l hl, ln_ones, if_pos hl, e]
  have hi : i < 26 := (Nat.pow_lt_pow_iff_right (by decide)).1 (e ▸ hy l)
  have hp : 0 < 2 ^ i := Nat.two_pow_pos i
  have hp' : 2 ^ (i + 1) ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) hi
  rw [show 2 ^ 31 + 2 * 2 ^ i - 1 = 2 ^ 31 * 1 + (2 ^ (i + 1) - 1) by rw [Nat.pow_succ]; omega, Nat.two_pow_add_eq_or_of_lt (by omega), Nat.mul_one, Nat.testBit_or, Nat.testBit_two_pow,
    Nat.testBit_two_pow_sub_one, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff]
  omega
/-- the pair `y z` is still open -/
def cnd (r : Nat → Nat) (n p κ y z : Nat) : Prop :=
  p.testBit y = true ∧ y < z ∧ n.testBit z = true ∧ (r y).testBit z = true ∧ (κ.testBit z = true → ∃ c, c < y ∧ p.testBit c = true)
open Classical in
/-- the open pairs -/
noncomputable def opn (r : Nat → Nat) (n p κ : Nat) : Finset (Nat × Nat) := (range 26 ×ˢ range 26).filter fun s => cnd r n p κ s.1 s.2
/-- the sum of the values of the open pairs -/
noncomputable def Rem (v : Nat → Nat → Nat) (r : Nat → Nat) (n p κ : Nat) : Nat := ∑ s ∈ opn r n p κ, v s.1 s.2
theorem mem_opn {r : Nat → Nat} {n p κ y z : Nat} : (y, z) ∈ opn r n p κ ↔ (y < 26 ∧ z < 26) ∧ cnd r n p κ y z := by
  classical
  unfold opn; rw [mem_filter, mem_product, mem_range, mem_range]
theorem oneF_ok (H : Wd k x Q N L C1 C0 a1 a0 b1 b0) {w : Nat → Nat} {P K : Nat} (Po : Ok k P) (Pb : ∀ l y, (ln P l).testBit y = true → (ln N l).testBit y = true)
    (hl : l < 2 ^ k) {R : Nat → Prop} {f : Nat → Nat → Nat → Nat}
    (h : ∀ P' K' e, Ok k P' → (∀ l y, (ln P' l).testBit y = true → (ln N l).testBit y = true) → W16 k e →
      Rem (fun y z => vl w (KY (rw' Q l) (ln C1 l) (ln C0 l) x y z)) (rw' Q l) (ln N l) (ln P' l) (ln K' l) + vl w (ln e l) ≤
        Rem (fun y z => vl w (KY (rw' Q l) (ln C1 l) (ln C0 l) x y z)) (rw' Q l) (ln N l) (ln P l) (ln K l) → R (f P' K' e)) :
    R (oneF (ones k) x Q N L a1 a0 b1 b0 P K f) := by
  have hx := H.hx
  have b1' : Nat.add x 1 + Nat.sub 25 x ≤ 32 := by show x + 1 + (25 - x) ≤ 32; omega
  have b2' : Nat.add x 2 + Nat.sub 24 x ≤ 32 := by show x + 2 + (24 - x) ≤ 32; omega
  have Pl : Lo P := lo_of25 fun l u h => (H.Nb l u (Pb l u h)).2
  have Nl : Lo N := lo_of25 fun l u h => (H.Nb l u h).2
  have two : ∀ {i j : Nat}, i < j → 2 ^ i < 2 ^ j := Nat.pow_lt_pow_right (by decide)
  unfold oneF
  dsimp only
  have Yc := lwb_cases Po Pl
  have yo := ok_lwb (ones k) Po
  have yl := lo_lwb (ones k) Pl
  generalize lwb (ones k) P = y at *
  have y26 : ∀ l, ln y l < 2 ^ 26 := fun l => by
    rcases Yc l with ⟨-, e⟩ | ⟨a, e, h, -⟩ <;> rw [e]
    · decide
    · exact two (by have := (H.Nb l a (Pb l a h)).2; omega)
  have Qyo : Ok k (sF (ones k) Q y (Nat.add x 1) (Nat.sub 25 x)) := ok_sF b1'
  have Qyl : Lo (sF (ones k) Q y (Nat.add x 1) (Nat.sub 25 x)) := lo_sF (fun i hi => H.Ql i (by have : i < x + 1 + (25 - x) := hi; omega)) b1'
  have Qy1 : ∀ l i, l < 2 ^ k → ln y l = 2 ^ i → (ln N l).testBit i = true → ln (sF (ones k) Q y (Nat.add x 1) (Nat.sub 25 x)) l = ln (Q i) l := fun l i hl e hi =>
    ln_sF_one b1' hl (by have := (H.Nb l i hi).1; show x + 1 ≤ i; omega) (by have := (H.Nb l i hi).2; show i < x + 1 + (25 - x); omega) e
  have Qy0 : ∀ l, ln y l = 0 → ln (sF (ones k) Q y (Nat.add x 1) (Nat.sub 25 x)) l = 0 := fun l e => ln_sF_zero b1' e
  generalize sF (ones k) Q y (Nat.add x 1) (Nat.sub 25 x) = Qy at *
  have yd : ∀ l, dg (ln Qy l) ≤ 32 := fun l => by
    by_cases hl : l < 2 ^ k
    · rcases Yc l with ⟨-, e⟩ | ⟨a, e, h, -⟩
      · rw [Qy0 l e]; decide
      · rw [Qy1 l a hl e (Pb l a h)]; exact H.Qd a l (H.Nb l a (Pb l a h)).2
    · rw [ln_of_ok Qyo (Nat.not_lt.1 hl)]; decide
  -- the candidates for the third vertex
  have Zb : ∀ l i j, l < 2 ^ k → ln y l = 2 ^ i → (ln N l).testBit i = true → ((ln (dif (Nat.land Qy N) (Nat.lor K (Nat.sub (Nat.lor (Nat.shiftLeft y 1) (Nat.mul 2147483648 (ones k))) (ones k)))) l).testBit j = true ↔
      (ln (Q i) l).testBit j = true ∧ (ln N l).testBit j = true ∧ (ln K l).testBit j = false ∧ i < j) := fun l i j hl e hi => by
    rw [bit_dif, bit_land, bit_lor, Qy1 l i hl e hi, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨h1, h2, h3, Nat.lt_of_not_le fun q => ?_⟩
      rw [(low_bits y26 hl e (by have := (H.Nb l j h2).2; omega)).2 q] at h4; cases h4
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨⟨h1, h2⟩, h3, ?_⟩
      rw [← Bool.not_eq_true, low_bits y26 hl e (by have := (H.Nb l j h2).2; omega)]; omega
  have Z0 : ∀ l, ln y l = 0 → ln (dif (Nat.land Qy N) (Nat.lor K (Nat.sub (Nat.lor (Nat.shiftLeft y 1) (Nat.mul 2147483648 (ones k))) (ones k)))) l = 0 := fun l e => ln_eq_zero fun i hi => by
    rw [bit_dif, bit_land, Qy0 l e, Nat.zero_testBit] at hi; cases hi
  have Zo : Ok k (dif (Nat.land Qy N) (Nat.lor K (Nat.sub (Nat.lor (Nat.shiftLeft y 1) (Nat.mul 2147483648 (ones k))) (ones k)))) := ok_dif (ok_landl Qyo _) _
  have Zl : Lo (dif (Nat.land Qy N) (Nat.lor K (Nat.sub (Nat.lor (Nat.shiftLeft y 1) (Nat.mul 2147483648 (ones k))) (ones k)))) := lo_dif (lo_landl Qyl _) _
  generalize dif (Nat.land Qy N) (Nat.lor K (Nat.sub (Nat.lor (Nat.shiftLeft y 1) (Nat.mul 2147483648 (ones k))) (ones k))) = Z at *
  have Rb := bit_rst Zo Zl
  have ro := ok_rst (ones k) Zo
  have rl := lo_rst (ones k) Zl
  have Zc : ∀ l, _ := lwb_cases Zo Zl
  have zo := ok_lwb (ones k) Zo
  have zl := lo_lwb (ones k) Zl
  change ∀ l, (ln Z l = 0 ∧ ln (Nat.xor Z (rst (ones k) Z)) l = 0) ∨ ∃ a, ln (Nat.xor Z (rst (ones k) Z)) l = 2 ^ a ∧ (ln Z l).testBit a = true ∧ ∀ c, c < a → (ln Z l).testBit c = false at Zc
  change Ok k (Nat.xor Z (rst (ones k) Z)) at zo
  change Lo (Nat.xor Z (rst (ones k) Z)) at zl
  generalize Nat.xor Z (rst (ones k) Z) = z at *
  -- the third vertex lies above the second one
  have zb : ∀ l j, l < 2 ^ k → (ln Z l).testBit j = true → ∃ i, ln y l = 2 ^ i ∧ (ln P l).testBit i = true ∧ (∀ c, c < i → (ln P l).testBit c = false) ∧ (ln (Q i) l).testBit j = true ∧
      (ln N l).testBit j = true ∧ (ln K l).testBit j = false ∧ i < j := fun l j hl hj => by
    rcases Yc l with ⟨-, e⟩ | ⟨a, e, h, h'⟩
    · rw [Z0 l e, Nat.zero_testBit] at hj; cases hj
    · exact ⟨a, e, h, h', (Zb l a j hl e (Pb l a h)).1 hj⟩
  have Qzo : Ok k (sF (ones k) Q z (Nat.add x 2) (Nat.sub 24 x)) := ok_sF b2'
  have Qzl : Lo (sF (ones k) Q z (Nat.add x 2) (Nat.sub 24 x)) := lo_sF (fun i hi => H.Ql i (by have : i < x + 2 + (24 - x) := hi; omega)) b2'
  have Qz1 : ∀ l j, l < 2 ^ k → ln z l = 2 ^ j → (ln Z l).testBit j = true → ln (sF (ones k) Q z (Nat.add x 2) (Nat.sub 24 x)) l = ln (Q j) l := fun l j hl e hj => by
    obtain ⟨i, -, h1, -, -, h2, -, h3⟩ := zb l j hl hj
    have := (H.Nb l i (Pb l i h1)).1; have := (H.Nb l j h2).2
    exact ln_sF_one b2' hl (by show x + 2 ≤ j; omega) (by show j < x + 2 + (24 - x); omega) e
  have Qz0 : ∀ l, ln z l = 0 → ln (sF (ones k) Q z (Nat.add x 2) (Nat.sub 24 x)) l = 0 := fun l e => ln_sF_zero b2' e
  generalize sF (ones k) Q z (Nat.add x 2) (Nat.sub 24 x) = Qz at *
  have zd : ∀ l, dg (ln Qz l) ≤ 32 := fun l => by
    by_cases hl : l < 2 ^ k
    · rcases Zc l with ⟨-, e⟩ | ⟨a, e, h, -⟩
      · rw [Qz0 l e]; decide
      · rw [Qz1 l a hl e h]; obtain ⟨-, -, -, -, -, h2, -⟩ := zb l a hl h; exact H.Qd a l (H.Nb l a h2).2
    · rw [ln_of_ok Qzo (Nat.not_lt.1 hl)]; decide
  obtain ⟨eW, eK⟩ := keyF_ok H yo zo yl zl Qyo Qzo Qyl Qzl yd zd
  have e0 : ln z l = 0 → ln (Nat.land (keyF (ones k) L a1 a0 b1 b0 y z Qy Qz) (nz (ones k) z)) l = 0 := fun e => by
    rw [ln_land_mk (mk_nz k z), ln_nz zo zl, e]; rfl
  generalize Nat.land (keyF (ones k) L a1 a0 b1 b0 y z Qy Qz) (nz (ones k) z) = E at *
  have P'b : ∀ l b, (ln (dif P (dif y (nz (ones k) (rst (ones k) Z)))) l).testBit b = true ↔ (ln P l).testBit b = true ∧ ¬((ln y l).testBit b = true ∧ ln (rst (ones k) Z) l = 0) := fun l b => by
    rw [bit_dif, bit_dif, ln_nz ro rl, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    by_cases g : ln (rst (ones k) Z) l = 0
    · rw [if_pos g, Nat.zero_testBit]; simp [g]
    · rw [if_neg g]
      constructor
      · rintro ⟨h1, -⟩; exact ⟨h1, fun q => g q.2⟩
      · rintro ⟨h1, -⟩
        refine ⟨h1, fun q => ?_⟩
        have := q.2; rw [Nat.testBit_two_pow_sub_one, decide_eq_false_iff_not] at this
        exact this (bit_lt h1)
  have K'b : ∀ l b, (ln (Nat.land (Nat.lor K z) (nz (ones k) (rst (ones k) Z))) l).testBit b = true ↔ ((ln K l).testBit b = true ∨ (ln z l).testBit b = true) ∧ ln (rst (ones k) Z) l ≠ 0 := fun l b => by
    rw [ln_land_mk (mk_nz k _), ln_nz ro rl]
    by_cases g : ln (rst (ones k) Z) l = 0
    · simp [g]
    · rw [if_neg g, if_neg (by decide), bit_lor, Bool.or_eq_true]; exact ⟨fun q => ⟨q, g⟩, fun q => q.1⟩
  refine h _ _ _ (ok_dif Po _) (fun l b hb => Pb l b ((P'b l b).1 hb).1) eW ?_
  generalize dif P (dif y (nz (ones k) (rst (ones k) Z))) = P' at *
  generalize Nat.land (Nat.lor K z) (nz (ones k) (rst (ones k) Z)) = K' at *
  -- the open pairs become fewer
  have key : ∀ s ∈ opn (rw' Q l) (ln N l) (ln P' l) (ln K' l), s ∈ opn (rw' Q l) (ln N l) (ln P l) (ln K l) ∧ ∀ i j, ln y l = 2 ^ i → ln z l = 2 ^ j → s ≠ (i, j) := by
    rintro ⟨a, b⟩ hs
    obtain ⟨hr, h1, h2, h3, h4, h5⟩ := mem_opn.1 hs
    obtain ⟨p1, p2⟩ := (P'b l a).1 h1
    rcases Yc l with ⟨e, -⟩ | ⟨i, e, hi, hi'⟩
    · rw [e, Nat.zero_testBit] at p1; cases p1
    have ia : i ≤ a := Nat.le_of_not_lt fun q => by rw [hi' a q] at p1; cases p1
    refine ⟨mem_opn.2 ⟨hr, p1, h2, h3, h4, fun hK => ?_⟩, ?_⟩
    · by_cases g : ln (rst (ones k) Z) l = 0
      · refine ⟨i, Nat.lt_of_le_of_ne ia fun q => p2 ⟨?_, g⟩, hi⟩
        rw [e, q, Nat.testBit_two_pow]; simp
      · obtain ⟨c, hc, hc'⟩ := h5 ((K'b l b).2 ⟨.inl hK, g⟩)
        exact ⟨c, hc, ((P'b l c).1 hc').1⟩
    · rintro i' j' ei ej q
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj q
      have q' : (ln y l).testBit a = true := by rw [ei, Nat.testBit_two_pow]; simp
      by_cases g : ln (rst (ones k) Z) l = 0
      · exact p2 ⟨q', g⟩
      · obtain ⟨c, hc, hc'⟩ := h5 ((K'b l b).2 ⟨.inr (by rw [ej, Nat.testBit_two_pow]; simp), g⟩)
        have : i = a := by rw [e, Nat.testBit_two_pow] at q'; exact of_decide_eq_true q'
        rw [this] at hi'
        exact absurd ((P'b l c).1 hc').1 (by rw [hi' c hc]; decide)
  rcases Zc l with ⟨-, e⟩ | ⟨j, e, hj, -⟩
  · rw [e0 e, vl_zero, Nat.add_zero]
    exact sum_le_sum_of_subset fun s hs => (key s hs).1
  · obtain ⟨i, ey, hi, hi', hij, hN, hK, lt⟩ := zb l j hl hj
    have m : (i, j) ∈ opn (rw' Q l) (ln N l) (ln P l) (ln K l) := by
      have := (H.Nb l i (Pb l i hi)).2; have := (H.Nb l j hN).2
      exact mem_opn.2 ⟨⟨by omega, by omega⟩, hi, lt, hN, hij, fun q => by rw [hK] at q; cases q⟩
    rw [eK l i j hl ey e (Qy1 l i hl ey (Pb l i hi)) (Qz1 l j hl e hj)]
    unfold Rem
    rw [← sum_erase_add _ _ m]
    exact Nat.add_le_add_right (sum_le_sum_of_subset fun s hs => mem_erase.2 ⟨(key s hs).2 i j ey e, (key s hs).1⟩) _

/-! ## the loop -/
theorem loopF_ok (H : Wd k x Q N L C1 C0 a1 a0 b1 b0) {w : Nat → Nat} (hl : l < 2 ^ k) {R : Nat → Prop} {lk : Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Nat → Nat) → Nat}
    (hL : LkOk k l w R lk) (m t : Nat) {f : Nat → Nat → Nat → Nat → Nat → Nat} {q : Nat} (hf : ∀ a b c d S, Qw k l w a b c d S q → R (f a b c d S)) (n : Nat) :
    ∀ P K a b c d S p, Ok k P → (∀ l y, (ln P l).testBit y = true → (ln N l).testBit y = true) → Qw k l w a b c d S p →
      p + Rem (fun y z => vl w (KY (rw' Q l) (ln C1 l) (ln C0 l) x y z)) (rw' Q l) (ln N l) (ln P l) (ln K l) ≤ q →
      R (loopF (oneF (ones k) x Q N L a1 a0 b1 b0) (fun K f => feed (ones k) m lk K f t) f n P K a b c d S) := by
  induction n with
  | zero => intro P K a b c d S p _ _ h hq; exact hf _ _ _ _ _ (h.mono (by omega))
  | succ n ih =>
    intro P K a b c d S p Po Pb h hq
    refine iteN_ok (hf _ _ _ _ _ (h.mono (by omega))) ?_
    refine oneF_ok H (w := w) Po Pb hl fun P' K' e Po' Pb' he le => ?_
    exact feed_ok hL m he (fun a b c d S h' => ih P' K' a b c d S _ Po' Pb' h' (by omega)) t a b c d S h
end T25.Lane.Hl
#print axioms T25.Lane.Hl.loopF_ok
