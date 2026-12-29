module
public import T25.LaneE1
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
/-! E3: the word of a star read off the rows of its neighbours, and its key: `walk_ok`, `key_ok`, `key_lt`, `keyW_ne`. -/
@[expose] public section
namespace T25.Lane
section
/-- `h` letters of two bits, first letter highest, seven places -/
def wordOf (d : Nat → Nat) (h : Nat) : Nat := (List.range 7).foldl (fun w i => 4 * w + if i < h then d i else 0) 0
def letr (l1 l0 b : Nat) : Nat := 2 * (l1.testBit b).toNat + (l0.testBit b).toNat
/-- in lane `l`: `y` is the cycle of the `h` neighbours of a vertex with neighbour set `Nv`, without chords -/
structure Cyc (l : Nat) (N : Nat → Nat) (Nv h : Nat) (y : Nat → Nat) : Prop where
  h4 : 4 ≤ h
  h7 : h ≤ 7
  rng : ∀ i, i < h → 1 ≤ y i ∧ y i ≤ 25
  inj : ∀ i j, i < h → j < h → y i = y j → i = j
  nv : ∀ b, (ln Nv l).testBit b = true ↔ ∃ i, i < h ∧ y i = b
  adj : ∀ i j, i < h → j < h → ((ln (N (y i)) l).testBit (y j) = true ↔ j = (i + 1) % h ∨ j = (i + h - 1) % h)

/-! ## the word, without lanes -/
theorem wordOf_eq (d : Nat → Nat) (h : Nat) : wordOf d h = 4 * (4 * (4 * (4 * (4 * (4 * (if 0 < h then d 0 else 0) + if 1 < h then d 1 else 0) + if 2 < h then d 2 else 0) +
    if 3 < h then d 3 else 0) + if 4 < h then d 4 else 0) + if 5 < h then d 5 else 0) + if 6 < h then d 6 else 0 := by
  simp [wordOf, List.range_succ]

theorem wordOf_lt {d : Nat → Nat} (hd : ∀ i, d i ≤ 3) (h : Nat) : wordOf d h < 2 ^ 14 := by
  have a : ∀ i, (if i < h then d i else 0) ≤ 3 := fun i => by split; exact hd i; omega
  rw [wordOf_eq]
  have := a 0; have := a 1; have := a 2; have := a 3; have := a 4; have := a 5; have := a 6
  omega

theorem wordOf_congr {d d' : Nat → Nat} {h : Nat} (e : ∀ i, i < h → d i = d' i) : wordOf d h = wordOf d' h := by
  rw [wordOf_eq, wordOf_eq]
  have a : ∀ i, (if i < h then d i else 0) = if i < h then d' i else 0 := fun i => by split; exact e i ‹_›; rfl
  simp only [a]

theorem letr_le (l1 l0 b : Nat) : letr l1 l0 b ≤ 3 := by
  unfold letr; have := Bool.toNat_le (l1.testBit b); have := Bool.toNat_le (l0.testBit b); omega

/-- one letter further -/
theorem wordOf_turn {d : Nat → Nat} (hd : ∀ i, d i ≤ 3) {h : Nat} (h4 : 4 ≤ h) (h7 : h ≤ 7) :
    wordOf (fun i => d ((i + 1) % h)) h = 4 * (wordOf d h % 4096) + wordOf d h / 4096 * 4 ^ (7 - h) := by
  have := hd 0; have := hd 1; have := hd 2; have := hd 3; have := hd 4; have := hd 5; have := hd 6
  rw [wordOf_eq, wordOf_eq]
  interval_cases h <;> simp <;> omega

/-! ## the cycle from another start, in the other direction -/
/-- `i -> r + s i` keeps the cycle -/
def StepQ (h r s i j : Nat) : Prop :=
  (((r + s * j) % h = ((r + s * i) % h + 1) % h ∨ (r + s * j) % h = ((r + s * i) % h + h - 1) % h) ↔ j = (i + 1) % h ∨ j = (i + h - 1) % h) ∧ ((r + s * i) % h = (r + s * j) % h → i = j)
instance (h r s i j : Nat) : Decidable (StepQ h r s i j) := by unfold StepQ; infer_instance
theorem step_dec : ∀ h, h < 8 → 4 ≤ h → ∀ s ∈ [1, h - 1], ∀ r, r < h → ∀ i, i < h → (∃ j ∈ List.range h, (r + s * j) % h = i) ∧ ∀ j, j < h → StepQ h r s i j := by decide +kernel
theorem step_all {h r s i : Nat} (h4 : 4 ≤ h) (h7 : h ≤ 7) (hr : r < h) (hs : s = 1 ∨ s = h - 1) (hi : i < h) :
    (∃ j, j < h ∧ (r + s * j) % h = i) ∧ ∀ j, j < h → StepQ h r s i j := by
  obtain ⟨⟨j, a, b⟩, c⟩ := step_dec h (by omega) h4 s (by simpa using hs) r hr i hi
  exact ⟨⟨j, List.mem_range.mp a, b⟩, c⟩

theorem Cyc.turn {l : Nat} {N : Nat → Nat} {Nv h : Nat} {y : Nat → Nat} (H : Cyc l N Nv h y) {r s : Nat} (hr : r < h) (hs : s = 1 ∨ s = h - 1) :
    Cyc l N Nv h (fun i => y ((r + s * i) % h)) where
  h4 := H.h4
  h7 := H.h7
  rng := fun i _ => H.rng _ (Nat.mod_lt _ (by have := H.h4; omega))
  inj := fun i j hi hj e => ((step_all H.h4 H.h7 hr hs hi).2 j hj).2 (H.inj _ _ (Nat.mod_lt _ (by have := H.h4; omega)) (Nat.mod_lt _ (by have := H.h4; omega)) e)
  nv := fun b => by
    rw [H.nv]; constructor
    · rintro ⟨i, hi, e⟩; obtain ⟨j, hj, f⟩ := (step_all H.h4 H.h7 hr hs hi).1; exact ⟨j, hj, by rw [f]; exact e⟩
    · rintro ⟨i, hi, e⟩; exact ⟨_, Nat.mod_lt _ (by have := H.h4; omega), e⟩
  adj := fun i j hi hj => by
    rw [H.adj _ _ (Nat.mod_lt _ (by have := H.h4; omega)) (Nat.mod_lt _ (by have := H.h4; omega))]
    exact ((step_all H.h4 H.h7 hr hs hi).2 j hj).1
end
section
/-! ## a letter -/

/-- `m` letters so far -/
def Wd (k m w : Nat) : Prop := Ok k w ∧ ∀ l, ln w l < 4 ^ m

theorem lor_add {a b i : Nat} (hb : b < 2 ^ i) : Nat.lor (a <<< i) b = a * 2 ^ i + b := by
  have := Nat.shiftLeft_add_eq_or_of_lt hb a
  rw [← Nat.shiftLeft_eq]; exact this.symm

theorem ln_lett {k l1 l0 y w m : Nat} (h1 : Ok k l1) (h2 : Lo l1) (h3 : Ok k l0) (h4 : Lo l0) (hm : m < 16) (hw : Wd k m w) (l : Nat) :
    ln (lett (ones k) l1 l0 y w) l = 4 * ln w l + (2 * (if ln (Nat.land l1 y) l = 0 then 0 else 1) + if ln (Nat.land l0 y) l = 0 then 0 else 1) := by
  have a1 := ok_landl h1 y; have b1 := lo_landl h2 y; have a0 := ok_landl h3 y; have b0 := lo_landl h4 y
  have c1 : ∀ l', ln (fl (ones k) (Nat.land l1 y)) l' ≤ 1 := fl_le; have c0 : ∀ l', ln (fl (ones k) (Nat.land l0 y)) l' ≤ 1 := fl_le
  have p : 4 ^ m ≤ 4 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold lett
  rw [ln_lor, ln_lor, ln_shl (i := 2) (by omega) (fun l => lt_of_lt_of_le (hw.2 l) (p.trans (by norm_num))), ln_shl (i := 1) (by omega) (fun l => lt_of_le_of_lt (c1 l) (by norm_num)),
    lor_add (i := 1) (by have := c0 l; omega), lor_add (i := 2) (by have := c0 l; have := c1 l; omega), ln_fl a1 b1, ln_fl a0 b0]
  ring

theorem wd_lett {k l1 l0 y w m : Nat} (h1 : Ok k l1) (h2 : Lo l1) (h3 : Ok k l0) (h4 : Lo l0) (hm : m < 16) (hw : Wd k m w) :
    Wd k (m + 1) (lett (ones k) l1 l0 y w) := by
  constructor
  · refine ok_of_ln fun l hl => ?_
    rw [ln_lett h1 h2 h3 h4 hm hw, ln_of_ok hw.1 hl, ln_of_ok (ok_landl h1 y) hl, ln_of_ok (ok_landl h3 y) hl]; simp
  · intro l; rw [ln_lett h1 h2 h3 h4 hm hw, pow_succ]; have := hw.2 l; split <;> split <;> omega

/-- one element or none -/
theorem land_single {a b Y : Nat} (hY : ∀ c, Y.testBit c = true ↔ c = b) : (if Nat.land a Y = 0 then 0 else 1) = (a.testBit b).toNat := by
  have t : Nat.land a Y = 0 ↔ a.testBit b = false := by
    constructor
    · intro h
      have := congrArg (·.testBit b) h
      simp only [Nat.zero_testBit] at this
      have e : (Nat.land a Y).testBit b = (a.testBit b && Y.testBit b) := Nat.testBit_and a Y b
      rw [e, (hY b).mpr rfl, Bool.and_true] at this; exact this
    · intro h
      refine Nat.eq_of_testBit_eq fun c => ?_
      have e : (Nat.land a Y).testBit c = (a.testBit c && Y.testBit c) := Nat.testBit_and a Y c
      rw [e, Nat.zero_testBit]
      by_cases hc : c = b
      · rw [hc, h]; rfl
      · rw [Bool.eq_false_iff.mpr fun q => hc ((hY c).mp q), Bool.and_false]
  by_cases c : a.testBit b = true
  · rw [if_neg (fun q => by rw [t.mp q] at c; exact Bool.noConfusion c), c]; rfl
  · rw [if_pos (t.mpr (by simpa using c)), Bool.eq_false_iff.mpr c]; rfl
end
section
/-- the first `i` letters -/
def letters (d : Nat → Nat) (h i : Nat) : Nat := (List.range i).foldl (fun w i => 4 * w + if i < h then d i else 0) 0
theorem letters_succ (d : Nat → Nat) (h i : Nat) : letters d h (i + 1) = 4 * letters d h i + if i < h then d i else 0 := by
  unfold letters; rw [List.range_succ, List.foldl_append]; rfl

theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and a b i
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor a b i

theorem wd_walk {k : Nat} {N : Nat → Nat} {l1 l0 : Nat} (h1 : Ok k l1) (h2 : Lo l1) (h3 : Ok k l0) (h4 : Lo l0) :
    ∀ (n : Nat) {i Y R w : Nat}, i + n < 16 → Wd k i w → Wd k (i + n + 1) (walkL (ones k) N l1 l0 n Y R w)
  | 0, _, _, _, _, hi, hw => wd_lett h1 h2 h3 h4 (by omega) hw
  | n + 1, i, Y, R, w, hi, hw => by
    rw [show i + (n + 1) + 1 = i + 1 + n + 1 by omega]
    exact wd_walk h1 h2 h3 h4 n (i := i + 1) (by omega) (wd_lett h1 h2 h3 h4 (y := Y) (by omega) hw)

theorem wd_walk6 {k : Nat} (N : Nat → Nat) {l1 l0 : Nat} (Nv : Nat) (h1 : Ok k l1) (h2 : Lo l1) (h3 : Ok k l0) (h4 : Lo l0) : Wd k 7 (walk6 (ones k) N l1 l0 Nv) :=
  wd_walk h1 h2 h3 h4 5 (i := 1) (by omega) (wd_lett h1 h2 h3 h4 (by omega) (m := 0) ⟨Nat.two_pow_pos _, fun l => by rw [ln_zero]; norm_num⟩)

variable {k : Nat} {N : Nat → Nat} {l1 l0 Nv l h : Nat} {z : Nat → Nat}

/-- the letter of place `i`, nothing behind the last place -/
theorem lett_at (h1 : Ok k l1) (h2 : Lo l1) (h3 : Ok k l0) (h4 : Lo l0) {i Y w m : Nat} (hm : m < 16) (hw : Wd k m w)
    (hY : ∀ b, (ln Y l).testBit b = true ↔ i < h ∧ z i = b) :
    ln (lett (ones k) l1 l0 Y w) l = 4 * ln w l + if i < h then letr (ln l1 l) (ln l0 l) (z i) else 0 := by
  rw [ln_lett h1 h2 h3 h4 hm hw, ln_land, ln_land]
  by_cases c : i < h
  · have s : ∀ b, (ln Y l).testBit b = true ↔ b = z i := fun b => by rw [hY]; exact ⟨fun q => q.2.symm, fun q => ⟨c, q.symm⟩⟩
    rw [if_pos c, land_single s, land_single s]; rfl
  · have : ln Y l = 0 := Nat.eq_of_testBit_eq fun b => by
      rw [Nat.zero_testBit, Bool.eq_false_iff]; exact fun q => c ((hY b).mp q).1
    have e : ∀ a, Nat.land a 0 = 0 := fun a => Nat.and_zero a
    rw [if_neg c, this, e, e]; rfl

/-- the neighbours of place `i` that are left -/
theorem nb_at (H : Cyc l N Nv h z) (hl : l < 2 ^ k) {i Y R : Nat} (hi : 1 ≤ i)
    (hY : ∀ b, (ln Y l).testBit b = true ↔ i < h ∧ z i = b) (hR : ∀ b, (ln R l).testBit b = true ↔ ∃ j, i < j ∧ j < h ∧ z j = b) (b : Nat) :
    (ln (Nat.land (sel (ones k) N Y) R) l).testBit b = true ↔ i + 1 < h ∧ z (i + 1) = b := by
  rw [ln_land, tb_land, Bool.and_eq_true, bit_sel, hR]
  constructor
  · rintro ⟨⟨-, c, -, -, hc, hb⟩, j, ij, jh, rfl⟩
    obtain ⟨ih, rfl⟩ := (hY c).mp hc
    rcases (H.adj i j ih jh).mp hb with e | e
    · rcases Nat.lt_or_ge (i + 1) h with q | q
      · rw [Nat.mod_eq_of_lt q] at e; subst e; exact ⟨q, rfl⟩
      · rw [show i + 1 = h by omega, Nat.mod_self] at e; omega
    · rw [show i + h - 1 = i - 1 + h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at e; omega
  · rintro ⟨q, rfl⟩
    exact ⟨⟨hl, z i, (H.rng i (by omega)).1, (H.rng i (by omega)).2, (hY _).mpr ⟨by omega, rfl⟩,
      (H.adj i (i + 1) (by omega) q).mpr (Or.inl (Nat.mod_eq_of_lt q).symm)⟩, i + 1, by omega, q, rfl⟩

/-- what is left after a place -/
theorem left_at (H : Cyc l N Nv h z) {i Y R : Nat} (hY : ∀ b, (ln Y l).testBit b = true ↔ i + 1 < h ∧ z (i + 1) = b)
    (hR : ∀ b, (ln R l).testBit b = true ↔ ∃ j, i < j ∧ j < h ∧ z j = b) (b : Nat) :
    (ln (Nat.xor R Y) l).testBit b = true ↔ ∃ j, i + 1 < j ∧ j < h ∧ z j = b := by
  rw [ln_xor, tb_xor]
  constructor
  · intro q
    by_cases a : (ln Y l).testBit b = true
    · have r : (ln R l).testBit b = true := by obtain ⟨s, t⟩ := (hY b).mp a; exact (hR b).mpr ⟨i + 1, by omega, s, t⟩
      rw [a, r] at q; exact Bool.noConfusion q
    · have r : (ln R l).testBit b = true := by rw [Bool.eq_false_iff.mpr a, Bool.xor_false] at q; exact q
      obtain ⟨j, ij, jh, e⟩ := (hR b).mp r
      refine ⟨j, ?_, jh, e⟩
      rcases Nat.lt_or_ge (i + 1) j with t | t
      · exact t
      · obtain rfl : j = i + 1 := by omega
        exact absurd ((hY b).mpr ⟨jh, e⟩) a
  · rintro ⟨j, ij, jh, e⟩
    have r : (ln R l).testBit b = true := (hR b).mpr ⟨j, by omega, jh, e⟩
    have a : (ln Y l).testBit b = false := Bool.eq_false_iff.mpr fun q => by
      obtain ⟨s, t⟩ := (hY b).mp q
      have := H.inj _ _ s jh (t.trans e.symm); omega
    rw [r, a]; rfl

theorem walkL_at (h1 : Ok k l1) (h2 : Lo l1) (h3 : Ok k l0) (h4 : Lo l0) (H : Cyc l N Nv h z) (hl : l < 2 ^ k) :
    ∀ (n : Nat) {i Y R w : Nat}, 1 ≤ i → i + n < 16 → Wd k i w → (∀ b, (ln Y l).testBit b = true ↔ i < h ∧ z i = b) →
      (∀ b, (ln R l).testBit b = true ↔ ∃ j, i < j ∧ j < h ∧ z j = b) → ln w l = letters (fun i => letr (ln l1 l) (ln l0 l) (z i)) h i →
      ln (walkL (ones k) N l1 l0 n Y R w) l = letters (fun i => letr (ln l1 l) (ln l0 l) (z i)) h (i + n + 1)
  | 0, i, Y, R, w, _, hi, hw, hY, _, e => by
    show ln (lett (ones k) l1 l0 Y w) l = _
    rw [lett_at h1 h2 h3 h4 (by omega) hw hY, e]; exact (letters_succ _ _ _).symm
  | n + 1, i, Y, R, w, i1, hi, hw, hY, hR, e => by
    have a := nb_at H hl i1 hY hR
    have := walkL_at h1 h2 h3 h4 H hl n (i := i + 1) (by omega) (by omega) (wd_lett h1 h2 h3 h4 (y := Y) (by omega) hw) a (left_at H a hR)
      (by rw [lett_at h1 h2 h3 h4 (by omega) hw hY, e]; exact (letters_succ _ _ _).symm)
    rw [show i + (n + 1) + 1 = i + 1 + n + 1 by omega]; exact this

/-- the walk when the cycle starts at its least label and goes to the smaller neighbour -/
theorem walk_main (hN : ∀ i, Ok k (N i) ∧ Lo (N i)) (h1 : Ok k l1) (h2 : Lo l1) (h3 : Ok k l0) (h4 : Lo l0) (h5 : Ok k Nv) (h6 : Lo Nv)
    (hl : l < 2 ^ k) (H : Cyc l N Nv h z) (m0 : ∀ i, i < h → z 0 ≤ z i) (m1 : z 1 ≤ z (h - 1)) :
    ln (walk6 (ones k) N l1 l0 Nv) l = wordOf (fun i => letr (ln l1 l) (ln l0 l) (z i)) h := by
  have hh := H.h4
  have a0 : ∀ b, (ln (lwb (ones k) Nv) l).testBit b = true ↔ 0 < h ∧ z 0 = b := fun b => by
    rw [bit_lwb h5 h6, H.nv]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, q⟩
      refine ⟨by omega, ?_⟩
      rcases Nat.lt_or_ge (z 0) (z i) with t | t
      · have := q _ t; rw [(H.nv _).mpr ⟨0, by omega, rfl⟩] at this; exact Bool.noConfusion this
      · exact le_antisymm (m0 i hi) t
    · rintro ⟨p, rfl⟩
      refine ⟨⟨0, p, rfl⟩, fun c hc => Bool.eq_false_iff.mpr fun q => ?_⟩
      obtain ⟨i, hi, rfl⟩ := (H.nv _).mp q; have := m0 i hi; omega
  have r0 : ∀ b, (ln (Nat.xor Nv (lwb (ones k) Nv)) l).testBit b = true ↔ ∃ j, 0 < j ∧ j < h ∧ z j = b := fun b => by
    rw [ln_xor, tb_xor]
    constructor
    · intro q
      by_cases a : (ln (lwb (ones k) Nv) l).testBit b = true
      · obtain ⟨s, t⟩ := (a0 b).mp a
        rw [a, (H.nv b).mpr ⟨0, s, t⟩] at q; exact Bool.noConfusion q
      · rw [Bool.eq_false_iff.mpr a, Bool.xor_false] at q
        obtain ⟨j, jh, e⟩ := (H.nv b).mp q
        refine ⟨j, ?_, jh, e⟩
        rcases Nat.eq_zero_or_pos j with rfl | t
        · exact absurd ((a0 b).mpr ⟨by omega, e⟩) a
        · exact t
    · rintro ⟨j, j0, jh, e⟩
      have a : (ln (lwb (ones k) Nv) l).testBit b = false := Bool.eq_false_iff.mpr fun q => by
        obtain ⟨s, t⟩ := (a0 b).mp q
        have := H.inj _ _ s jh (t.trans e.symm); omega
      rw [(H.nv b).mpr ⟨j, jh, e⟩, a]; rfl
  have n0 : ∀ b, (ln (Nat.land (sel (ones k) N (lwb (ones k) Nv)) (Nat.xor Nv (lwb (ones k) Nv))) l).testBit b = true ↔ z 1 = b ∨ z (h - 1) = b := fun b => by
    rw [ln_land, tb_land, Bool.and_eq_true, bit_sel, r0]
    constructor
    · rintro ⟨⟨-, c, -, -, hc, hb⟩, j, j0, jh, rfl⟩
      obtain ⟨p, rfl⟩ := (a0 c).mp hc
      rcases (H.adj 0 j p jh).mp hb with e | e
      · rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at e; subst e; exact Or.inl rfl
      · rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)] at e; subst e; exact Or.inr rfl
    · have p : 0 < h := by omega
      rintro (rfl | rfl)
      · exact ⟨⟨hl, z 0, (H.rng 0 p).1, (H.rng 0 p).2, (a0 _).mpr ⟨p, rfl⟩, (H.adj 0 1 p (by omega)).mpr (Or.inl (by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]))⟩, 1, by omega, by omega, rfl⟩
      · exact ⟨⟨hl, z 0, (H.rng 0 p).1, (H.rng 0 p).2, (a0 _).mpr ⟨p, rfl⟩, (H.adj 0 (h - 1) p (by omega)).mpr (Or.inr (by rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]))⟩, h - 1, by omega, by omega, rfl⟩
  have o1 : Ok k (Nat.land (sel (ones k) N (lwb (ones k) Nv)) (Nat.xor Nv (lwb (ones k) Nv))) := ok_landl (ok_sel _ _ _) _
  have o2 : Lo (Nat.land (sel (ones k) N (lwb (ones k) Nv)) (Nat.xor Nv (lwb (ones k) Nv))) := lo_landl (lo_sel _ (fun i => (hN i).2) _) _
  have a1 : ∀ b, (ln (lwb (ones k) (Nat.land (sel (ones k) N (lwb (ones k) Nv)) (Nat.xor Nv (lwb (ones k) Nv)))) l).testBit b = true ↔ 0 + 1 < h ∧ z (0 + 1) = b := fun b => by
    rw [bit_lwb o1 o2, n0]
    constructor
    · rintro ⟨q, r⟩
      refine ⟨by omega, ?_⟩
      rcases q with e | e
      · exact e
      · subst e
        rcases Nat.lt_or_ge (z 1) (z (h - 1)) with t | t
        · have := r _ t; rw [(n0 _).mpr (Or.inl rfl)] at this; exact Bool.noConfusion this
        · exact le_antisymm m1 t
    · rintro ⟨-, rfl⟩
      refine ⟨Or.inl rfl, fun c hc => Bool.eq_false_iff.mpr fun q => ?_⟩
      rcases (n0 _).mp q with e | e
      · subst e; exact absurd hc (lt_irrefl _)
      · subst e; exact absurd (lt_of_lt_of_le hc m1) (lt_irrefl _)
  have w0 : Wd k 0 0 := ⟨Nat.two_pow_pos _, fun l => by rw [ln_zero]; norm_num⟩
  refine walkL_at h1 h2 h3 h4 H hl 5 (i := 1) le_rfl (by omega) (wd_lett h1 h2 h3 h4 (by omega) w0) a1 (left_at H a1 r0) ?_
  rw [lett_at h1 h2 h3 h4 (by omega) w0 a0, ln_zero]
  show _ = letters _ h (0 + 1)
  rw [letters_succ]; rfl

theorem least_at (y : Nat → Nat) : ∀ h, 0 < h → ∃ r, r < h ∧ ∀ i, i < h → y r ≤ y i
  | 1, _ => ⟨0, by omega, fun i hi => by
      obtain rfl : i = 0 := by omega
      exact le_rfl⟩
  | h + 2, _ => by
    obtain ⟨r, hr, q⟩ := least_at y (h + 1) (by omega)
    rcases Nat.lt_or_ge (y (h + 1)) (y r) with t | t
    · exact ⟨h + 1, by omega, fun i hi => by
        rcases Nat.lt_or_ge i (h + 1) with s | s
        · exact t.le.trans (q i s)
        · obtain rfl : i = h + 1 := by omega
          exact le_rfl⟩
    · exact ⟨r, by omega, fun i hi => by
        rcases Nat.lt_or_ge i (h + 1) with s | s
        · exact q i s
        · obtain rfl : i = h + 1 := by omega
          exact t⟩

theorem walk_ok (hN : ∀ i, Ok k (N i) ∧ Lo (N i)) (h1 : Ok k l1) (h2 : Lo l1) (h3 : Ok k l0) (h4 : Lo l0) (h5 : Ok k Nv) (h6 : Lo Nv)
    {y : Nat → Nat} (hl : l < 2 ^ k) (H : Cyc l N Nv h y) :
    ∃ r s, r < h ∧ (s = 1 ∨ s = h - 1) ∧ ln (walk6 (ones k) N l1 l0 Nv) l = wordOf (fun i => letr (ln l1 l) (ln l0 l) (y ((r + s * i) % h))) h := by
  have hh := H.h4
  obtain ⟨r, hr, q⟩ := least_at y h (by omega)
  have m0 : ∀ s i, i < h → y ((r + s * 0) % h) ≤ y ((r + s * i) % h) := fun s i _ => by
    rw [Nat.mul_zero, Nat.add_zero, Nat.mod_eq_of_lt hr]; exact q _ (Nat.mod_lt _ (by omega))
  have e1 : (r + (h - 1) * (h - 1)) % h = (r + 1 * 1) % h := by
    have := H.h7; interval_cases h <;> omega
  have e2 : (r + (h - 1) * 1) % h = (r + 1 * (h - 1)) % h := by rw [Nat.mul_one, Nat.one_mul]
  rcases Nat.le_total (y ((r + 1 * 1) % h)) (y ((r + 1 * (h - 1)) % h)) with t | t
  · exact ⟨r, 1, hr, Or.inl rfl, walk_main hN h1 h2 h3 h4 h5 h6 hl (H.turn hr (Or.inl rfl)) (m0 1) t⟩
  · exact ⟨r, h - 1, hr, Or.inr rfl, walk_main hN h1 h2 h3 h4 h5 h6 hl (H.turn hr (Or.inr rfl)) (m0 _) (by show y _ ≤ y _; rw [e1, e2]; exact t)⟩
end
section
/-- all lanes below 14 bits -/
def W14 (k w : Nat) : Prop := Ok k w ∧ ∀ l, ln w l < 2 ^ 14

theorem fl_bit {k f : Nat} (h : Ok k f) (h' : ∀ l, ln f l ≤ 1) : fl (ones k) f = f := ln_ext fun l => by
  rw [ln_fl h (fun l => lt_of_le_of_lt (h' l) (by norm_num))]; have := h' l; split <;> omega

/-- the full lanes where the bit is 0 -/
theorem ln_no {k f : Nat} (h : Ok k f) (h' : ∀ l, ln f l ≤ 1) (l : Nat) :
    ln (nt (ones k) (Nat.mul 4294967295 f)) l = if l < 2 ^ k ∧ ln f l = 0 then 2 ^ 32 - 1 else 0 := by
  have h2 : Lo f := fun l => lt_of_le_of_lt (h' l) (by norm_num)
  have e : Nat.mul 4294967295 f = nz (ones k) f := by unfold nz; rw [fl_bit h h']
  have o : Ok k (nz (ones k) f) := ok_of_ln fun l hl => by rw [ln_nz h h2, ln_of_ok h hl]; rfl
  rw [e, ln_nt o, ln_nz h h2]
  by_cases a : l < 2 ^ k
  · by_cases b : ln f l = 0
    · rw [if_pos a, if_pos b, if_pos ⟨a, b⟩, Nat.sub_zero]
    · rw [if_pos a, if_neg b, if_neg (fun q => b q.2), Nat.sub_self]
  · rw [if_neg a, if_neg (fun q => a q.1)]

theorem mk_no {k f : Nat} (h : Ok k f) (h' : ∀ l, ln f l ≤ 1) : Mk (nt (ones k) (Nat.mul 4294967295 f)) := fun l => by
  rw [ln_no h h']; split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- the choice by a mask whose full lanes are known -/
theorem ln_mux_if {m : Nat} {p : Nat → Prop} [DecidablePred p] (h : ∀ l, ln m l = if p l then 2 ^ 32 - 1 else 0) (a b l : Nat) :
    ln (mux m a b) l = if p l then ln a l else ln b l := by
  rw [ln_mux (fun l => by rw [h]; split; exact Or.inr rfl; exact Or.inl rfl), h]
  by_cases c : p l
  · rw [if_pos c, if_pos c, if_neg (by norm_num)]
  · rw [if_neg c, if_neg c, if_pos rfl]

theorem ln_mux_no {k f : Nat} (h : Ok k f) (h' : ∀ l, ln f l ≤ 1) (a b l : Nat) :
    ln (mux (nt (ones k) (Nat.mul 4294967295 f)) a b) l = if l < 2 ^ k ∧ ln f l = 0 then ln a l else ln b l := ln_mux_if (p := fun l => l < 2 ^ k ∧ ln f l = 0) (ln_no h h') a b l

theorem and_low (x : Nat) : Nat.land (x <<< 2) 16380 = 4 * (x % 4096) := by
  have e : (x <<< 2) &&& (4095 <<< 2) = (x &&& 4095) <<< 2 := (Nat.shiftLeft_and_distrib).symm
  have f : x &&& 4095 = x % 4096 := Nat.and_two_pow_sub_one_eq_mod x 12
  rw [f, Nat.shiftLeft_eq (x % 4096)] at e
  rw [Nat.mul_comm 4]; exact e

theorem ln_turn {k f1 f0 w : Nat} (o1 : Ok k f1) (o0 : Ok k f0) (b1 : ∀ l, ln f1 l ≤ 1) (b0 : ∀ l, ln f0 l ≤ 1) (hw : W14 k w) (l : Nat) :
    ln (turn (ones k) (nt (ones k) (Nat.mul 4294967295 f0)) (nt (ones k) (Nat.mul 4294967295 f1)) w) l =
      Nat.lor (4 * (ln w l % 4096)) (ln w l / 4096 * 4 ^ (3 - (2 * ln f1 l + ln f0 l))) := by
  have t0 : ∀ l, ln (Nat.land (Nat.shiftRight w 12) (Nat.mul 3 (ones k))) l = ln w l / 4096 := fun l => by
    rw [ln_shr (by norm_num) (by omega)]
    by_cases a : l < 2 ^ k
    · rw [if_pos a]
      have e : (ln w l >>> 12) &&& 3 = (ln w l >>> 12) % 4 := Nat.and_two_pow_sub_one_eq_mod _ 2
      have q := hw.2 l
      show (ln w l >>> 12) &&& 3 = _
      rw [e, Nat.shiftRight_eq_div_pow]; omega
    · rw [if_neg a, ln_of_ok hw.1 (by omega)]
  have t1 : ∀ l, ln (mux (nt (ones k) (Nat.mul 4294967295 f0)) (Nat.shiftLeft (Nat.land (Nat.shiftRight w 12) (Nat.mul 3 (ones k))) 2) (Nat.land (Nat.shiftRight w 12) (Nat.mul 3 (ones k)))) l =
      ln w l / 4096 * 4 ^ (1 - ln f0 l) := fun l => by
    rw [ln_mux_no o0 b0, ln_shl (by omega) (fun l => by rw [t0]; have := hw.2 l; norm_num; omega), t0]
    have q := b0 l
    by_cases a : l < 2 ^ k
    · by_cases b : ln f0 l = 0
      · rw [if_pos ⟨a, b⟩, b, Nat.shiftLeft_eq]; rfl
      · rw [if_neg (fun q => b q.2), show ln f0 l = 1 by omega]; simp
    · rw [if_neg (fun q => a q.1), ln_of_ok hw.1 (by omega)]; simp
  unfold turn
  rw [ln_lor, ln_land, ln_const (by norm_num), ln_shl (i := 2) (by omega) (fun l => lt_trans (hw.2 l) (by norm_num)),
    ln_mux_no o1 b1, ln_shl (i := 4) (by omega) (fun l => by
      rw [t1]; have := hw.2 l
      have p : 4 ^ (1 - ln f0 l) ≤ 4 := (Nat.pow_le_pow_right (by norm_num) (by omega : 1 - ln f0 l ≤ 1))
      have : ln w l / 4096 * 4 ^ (1 - ln f0 l) ≤ 3 * 4 := Nat.mul_le_mul (by omega) p
      norm_num; omega), t1]
  have q1 := b1 l; have q0 := b0 l
  by_cases a : l < 2 ^ k
  · rw [if_pos a, and_low]
    by_cases b : ln f1 l = 0
    · rw [if_pos ⟨a, b⟩, b, Nat.shiftLeft_eq, Nat.mul_assoc, show 2 ^ 4 = 4 ^ 2 by norm_num, ← Nat.pow_add,
        show 1 - ln f0 l + 2 = 3 - (2 * 0 + ln f0 l) by omega]
    · rw [if_neg (fun q => b q.2), show ln f1 l = 1 by omega, show 1 - ln f0 l = 3 - (2 * 1 + ln f0 l) by omega]
  · rw [if_neg a, if_neg (fun q => a q.1), ln_of_ok hw.1 (by omega)]; simp

theorem w14_turn {k f1 f0 w : Nat} (o1 : Ok k f1) (o0 : Ok k f0) (b1 : ∀ l, ln f1 l ≤ 1) (b0 : ∀ l, ln f0 l ≤ 1) (hw : W14 k w) :
    W14 k (turn (ones k) (nt (ones k) (Nat.mul 4294967295 f0)) (nt (ones k) (Nat.mul 4294967295 f1)) w) := by
  constructor
  · refine ok_of_ln fun l hl => ?_
    rw [ln_turn o1 o0 b1 b0 hw, ln_of_ok hw.1 hl]; simp
  · intro l; rw [ln_turn o1 o0 b1 b0 hw]
    have q := hw.2 l
    refine Nat.or_lt_two_pow (by omega) ?_
    have p : 4 ^ (3 - (2 * ln f1 l + ln f0 l)) ≤ 64 := (Nat.pow_le_pow_right (by norm_num) (by omega : _ ≤ 3))
    have : ln w l / 4096 * 4 ^ (3 - (2 * ln f1 l + ln f0 l)) ≤ 3 * 64 := Nat.mul_le_mul (by omega) p
    omega

theorem wordOf_low (d : Nat → Nat) {h : Nat} (h4 : 4 ≤ h) (h7 : h ≤ 7) : wordOf d h % 4 ^ (7 - h) = 0 := by
  rw [wordOf_eq]; interval_cases h <;> simp <;> omega

/-- the word of a star turned by one letter -/
theorem turn_word {k f1 f0 w : Nat} (o1 : Ok k f1) (o0 : Ok k f0) (b1 : ∀ l, ln f1 l ≤ 1) (b0 : ∀ l, ln f0 l ≤ 1) (hw : W14 k w) {l : Nat}
    {d : Nat → Nat} (hd : ∀ i, d i ≤ 3) {h : Nat} (hh : h = 4 + 2 * ln f1 l + ln f0 l) (e : ln w l = wordOf d h) :
    ln (turn (ones k) (nt (ones k) (Nat.mul 4294967295 f0)) (nt (ones k) (Nat.mul 4294967295 f1)) w) l = wordOf (fun i => d ((i + 1) % h)) h := by
  have q1 := b1 l; have q0 := b0 l
  have h4 : 4 ≤ h := by omega
  have h7 : h ≤ 7 := by omega
  rw [ln_turn o1 o0 b1 b0 hw, e, show 3 - (2 * ln f1 l + ln f0 l) = 7 - h by omega, wordOf_turn hd h4 h7]
  have lt := wordOf_lt hd h
  have lo := wordOf_low d h4 h7
  generalize wordOf d h = x at lt lo
  have b : x / 4096 * 4 ^ (7 - h) < 2 ^ (2 * (7 - h) + 2) := by
    rw [Nat.pow_add, Nat.pow_mul]; norm_num; rw [Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by norm_num))
  have c : 4 * (x % 4096) = (4 * (x % 4096) / 2 ^ (2 * (7 - h) + 2)) <<< (2 * (7 - h) + 2) := by
    rw [Nat.shiftLeft_eq]; refine (Nat.div_mul_cancel ?_).symm
    interval_cases h <;> simp at lo ⊢ <;> omega
  conv_lhs => rw [c]
  rw [lor_add b]; conv_rhs => rw [c, Nat.shiftLeft_eq]

theorem ln_minl {k a b : Nat} (ha : W14 k a) (hb : W14 k b) (l : Nat) : ln (minl (ones k) a b) l = min (ln a l) (ln b l) := by
  have s1 : ∀ l, ln (Nat.lor a (Nat.mul 2147483648 (ones k))) l = if l < 2 ^ k then 2 ^ 31 + ln a l else 0 := fun l => by
    rw [ln_lor, ln_const (by norm_num)]
    split
    · have e : (1 <<< 31) ||| ln a l = 1 * 2 ^ 31 + ln a l := lor_add (lt_trans (ha.2 l) (by norm_num))
      show ln a l ||| 2147483648 = _
      rw [Nat.or_comm]; rw [Nat.one_mul] at e; exact e
    · rw [ln_of_ok ha.1 (by omega)]; rfl
  have s2 : ∀ l, ln (Nat.sub (Nat.lor a (Nat.mul 2147483648 (ones k))) b) l = (if l < 2 ^ k then 2 ^ 31 + ln a l else 0) - ln b l := fun l => by
    rw [ln_sub, s1]
    intro l; rw [s1]; have := hb.2 l; split
    · omega
    · rw [ln_of_ok hb.1 (by omega)]
  have s3 : ∀ l, ln (sp (ones k) 31 (Nat.sub (Nat.lor a (Nat.mul 2147483648 (ones k))) b)) l = if l < 2 ^ k ∧ ln b l ≤ ln a l then 2 ^ 32 - 1 else 0 := fun l => by
    rw [ln_sp _ _ _ _ (by omega), s2]
    refine if_congr (and_congr_right fun h => ?_) rfl rfl
    have := ha.2 l; have := hb.2 l
    rw [if_pos h]
    by_cases c : ln b l ≤ ln a l
    · rw [show 2 ^ 31 + ln a l - ln b l = 2 ^ 31 + (ln a l - ln b l) by omega, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]
      simp [c]
    · rw [Nat.testBit_lt_two_pow (by omega)]; simp [c]
  unfold minl
  rw [ln_mux_if (p := fun l => l < 2 ^ k ∧ ln b l ≤ ln a l) s3]
  by_cases h : l < 2 ^ k
  · by_cases c : ln b l ≤ ln a l
    · rw [if_pos ⟨h, c⟩, min_eq_right c]
    · rw [if_neg (fun q => c q.2), min_eq_left (by omega)]
  · rw [if_neg (fun q => h q.1), ln_of_ok ha.1 (by omega), ln_of_ok hb.1 (by omega)]; rfl

theorem w14_minl {k a b : Nat} (ha : W14 k a) (hb : W14 k b) : W14 k (minl (ones k) a b) :=
  ⟨ok_of_ln fun l hl => by rw [ln_minl ha hb, ln_of_ok ha.1 hl, Nat.zero_min], fun l => by rw [ln_minl ha hb]; exact lt_of_le_of_lt (min_le_left _ _) (ha.2 l)⟩

theorem canL_ok {k f1 f0 : Nat} (o1 : Ok k f1) (o0 : Ok k f0) (b1 : ∀ l, ln f1 l ≤ 1) (b0 : ∀ l, ln f0 l ≤ 1) {l : Nat} (P : Nat → Prop)
    (hP : ∀ w, W14 k w → P (ln w l) → P (ln (turn (ones k) (nt (ones k) (Nat.mul 4294967295 f0)) (nt (ones k) (Nat.mul 4294967295 f1)) w) l)) :
    ∀ (n : Nat) {w m : Nat}, W14 k w → W14 k m → P (ln w l) → P (ln m l) →
      W14 k (canL (ones k) (nt (ones k) (Nat.mul 4294967295 f0)) (nt (ones k) (Nat.mul 4294967295 f1)) n w m) ∧
        P (ln (canL (ones k) (nt (ones k) (Nat.mul 4294967295 f0)) (nt (ones k) (Nat.mul 4294967295 f1)) n w m) l)
  | 0, _, _, _, hm, _, pm => ⟨hm, pm⟩
  | n + 1, w, m, hw, hm, pw, pm => by
    have a := w14_turn o1 o0 b1 b0 hw
    have p := hP w hw pw
    refine canL_ok o1 o0 b1 b0 P hP n a (w14_minl hm a) p ?_
    rw [ln_minl hm a]
    rcases min_choice (ln m l) (ln (turn (ones k) (nt (ones k) (Nat.mul 4294967295 f0)) (nt (ones k) (Nat.mul 4294967295 f1)) w) l) with e | e <;> rw [e]
    · exact pm
    · exact p

/-- the degree and the word in one lane -/
theorem ln_head {k f1 f0 c : Nat} (b1 : ∀ l, ln f1 l ≤ 1) (b0 : ∀ l, ln f0 l ≤ 1) (hc : W14 k c) {l : Nat} (hl : l < 2 ^ k) :
    ln (Nat.xor (ones k) (Nat.lor (Nat.lor (Nat.shiftLeft f1 15) (Nat.shiftLeft f0 14)) c)) l = Nat.xor 1 ((2 * ln f1 l + ln f0 l) * 2 ^ 14 + ln c l) := by
  have e : Nat.lor (ln f1 l <<< 15) (ln f0 l <<< 14) = (2 * ln f1 l + ln f0 l) <<< 14 := by
    rw [lor_add (by rw [Nat.shiftLeft_eq]; have := b0 l; omega), Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega
  rw [ln_xor, ln_ones, if_pos hl, ln_lor, ln_lor, ln_shl (by omega) (fun l => lt_of_le_of_lt (b1 l) (by norm_num)), ln_shl (by omega) (fun l => lt_of_le_of_lt (b0 l) (by norm_num)),
    e, lor_add (hc.2 l)]
end
section
variable {k : Nat} {N : Nat → Nat} {l1 l0 Nv f1 f0 l h : Nat}

theorem w14_walk6 (N : Nat → Nat) (Nv : Nat) (h1 : Ok k l1) (h2 : Lo l1) (h3 : Ok k l0) (h4 : Lo l0) : W14 k (walk6 (ones k) N l1 l0 Nv) :=
  ⟨(wd_walk6 N Nv h1 h2 h3 h4).1, fun l => lt_of_lt_of_le ((wd_walk6 N Nv h1 h2 h3 h4).2 l) (by norm_num)⟩

theorem step_next (r s i h : Nat) : (r + s * ((i + 1) % h)) % h = ((r + s) % h + s * i) % h := by
  rw [Nat.add_mod r, Nat.mul_mod s ((i + 1) % h), Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, Nat.mod_add_mod, Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm s]

theorem key_ok (hN : ∀ i, Ok k (N i) ∧ Lo (N i)) (h1 : Ok k l1) (h2 : Lo l1) (h3 : Ok k l0) (h4 : Lo l0) (h5 : Ok k Nv) (h6 : Lo Nv)
    (hf1 : ∀ l, ln f1 l ≤ 1) (hf0 : ∀ l, ln f0 l ≤ 1) (ho1 : Ok k f1) (ho0 : Ok k f0)
    {y : Nat → Nat} (hl : l < 2 ^ k) (H : Cyc l N Nv h y) (hh : h = 4 + 2 * ln f1 l + ln f0 l) :
    ∃ r s, r < h ∧ (s = 1 ∨ s = h - 1) ∧
      ln (keyW (ones k) N l1 l0 Nv f1 f0) l = Nat.xor 1 ((h - 4) * 2 ^ 14 + wordOf (fun i => letr (ln l1 l) (ln l0 l) (y ((r + s * i) % h))) h) := by
  have w := w14_walk6 N Nv h1 h2 h3 h4
  obtain ⟨c, r, s, hr, hs, e⟩ := canL_ok ho1 ho0 hf1 hf0 (l := l)
    (fun x => ∃ r s, r < h ∧ (s = 1 ∨ s = h - 1) ∧ x = wordOf (fun i => letr (ln l1 l) (ln l0 l) (y ((r + s * i) % h))) h)
    (by
      rintro w hw ⟨r, s, hr, hs, e⟩
      refine ⟨(r + s) % h, s, Nat.mod_lt _ (by omega), hs, ?_⟩
      rw [turn_word ho1 ho0 hf1 hf0 hw (d := fun i => letr (ln l1 l) (ln l0 l) (y ((r + s * i) % h))) (fun i => letr_le _ _ _) hh e]
      simp only [step_next])
    6 w w (walk_ok hN h1 h2 h3 h4 h5 h6 hl H) (walk_ok hN h1 h2 h3 h4 h5 h6 hl H)
  refine ⟨r, s, hr, hs, ?_⟩
  unfold keyW
  rw [ln_head hf1 hf0 c hl, e, show h - 4 = 2 * ln f1 l + ln f0 l by omega]

/-- in every lane, also without a star, the key fits (for the other lanes of the look-up) -/
theorem key_lt (_hN : ∀ i, Ok k (N i) ∧ Lo (N i)) (h1 : Ok k l1) (h2 : Lo l1) (h3 : Ok k l0) (h4 : Lo l0) (_h5 : Ok k Nv) (_h6 : Lo Nv)
    (hf1 : ∀ l, ln f1 l ≤ 1) (hf0 : ∀ l, ln f0 l ≤ 1) (ho1 : Ok k f1) (ho0 : Ok k f0) :
    Ok k (keyW (ones k) N l1 l0 Nv f1 f0) ∧ ∀ l, ln (keyW (ones k) N l1 l0 Nv f1 f0) l < 2 ^ 16 := by
  have w := w14_walk6 N Nv h1 h2 h3 h4
  have c := (canL_ok ho1 ho0 hf1 hf0 (l := 0) (fun _ => True) (fun _ _ _ => trivial) 6 w w trivial trivial).1
  have o : Ok k (keyW (ones k) N l1 l0 Nv f1 f0) := by
    refine ok_of_ln fun l hl => ?_
    unfold keyW
    rw [ln_xor, ln_ones, if_neg (by omega), ln_lor, ln_lor, ln_shl (by omega) (fun l => lt_of_le_of_lt (hf1 l) (by norm_num)), ln_shl (by omega) (fun l => lt_of_le_of_lt (hf0 l) (by norm_num)),
      ln_of_ok ho1 hl, ln_of_ok ho0 hl, ln_of_ok c.1 hl]; rfl
  refine ⟨o, fun l => ?_⟩
  by_cases hl : l < 2 ^ k
  · unfold keyW
    rw [ln_head hf1 hf0 c hl]
    refine Nat.xor_lt_two_pow (by norm_num) ?_
    have := hf1 l; have := hf0 l; have := c.2 l; omega
  · rw [ln_of_ok o (by omega)]; norm_num

/-- the key is not zero in a lane with a star -/
theorem keyW_ne (hN : ∀ i, Ok k (N i) ∧ Lo (N i)) (h1 : Ok k l1) (h2 : Lo l1) (h3 : Ok k l0) (h4 : Lo l0) (h5 : Ok k Nv) (h6 : Lo Nv)
    (hf1 : ∀ l, ln f1 l ≤ 1) (hf0 : ∀ l, ln f0 l ≤ 1) (ho1 : Ok k f1) (ho0 : Ok k f0)
    {y : Nat → Nat} (hl : l < 2 ^ k) (H : Cyc l N Nv h y) (hh : h = 4 + 2 * ln f1 l + ln f0 l) : ln (keyW (ones k) N l1 l0 Nv f1 f0) l ≠ 0 := by
  obtain ⟨r, s, -, -, e⟩ := key_ok hN h1 h2 h3 h4 h5 h6 hf1 hf0 ho1 ho0 hl H hh
  rw [e]; intro q
  have a : (h - 4) * 2 ^ 14 + wordOf (fun i => letr (ln l1 l) (ln l0 l) (y ((r + s * i) % h))) h = 1 := (Nat.xor_eq_zero_iff.mp q).symm
  have h7 : h < 7 := by omega
  have b := wordOf_low (fun i => letr (ln l1 l) (ln l0 l) (y ((r + s * i) % h))) H.h4 H.h7
  have : wordOf (fun i => letr (ln l1 l) (ln l0 l) (y ((r + s * i) % h))) h % 4 = 0 := by
    have d : 4 ∣ 4 ^ (7 - h) := dvd_pow_self 4 (by omega)
    exact Nat.mod_eq_zero_of_dvd (d.trans (Nat.dvd_of_mod_eq_zero b))
  omega
end
end T25.Lane
