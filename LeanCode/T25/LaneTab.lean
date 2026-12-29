import T25.LaneTabK
import T25.LaneE2
import T25.LaneF1
import T25.GenWRoot
/-! The price table of the lanes is a formula in the tables of the class (`gOf`), the kernel check `entK` gives `TabOk`, and the values are at most half of the
slacks of `GenW.Slk`. -/
noncomputable section
namespace T25.Lane
open T25.Hull27 T25.Hull27.Atlas T25.Gen Finset
open T25.GenW (tabVal4 pk tabVal4_lt ent4_eq ent4)

/-- half of the smaller value for the word and the reversed word -/
def hfT (t : Tr) (j : Nat) (w : List Nat) : Nat := min (tabVal4 t 3 w.length (wnum w) j) (tabVal4 t 3 w.length (wnum w.reverse) j) / 2
/-- the two words of the table for a key -/
def gOf (W : GenW.Cls) (x : Nat) : Nat × Nat :=
  (x + 65536 * (if (keyDeg x).count 7 = 0 then hfT W.t2 0 (keyDeg x) else hfT W.t1 0 (keyDeg x)), hfT W.t2 1 (keyDeg x) + 65536 * hfT W.t2 2 (keyDeg x))

theorem hfT_lt (t : Tr) (j : Nat) (w : List Nat) : hfT t j w < 32768 := by
  have a := tabVal4_lt t 3 w.length (wnum w) j
  have b := min_le_left (tabVal4 t 3 w.length (wnum w) j) (tabVal4 t 3 w.length (wnum w.reverse) j)
  unfold hfT; omega

/-! ## the loop over the letters -/
def lst : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, y => lst n (y / 4) ++ [y % 4 + 4]

theorem lst_eq : ∀ n y, lst n y = (List.range n).map fun i => 4 + y / 4 ^ (n - 1 - i) % 4
  | 0, _ => rfl
  | n + 1, y => by
    rw [lst, lst_eq n, List.range_succ, List.map_append, List.map_singleton]
    congr 1
    · refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.mp hi
      rw [Nat.div_div_eq_div_mul, ← pow_succ', show n - 1 - i + 1 = n + 1 - 1 - i by omega]
    · rw [show n + 1 - 1 - n = 0 by omega, pow_zero, Nat.div_one, add_comm]

theorem dgs_ok (K : Nat → Nat → Nat → Bool) : ∀ n y (s : List Nat), dgs K n y (wnum s) (5 ^ s.length) (wnum s.reverse) (s.count 7) =
    K (wnum (lst n y ++ s)) (wnum (lst n y ++ s).reverse) ((lst n y ++ s).count 7)
  | 0, _, _ => rfl
  | n + 1, y, s => by
    have l3 : Nat.land y 3 = y % 4 := Nat.and_two_pow_sub_one_eq_mod y 2
    have r2 : Nat.shiftRight y 2 = y / 4 := Nat.shiftRight_eq_div_pow y 2
    have m := Nat.mod_lt y (show 0 < 4 by norm_num)
    have ih := dgs_ok K n (y / 4) ((y % 4 + 4) :: s)
    have e1 : Nat.add (wnum s) (Nat.mul (Nat.add (y % 4) 1) (5 ^ s.length)) = wnum ((y % 4 + 4) :: s) := by
      rw [wnum_cons, show y % 4 + 4 - 3 = y % 4 + 1 by omega]; exact Nat.add_comm _ _
    have e2 : Nat.mul 5 (5 ^ s.length) = 5 ^ ((y % 4 + 4) :: s).length := by rw [List.length_cons, pow_succ']; rfl
    have e3 : Nat.add (Nat.mul 5 (wnum s.reverse)) (Nat.add (y % 4) 1) = wnum ((y % 4 + 4) :: s).reverse := by
      rw [List.reverse_cons, wnum_append, show wnum [y % 4 + 4] = y % 4 + 1 by simp [wnum], List.length_singleton, pow_one, Nat.mul_comm (wnum _)]; rfl
    have e4 : Nat.add (s.count 7) (Nat.land (y % 4) (Nat.shiftRight (y % 4) 1)) = ((y % 4 + 4) :: s).count 7 := by
      rw [List.count_cons]
      generalize y % 4 = d at m
      interval_cases d <;> rfl
    show force _ _ = _
    simp only [force_eq]
    rw [l3, r2, e1, e2, e3, e4, lst, List.append_assoc]
    exact ih

/-- the letters of a key -/
theorem lst_key {x : Nat} (hx : x < 65536) : lst (keyLen x) ((Nat.xor 1 x) % 2 ^ 14 / 4 ^ (3 - (Nat.xor 1 x) / 2 ^ 14)) = keyDeg x := by
  have hz : Nat.xor 1 x < 2 ^ 16 := Nat.xor_lt_two_pow (by norm_num) (by omega)
  rw [lst_eq]; unfold keyDeg
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  unfold keyLen at hi ⊢
  generalize Nat.xor 1 x = z at hz hi ⊢
  have h3 : z / 2 ^ 14 ≤ 3 := by omega
  rw [Nat.div_div_eq_div_mul, ← pow_add, show 3 - z / 2 ^ 14 + (4 + z / 2 ^ 14 - 1 - i) = 6 - i by omega,
    show 2 ^ 14 = 4 ^ (6 - i) * 4 ^ (i + 1) by rw [← pow_add, show 6 - i + (i + 1) = 7 by omega]; norm_num, Nat.mod_mul_right_div_self,
    Nat.mod_mod_of_dvd _ (dvd_pow_self 4 (by omega))]

theorem keyLen_le {x : Nat} (hx : x < 65536) : keyLen x ≤ 7 := by
  have hz : Nat.xor 1 x < 2 ^ 16 := Nat.xor_lt_two_pow (by norm_num) (by omega)
  unfold keyLen; omega
theorem keyDeg_len (x : Nat) : (keyDeg x).length = keyLen x := by simp [keyDeg]

/-! ## one entry -/
theorem entL_ok (t : Tr) {h : Nat} (h4 : 4 ≤ h) (h7 : h ≤ 7) (i : Nat) (f : Nat → Bool) :
    entL t (192 + 8 * h) (Nat.mul 8 i) f = f (pk fun j => tabVal4 t 3 h i j) := by
  rw [← ent4_eq t h4 h7 i]; unfold entL; simp only [force_eq]; rfl

theorem mn_eq (a b : Nat) : mn a b = min a b := by
  unfold mn
  rcases Nat.le_total a b with h | h
  · rw [show Nat.ble a b = true from Nat.ble_eq.mpr h, min_eq_left h]
  · rcases Nat.lt_or_ge b a with h' | h'
    · rw [show Nat.ble a b = false from by rw [Bool.eq_false_iff]; exact fun q => absurd (Nat.ble_eq.mp q) (by omega), min_eq_right h]
    · rw [show Nat.ble a b = true from Nat.ble_eq.mpr h', min_eq_left h']; 

theorem hf_ok {f g : Nat → Nat} (hf' : ∀ j < 4, f j < 65536) (hg : ∀ j < 4, g j < 65536) {j : Nat} (hj : j < 4) : hf j (pk f) (pk g) = min (f j) (g j) / 2 := by
  have e : ∀ {f : Nat → Nat}, (∀ j < 4, f j < 65536) → Nat.land (Nat.shiftRight (pk f) (Nat.mul 32 j)) 65535 = f j := fun {f} h => by
    have := GenW.lane_pk h hj
    rw [Gen.lane, show 16 * (2 * j) = 32 * j by ring] at this
    rw [land65535, show Nat.shiftRight (pk f) (Nat.mul 32 j) = pk f / 2 ^ (32 * j) from Nat.shiftRight_eq_div_pow _ _]; exact this
  unfold hf; rw [e hf', e hg, mn_eq]; exact Nat.shiftRight_eq_div_pow _ 1

theorem leaf_ok {W : GenW.Cls} {a b : Nat} (h : leaf W a b = true) (h0 : a % 65536 ≠ 0) : (a, b) = gOf W (a % 65536) := by
  have hx := Nat.mod_lt a (show 0 < 65536 by norm_num)
  have l16 : Nat.land a 65535 = a % 65536 := land65535 a
  unfold leaf at h
  simp only [force_eq, l16] at h
  generalize a % 65536 = x at *
  rw [show Nat.beq x 0 = false from by rw [Bool.eq_false_iff]; exact fun q => h0 (Nat.eq_of_beq_eq_true q)] at h
  have hz : Nat.xor 1 x < 2 ^ 16 := Nat.xor_lt_two_pow (by norm_num) (by omega)
  have e1 : Nat.shiftRight (Nat.xor 1 x) 14 = Nat.xor 1 x / 2 ^ 14 := Nat.shiftRight_eq_div_pow _ _
  have e2 : Nat.shiftRight (Nat.land (Nat.xor 1 x) 16383) (Nat.mul 2 (Nat.sub 3 (Nat.xor 1 x / 2 ^ 14))) = (Nat.xor 1 x) % 2 ^ 14 / 4 ^ (3 - (Nat.xor 1 x) / 2 ^ 14) := by
    rw [show Nat.land (Nat.xor 1 x) 16383 = Nat.xor 1 x % 2 ^ 14 from Nat.and_two_pow_sub_one_eq_mod _ 14, show 4 ^ (3 - Nat.xor 1 x / 2 ^ 14) = 2 ^ (2 * (3 - Nat.xor 1 x / 2 ^ 14)) by rw [pow_mul]; norm_num]
    exact Nat.shiftRight_eq_div_pow _ _
  have e3 : Nat.add 224 (Nat.mul 8 (Nat.xor 1 x / 2 ^ 14)) = 192 + 8 * keyLen x := by unfold keyLen; show 224 + 8 * _ = _; ring
  have k4 : 4 ≤ keyLen x := by unfold keyLen; omega
  have k7 := keyLen_le hx
  simp only [e1] at h
  rw [e2, e3, show Nat.add 4 (Nat.xor 1 x / 2 ^ 14) = keyLen x from rfl] at h
  have D := dgs_ok (fun Q R c => entL W.t2 (192 + 8 * keyLen x) (Nat.mul 8 Q) fun e => entL W.t2 (192 + 8 * keyLen x) (Nat.mul 8 R) fun e' =>
        and (Nat.beq b (Nat.add (hf 1 e e') (Nat.shiftLeft (hf 2 e e') 16)))
          (Bool.rec (motive := fun _ => Bool) (entL W.t1 (192 + 8 * keyLen x) (Nat.mul 8 Q) fun e => entL W.t1 (192 + 8 * keyLen x) (Nat.mul 8 R) fun e' => Nat.beq a (Nat.add x (Nat.shiftLeft (hf 0 e e') 16)))
            (Nat.beq a (Nat.add x (Nat.shiftLeft (hf 0 e e') 16))) (Nat.beq c 0))) (keyLen x) ((Nat.xor 1 x) % 2 ^ 14 / 4 ^ (3 - (Nat.xor 1 x) / 2 ^ 14)) []
  rw [List.append_nil, lst_key hx] at D
  have h : _ = true := D.symm.trans h
  simp only [entL_ok _ k4 k7] at h
  have lt : ∀ t i, ∀ j < 4, tabVal4 t 3 (keyLen x) i j < 65536 := fun t i j _ => tabVal4_lt _ _ _ _ _
  rw [hf_ok (lt _ _) (lt _ _) (by norm_num), hf_ok (lt _ _) (lt _ _) (by norm_num), hf_ok (lt _ _) (lt _ _) (by norm_num), hf_ok (lt _ _) (lt _ _) (by norm_num)] at h
  obtain ⟨hb, ha⟩ := and_iff.mp h
  have sh : ∀ u v, Nat.add u (Nat.shiftLeft v 16) = u + 65536 * v := fun u v => by
    show u + v <<< 16 = _; rw [Nat.shiftLeft_eq, Nat.mul_comm v]
  have hb := Nat.eq_of_beq_eq_true hb
  rw [sh] at hb
  unfold gOf hfT
  rw [keyDeg_len]
  refine Prod.ext ?_ hb
  show a = _
  by_cases c : (keyDeg x).count 7 = 0
  · rw [c, show Nat.beq 0 0 = true from rfl] at ha
    have ha := Nat.eq_of_beq_eq_true ha
    rw [sh] at ha; rw [if_pos c]; exact ha
  · rw [show Nat.beq ((keyDeg x).count 7) 0 = false from by rw [Bool.eq_false_iff]; exact fun q => c (Nat.eq_of_beq_eq_true q)] at ha
    have ha := Nat.eq_of_beq_eq_true ha
    rw [sh] at ha; rw [if_neg c]; exact ha

/-! ## all lanes -/
theorem spl_ok {f : Nat → Nat → Bool} : ∀ (k : Nat) {X Y : Nat}, Ok k X → Ok k Y → spl f k X Y = true → ∀ c < 2 ^ k, f (ln X c) (ln Y c) = true
  | 0, X, Y, hX, hY, h, c, hc => by
    obtain rfl : c = 0 := by simpa using hc
    have e : ∀ {X}, Ok 0 X → ln X 0 = X := fun {X} h => by
      unfold ln; rw [Nat.mul_zero, Nat.shiftRight_zero]; exact Nat.mod_eq_of_lt (by unfold Ok at h; simpa using h)
    rw [e hX, e hY]; exact h
  | k + 1, X, Y, hX, hY, h, c, hc => by
    have h : force _ _ = true := h
    simp only [force_eq] at h
    have m : Nat.shiftLeft 32 k = 32 * 2 ^ k := Nat.shiftLeft_eq _ _
    have M : ∀ X, Nat.land X (Nat.sub (Nat.shiftLeft 1 (32 * 2 ^ k)) 1) = X % 2 ^ (32 * 2 ^ k) := fun X => by
      rw [show Nat.shiftLeft 1 (32 * 2 ^ k) = 2 ^ (32 * 2 ^ k) by show 1 <<< _ = _; rw [Nat.shiftLeft_eq, one_mul]]; exact Nat.and_two_pow_sub_one_eq_mod X _
    rw [m, M, M] at h
    obtain ⟨h1, h2⟩ := and_iff.mp h
    have p : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
    have lo : ∀ (X c : Nat), c < 2 ^ k → ln (X % 2 ^ (32 * 2 ^ k)) c = ln X c := fun X c hc => by
      refine Nat.eq_of_testBit_eq fun b => ?_
      rw [bit_ln, bit_ln, Nat.testBit_mod_two_pow]
      by_cases hb : b < 32
      · rw [show decide (32 * c + b < 32 * 2 ^ k) = true from decide_eq_true (by omega), Bool.true_and]
      · rw [decide_eq_false hb, Bool.false_and, Bool.false_and]
    have hi : ∀ (X c : Nat), ln (Nat.shiftRight X (32 * 2 ^ k)) c = ln X (c + 2 ^ k) := fun X c => ln_down X (2 ^ k) c
    rcases Nat.lt_or_ge c (2 ^ k) with q | q
    · have := spl_ok k (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.mod_lt _ (Nat.two_pow_pos _)) h1 c q
      rwa [lo _ _ q, lo _ _ q] at this
    · have o : ∀ {X}, Ok (k + 1) X → Ok k (Nat.shiftRight X (32 * 2 ^ k)) := fun {X} h => ok_of_ln fun l hl => by rw [hi]; exact ln_of_ok h (by omega)
      have := spl_ok k (o hX) (o hY) h2 (c - 2 ^ k) (by omega)
      rwa [hi, hi, Nat.sub_add_cancel q] at this

theorem entK_ok {W : GenW.Cls} {k : Nat} {e : Nat × Nat} (h : entK W k e = true) :
    Ok k e.1 ∧ Ok k e.2 ∧ ∀ c, c < 2 ^ k → ln e.1 c % 2 ^ 16 ≠ 0 → (ln e.1 c, ln e.2 c) = gOf W (ln e.1 c % 2 ^ 16) := by
  unfold entK at h
  simp only [force_eq] at h
  obtain ⟨h1, h⟩ := and_iff.mp h
  obtain ⟨h2, h⟩ := and_iff.mp h
  have o : ∀ {X}, Nat.beq (Nat.shiftRight X (Nat.shiftLeft 32 k)) 0 = true → Ok k X := fun {X} h => by
    have h : X >>> (Nat.shiftLeft 32 k) = 0 := Nat.eq_of_beq_eq_true h
    rw [show Nat.shiftLeft 32 k = 32 * 2 ^ k from Nat.shiftLeft_eq _ _, Nat.shiftRight_eq_div_pow] at h
    exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp h
  exact ⟨o h1, o h2, fun c hc h0 => leaf_ok (spl_ok k (o h1) (o h2) h c hc) h0⟩

/-- **the table of the lanes is the formula** -/
theorem tab_ok {W : GenW.Cls} {k : Nat} {C : Tab} (h : ∀ e ∈ C.e, entK W k e = true) : TabOk k C (gOf W) := fun e he => entK_ok (h e he)
end T25.Lane
