import T25.LaneFit
import T25.LaneE1b
/-! `settle`: the forced degrees of the lanes without choices, first the words of one lane. -/
namespace T25.Lane
/-! ## numbers with four bytes -/
theorem and_top (Q : Nat) (h : Q < 2 ^ 32) : Q &&& 2155905152 = 0 ↔ Q % 256 < 128 ∧ Q / 256 % 256 < 128 ∧ Q / 65536 % 256 < 128 ∧ Q / 16777216 < 128 := by
  have e : (2155905152 : Nat) = 2 ^ 7 ||| (2 ^ 15 ||| (2 ^ 23 ||| 2 ^ 31)) := by decide
  rw [e, Nat.and_or_distrib_left, Nat.and_or_distrib_left, Nat.and_or_distrib_left, Nat.or_eq_zero_iff, Nat.or_eq_zero_iff, Nat.or_eq_zero_iff,
    Nat.and_two_pow, Nat.and_two_pow, Nat.and_two_pow, Nat.and_two_pow]
  have t : ∀ i, (Q.testBit i).toNat * 2 ^ i = 0 ↔ Q / 2 ^ i % 2 = 0 := fun i => by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (Q / 2 ^ i) with q | q <;> simp [q]
  rw [t, t, t, t]; omega
/-- a sum without a carry -/
theorem add_or {x y : Nat} (h : x &&& y = 0) : x + y = x ||| y := by
  have b : ∀ i, ¬ (x.testBit i = true ∧ y.testBit i = true) := fun i q => by
    have := congrArg (fun z => z.testBit i) h
    rw [Nat.testBit_and, q.1, q.2, Nat.zero_testBit] at this; cases this
  have f : ∀ (z i : Nat), fd 1 z i = (z.testBit i).toNat := fun z i => by
    unfold fd; rw [Nat.one_mul, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (z / 2 ^ i) with q | q <;> simp [q]
  apply fd_ext (w := 1) (by decide)
  intro i
  rw [fd_add (w := 1) (fun i => ?_), f, f, f, Nat.testBit_or]
  · have := b i
    cases h1 : x.testBit i <;> cases h2 : y.testBit i <;> simp_all
  · rw [f, f]; have := b i
    cases h1 : x.testBit i <;> cases h2 : y.testBit i <;> simp_all
theorem top_add {Q : Nat} (h : Q &&& 2155905152 = 0) : Q + 2155905152 = Q ||| 2155905152 := add_or h
theorem top_and {Q : Nat} (h : Q &&& 2155905152 = 0) : (Q + 2155905152) &&& 2155905152 = 2155905152 := by
  rw [top_add h, Nat.and_or_distrib_right, h, Nat.zero_or, Nat.and_self]
theorem top_xor {Q : Nat} (h : Q &&& 2155905152 = 0) : (Q + 2155905152) ^^^ 2155905152 = Q := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [top_add h, Nat.testBit_xor, Nat.testBit_or]
  have := congrArg (fun z => z.testBit i) h
  rw [Nat.testBit_and, Nat.zero_testBit] at this
  cases h1 : Q.testBit i <;> cases h2 : Nat.testBit 2155905152 i <;> simp_all
/-- the byte `h` plus 127 reaches the bit `8 h + 7` iff it is not 0 -/
theorem byte_pos {Q : Nat} (hQ : Q < 2 ^ 32) (h0 : Q &&& 2155905152 = 0) {h : Nat} (hh : h < 4) : (Q + 2139062143).testBit (8 * h + 7) = decide (1 ≤ Q / 2 ^ (8 * h) % 256) := by
  have := (and_top Q hQ).1 h0
  have c : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
  rw [Nat.testBit_eq_decide_div_mod_eq]
  apply decide_eq_decide.2
  rcases c with rfl | rfl | rfl | rfl <;> (norm_num; omega)
theorem bytes_or {a b c d : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256) : (a ||| b <<< 8) ||| (c <<< 16 ||| d <<< 24) = a + 256 * b + 65536 * c + 16777216 * d := by
  have h1 : b <<< 8 ||| a = b <<< 8 + a := (Nat.shiftLeft_add_eq_or_of_lt (by omega) b).symm
  have h2 : (d <<< 8 ||| c) <<< 16 = c <<< 16 ||| d <<< 24 := by
    rw [Nat.shiftLeft_or_distrib, ← Nat.shiftLeft_add, Nat.or_comm]
  have h3 : d <<< 8 ||| c = d <<< 8 + c := (Nat.shiftLeft_add_eq_or_of_lt (by omega) d).symm
  rw [← h2, Nat.or_comm, Nat.or_comm a, h1, h3, ← Nat.shiftLeft_add_eq_or_of_lt (by rw [Nat.shiftLeft_eq]; omega)]
  simp only [Nat.shiftLeft_eq]; omega

/-! ## the words -/
def seF (O : Nat) (s : PL) : Nat := nt O (nz O s.x)
def seU (s : PL) : Nat := dif s.o1 s.l2
def seC (s : PL) : Nat := dif (dif s.u s.l2) s.o1
def seP (O : Nat) (s : PL) (h : Nat) : Nat := qp O (Nat.add s.qq (Nat.mul 2139062143 O)) h
def seO4 (O : Nat) (s : PL) : Nat := dif (Nat.land (seU s) (seP O s 0)) (Nat.land s.k2 (Nat.lor s.k1 s.k0))
def seO5 (O : Nat) (s : PL) : Nat := dif (Nat.land (seU s) (seP O s 1)) (Nat.land s.k2 s.k1)
def seO6 (O : Nat) (s : PL) : Nat := dif (Nat.land (seU s) (seP O s 2)) (Nat.land (Nat.land s.k2 s.k1) s.k0)
def seO7 (O : Nat) (s : PL) : Nat := Nat.land (seU s) (seP O s 3)
def se4 (O : Nat) (s : PL) : Nat := Nat.land (seF O s) (Nat.lor (dif (seO4 O s) (Nat.lor (seO5 O s) (Nat.lor (seO6 O s) (seO7 O s)))) (dif (Nat.land (seC s) s.k2) (Nat.lor s.k1 s.k0)))
def se5 (O : Nat) (s : PL) : Nat := Nat.land (seF O s) (Nat.lor (dif (seO5 O s) (Nat.lor (seO4 O s) (Nat.lor (seO6 O s) (seO7 O s)))) (dif (Nat.land (seC s) (Nat.land s.k2 (Nat.lor s.k1 s.k0))) s.k1))
def se6 (O : Nat) (s : PL) : Nat := Nat.land (seF O s) (Nat.lor (dif (seO6 O s) (Nat.lor (seO4 O s) (Nat.lor (seO5 O s) (seO7 O s)))) (dif (Nat.land (seC s) (Nat.land s.k2 s.k1)) s.k0))
def se7 (O : Nat) (s : PL) : Nat := Nat.land (seF O s) (Nat.lor (dif (seO7 O s) (Nat.lor (seO4 O s) (Nat.lor (seO5 O s) (seO6 O s)))) (Nat.land (seC s) (Nat.land (Nat.land s.k2 s.k1) s.k0)))
def seB (O : Nat) (s : PL) : Nat := Nat.land (seF O s) (Nat.lor (dif (seU s) (Nat.lor (Nat.lor (seO4 O s) (seO5 O s)) (Nat.lor (seO6 O s) (seO7 O s)))) (dif (seC s) s.k2))
theorem settle_eq (O : Nat) (s : PL) : settle O s = settle1 O s (se4 O s) (se5 O s) (se6 O s) (se7 O s) (seB O s) := rfl
def seQ (O Q F4 F5 F6 F7 : Nat) : Nat :=
  Nat.sub (Nat.lor Q (Nat.mul 2155905152 O)) (Nat.lor (Nat.lor (pc O F4) (Nat.shiftLeft (pc O F5) 8)) (Nat.lor (Nat.shiftLeft (pc O F6) 16) (Nat.shiftLeft (pc O F7) 24)))
def seA (O q bad : Nat) : Nat := nt O (nz O (Nat.lor bad (Nat.shiftRight (Nat.xor (Nat.land q (Nat.mul 2155905152 O)) (Nat.mul 2155905152 O)) 1)))
theorem settle1_eq (O : Nat) (s : PL) (F4 F5 F6 F7 bad : Nat) : settle1 O s F4 F5 F6 F7 bad =
    { s with qq := Nat.land (Nat.xor (seQ O s.qq F4 F5 F6 F7) (Nat.mul 2155905152 O)) (seA O (seQ O s.qq F4 F5 F6 F7) bad), l2 := Nat.lor s.l2 (Nat.lor (Nat.lor F4 F5) (Nat.lor F6 F7)), l1 := Nat.lor s.l1 (Nat.lor F6 F7), l0 := Nat.lor s.l0 (Nat.lor F5 F7), o1 := Nat.land s.o1 (seA O (seQ O s.qq F4 F5 F6 F7) bad), u := Nat.land s.u (seA O (seQ O s.qq F4 F5 F6 F7) bad), p := Nat.land s.p (seA O (seQ O s.qq F4 F5 F6 F7) bad), x := Nat.land s.x (seA O (seQ O s.qq F4 F5 F6 F7) bad) } := rfl
variable {k l : Nat} {F4 F5 F6 F7 bad Q : Nat}
/-- the budgets of the degrees after the subtraction -/
theorem ln_seQ (h4 : Ok k F4) (h5 : Ok k F5) (h6 : Ok k F6) (h7 : Ok k F7) (hQ : Ok k Q) (l : Nat) :
    ln (seQ (ones k) Q F4 F5 F6 F7) l = if l < 2 ^ k then (ln Q l ||| 2155905152) -
      (ln (pc (ones k) F4) l + 256 * ln (pc (ones k) F5) l + 65536 * ln (pc (ones k) F6) l + 16777216 * ln (pc (ones k) F7) l) else 0 := by
  have p := fun {X : Nat} (h : Ok k X) (l : Nat) => pc_le h l
  have D : ∀ l, ln (Nat.lor (Nat.lor (pc (ones k) F4) (Nat.shiftLeft (pc (ones k) F5) 8)) (Nat.lor (Nat.shiftLeft (pc (ones k) F6) 16) (Nat.shiftLeft (pc (ones k) F7) 24))) l =
      ln (pc (ones k) F4) l + 256 * ln (pc (ones k) F5) l + 65536 * ln (pc (ones k) F6) l + 16777216 * ln (pc (ones k) F7) l := fun l => by
    rw [ln_lor, ln_lor, ln_lor, ln_shl (by decide) fun l => Nat.lt_of_le_of_lt (p h5 l) (by decide), ln_shl (by decide) fun l => Nat.lt_of_le_of_lt (p h6 l) (by decide),
      ln_shl (by decide) fun l => Nat.lt_of_le_of_lt (p h7 l) (by decide)]
    exact bytes_or (Nat.lt_of_le_of_lt (p h4 l) (by decide)) (Nat.lt_of_le_of_lt (p h5 l) (by decide)) (Nat.lt_of_le_of_lt (p h6 l) (by decide))
  have U : ∀ l, ln (Nat.lor Q (Nat.mul 2155905152 (ones k))) l = if l < 2 ^ k then ln Q l ||| 2155905152 else 0 := fun l => by
    rw [ln_lor, ln_const (by decide)]; split
    · rfl
    · rename_i h; rw [ln_of_ok hQ (Nat.not_lt.1 h)]; rfl
  unfold seQ
  rw [ln_sub fun l => ?_, D, U]
  · split
    · rfl
    · rw [Nat.zero_sub]
  · rw [D, U]
    split
    · have := p h4 l; have := p h5 l; have := p h6 l; have := p h7 l
      have : 2155905152 ≤ ln Q l ||| 2155905152 := Nat.right_le_or
      omega
    · rename_i h
      have h := Nat.not_lt.1 h
      rw [ln_of_ok (ok_pc k _) h, ln_of_ok (ok_pc k _) h, ln_of_ok (ok_pc k _) h, ln_of_ok (ok_pc k _) h]
/-- the lanes that stay in use -/
theorem ln_seA {q : Nat} (hq : Ok k q) (hb : Ok k bad) (hb' : Lo bad) {l : Nat} (hl : l < 2 ^ k) :
    ln (seA (ones k) q bad) l = if ln bad l = 0 ∧ ln q l &&& 2155905152 = 2155905152 then 2 ^ 32 - 1 else 0 := by
  have V : ∀ l, ln (Nat.xor (Nat.land q (Nat.mul 2155905152 (ones k))) (Nat.mul 2155905152 (ones k))) l = if l < 2 ^ k then (ln q l &&& 2155905152) ^^^ 2155905152 else 0 := fun l => by
    rw [ln_xor, ln_land, ln_const (by decide)]; split
    · rfl
    · exact congrArg (fun z => Nat.xor z 0) (Nat.and_zero _)
  have ev : ∀ x : Nat, ((x &&& 2155905152) ^^^ 2155905152) % 2 = 0 := fun x => by
    have : ((x &&& 2155905152) ^^^ 2155905152).testBit 0 = false := by rw [Nat.testBit_xor, Nat.testBit_and]; simp [show Nat.testBit 2155905152 0 = false by decide]
    rw [Nat.testBit_zero, decide_eq_false_iff_not] at this; omega
  have S : ∀ l, ln (Nat.shiftRight (Nat.xor (Nat.land q (Nat.mul 2155905152 (ones k))) (Nat.mul 2155905152 (ones k))) 1) l = if l < 2 ^ k then ((ln q l &&& 2155905152) ^^^ 2155905152) / 2 else 0 := fun l => by
    rw [ln_shr' (by decide), V, V]
    have : (if l + 1 < 2 ^ k then (ln q (l + 1) &&& 2155905152) ^^^ 2155905152 else 0) % 2 ^ 1 = 0 := by split; exact ev _; rfl
    rw [this, Nat.zero_shiftLeft, Nat.add_zero, Nat.shiftRight_eq_div_pow]; split <;> rfl
  have wo : Ok k (Nat.lor bad (Nat.shiftRight (Nat.xor (Nat.land q (Nat.mul 2155905152 (ones k))) (Nat.mul 2155905152 (ones k))) 1)) :=
    ok_lor hb (ok_shr (ok_xor (ok_landl hq _) (ok_const (by decide) k)) 1)
  have wl : Lo (Nat.lor bad (Nat.shiftRight (Nat.xor (Nat.land q (Nat.mul 2155905152 (ones k))) (Nat.mul 2155905152 (ones k))) 1)) := lo_lor hb' fun l => by
    rw [S]; split
    · have : ((ln q l &&& 2155905152) ^^^ 2155905152) < 2 ^ 32 := Nat.xor_lt_two_pow (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (by decide)
      omega
    · decide
  unfold seA
  rw [ln_nt_mk (ok_nz k _) (mk_nz k _) hl, ln_nz wo wl, ln_lor, S, if_pos hl]
  have e : Nat.lor (ln bad l) (((ln q l &&& 2155905152) ^^^ 2155905152) / 2) = 0 ↔ ln bad l = 0 ∧ ln q l &&& 2155905152 = 2155905152 := by
    rw [lor_def, Nat.or_eq_zero_iff]
    have := ev (ln q l)
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, Nat.xor_eq_zero_iff.1 (by omega)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2, Nat.xor_self]⟩
  by_cases c : ln bad l = 0 ∧ ln q l &&& 2155905152 = 2155905152
  · rw [if_pos (e.2 c), if_pos c]; rfl
  · rw [if_neg fun h => c (e.1 h), if_neg c]; rfl
theorem mk_seA (q bad : Nat) : Mk (seA (ones k) q bad) := mk_nt k (mk_nz k _)
theorem ok_seA (q bad : Nat) : Ok k (seA (ones k) q bad) := ok_nt (ok_nz k _)


/-! ## the pool after `settle` -/
variable {P : PL}
theorem ok_seF (_h : Ok k P.x) : Ok k (seF (ones k) P) := ok_nt (ok_nz k _)
theorem se_ok (h : Wf k P) : Ok k (se4 (ones k) P) ∧ Ok k (se5 (ones k) P) ∧ Ok k (se6 (ones k) P) ∧ Ok k (se7 (ones k) P) ∧ Ok k (seB (ones k) P) :=
  ⟨ok_landl (ok_seF h.okx) _, ok_landl (ok_seF h.okx) _, ok_landl (ok_seF h.okx) _, ok_landl (ok_seF h.okx) _, ok_landl (ok_seF h.okx) _⟩
theorem se_lo (h : Wf k P) : Lo (se4 (ones k) P) ∧ Lo (se5 (ones k) P) ∧ Lo (se6 (ones k) P) ∧ Lo (se7 (ones k) P) ∧ Lo (seB (ones k) P) := by
  have u : Lo (seU P) := lo_dif (h.lo' .o1) _
  have c : Lo (seC P) := lo_dif (lo_dif (h.lo' .u) _) _
  have o4 : Lo (seO4 (ones k) P) := lo_dif (lo_landl u _) _
  have o5 : Lo (seO5 (ones k) P) := lo_dif (lo_landl u _) _
  have o6 : Lo (seO6 (ones k) P) := lo_dif (lo_landl u _) _
  have o7 : Lo (seO7 (ones k) P) := lo_landl u _
  exact ⟨lo_landr _ (lo_lor (lo_dif o4 _) (lo_dif (lo_landl c _) _)), lo_landr _ (lo_lor (lo_dif o5 _) (lo_dif (lo_landl c _) _)), lo_landr _ (lo_lor (lo_dif o6 _) (lo_dif (lo_landl c _) _)),
    lo_landr _ (lo_lor (lo_dif o7 _) (lo_landl c _)), lo_landr _ (lo_lor (lo_dif u _) (lo_dif c _))⟩
theorem ok_seQ (h : Ok k Q) (F4 F5 F6 F7 : Nat) : Ok k (seQ (ones k) Q F4 F5 F6 F7) := ok_sub (ok_lor h (ok_const (by decide) k)) _
theorem settle_wk (h : Wf k P) : Wk k (settle (ones k) P) := by
  obtain ⟨o4, o5, o6, o7, oB⟩ := se_ok h
  obtain ⟨l4, l5, l6, l7, lB⟩ := se_lo h
  rw [settle_eq, settle1_eq]
  have qo := ok_seQ (h.ok' .qq) (se4 (ones k) P) (se5 (ones k) P) (se6 (ones k) P) (se7 (ones k) P)
  have A := fun {l : Nat} (hl : l < 2 ^ k) => ln_seA qo oB lB hl
  have M := mk_seA (k := k) (seQ (ones k) (P.get .qq) (se4 (ones k) P) (se5 (ones k) P) (se6 (ones k) P) (se7 (ones k) P)) (seB (ones k) P)
  have a := h.ok'
  have b := h.lo'
  refine ⟨all_iff.2 fun i => ?_, all_iff.2 fun i => ?_, fun l e => ?_⟩
  · cases i with
    | l2 => exact ok_lor (a .l2) (ok_lor (ok_lor o4 o5) (ok_lor o6 o7))
    | l1 => exact ok_lor (a .l1) (ok_lor o6 o7)
    | l0 => exact ok_lor (a .l0) (ok_lor o5 o7)
    | qq => exact ok_landl (ok_xor qo (ok_const (by decide) k)) _
    | o1 => exact ok_landl (a .o1) _
    | u => exact ok_landl (a .u) _
    | p => exact ok_landl (a .p) _
    | x => exact ok_landl (a .x) _
    | q i => exact a (.q i)
    | t i => exact a (.t i)
    | o2 => exact a .o2
    | k2 => exact a .k2
    | k1 => exact a .k1
    | k0 => exact a .k0
    | b0 => exact a .b0
    | b1 => exact a .b1
    | a => exact a .a
    | b => exact a .b
    | na => exact a .na
    | nb => exact a .nb
  · cases i with
    | l2 => exact lo_lor (b .l2) (lo_lor (lo_lor l4 l5) (lo_lor l6 l7))
    | l1 => exact lo_lor (b .l1) (lo_lor l6 l7)
    | l0 => exact lo_lor (b .l0) (lo_lor l5 l7)
    | qq =>
      refine lo_iff.2 fun l => ?_
      show (ln (Nat.land (Nat.xor (seQ (ones k) (P.get .qq) _ _ _ _) (Nat.mul 2155905152 (ones k))) (seA (ones k) (seQ (ones k) (P.get .qq) _ _ _ _) _)) l).testBit 31 = false
      rcases Nat.lt_or_ge l (2 ^ k) with hl | hl
      · rw [bit_land, bit_xor, A hl, ln_const (by decide), if_pos hl]
        split
        · rename_i c
          have := congrArg (fun z => z.testBit 31) c.2
          simp only [Nat.testBit_and] at this
          rw [show Nat.testBit 2155905152 31 = true by decide, Bool.and_true] at this
          rw [this]; rfl
        · rw [Nat.zero_testBit, Bool.and_false]
      · rw [ln_of_ok (ok_landl (ok_xor qo (ok_const (by decide) k)) _) hl, Nat.zero_testBit]
    | o1 => exact lo_landl (b .o1) _
    | u => exact lo_landl (b .u) _
    | p => exact lo_landl (b .p) _
    | x => exact lo_landl (b .x) _
    | q i => exact b (.q i)
    | t i => exact b (.t i)
    | o2 => exact b .o2
    | k2 => exact b .k2
    | k1 => exact b .k1
    | k0 => exact b .k0
    | b0 => exact b .b0
    | b1 => exact b .b1
    | a => exact b .a
    | b => exact b .b
    | na => exact b .na
    | nb => exact b .nb
  · have e : ln (Nat.land P.u (seA (ones k) (seQ (ones k) (P.get .qq) (se4 (ones k) P) (se5 (ones k) P) (se6 (ones k) P) (se7 (ones k) P)) (seB (ones k) P))) l = 0 := e
    have r : ∀ X, ln (Nat.land X (seA (ones k) (seQ (ones k) (P.get .qq) (se4 (ones k) P) (se5 (ones k) P) (se6 (ones k) P) (se7 (ones k) P)) (seB (ones k) P))) l = _ := fun X => ln_land_mk M X l
    show ln (Nat.land P.o1 (seA (ones k) (seQ (ones k) (P.get .qq) (se4 (ones k) P) (se5 (ones k) P) (se6 (ones k) P) (se7 (ones k) P)) (seB (ones k) P))) l = 0 ∧
      ln (Nat.land P.x (seA (ones k) (seQ (ones k) (P.get .qq) (se4 (ones k) P) (se5 (ones k) P) (se6 (ones k) P) (se7 (ones k) P)) (seB (ones k) P))) l = 0
    rw [r] at e ⊢
    rw [r]
    split at e
    · rename_i c; rw [if_pos c, if_pos c]; exact ⟨rfl, rfl⟩
    · rename_i c; rw [if_neg c, if_neg c]; exact ⟨h.dz .o1 l e, h.dz .x l e⟩
/-- the words of a lane that stays in use -/
theorem settle_vw (h : Wf k P) {l : Nat} (hl : l < 2 ^ k) (Q' : Nat) (hB : ln (seB (ones k) P) l = 0) (h0 : Nat.land Q' 2155905152 = 0)
    (hq : ln P.qq l = Q' + (ln (pc (ones k) (se4 (ones k) P)) l + 256 * ln (pc (ones k) (se5 (ones k) P)) l + 65536 * ln (pc (ones k) (se6 (ones k) P)) l + 16777216 * ln (pc (ones k) (se7 (ones k) P)) l))
    (hq0 : Nat.land (ln P.qq l) 2155905152 = 0) :
    vw (settle (ones k) P) l = { vw P l with qq := Q', l2 := Nat.lor (ln P.l2 l) (Nat.lor (Nat.lor (ln (se4 (ones k) P) l) (ln (se5 (ones k) P) l)) (Nat.lor (ln (se6 (ones k) P) l) (ln (se7 (ones k) P) l))), l1 := Nat.lor (ln P.l1 l) (Nat.lor (ln (se6 (ones k) P) l) (ln (se7 (ones k) P) l)), l0 := Nat.lor (ln P.l0 l) (Nat.lor (ln (se5 (ones k) P) l) (ln (se7 (ones k) P) l)) } := by
  obtain ⟨o4, o5, o6, o7, oB⟩ := se_ok h
  obtain ⟨-, -, -, -, lB⟩ := se_lo h
  have oq : Ok k P.qq := h.ok' .qq
  have qo := ok_seQ oq (se4 (ones k) P) (se5 (ones k) P) (se6 (ones k) P) (se7 (ones k) P)
  have V : ln (seQ (ones k) P.qq (se4 (ones k) P) (se5 (ones k) P) (se6 (ones k) P) (se7 (ones k) P)) l = Q' + 2155905152 := by
    rw [ln_seQ o4 o5 o6 o7 oq l, if_pos hl]
    show (ln P.qq l ||| 2155905152) - _ = _
    rw [← top_add hq0]; omega
  have A : ln (seA (ones k) (seQ (ones k) P.qq (se4 (ones k) P) (se5 (ones k) P) (se6 (ones k) P) (se7 (ones k) P)) (seB (ones k) P)) l = 2 ^ 32 - 1 := by
    rw [ln_seA qo oB lB hl]
    exact if_pos ⟨hB, by show ln (seQ (ones k) P.qq _ _ _ _) l &&& _ = _; rw [V]; exact top_and h0⟩
  have W : ∀ X, ln (Nat.land X (seA (ones k) (seQ (ones k) P.qq (se4 (ones k) P) (se5 (ones k) P) (se6 (ones k) P) (se7 (ones k) P)) (seB (ones k) P))) l = ln X l := fun X => by
    rw [ln_land, A]; exact and_f X l
  rw [settle_eq, settle1_eq]
  refine get_ext fun i => ?_
  rw [vw, get_map]
  cases i with
  | l2 => show ln (Nat.lor P.l2 (Nat.lor (Nat.lor _ _) (Nat.lor _ _))) l = _; rw [ln_lor, ln_lor, ln_lor, ln_lor]; rfl
  | l1 => show ln (Nat.lor P.l1 (Nat.lor _ _)) l = _; rw [ln_lor, ln_lor]; rfl
  | l0 => show ln (Nat.lor P.l0 (Nat.lor _ _)) l = _; rw [ln_lor, ln_lor]; rfl
  | qq => exact (W _).trans (by rw [ln_xor, V, ln_const (by decide), if_pos hl]; exact top_xor h0)
  | o1 => exact W P.o1
  | u => exact W P.u
  | p => exact W P.p
  | x => exact W P.x
  | _ => rfl
/-- waiting lanes do not change; the bits 7, 15, 23, 31 of `qq` are free in a live lane, `fit_qq` -/
theorem settle_old (h : Wf k P) {l : Nat} (hx : ln P.x l ≠ 0) (hq : Nat.land (ln P.qq l) 2155905152 = 0) : vw (settle (ones k) P) l = vw P l := by
  have hl : l < 2 ^ k := Nat.lt_of_not_le fun h' => hx (ln_of_ok h.okx h')
  have f : ln (seF (ones k) P) l = 0 := by unfold seF; rw [ln_nt_mk (ok_nz k _) (mk_nz k _) hl, ln_nz h.okx h.lox, if_neg hx]; rfl
  have z : ∀ X, ln (Nat.land (seF (ones k) P) X) l = 0 := fun X => by rw [ln_land, f]; exact Nat.zero_and _
  obtain ⟨o4, o5, o6, o7, oB⟩ := se_ok h
  have p : ∀ {X : Nat}, Ok k X → ln X l = 0 → ln (pc (ones k) X) l = 0 := fun {X} a b => by rw [ln_pc' a, b]; simp
  have z4 : ln (se4 (ones k) P) l = 0 := z _
  have z5 : ln (se5 (ones k) P) l = 0 := z _
  have z6 : ln (se6 (ones k) P) l = 0 := z _
  have z7 : ln (se7 (ones k) P) l = 0 := z _
  rw [settle_vw h hl (ln P.qq l) (z _) hq (by rw [p o4 z4, p o5 z5, p o6 z6, p o7 z7]; omega) hq, z4, z5, z6, z7, show Nat.lor (Nat.lor 0 0) (Nat.lor 0 0) = 0 by decide, show Nat.lor 0 0 = 0 by decide, or_z, or_z, or_z]
  rfl
end T25.Lane
