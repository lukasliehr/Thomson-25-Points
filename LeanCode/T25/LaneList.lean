import T25.LaneListK
import T25.LaneFace
import T25.LaneIo
import T25.GenBlk
/-! Finished lanes: the look-up in the list of the class (program T25/LaneListK.lean) is sound. `tstL_ok`: if no lane is left, then no lane is a triangulation
that differs from all hulls of the list and their mirror images. -/
namespace T25.Lane
open T25.Hull27 T25.Hull27.Atlas Finset
open T25.Gen hiding nx
open T25.HC1 (nx nx_lt nx3 nx_0 nx_1 nx_2 dk add_bit dart1_sound Darts darts_of)
variable {T : Atlas}

theorem dart1_mono {a b M : ℕ} {f g : ℕ → Bool} (h : ∀ M, f M = true → g M = true) (e : dart1 a b f M = true) : dart1 a b g M = true := by
  obtain ⟨h1, h2⟩ := and_iff.mp e
  exact and_iff.mpr ⟨h1, h _ h2⟩

theorem byts (F : ℕ) : Nat.land F 255 = byt F 0 ∧ Nat.land (Nat.shiftRight F 8) 255 = byt F 1 ∧ Nat.land (Nat.shiftRight F 16) 255 = byt F 2 :=
  ⟨by rw [land255]; simp [byt], by rw [show Nat.shiftRight F 8 = Nat.shiftRight F (8 * 1) from rfl, by_eq], by rw [show Nat.shiftRight F 16 = Nat.shiftRight F (8 * 2) from rfl, by_eq]⟩
theorem byt3 (F y : ℕ) : byt (Nat.shiftRight F 24) y = byt F (y + 3) := by
  rw [show Nat.shiftRight F 24 = Nat.shiftRight F (8 * 3) from rfl, shr, byt_div, Nat.add_comm]
theorem nx_add3 (y : ℕ) : nx (y + 3) = nx y + 3 := by unfold nx; omega

theorem dartsG_eq (G n F M : ℕ) : dartsG G (n + 1) F M = and (lab1 (byt F 0)) (and (lab1 (byt F 1)) (and (lab1 (byt F 2))
    (dart1 (byt F 0) (byt F 1) (dart1 (byt F 1) (byt F 2) (dart1 (byt F 2) (byt F 0) (dartsG G n (Nat.shiftRight F 24)))) M))) := by
  obtain ⟨h0, h1, h2⟩ := byts F
  rw [← h0, ← h1, ← h2]
  show stpD (dartsG G n) F M = _
  unfold stpD; simp only [frc_eq]
theorem darts_eq (n F M : ℕ) : darts (n + 1) F M = and (lab1 (byt F 0)) (and (lab1 (byt F 1)) (and (lab1 (byt F 2))
    (dart1 (byt F 0) (byt F 1) (dart1 (byt F 1) (byt F 2) (dart1 (byt F 2) (byt F 0) (darts n (Nat.shiftRight F 24)))) M))) := by
  obtain ⟨h0, h1, h2⟩ := byts F
  rw [← h0, ← h1, ← h2]; rfl

theorem dartsG_darts {G : ℕ} : ∀ {n F M : ℕ}, dartsG G n F M = true → darts n F M = true
  | 0, _, _, _ => rfl
  | n + 1, F, M, h => by
    rw [dartsG_eq] at h; rw [darts_eq]
    obtain ⟨a, h⟩ := and_iff.mp h
    obtain ⟨b, h⟩ := and_iff.mp h
    obtain ⟨c, h⟩ := and_iff.mp h
    exact and_iff.mpr ⟨a, and_iff.mpr ⟨b, and_iff.mpr ⟨c, dart1_mono (fun _ => dart1_mono fun _ => dart1_mono fun _ => dartsG_darts) h⟩⟩⟩

theorem dartsG_bits {G : ℕ} : ∀ {n F M : ℕ}, dartsG G n F M = true → ∀ j, G.testBit j = true ↔ M.testBit j = true ∨ ∃ y < 3 * n, j = dk (byt F y) (byt F (nx y))
  | 0, F, M, h, j => by
    obtain rfl : M = G := Nat.eq_of_beq_eq_true h
    simp
  | n + 1, F, M, h, j => by
    rw [dartsG_eq] at h
    obtain ⟨-, h⟩ := and_iff.mp h
    obtain ⟨-, h⟩ := and_iff.mp h
    obtain ⟨-, h⟩ := and_iff.mp h
    obtain ⟨n0, h⟩ := dart1_sound h
    obtain ⟨n1, h⟩ := dart1_sound h
    obtain ⟨n2, h⟩ := dart1_sound h
    rw [dartsG_bits h j, add_bit n2, add_bit n1, add_bit n0]
    simp only [byt3, ← nx_add3, Bool.or_eq_true, decide_eq_true_eq]
    have x0 : nx 0 = 1 := rfl
    have x1 : nx 1 = 2 := rfl
    have x2 : nx 2 = 0 := rfl
    constructor
    · rintro ((((h | h) | h) | h) | ⟨y, hy, h⟩)
      · exact .inl h
      · exact .inr ⟨0, by omega, by rw [x0]; exact h⟩
      · exact .inr ⟨1, by omega, by rw [x1]; exact h⟩
      · exact .inr ⟨2, by omega, by rw [x2]; exact h⟩
      · exact .inr ⟨y + 3, by omega, h⟩
    · rintro (h | ⟨y, hy, h⟩)
      · exact .inl (.inl (.inl (.inl h)))
      · rcases Nat.lt_or_ge y 3 with l | l
        · have : y = 0 ∨ y = 1 ∨ y = 2 := by omega
          rcases this with rfl | rfl | rfl
          · rw [x0] at h; exact .inl (.inl (.inl (.inr h)))
          · rw [x1] at h; exact .inl (.inl (.inr h))
          · rw [x2] at h; exact .inl (.inr h)
        · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' l
          exact .inr ⟨z, by omega, h⟩

theorem iteF {α : Type} (a b : α) : ite' false a b = b := rfl
theorem iteT {α : Type} (a b : α) : ite' true a b = a := rfl
theorem ite_or {b c : Bool} : ite' b true c = (b || c) := by cases b <;> rfl
theorem fineG_eq (a b c n F : ℕ) : fineG a b c (n + 1) F = ite' (or (and (Nat.beq (byt F 0) b) (and (Nat.beq (byt F 1) a) (not (Nat.beq (byt F 2) c))))
    (or (and (Nat.beq (byt F 1) b) (and (Nat.beq (byt F 2) a) (not (Nat.beq (byt F 0) c)))) (and (Nat.beq (byt F 2) b) (and (Nat.beq (byt F 0) a) (not (Nat.beq (byt F 1) c))))))
      true (fineG a b c n (Nat.shiftRight F 24)) := by
  obtain ⟨h0, h1, h2⟩ := byts F
  rw [← h0, ← h1, ← h2]
  show stpF a b c (fineG a b c n) F = _
  unfold stpF; simp only [frc_eq]
theorem nbf {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by rw [Bool.eq_false_iff, Ne, Nat.beq_eq]
theorem fineG_ok {a b c : ℕ} : ∀ {n F : ℕ}, fineG a b c n F = true → ∃ y < 3 * n, byt F y = b ∧ byt F (nx y) = a ∧ byt F (nx (nx y)) ≠ c
  | 0, _, h => by cases h
  | n + 1, F, h => by
    rw [fineG_eq, ite_or] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, nbf] at h
    rcases h with (h | h | h) | h
    · exact ⟨0, by omega, h.1, h.2.1, h.2.2⟩
    · exact ⟨1, by omega, h.1, h.2.1, h.2.2⟩
    · exact ⟨2, by omega, h.1, h.2.1, h.2.2⟩
    · obtain ⟨y, hy, e⟩ := fineG_ok (n := n) h
      simp only [byt3, ← nx_add3] at e
      exact ⟨y + 3, by omega, e⟩

theorem shl_bit (G : ℕ) {a b : ℕ} (h : 1 ≤ a) : (Nat.shiftLeft G 32).testBit (32 * a + b) = G.testBit (32 * (a - 1) + b) := by
  rw [show Nat.shiftLeft G 32 = G <<< 32 from rfl, Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and, show 32 * a + b - 32 = 32 * (a - 1) + b by omega]
theorem sameG_ok {G F : ℕ} (h : sameG G F = true) : RowsF F fun a b => (Nat.shiftLeft G 32).testBit (32 * a + b) = true := by
  obtain ⟨h1, h2⟩ := and_iff.mp h
  obtain ⟨b0, b1, b2⟩ := byts F
  rw [b0, b1, b2] at h2
  obtain ⟨l, inj⟩ := darts_of (dartsG_darts h1)
  have bits := dartsG_bits h1
  have dd (y : ℕ) (hy : y < 138) : dk (byt F y) (byt F (nx y)) = 32 * fv F y + fv F (nx y) := by
    unfold dk; have := (l y hy).2.2; have := (l _ (nx_lt hy)).2.2; omega
  refine ⟨fun y hy => ⟨(l y hy).1, (l y hy).2.1⟩, inj, fun y hy => (bits _).mpr (.inr ⟨y, by omega, (dd y hy).symm⟩), fun a b a1 a2 b1 b2 e => ?_, ?_⟩
  · rcases (bits _).mp e with e | ⟨y, hy, e⟩
    · rw [Nat.zero_testBit] at e; cases e
    · have hy : y < 138 := by omega
      rw [dd y hy] at e
      have := l y hy; have := l _ (nx_lt hy)
      exact ⟨y, hy, by omega, by omega⟩
  · obtain ⟨y, hy, e1, e2, e3⟩ := fineG_ok h2
    have hy : y < 138 := by omega
    have n0 : nx 0 = 1 := rfl
    have n1 : nx (nx 0) = 2 := rfl
    exact ⟨0, by norm_num, y, hy, by rw [n0]; unfold fv; rw [e1], by unfold fv; rw [e2], by
      rw [n1]; intro k
      have := (l _ (nx_lt (nx_lt hy))).2.2; have := (l 2 (by norm_num)).2.2; omega⟩

/-! ## the list -/
/-- the rows of the list are those of the hulls `H` -/
def Lst.Ok (L : Lst) (H : Gen.Tr) : Prop := ∀ j < L.n, sameG (L.row j) (hullB H j) = true
theorem sameB_ok {B H : ℕ} : ∀ {c : ℕ}, sameB B H c = true → ∀ i < c, sameG (rowAt B i) (hullAt H i) = true
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | c + 1, h, i, hi => by
    obtain ⟨h1, h2⟩ := and_iff.mp h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with q | rfl
    · exact sameB_ok h2 i q
    · exact h1
/-- the first `m` blocks of the list are right -/
def Lst.Upto (L : Lst) (H : Gen.Tr) (m : ℕ) : Prop := ∀ j < L.n, j / 256 < m → sameG (L.row j) (hullB H j) = true
theorem Lst.Upto.nil {L : Lst} {H : Gen.Tr} : L.Upto H 0 := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem Lst.Upto.snoc {L : Lst} {H : Gen.Tr} {m B C c : ℕ} (h : L.Upto H m) (s : sameB B C c = true) (e : (Nat.beq (L.G.get m) B && (Nat.beq (H.get m) C && Nat.ble L.n (256 * m + c))) = true) : L.Upto H (m + 1) := fun j hj hm => by
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm with q | q
  · exact h j hj q
  · rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at e
    have c := Nat.le_of_ble_eq_true e.2.2
    have r := sameB_ok s (j % 256) (by have := Nat.div_add_mod j 256; omega)
    unfold Lst.row hullB
    rw [show Nat.shiftRight j 8 = j / 256 from Nat.shiftRight_eq_div_pow j 8, show Nat.land j 255 = j % 256 from Nat.and_two_pow_sub_one_eq_mod j 8, q, e.1, e.2.1]
    exact r
/-- the same for a full block -/
theorem Lst.Upto.snocF {L : Lst} {H : Gen.Tr} {m B C : ℕ} (h : L.Upto H m) (s : sameB B C 256 = true) (e : (Nat.beq (L.G.get m) B && Nat.beq (H.get m) C) = true) : L.Upto H (m + 1) := fun j hj hm => by
  rcases Nat.lt_succ_iff_lt_or_eq.mp hm with q | q
  · exact h j hj q
  · rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at e
    have r := sameB_ok s (j % 256) (Nat.mod_lt _ (by norm_num))
    unfold Lst.row hullB
    rw [show Nat.shiftRight j 8 = j / 256 from Nat.shiftRight_eq_div_pow j 8, show Nat.land j 255 = j % 256 from Nat.and_two_pow_sub_one_eq_mod j 8, q, e.1, e.2]
    exact r
theorem Lst.Upto.ok {L : Lst} {H : Gen.Tr} {m : ℕ} (h : L.Upto H m) (e : L.n ≤ 256 * m) : L.Ok H := fun j hj => h j hj (by omega)

theorem has_ok {L : Lst} {G : ℕ} (h : L.has G = true) : ∃ j < L.n, L.row j = G := by
  unfold Lst.has at h; rw [frc_eq, frc_eq] at h
  have key : ∀ m c, L.try G m c = true → ∃ j < L.n, L.row j = G := by
    intro m
    induction m with
    | zero => intro c h; cases h
    | succ m ih =>
      intro c h
      have h : ite' (Nat.beq c 0) false (frc _ _) = true := h
      cases e : Nat.beq c 0 <;> rw [e] at h
      · rw [iteF, frc_eq, ite_or, Bool.or_eq_true, Bool.and_eq_true] at h
        rcases h with h | h
        · exact ⟨_, Nat.le_of_ble_eq_true h.1, Nat.eq_of_beq_eq_true h.2⟩
        · exact ih _ ((frc_eq _ _).symm.trans h)
      · cases h
  exact key _ _ h

/-! ## the rows of a lane -/
theorem ln_bit (X l y : ℕ) : (ln X l).testBit y = (decide (y < 32) && X.testBit (32 * l + y)) := by
  unfold ln; rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
/-- lanes one after the other -/
def horn (l : ℕ) (L : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun X _ ih => Nat.add (Nat.land (Nat.shiftRight X (Nat.mul 32 l)) 4294967295) (Nat.shiftLeft ih 32)) L
theorem ln_horn (l : ℕ) : ∀ (L : List ℕ) (i : ℕ), ln (horn l L) i = ln (L.getD i 0) l
  | [], i => by rw [show horn l [] = 0 from rfl, ln_zero, List.getD_nil, ln_zero]
  | X :: L, i => by
    have e : horn l (X :: L) = ln X l + horn l L * 2 ^ 32 := by
      show Nat.land (Nat.shiftRight X (Nat.mul 32 l)) 4294967295 + Nat.shiftLeft (horn l L) 32 = _
      rw [show Nat.shiftLeft (horn l L) 32 = horn l L <<< 32 from rfl, Nat.shiftLeft_eq, show (4294967295 : ℕ) = 2 ^ 32 - 1 by norm_num]
      exact congrArg (· + _) (Nat.and_two_pow_sub_one_eq_mod _ 32)
    have lt := ln_lt X l
    rw [e]
    cases i with
    | zero => rw [List.getD_cons_zero]; unfold ln at lt ⊢; rw [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lt]
    | succ i =>
      rw [List.getD_cons_succ, ← ln_horn l L i, ln_fd, fd_succ, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt lt, zero_add]; rfl
theorem rowG_bit (F : T25.Lane.GL) (l : ℕ) {x y : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 25) (hy : y < 32) : (Nat.shiftLeft (rowG F l) 32).testBit (32 * x + y) = (ln (F.ff.q x) l).testBit y := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le' h1
  rw [shl_bit _ h1, Nat.add_sub_cancel]
  have k := ln_bit (horn l [F.q1, F.q2, F.q3, F.q4, F.q5, F.q6, F.q7, F.q8, F.q9, F.q10, F.q11, F.q12, F.q13, F.q14, F.q15, F.q16, F.q17, F.q18, F.q19, F.q20, F.q21, F.q22, F.q23, F.q24, F.q25]) x y
  rw [decide_eq_true hy, Bool.true_and, ln_horn] at k
  refine (show (rowG F l).testBit (32 * x + y) = _ from k.symm).trans ?_
  have : x < 25 := by omega
  interval_cases x <;> rfl

/-! ## the loop -/
theorem dif_bit (X Y i : ℕ) : (dif X Y).testBit i = (X.testBit i && !Y.testBit i) := by
  unfold dif; rw [show Nat.xor X (Nat.land X Y) = X ^^^ (X &&& Y) from rfl, Nat.testBit_xor, Nat.testBit_and]; cases X.testBit i <;> cases Y.testBit i <;> rfl
theorem allL_ok {L : Lst} {k : ℕ} {F : T25.Lane.GL} : ∀ {n u : ℕ}, allL L k F n u = 0 → ∀ l, u.testBit (32 * l) = true → L.has (rowG F l) = true
  | 0, u, h, l, hl => by
    have h : u = 0 := h
    rw [h, Nat.zero_testBit] at hl; cases hl
  | n + 1, u, h, l, hl => by
    have h : ite' (Nat.beq u 0) 0 (frc (low k u 0) fun l => frc (rowG F l) fun G => ite' (L.has G) (frc (dif u (Nat.shiftLeft 1 (Nat.mul 32 l))) (allL L k F n)) 1) = 0 := h
    cases e : Nat.beq u 0 <;> rw [e] at h
    · rw [iteF, frc_eq, frc_eq] at h
      generalize low k u 0 = a at h
      cases e : L.has (rowG F a) <;> rw [e] at h
      · rw [iteF] at h; exact absurd h (by decide)
      · rw [iteT, frc_eq] at h
        rcases Decidable.em (l = a) with rfl | ne
        · exact e
        · refine allL_ok h l ?_
          have b : (Nat.shiftLeft 1 (Nat.mul 32 a)).testBit (32 * l) = false := by
            rw [show Nat.shiftLeft 1 (Nat.mul 32 a) = 1 <<< (32 * a) from rfl, Nat.one_shiftLeft, Nat.testBit_two_pow_of_ne (by omega)]
          rw [dif_bit, hl, b]; rfl
    · rw [Nat.eq_of_beq_eq_true e, Nat.zero_testBit] at hl; cases hl

/-- the labels of a finished lane -/
theorem fin_nb {w : FF} (H : Fin T w) : ∃ φ, Nb T φ (fun a b => (w.q a).testBit b = true) := by
  obtain ⟨φ, onto, -, ed, -, -⟩ := H
  have c : Set.InjOn φ (Icc 1 25 : Finset ℕ) := Finset.injOn_of_surjOn_of_card_le (t := (univ : Finset Label)) φ (fun _ _ => mem_coe.mpr (mem_univ _))
    (fun v _ => by obtain ⟨x, hx, e⟩ := onto v; exact ⟨x, mem_coe.mpr (mem_Icc.mpr hx), e⟩) (by simp [Fintype.card_fin])
  exact ⟨φ, ⟨fun x y a b c' d e => c (mem_coe.mpr (mem_Icc.mpr ⟨a, b⟩)) (mem_coe.mpr (mem_Icc.mpr ⟨c', d⟩)) e, fun v => onto v, fun x y a b c d => ed x y ⟨a, b⟩ ⟨c, d⟩⟩⟩

/-- **A lane on the list is a hull of the list or its mirror image.** -/
theorem has_fit {σ : Label → ℕ} {C0 : Gen.Cls} (X : Gen.Ctx T σ C0) {L : Lst} {HT : Gen.Tr} (LO : L.Ok HT) {F : T25.Lane.GL} {l : ℕ} (H : Fin T (vf F.ff l)) (h : L.has (rowG F l) = true) :
    ∃ j < L.n, Gen.Fit T (hullAt (listB HT L.n) j) ∨ Gen.Fit (Gen.flip T) (hullAt (listB HT L.n) j) := by
  obtain ⟨j, hj, e⟩ := has_ok h
  obtain ⟨φ, N⟩ := fin_nb H
  have N' : Nb T φ fun a b => (Nat.shiftLeft (rowG F l) 32).testBit (32 * a + b) = true := ⟨N.inj, N.onto, fun x y a b c d => by
    rw [rowG_bit F l a b (by omega)]; exact N.edge x y a b c d⟩
  refine ⟨j, hj, ?_⟩
  rw [hullAt_listB hj]
  exact orient X.ht.toRegular X.pure X.conn N' (sameG_ok (e ▸ LO j hj))

/-- **The test with a list**: `S` marks at least all lanes that are a hull of `T`. -/
theorem tstL_ok {σ : Label → ℕ} {C0 : Gen.Cls} (X : Gen.Ctx T σ C0) {L : Lst} {HT : Gen.Tr} (LO : L.Ok HT) (no : NoFit (listB HT L.n) L.n T) {S : ℕ → T25.Lane.GL → ℕ} {kn km : ℕ}
    (hS : ∀ k F l, kn ≤ k → k ≤ km → WfF k F.ff → l < 2 ^ k → Fin T (vf F.ff l) → (S k F).testBit (32 * l) = true) : TestOk (Fin T) (tstL S L) kn km := by
  rintro k F h1 h2 hF e ⟨l, hu, H⟩
  have hl : l < 2 ^ k := by
    by_contra k'
    exact hu (ln_of_ok (hF.ok.2.2.2.2.2.2) (Nat.not_lt.mp k'))
  obtain ⟨j, hj, f⟩ := has_fit X LO H (allL_ok ((frc_eq _ _).symm.trans e) l (hS k F l h1 h2 hF hl H))
  exact f.elim (no j hj).1 (no j hj).2

theorem every_ok {k l : ℕ} {F : T25.Lane.GL} (hl : l < 2 ^ k) (H : Fin T (vf F.ff l)) : (every k F).testBit (32 * l) = true := by
  obtain ⟨_, _, _, _, _, u⟩ := H
  have u : ln F.u l = 67108862 := u
  have a := ln_bit F.u l 1
  rw [u] at a
  have b := ln_bit (ones k) l 0
  rw [ln_ones, if_pos hl] at b
  show (Nat.shiftRight F.u 1 &&& ones k).testBit (32 * l) = true
  rw [Nat.testBit_and, show Nat.shiftRight F.u 1 = F.u >>> 1 from rfl, Nat.testBit_shiftRight, Nat.add_comm 1, Bool.and_eq_true]
  constructor
  · rw [← Bool.true_and (Nat.testBit _ _)]; exact a.symm.trans (by decide)
  · rw [← Bool.true_and (Nat.testBit _ _)]; exact b.symm.trans (by decide)
end T25.Lane
