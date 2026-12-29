import T25.FinGivK
import T25.FinLaneV
import T25.FinLaneOk
import T25.LaneList
import T25.ClassGlue
/-! The test of finished hulls with given labels is sound (program T25/FinGivK.lean).
`Dead r`: the row number `r` is not the hull of a minimizer. `poolG_ok`: the rows of a pool that passes are dead. `DeadB.noSet`: the hulls of a block that have these rows are impossible. -/
set_option Elab.async false
noncomputable section
namespace T25.Lane.Hl
open Finset T25.Hull27 CaseGeometry T25.HC9
open T25.HC1 (tri_facts Darts lay_of dt_surj nx nx_lt)
variable {k l : Nat}

/-- the pairs of neighbours of a row number -/
def AdR (r a b : ℕ) : Prop := (Nat.shiftLeft r 32).testBit (32 * a + b) = true
/-- **the row number is not the hull of a minimizer, and neither is its mirror image** -/
def Dead (r : ℕ) : Prop := ∀ T, Rl T → ∀ φ, ¬Nb T φ (AdR r)

/-- `fin_ok` without the degrees -/
theorem fin_okN {F : FTab} {w : Nat → Nat} {C : HC1.Dat} {DT dl th h0 b : ℕ} (G : TabR F w C DT dl th h0 b) (hk : k ≤ 16) (hC : TabOk k F.C (gv w)) (h07 : Known) (m : Nat) {P : FF}
    (hl : l < 2 ^ k) {T : Atlas} (hT : Rl T) {φ : ℕ → Label} (hN : Nb T φ fun x y => (ln (P.q x) l).testBit y = true) (hu : ln P.u l = 67108862) :
    (ln (fin k m F P) l).testBit 1 = true := by
  obtain ⟨Y, hY, A, hT⟩ := hT
  have R : Row k fun x => Nat.land (P.q x) (Nat.mul 67108862 (ones k)) := ⟨fun x => ok_landr _ (ok_const (by decide) k), fun x l y h => bit_msk h⟩
  have bt : ∀ x y, x ∈ Icc 1 25 → y ∈ Icc 1 25 → (ln (Nat.land (P.q x) (Nat.mul 67108862 (ones k))) l).testBit y = (ln (P.q x) l).testBit y := fun x y hx hy => by
    have hy := mem_Icc.1 hy
    rw [bit_land, ln_const (by decide), if_pos hl, fin_tab y (by omega), decide_eq_true hy.1, decide_eq_true hy.2]; simp
  have N : Num T φ fun x y => (ln (Nat.land (P.q x) (Nat.mul 67108862 (ones k))) l).testBit y := by
    refine ⟨fun x hx y hy h => hN.inj x y (mem_Icc.1 hx).1 (mem_Icc.1 hx).2 (mem_Icc.1 hy).1 (mem_Icc.1 hy).2 h, fun x hx y hy => ?_⟩
    show (ln (Nat.land (P.q x) (Nat.mul 67108862 (ones k))) l).testBit y = true ↔ _
    rw [bt x y hx hy]; exact (hN.edge x y (mem_Icc.1 hx).1 (mem_Icc.1 hx).2 (mem_Icc.1 hy).1 (mem_Icc.1 hy).2).symm
  rw [fin_eq]
  refine sumQ_ok (R := fun X => (ln X l).testBit 1 = true) (fun c0 c1 c2 c3 c4 => ?_) 25 0 0 0 0 0
  refine core_ok (pln_ok _) R hk hC G.w16 m ?_ hl G.bd (small G (pln_ok _) R h07 hY A hT N)
  rw [hu]; decide

/-! ## the pool of a list of rows -/
theorem hornK_eq (l : ℕ) (L : List ℕ) : hornK l L = horn l L := rfl
theorem used_eq : ∀ L : List ℕ, usedK L = horn 0 (L.map fun _ => 67108862)
  | [] => rfl
  | _ :: L => by
    show 67108862 + Nat.shiftLeft (usedK L) 32 = Nat.land (Nat.shiftRight 67108862 (Nat.mul 32 0)) 4294967295 + Nat.shiftLeft (horn 0 (L.map fun _ => 67108862)) 32
    rw [used_eq L, show Nat.land (Nat.shiftRight 67108862 (Nat.mul 32 0)) 4294967295 = 67108862 by decide +kernel]
theorem used_ln (L : List ℕ) {i : ℕ} (h : i < L.length) : ln (usedK L) i = 67108862 := by
  rw [used_eq, ln_horn, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact h), List.getElem_map]; decide +kernel
theorem lenK_eq : ∀ L : List ℕ, lenK L = L.length
  | [] => rfl
  | _ :: L => congrArg Nat.succ (lenK_eq L)
theorem nthL_get : ∀ (L : List ℕ) (i : ℕ), nthL L i = L.getD i 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: L, i + 1 => by rw [List.getD_cons_succ]; exact nthL_get L i
/-- the words of the pool -/
def wds (R : List ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | i + 1, acc => wds R i (hornK i R :: acc)
theorem wordsK_eq (R : List ℕ) (f : List ℕ → ℕ) : ∀ n acc, wordsK R n f acc = f (wds R n acc)
  | 0, _ => rfl
  | n + 1, acc => by
    show frc (hornK n R) (fun q => wordsK R n f (q :: acc)) = _
    rw [frc_eq, wordsK_eq R f n]; rfl
theorem wds_get (R : List ℕ) : ∀ n acc i, (wds R n acc).getD i 0 = if i < n then hornK i R else acc.getD (i - n) 0
  | 0, acc, i => by rw [if_neg (Nat.not_lt_zero _)]; rfl
  | n + 1, acc, i => by
    show (wds R n (hornK n R :: acc)).getD i 0 = _
    rw [wds_get R n]
    rcases Nat.lt_trichotomy i n with h | rfl | h
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg (Nat.lt_irrefl _), if_pos (Nat.lt_succ_self _), Nat.sub_self, List.getD_cons_zero]
    · rw [if_neg (by omega), if_neg (by omega), show i - n = (i - (n + 1)) + 1 by omega, List.getD_cons_succ]
/-- the pool of the program -/
def plP (R : List ℕ) : FF := ⟨nthL (0 :: wds R 25 []), 0, 0, 0, 0, 0, usedK R⟩
theorem plP_q (R : List ℕ) {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ 25) : (plP R).q x = horn (x - 1) R := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le' h1
  show nthL (0 :: wds R 25 []) (x + 1) = _
  rw [nthL_get, List.getD_cons_succ, wds_get, if_pos (by omega)]; rfl
theorem finG_eq (T : FTab) (m : ℕ) (R : List ℕ) (p0 p1 p2 p3 : ℕ) : finG T m R p0 p1 p2 p3 = fin 9 m ⟨T.C, T.b, T.w, givR p0 p1 p2 p3⟩ (plP R) := by
  unfold finG
  rw [frc_eq, wordsK_eq, finV_eq]; rfl

theorem TabR.data {T : FTab} {w : Nat → Nat} {C : HC1.Dat} {DT dl th h0 b : ℕ} (G : TabR T w C DT dl th h0 b) (p0 p1 p2 p3 : ℕ) :
    TabR ⟨T.C, T.b, T.w, givR p0 p1 p2 p3⟩ w C DT dl th h0 b := ⟨G.rule, G.col, G.w16, G.giv, G.tb, G.th, G.wt, G.bd⟩

/-- **A pool that passes: none of its rows is the hull of a minimizer.** -/
theorem finG_ok {T : FTab} {w : Nat → Nat} {C : HC1.Dat} {DT dl th h0 b : ℕ} (G : TabR T w C DT dl th h0 b) (hC : TabOk 9 T.C (gv w)) (h07 : Known) {m : ℕ} {R : List ℕ} {p0 p1 p2 p3 : ℕ}
    (hR : R.length ≤ 512) (h : finG T m R p0 p1 p2 p3 = 0) : ∀ r ∈ R, Dead r := by
  intro r hr T' hT φ N
  obtain ⟨l, hl, e⟩ := List.mem_iff_getElem.mp hr
  have hl9 : l < 2 ^ 9 := by omega
  have key := fin_okN (G.data p0 p1 p2 p3) (by decide : 9 ≤ 16) hC h07 m (P := plP R) hl9 hT (φ := φ) ⟨N.inj, N.onto, fun x y x1 x2 y1 y2 => ?_⟩ (used_ln R hl)
  · rw [← finG_eq, h, ln_zero, Nat.zero_testBit] at key; cases key
  · rw [N.edge x y x1 x2 y1 y2, plP_q R x1 x2, ln_horn, List.getD_eq_getElem _ _ hl, e, ln_bit, decide_eq_true (by omega : y < 32), Bool.true_and]
    unfold AdR; rw [shl_bit _ x1]

/-! ## rows of a list and hulls -/
/-- a fitted hull code with the rows `ad` gives all neighbours of the triangulation -/
theorem fit_nb (h07 : Known) {Y : Config} (hY : minimizes Y) (A : Faceted Y) {T : Atlas} (hT : T = A.atlas ∨ T = Gen.flip A.atlas) {F : ℕ} {ad : ℕ → ℕ → Prop} (R : RowsF F ad)
    (D : Darts F) (fit : Gen.Fit T F) : ∃ φ, Nb T φ ad := by
  obtain ⟨φ, inj, tri⟩ := fit
  have L := lay_of inj tri
  have cnt := (tri_facts h07 hY A hT).2.2
  refine ⟨φ, inj, fun v => ?_, fun x y x1 x2 y1 y2 => ⟨fun e => ?_, fun e => ?_⟩⟩
  · have s : Function.Injective fun j : Label => φ (j.val + 1) := fun i j e =>
      Fin.ext (Nat.succ.inj (inj _ _ (by omega) (by omega) (by omega) (by omega) e))
    obtain ⟨j, e⟩ := Finite.injective_iff_surjective.mp s v
    exact ⟨j.val + 1, ⟨by omega, by omega⟩, e⟩
  · obtain ⟨z, hz⟩ := dt_surj L D cnt ⟨(φ x, φ y), e⟩
    have h := Subtype.ext_iff.mp hz
    have e1 : φ (Gen.fv F z) = φ x := congrArg Prod.fst h
    have e2 : φ (Gen.fv F (nx z)) = φ y := congrArg Prod.snd h
    have a := R.lab z z.2; have b := R.lab _ (nx_lt z.2)
    have := R.dart z z.2
    rwa [inj _ _ a.1 a.2 x1 x2 e1, inj _ _ b.1 b.2 y1 y2 e2] at this
  · obtain ⟨z, hz, e1, e2⟩ := R.all x y x1 x2 y1 y2 e
    rw [← e1, ← e2]; exact (L.tri z hz).a.edge

theorem Dead.noHull (h07 : Known) {r F : ℕ} (d : Dead r) (s : sameG r F = true) : Gen.NoHull F := by
  intro Y hY A _ f
  have R := sameG_ok s
  have D := HC1.darts_of (dartsG_darts (Gen.and_iff.mp s).1)
  rcases f with f | f
  · obtain ⟨φ, N⟩ := fit_nb h07 hY A (.inl rfl) R D f
    exact d _ ⟨Y, hY, A, .inl rfl⟩ φ N
  · obtain ⟨φ, N⟩ := fit_nb h07 hY A (.inr rfl) R D f
    exact d _ ⟨Y, hY, A, .inr rfl⟩ φ N

/-! ## blocks -/
/-- the rows of the block `B` with a bit in `G` are dead -/
def DeadB (B G : ℕ) : Prop := ∀ i < 256, G.testBit i = true → Dead (rowAt B i)
theorem DeadB.noSet (h07 : Known) {B H c G : ℕ} (d : DeadB B G) (s : sameB B H c = true) (hc : c ≤ 256) : Gen.NoSet H c G :=
  fun i hi b => (d i (by omega) b).noHull h07 (sameB_ok s i hi)

def selL (B G : ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | i + 1, acc => if Nat.beq (Nat.land (Nat.shiftRight G i) 1) 1 = true then selL B G i (rowAt B i :: acc) else selL B G i acc
theorem selK_eq (B G : ℕ) (f : List ℕ → Bool) : ∀ n acc, selK B G n f acc = f (selL B G n acc)
  | 0, _ => rfl
  | n + 1, acc => by
    show ite' _ (frc (rowAt B n) fun r => selK B G n f (r :: acc)) (selK B G n f acc) = _
    unfold selL
    split
    · rename_i h; rw [ite_t h, frc_eq, selK_eq B G f n]
    · rename_i h; rw [ite_f h, selK_eq B G f n]
theorem selL_old (B G : ℕ) {r : ℕ} : ∀ n acc, r ∈ acc → r ∈ selL B G n acc
  | 0, _, h => h
  | n + 1, acc, h => by
    unfold selL; split
    · exact selL_old B G n _ (List.mem_cons_of_mem _ h)
    · exact selL_old B G n _ h
theorem selL_new (B G : ℕ) {i : ℕ} (b : G.testBit i = true) : ∀ n acc, i < n → rowAt B i ∈ selL B G n acc
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, acc, h => by
    have t : i = n → Nat.beq (Nat.land (Nat.shiftRight G n) 1) 1 = true := by
      rintro rfl
      rw [Nat.beq_eq]
      have := Nat.testBit_eq_decide_div_mod_eq (x := G) (i := i)
      rw [b] at this
      have := of_decide_eq_true this.symm
      rw [show Nat.land (Nat.shiftRight G i) 1 = Nat.shiftRight G i % 2 from Nat.and_two_pow_sub_one_eq_mod _ 1, show Nat.shiftRight G i = G / 2 ^ i from Nat.shiftRight_eq_div_pow _ _]
      exact this
    unfold selL
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with q | q
    · split
      · exact selL_new B G b n _ q
      · exact selL_new B G b n _ q
    · rw [if_pos (t q), ← q]; exact selL_old B G i _ List.mem_cons_self
def selF : List (ℕ × ℕ) → List ℕ → List ℕ
  | [], acc => acc
  | p :: L, acc => selF L (selL p.1 p.2 256 acc)
theorem selA_eq (f : List ℕ → Bool) : ∀ L acc, selA f L acc = f (selF L acc)
  | [], _ => rfl
  | p :: L, acc => by
    show selK p.1 p.2 256 (fun a => selA f L a) acc = _
    rw [selK_eq, selA_eq f L]; rfl
theorem selF_old {r : ℕ} : ∀ (L : List (ℕ × ℕ)) acc, r ∈ acc → r ∈ selF L acc
  | [], _, h => h
  | p :: L, acc, h => selF_old L _ (selL_old p.1 p.2 256 _ h)
theorem selF_new {p : ℕ × ℕ} {i : ℕ} (hi : i < 256) (b : p.2.testBit i = true) : ∀ (L : List (ℕ × ℕ)) acc, p ∈ L → rowAt p.1 i ∈ selF L acc
  | [], _, h => absurd h List.not_mem_nil
  | q :: L, acc, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact selF_old L _ (selL_new _ _ b 256 _ hi)
    · exact selF_new hi b L _ h

/-- **The rows of a pool that passes are not the hulls of minimizers.** -/
theorem poolG_ok {T : FTab} {w : Nat → Nat} {C : HC1.Dat} {DT dl th h0 b : ℕ} (G : TabR T w C DT dl th h0 b) (hC : TabOk 9 T.C (gv w)) (h07 : Known) {m : ℕ} {L : List (ℕ × ℕ)} {p0 p1 p2 p3 : ℕ}
    (h : poolG T m L p0 p1 p2 p3 = true) : ∀ p ∈ L, DeadB p.1 p.2 := by
  unfold poolG at h
  rw [selA_eq, Bool.and_eq_true, Nat.beq_eq, lenK_eq] at h
  exact fun p hp i hi b => finG_ok G hC h07 (Nat.le_of_ble_eq_true h.1) h.2 _ (selF_new hi b L [] hp)
end T25.Lane.Hl
#print axioms T25.Lane.Hl.finG_ok
#print axioms T25.Lane.Hl.poolG_ok
#print axioms T25.Lane.Hl.DeadB.noSet
