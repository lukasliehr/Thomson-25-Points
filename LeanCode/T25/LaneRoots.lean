import T25.LaneRoot
import T25.LaneRootsK
import T25.LaneCutOk
import T25.LaneIo
import T25.LaneClass
/-! Start pools with many roots, and the end theorem of a class: tables, start pools, units and the test of the finished hulls close the roots. -/
namespace T25.Lane
open T25.Hull27 T25.Hull27.Atlas Finset
variable {T : Atlas} {σ : ℕ → Label → ℕ} {v0 : Label} {W : GenW.Cls} {N : List ℕ} {R : List (List ℕ)} {S : PL} {k : ℕ} {rt : List ℕ}

theorem rootsL_ok : ∀ {R : List (List ℕ)} {i : ℕ}, rootsL W N S R i = true → ∀ j < R.length, rootB W N (R.getD j []) (vw S (i + j)) = true
  | [], _, _, j, h => absurd h (Nat.not_lt_zero j)
  | a :: R, i, h, j, hj => by
    have h : (rootB W N a (vw S i) && rootsL W N S R (Nat.succ i)) = true := h
    rw [Bool.and_eq_true] at h
    cases j with
    | zero => exact h.1
    | succ j =>
      have := rootsL_ok h.2 j (Nat.lt_of_succ_lt_succ hj)
      rw [Nat.succ_add_eq_add_succ] at this; exact this
theorem rowsB_ok {B : ℕ} : ∀ {n : ℕ}, rowsB S B n = true → ∀ i ≤ n, S.q i < B ∧ S.t i < B
  | 0, h, i, hi => by
    have h : (Nat.ble (Nat.succ (S.q 0)) B && Nat.ble (Nat.succ (S.t 0)) B) = true := h
    rw [Bool.and_eq_true] at h
    obtain rfl : i = 0 := by omega
    exact ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2⟩
  | n + 1, h, i, hi => by
    have h : ((Nat.ble (Nat.succ (S.q (Nat.succ n))) B && Nat.ble (Nat.succ (S.t (Nat.succ n))) B) && rowsB S B n) = true := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    by_cases c : i ≤ n
    · exact rowsB_ok h.2 i c
    · obtain rfl : i = n + 1 := by omega
      exact ⟨Nat.le_of_ble_eq_true h.1.1, Nat.le_of_ble_eq_true h.1.2⟩
theorem restB_ok {B : ℕ} (h : restB S B = true) : ∀ i : Ix, (∀ j, i ≠ .q j) → (∀ j, i ≠ .t j) → S.get i < B := by
  have h : (Nat.ble (Nat.succ S.o1) B && (Nat.ble (Nat.succ S.o2) B && (Nat.ble (Nat.succ S.l2) B && (Nat.ble (Nat.succ S.l1) B && (Nat.ble (Nat.succ S.l0) B && (Nat.ble (Nat.succ S.k2) B &&
    (Nat.ble (Nat.succ S.k1) B && (Nat.ble (Nat.succ S.k0) B && (Nat.ble (Nat.succ S.qq) B && (Nat.ble (Nat.succ S.u) B && (Nat.ble (Nat.succ S.p) B && (Nat.ble (Nat.succ S.b0) B &&
    (Nat.ble (Nat.succ S.b1) B && (Nat.ble (Nat.succ S.a) B && (Nat.ble (Nat.succ S.b) B && (Nat.ble (Nat.succ S.na) B && (Nat.ble (Nat.succ S.nb) B && (Nat.ble (Nat.succ S.x) B && true)))))))))))))))))) = true := h
  simp only [Bool.and_eq_true] at h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, -⟩ := h
  intro i h1 h2
  cases i with
  | q j => exact absurd rfl (h1 j)
  | t j => exact absurd rfl (h2 j)
  | _ => first
    | exact Nat.le_of_ble_eq_true a1 | exact Nat.le_of_ble_eq_true a2 | exact Nat.le_of_ble_eq_true a3 | exact Nat.le_of_ble_eq_true a4 | exact Nat.le_of_ble_eq_true a5 | exact Nat.le_of_ble_eq_true a6
    | exact Nat.le_of_ble_eq_true a7 | exact Nat.le_of_ble_eq_true a8 | exact Nat.le_of_ble_eq_true a9 | exact Nat.le_of_ble_eq_true a10 | exact Nat.le_of_ble_eq_true a11 | exact Nat.le_of_ble_eq_true a12
    | exact Nat.le_of_ble_eq_true a13 | exact Nat.le_of_ble_eq_true a14 | exact Nat.le_of_ble_eq_true a15 | exact Nat.le_of_ble_eq_true a16 | exact Nat.le_of_ble_eq_true a17 | exact Nat.le_of_ble_eq_true a18
structure RootsS (W : GenW.Cls) (N : List ℕ) (R : List (List ℕ)) (S : PL) : Prop where
  root : ∀ i < R.length, rootB W N (R.getD i []) (vw S i) = true
  lt : ∀ i, S.get i < 2 ^ (32 * R.length)
theorem rootsB_ok (h : rootsB W N R S = true) (hz : ∀ i, 25 < i → S.q i = 0 ∧ S.t i = 0) : RootsS W N R S := by
  have h : (rootsL W N S R 0 && (rowsB S (Nat.shiftLeft 1 (Nat.mul 32 R.length)) 25 && restB S (Nat.shiftLeft 1 (Nat.mul 32 R.length)))) = true := h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have e : Nat.shiftLeft 1 (Nat.mul 32 R.length) = 2 ^ (32 * R.length) := by rw [shl_def, Nat.shiftLeft_eq, Nat.one_mul]; rfl
  rw [e] at h
  refine ⟨fun i hi => by have := rootsL_ok h.1 i hi; rwa [Nat.zero_add] at this, fun i => ?_⟩
  have p := Nat.two_pow_pos (32 * R.length)
  cases i with
  | q i =>
    by_cases c : i ≤ 25
    · exact (rowsB_ok h.2.1 i c).1
    · show S.q i < _; rw [(hz i (by omega)).1]; exact p
  | t i =>
    by_cases c : i ≤ 25
    · exact (rowsB_ok h.2.1 i c).2
    · show S.t i < _; rw [(hz i (by omega)).2]; exact p
  | _ => exact restB_ok h.2.2 _ (fun _ q => by cases q) fun _ q => by cases q
theorem vw_hz (hz : ∀ i, 25 < i → S.q i = 0 ∧ S.t i = 0) (l : ℕ) : ∀ i, 25 < i → (vw S l).q i = 0 ∧ (vw S l).t i = 0 := fun i hi => by
  show ln (S.q i) l = 0 ∧ ln (S.t i) l = 0
  rw [(hz i hi).1, (hz i hi).2, ln_zero]; exact ⟨rfl, rfl⟩
/-- the start pool is a pool -/
theorem roots_wf (h : rootsB W N R S = true) (hz : ∀ i, 25 < i → S.q i = 0 ∧ S.t i = 0) (hk : R.length ≤ 2 ^ k) : Wf k S := by
  have G := rootsB_ok h hz
  have z : ∀ i l, R.length ≤ l → ln (S.get i) l = 0 := fun i l hl => fd_of_lt (w := 32) (G.lt i) hl
  have a : ∀ i l, l < R.length → ln (S.get i) l < 2 ^ 31 := fun i l hl => by
    have := all_iff.1 ((rootB_ok (G.root l hl)).all (vw_hz hz l)) i
    unfold vw at this; rwa [get_map] at this
  refine wf_of (fun i => ok_of_ln fun l hl => z i l (hk.trans hl)) (fun i l => ?_) fun i l e => ?_
  · rcases Nat.lt_or_ge l R.length with q | q
    · exact a i l q
    · rw [z i l q]; decide
  · rcases Nat.lt_or_ge l R.length with q | q
    · have : ln S.u l = 510 := (rootB_ok (G.root l q)).w.u
      rw [this] at e; cases e
    · exact z i l q
/-- a triangulation with one of the roots is live in the start pool -/
theorem roots_ex (r : T.Regular) (pure : T.Pure) (cap : Gen.Cap T) (K : GenW.Slk T σ v0 W) (hN : ∀ k, 4 ≤ k → k ≤ 7 → Gen.num T k = Gen.cn N k) (hr : rt ∈ R) (H : GenW.Has T v0 rt)
    (h : rootsB W N R S = true) (hz : ∀ i, 25 < i → S.q i = 0 ∧ S.t i = 0) : Ex (Liv T σ (budOf W) v0) S := by
  have G := rootsB_ok h hz
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have b := G.root i hi
  rw [List.getD_eq_getElem _ _ hi] at b
  obtain ⟨φ, h1, F, hx⟩ := root_fit r pure cap K hN H b (vw_hz hz i)
  rw [vw_zero ((rootB_ok b).all (vw_hz hz i))] at F hx
  exact ⟨i, by rw [show ln S.u i = (vw S i).u from rfl, F.u]; decide, .inl ⟨hx, φ, 8, h1, F, .inl hx⟩⟩

/-! ## the end theorem -/
theorem pl_hz (S : FL) : ∀ i, 25 < i → S.pl.q i = 0 ∧ S.pl.t i = 0
  | i, h => by obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 26 ≤ i from h); exact ⟨rfl, rfl⟩
/-- everything of a class that does not depend on the root: the iteration `I` is the program with tables `Ct` that belong to `W`; `E` is a test of the finished hulls -/
structure ClsOk (W : GenW.Cls) (P : Atlas → Prop) (N : List ℕ) (Ct : ℕ → Tab) (I : Nat → Nat → Nat → FL → FL → FL → T25.Lane.GL → Io) (E : Nat → T25.Lane.GL → Nat) (C : Pol) : Prop where
  km : C.km ≤ 16
  tab : ∀ k, C.kn ≤ k → k ≤ C.km → TabOk k (Ct k) (gOf W)
  it : ∀ k it P Z A F, C.kn ≤ k → k ≤ C.km → I k (ones k) it P Z A F = ioS Ct k (ones k) it P Z A F
  test : ∀ (T : Atlas), Gen.Ctx T GenW.z0 GenW.free0 → Gen.Cap T → (∀ k, 4 ≤ k → k ≤ 7 → Gen.num T k = Gen.cn N k) → P T → TestOk (Fin T) E C.kn C.km
variable {P : Atlas → Prop} {Ct : ℕ → Tab} {I : Nat → Nat → Nat → FL → FL → FL → T25.Lane.GL → Io} {E : Nat → T25.Lane.GL → Nat} {C : Pol} {f : ℕ} {S : FL}
theorem ClsOk.none (H : ClsOk W P N Ct I E C) (hk : R.length ≤ 2 ^ k) (h : rootsB W N R S.pl = true)
    (go : ∀ (T : Atlas) (σ : ℕ → Label → ℕ) (v0 : Label), Wf k S.pl → StepOk (Liv T σ (budOf W) v0) (Fin T) I C.kn C.km → TestOk (Fin T) E C.kn C.km → ¬Ex (Liv T σ (budOf W) v0) S.pl) : ShutsP W P N R := by
  intro r hr T σ v0 X cap K hN no Hr
  have s := io_ok (W := W) (v0 := v0) (bud := budOf W) (s := σ) X (cap.lone v0) H.km H.tab K (fun j hj => budOf_ok K (by omega)) H.it
  exact go T σ v0 (roots_wf h (pl_hz S) hk) s (H.test T X cap hN no) (roots_ex X.ht.toRegular X.pure cap K hN hr Hr h (pl_hz S))
/-- **roots that are one unit** -/
theorem ClsOk.one (H : ClsOk W P N Ct I E C) (h1 : C.kn ≤ k) (h2 : k ≤ C.km) (hk : R.length ≤ 2 ^ k) (h : rootsB W N R S.pl = true) (g : (runP I E C f k S []).good = true) : ShutsP W P N R :=
  H.none hk h fun T σ v0 w s e => one_ok (loc_liv T σ (budOf W) v0) s e h1 h2 w g
/-- **roots with a tree of cuts** -/
theorem ClsOk.cuts (H : ClsOk W P N Ct I E C) (h1 : C.kn ≤ k) (h2 : k ≤ C.km) (hk : R.length ≤ 2 ^ k) (h : rootsB W N R S.pl = true) {t : Kd} {n w : ℕ} (hc : t.chk C.kn C.km w 0 = true)
    (g : AllL (fun p => (runP I E C f k S p).good = true) (t.paths n w)) : ShutsP W P N R :=
  H.none hk h fun T σ v0 wP s e => cuts_ok (loc_liv T σ (budOf W) v0) (loc_fin T) s e hc h1 h2 wP g
end T25.Lane
