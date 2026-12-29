import T25.GenXBank

/-! # The bank of the faster checker: the new state -/

noncomputable section
namespace T25.GenX
open T25.Gen T25.GenW CAP
open Hull27 Hull27.Atlas Finset
open scoped Classical

variable {T : Atlas} {s : ℕ → Label → ℕ} {v0 : Label} {C0 : Gen.Cls} {C : GenW.Cls} {V : View} {φ : ℕ → Label}
  {w b h i c D t st N : ℕ} {hs : List ℕ} {Hs : List (List ℕ)} {r : Ag}

theorem getQ_eq (C : GenW.Cls) {q : ℕ} (hq : q < 512) :
    getQ C q = C.t0.get q ∧ getQ C (512 + q) = C.t1.get q ∧ getQ C (1024 + q) = C.t2.get q := by
  have l : ∀ z, Nat.land z 511 = z % 512 := fun z => Nat.and_two_pow_sub_one_eq_mod z 9
  unfold getQ
  refine ⟨?_, ?_, ?_⟩
  all_goals rw [l]
  · rw [show Nat.ble q 511 = true from Nat.ble_eq.mpr (by omega), Nat.mod_eq_of_lt hq]
  · rw [show Nat.ble (512 + q) 511 = false from by rw [nble]; simp; omega, show Nat.ble (512 + q) 1023 = true from Nat.ble_eq.mpr (by omega), show (512 + q) % 512 = q by omega]
  · rw [show Nat.ble (1024 + q) 511 = false from by rw [nble]; simp; omega, show Nat.ble (1024 + q) 1023 = false from by rw [nble]; simp; omega,
      show (1024 + q) % 512 = q by omega]

/-- the table for the entry: root, neighbour of the root, another vertex -/
def tabE (C : GenW.Cls) (D t : ℕ) : Tr :=
  if iE D t = 1 then C.t0 else if Nat.land (Nat.shiftRight (ROW D t) 8) 1 = 1 then C.t1 else C.t2

theorem entX_eq (C : GenW.Cls) (hN : N < 78125) (o : Nat.land (Nat.shiftRight (ROW D t) 8) 1 ≤ 1) :
    entX C D t (8 * N) = pk fun j => tabVal4 (tabE C D t) (sE D t) (4 + eE D t) N j := by
  have e3 := eE_le (D := D) (t := t)
  have s3 := sE_le (D := D) (t := t)
  have ec : Nat.land (Nat.shiftRight (code D t) 11) 3 = eE D t := by
    unfold eE
    rw [show 3 = 2 ^ 2 - 1 by norm_num, land_pow, show Nat.shiftRight (code D t) 11 = Nat.shiftRight (code D t) 8 / 8 by
      rw [show Nat.shiftRight (code D t) 8 / 8 = Nat.shiftRight (Nat.shiftRight (code D t) 8) 3 from (Nat.shiftRight_eq_div_pow _ 3).symm, sh_add]]
    rfl
  set q := (4 + eE D t) % 4 + 4 * sE D t + 16 * (N / 3125)
  have hq : q < 512 := by omega
  have key : (Nat.rec (motive := fun _ => ℕ) 0 (fun q _ => getQ C q) (Nat.add (KQ D t) (Nat.mul 16 (Nat.div (8 * N) 25000))) : ℕ) = (tabE C D t).get q := by
    have e8 : Nat.mul 16 (Nat.div (8 * N) 25000) = 16 * (N / 3125) := by show 16 * (8 * N / 25000) = _; omega
    unfold KQ tabE
    rw [ec, e8, VR_eq, nbeq, sel_eq]
    show (Nat.rec (motive := fun _ => ℕ) 0 (fun q _ => getQ C q) ((if decide (8 * iE D t = 8) = true then 1 else 1025 - 512 * Nat.land (Nat.shiftRight (ROW D t) 8) 1) + (eE D t + 4 * sE D t) + 16 * (N / 3125)) : ℕ) = _
    obtain ⟨g0, g1, g2⟩ := getQ_eq C hq
    by_cases i1 : iE D t = 1
    · rw [if_pos i1, if_pos (by simp [i1]), show 1 + (eE D t + 4 * sE D t) + 16 * (N / 3125) = q + 1 by omega]; exact g0
    · rw [if_neg i1, if_neg (by simp; omega)]
      by_cases o1 : Nat.land (Nat.shiftRight (ROW D t) 8) 1 = 1
      · rw [if_pos o1, o1, show 1025 - 512 * 1 + (eE D t + 4 * sE D t) + 16 * (N / 3125) = 512 + q + 1 by omega]; exact g1
      · rw [if_neg o1, show Nat.land (Nat.shiftRight (ROW D t) 8) 1 = 0 by omega, show 1025 - 512 * 0 + (eE D t + 4 * sE D t) + 16 * (N / 3125) = 1024 + q + 1 by omega]; exact g2
  unfold entX
  rw [key, land_M4]
  refine packSum_congr _ _ fun j _ => ?_
  unfold tabVal4
  show Nat.shiftRight ((tabE C D t).get q) (16 * (8 * N % 25000)) / _ % _ = _
  rw [show 16 * (8 * N % 25000) = 128 * (N % 3125) by omega,
    show ∀ a k, Nat.shiftRight a k = a / 2 ^ k from fun a k => Nat.shiftRight_eq_div_pow a k, Nat.div_div_eq_div_mul, ← pow_add]

/-- The neighbours in cyclic order: word, walk and edges -/
theorem ring_word (R : Gen.Real T z0 V 0 (fun _ => False) Hs φ) {x : ℕ → ℕ} {n : ℕ} (hx : ∀ j < n + 1, x j ≠ 0) (ht : ∀ j < n, V.τ (x j) i = x (j + 1)) :
    V.word i (n + 1) (x 0) = (List.range (n + 1)).map (fun j => V.lab (x j)) ∧ V.walk i n (x 0) ≠ 0 := by
  induction n generalizing x with
  | zero => exact ⟨rfl, hx 0 (by omega)⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (x := fun j => x (j + 1)) (fun j hj => hx (j + 1) (by omega)) fun j hj => ht (j + 1) (by omega)
    refine ⟨?_, ?_⟩
    · conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      rw [View.word, ht 0 (by omega), h1]; rfl
    · rw [View.walk, ht 0 (by omega)]; exact h2

theorem bank_new (X : Ctx T z0 C0) (K : Slk T s v0 C) (S : St T s v0 w b hs) (e : Nat.land w (MR D t) = NR D t) :
    ∃ v, v = Nat.add b (entX C D t (Nat.shiftRight (Nat.mod (digs (Nat.mul (Nat.land w low) (CR D t))) M5) 256)) ∧
      St T s v0 (Nat.add w (KR D t)) v hs ∧ Nat.land (Nat.add v C.c) H4 = 0 := by
  obtain ⟨V, φ, Hs, R, E, rfl, hz⟩ := S
  obtain ⟨i1, iN, lab, mk, row, nz, one, s0, s1⟩ := test_eq E e
  have n25 := E.n28
  have e3 := eE_le (D := D) (t := t)
  have s3 := sE_le (D := D) (t := t)
  set i := iE D t
  set x := lt (cE D t)
  have ii : V.id i := ⟨i1, iN⟩
  have l0 : V.lab i = 4 + eE D t := by
    rw [E.lab i i1 (by omega), Gen.code] at lab
    split_ifs at lab <;> omega
  have hl : deg T (φ i) = 4 + eE D t := by rw [← R.lab i ii (by omega)]; exact l0
  have ht : ∀ j < 4 + eE D t, V.τ (x j) i = x (j + 1) := fun j hj => by
    have := row j hj
    rw [E.third (x j) i (Nat.lt_succ_iff.mp (lt_le _ _)) i1 (by omega)] at this; omega
  obtain ⟨hw, wz⟩ := ring_word (i := i) (n := 3 + eE D t) R (x := x) (fun j hj => nz j (by omega)) fun j hj => ht j (by omega)
  have ids : ∀ j < 4 + eE D t, V.id (x j) := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · exact (R.map.dom (x 0) i (by rw [ht 0 (by omega)]; exact nz 1 (by omega))).1
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have t1 := ht k (by omega)
      have := (R.map.dom (x k) i (by rw [t1]; exact nz (k + 1) hj)).2.2
      rwa [t1] at this
  have edge : ∀ j < 4 + eE D t, T.edge (φ i) (φ (x j)) := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · exact X.ht.rev (R.map.edge (x 0) i (by rw [ht 0 (by omega)]; exact nz 1 (by omega))).1
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have t1 := ht k (by omega)
      have r1 := R.map.rot (x k) i (by rw [t1]; exact nz (k + 1) hj)
      rw [t1] at r1
      exact (R.map.edge i (x (k + 1)) (by rw [r1]; exact nz k (by omega))).1
  -- the number of the word
  have hN : Nat.shiftRight (Nat.mod (digs (Nat.mul (Nat.land w low) (CR D t))) M5) 256 = 8 * wnum ((List.range (4 + eE D t)).map fun j => V.lab (x j)) := by
    rw [CR_eq]
    refine idx_eq (by omega) (by omega) ?_ (fun j _ => lt_le _ _) (fun j hj => ?_) fun j hj => ?_
    · rw [low_eq]; exact (Nat.mod_lt _ (by positivity)).trans_eq (by norm_num)
    · have := ids j hj
      rw [low_eq, byt_low (lt_le _ _)]; exact E.lab _ this.1 (this.2.trans (by omega))
    · have := ids j hj
      exact E.lab7 _ this.1 (this.2.trans (by omega))
  have lN : wnum ((List.range (4 + eE D t)).map fun j => V.lab (x j)) < 78125 := by
    refine (wnum_lt fun p hp => ?_).trans_le ?_
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
      have := ids j (List.mem_range.mp hj)
      have := E.lab7 (x j) this.1 (this.2.trans (by omega)); omega
    · rw [List.length_map, List.length_range]; exact (Nat.pow_le_pow_right (by norm_num) (show 4 + eE D t ≤ 7 by omega)).trans (by norm_num)
  rw [hN, entX_eq C lN (by rcases one with h | h <;> omega)]
  -- the values are at most the slack
  have q4 := E.q 4 le_rfl (by norm_num); have q7 := E.q 7 (by norm_num) le_rfl
  have q28 := E.q28 4; have q29 := E.q28 7
  have F := R.word (x := i) X.reg (3 + eE D t) (x 0) (ids 0 (by omega)) wz
  rw [show 3 + eE D t + 1 = 4 + eE D t by omega] at F hw
  have main : ∀ t' : Tr, TabOk t' (deg T (φ i)) →
      (∀ j < 4, ∀ u, T.edge (φ i) u → tabVal4 t' 3 (deg T (φ i)) (wnum (letters T (φ i) (deg T (φ i)) u)) j ≤ s j (φ i)) →
      ∀ j < 4, tabVal4 t' (sE D t) (4 + eE D t) (wnum ((List.range (4 + eE D t)).map fun j => V.lab (x j))) j ≤ s j (φ i) := by
    intro t' tab le j hj
    refine le_trans ?_ (le j hj _ (edge 0 (by omega)))
    rw [← hw]
    rw [hl] at tab ⊢
    refine tab j hj (sE D t) s3 _ _ (by rw [letters_len]) (F.imp fun p d ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.imp_right fun ⟨h4, h5⟩ => ⟨h4, fun k => ?_, fun k => ?_⟩⟩)
    · subst k
      by_contra k
      have := s0 (by omega)
      rw [show cnt 4 = 0 from rfl] at q4; omega
    · subst k
      by_contra k
      have := s1 (by omega)
      rw [show cnt 7 = 31 from rfl] at q7; omega
  have hv : ∀ j < 4, tabVal4 (tabE C D t) (sE D t) (4 + eE D t) (wnum ((List.range (4 + eE D t)).map fun j => V.lab (x j))) j ≤ s j (φ i) := by
    unfold tabE
    by_cases h1 : iE D t = 1
    · have p1 : φ i = v0 := by rw [show i = 1 from h1]; exact hz.1
      rw [if_pos h1]
      refine main _ ?_ ?_
      · rw [p1, K.d0]; exact K.tab0
      · rw [p1, K.d0]; exact K.le0
    · rw [if_neg h1]
      have reg := X.reg (φ i)
      split_ifs with o1
      · obtain ⟨j, hj, xj⟩ := (one.resolve_left (by omega)).2
        refine main _ (K.tab1 _ reg.1 reg.2) fun k hk u e => K.le1 k hk _ u ?_ e
        have := edge j hj
        rwa [xj, hz.1] at this
      · exact main _ (K.tab2 _ reg.1 reg.2) fun j hj u e => K.le2 j hj _ u (fun h => h1 (R.map.inj i 1 ii ⟨le_rfl, E.n1⟩ (h.trans hz.1.symm))) e
  obtain ⟨R2, hz2⟩ := hz.marked R ii mk hv
  obtain ⟨B, hc, hB1, hB2⟩ := K.bud
  obtain ⟨β, eb, bd⟩ := hz2.budget R2 hB2
  refine ⟨_, rfl, ⟨_, φ, Hs, R2, ?_, rfl, hz2⟩, ?_⟩
  · rw [K_eq]; exact E.one_mark i1 iN mk
  · rw [eb]; exact lanes_ok bd hB1 hc
end T25.GenX
