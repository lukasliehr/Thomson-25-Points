import T25.LaneSettleW
import T25.LaneGeo
/-! `settle`, second part: the forced degrees are right, the state stays a part of the triangulation. -/
namespace T25.Lane
open T25.Hull27 T25.Hull27.Atlas Finset
variable {T : Atlas} {s : ℕ → Label → ℕ} {bud : ℕ → ℕ} {φ : ℕ → Label} {n k l : ℕ} {P w : PL} {σ : Label → ℕ} {C0 : Gen.Cls}

theorem num_le (T : Atlas) (h : ℕ) : Gen.num T h ≤ 25 := (card_le_univ _).trans (by decide)
theorem fit_byte (F : Fit T s bud φ n w) {h : ℕ} (hh : h < 4) : w.qq / 2 ^ (8 * h) % 256 ≤ 25 := by
  have := F.qq h hh; have := num_le T (4 + h); omega
/-- the bits 7, 15, 23, 31 of `qq` are free in a live lane -/
theorem fit_qq (F : Fit T s bud φ n w) : Nat.land w.qq 2155905152 = 0 := by
  have h0 := fit_byte F (h := 0) (by omega)
  have h1 := fit_byte F (h := 1) (by omega)
  have h2 := fit_byte F (h := 2) (by omega)
  have h3 := fit_byte F (h := 3) (by omega)
  have := F.qt
  norm_num at h0 h1 h2 h3
  exact (and_top _ F.qt).2 (by omega)
/-- number of elements of a word as a number of labels -/
def cl (n f : ℕ) : ℕ := ((Icc 1 n).filter fun x => f.testBit x = true).card
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 0 in
theorem se_bits : ∀ (L2 L1 L0 f4 f5 f6 f7 : Bool), (L1 = true → L2 = true) → (L0 = true → L2 = true) → (L2 = true → f4 = false ∧ f5 = false ∧ f6 = false ∧ f7 = false) →
    (f4 = true → f5 = false ∧ f6 = false ∧ f7 = false) → (f5 = true → f6 = false ∧ f7 = false) → (f6 = true → f7 = false) →
    (fun (l2 : Bool) (d : ℕ) => ((l2 = true ∧ d = 0) ↔ (L2 = true ∧ 2 * L1.toNat + L0.toNat = 0) ∨ f4 = true) ∧ ((l2 = true ∧ d = 1) ↔ (L2 = true ∧ 2 * L1.toNat + L0.toNat = 1) ∨ f5 = true) ∧
      ((l2 = true ∧ d = 2) ↔ (L2 = true ∧ 2 * L1.toNat + L0.toNat = 2) ∨ f6 = true) ∧ ((l2 = true ∧ d = 3) ↔ (L2 = true ∧ 2 * L1.toNat + L0.toNat = 3) ∨ f7 = true) ∧
      ((L1 || (f6 || f7)) = true → l2 = true) ∧ ((L0 || (f5 || f7)) = true → l2 = true))
      (L2 || ((f4 || f5) || (f6 || f7))) (2 * (L1 || (f6 || f7)).toNat + (L0 || (f5 || f7)).toNat) := by
  decide +kernel
theorem by_dig {q a b c d : ℕ} (hq : q = a + 256 * b + 65536 * c + 16777216 * d) (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) :
    q % 256 = a ∧ q / 256 % 256 = b ∧ q / 65536 % 256 = c ∧ q / 16777216 % 256 = d := by subst hq; omega
/-- subtraction byte by byte -/
theorem by_sub {q c0 c1 c2 c3 : ℕ} (t : q < 2 ^ 32) (h0 : c0 ≤ q % 256) (h1 : c1 ≤ q / 256 % 256) (h2 : c2 ≤ q / 65536 % 256) (h3 : c3 ≤ q / 16777216 % 256) :
    ∃ Q, q = Q + (c0 + 256 * c1 + 65536 * c2 + 16777216 * c3) ∧ Q < 2 ^ 32 ∧ Q % 256 + c0 = q % 256 ∧ Q / 256 % 256 + c1 = q / 256 % 256 ∧ Q / 65536 % 256 + c2 = q / 65536 % 256 ∧
      Q / 16777216 % 256 + c3 = q / 16777216 % 256 := by
  have e : q = q % 256 + 256 * (q / 256 % 256) + 65536 * (q / 65536 % 256) + 16777216 * (q / 16777216 % 256) := by omega
  have l0 : q % 256 < 256 := Nat.mod_lt _ (by decide)
  have l1 : q / 256 % 256 < 256 := Nat.mod_lt _ (by decide)
  have l2 : q / 65536 % 256 < 256 := Nat.mod_lt _ (by decide)
  have l3 : q / 16777216 % 256 < 256 := Nat.mod_lt _ (by decide)
  generalize q % 256 = a0 at *; generalize q / 256 % 256 = a1 at *; generalize q / 65536 % 256 = a2 at *; generalize q / 16777216 % 256 = a3 at *
  obtain ⟨m0, m1, m2, m3⟩ := by_dig (q := (a0 - c0) + 256 * (a1 - c1) + 65536 * (a2 - c2) + 16777216 * (a3 - c3)) rfl (by omega) (by omega) (by omega) (by omega)
  refine ⟨(a0 - c0) + 256 * (a1 - c1) + 65536 * (a2 - c2) + 16777216 * (a3 - c3), by omega, by omega, ?_⟩
  rw [m0, m1, m2, m3]; omega
/-- labels get a new degree -/
theorem se_fit (F : Fit T s bud φ n w) {f4 f5 f6 f7 : ℕ}
    (h4 : ∀ x, f4.testBit x = true → Lb n x ∧ w.l2.testBit x = false ∧ Gen.deg T (φ x) = 4) (h5 : ∀ x, f5.testBit x = true → Lb n x ∧ w.l2.testBit x = false ∧ Gen.deg T (φ x) = 5)
    (h6 : ∀ x, f6.testBit x = true → Lb n x ∧ w.l2.testBit x = false ∧ Gen.deg T (φ x) = 6) (h7 : ∀ x, f7.testBit x = true → Lb n x ∧ w.l2.testBit x = false ∧ Gen.deg T (φ x) = 7) :
    ∃ Q', Nat.land Q' 2155905152 = 0 ∧ w.qq = Q' + (cl n f4 + 256 * cl n f5 + 65536 * cl n f6 + 16777216 * cl n f7) ∧
      Fit T s bud φ n { w with qq := Q', l2 := Nat.lor w.l2 (Nat.lor (Nat.lor f4 f5) (Nat.lor f6 f7)), l1 := Nat.lor w.l1 (Nat.lor f6 f7), l0 := Nat.lor w.l0 (Nat.lor f5 f7) } := by
  have B := fun x => se_bits (w.l2.testBit x) (w.l1.testBit x) (w.l0.testBit x) (f4.testBit x) (f5.testBit x) (f6.testBit x) (f7.testBit x) (F.l1 x) (F.l0 x)
    (fun e => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← Bool.not_eq_true] <;> intro q
      · have := (h4 x q).2.1; rw [e] at this; cases this
      · have := (h5 x q).2.1; rw [e] at this; cases this
      · have := (h6 x q).2.1; rw [e] at this; cases this
      · have := (h7 x q).2.1; rw [e] at this; cases this)
    (fun e => by
      have := (h4 x e).2.2
      refine ⟨?_, ?_, ?_⟩ <;> rw [← Bool.not_eq_true] <;> intro q
      · have := (h5 x q).2.2; omega
      · have := (h6 x q).2.2; omega
      · have := (h7 x q).2.2; omega)
    (fun e => by
      have := (h5 x e).2.2
      refine ⟨?_, ?_⟩ <;> rw [← Bool.not_eq_true] <;> intro q
      · have := (h6 x q).2.2; omega
      · have := (h7 x q).2.2; omega)
    (fun e => by
      have := (h6 x e).2.2
      rw [← Bool.not_eq_true]; intro q
      have := (h7 x q).2.2; omega)
  have b2 : ∀ x, (Nat.lor w.l2 (Nat.lor (Nat.lor f4 f5) (Nat.lor f6 f7))).testBit x = (w.l2.testBit x || ((f4.testBit x || f5.testBit x) || (f6.testBit x || f7.testBit x))) := fun x => by
    simp only [lor_def, Nat.testBit_or]
  have b1 : ∀ x, (Nat.lor w.l1 (Nat.lor f6 f7)).testBit x = (w.l1.testBit x || (f6.testBit x || f7.testBit x)) := fun x => by simp only [lor_def, Nat.testBit_or]
  have b0 : ∀ x, (Nat.lor w.l0 (Nat.lor f5 f7)).testBit x = (w.l0.testBit x || (f5.testBit x || f7.testBit x)) := fun x => by simp only [lor_def, Nat.testBit_or]
  -- old and new labels of one degree
  have key : ∀ (h f : ℕ), h < 4 → (∀ x, f.testBit x = true → Lb n x ∧ w.l2.testBit x = false ∧ Gen.deg T (φ x) = 4 + h) →
      ((Icc 1 n).filter fun x => (w.l2.testBit x = true ∧ letr w.l1 w.l0 x = h) ∨ f.testBit x = true).card = ((Icc 1 n).filter fun x => w.l2.testBit x = true ∧ letr w.l1 w.l0 x = h).card + cl n f ∧
      ((Icc 1 n).filter fun x => w.l2.testBit x = true ∧ letr w.l1 w.l0 x = h).card + cl n f ≤ Gen.num T (4 + h) := by
    intro h f hh hf
    have e : ((Icc 1 n).filter fun x => (w.l2.testBit x = true ∧ letr w.l1 w.l0 x = h) ∨ f.testBit x = true).card = ((Icc 1 n).filter fun x => w.l2.testBit x = true ∧ letr w.l1 w.l0 x = h).card + cl n f := by
      rw [filter_or, card_union_of_disjoint]; rfl
      rw [disjoint_left]; intro x h1 h2
      have a := (mem_filter.1 h1).2.1; rw [(hf x (mem_filter.1 h2).2).2.1] at a; cases a
    refine ⟨e, ?_⟩
    rw [← e, ← card_image_of_injOn (f := φ)]
    · refine card_le_card fun v hv => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases (mem_filter.1 hx).2 with q | q
      · rw [(F.l2 x q.1).2, q.2]
      · exact (hf x q).2.2
    · intro x hx y hy q
      exact F.inj x y (mem_Icc.1 (mem_filter.1 hx).1) (mem_Icc.1 (mem_filter.1 hy).1) q
  have k0 := key 0 f4 (by omega) h4
  have k1 := key 1 f5 (by omega) h5
  have k2 := key 2 f6 (by omega) h6
  have k3 := key 3 f7 (by omega) h7
  have q0 := F.qq 0 (by omega); have q1 := F.qq 1 (by omega); have q2 := F.qq 2 (by omega); have q3 := F.qq 3 (by omega)
  have n0 := num_le T (4 + 0); have n1 := num_le T (4 + 1); have n2 := num_le T (4 + 2); have n3 := num_le T (4 + 3)
  have qt := F.qt
  generalize cl n f4 = c0 at *; generalize cl n f5 = c1 at *; generalize cl n f6 = c2 at *; generalize cl n f7 = c3 at *
  set d0 := ((Icc 1 n).filter fun x => w.l2.testBit x = true ∧ letr w.l1 w.l0 x = 0).card
  set d1 := ((Icc 1 n).filter fun x => w.l2.testBit x = true ∧ letr w.l1 w.l0 x = 1).card
  set d2 := ((Icc 1 n).filter fun x => w.l2.testBit x = true ∧ letr w.l1 w.l0 x = 2).card
  set d3 := ((Icc 1 n).filter fun x => w.l2.testBit x = true ∧ letr w.l1 w.l0 x = 3).card
  norm_num at q0 q1 q2 q3 k0 k1 k2 k3 n0 n1 n2 n3
  obtain ⟨Q', hQ, t, y0, y1, y2, y3⟩ := by_sub (c0 := c0) (c1 := c1) (c2 := c2) (c3 := c3) qt (by omega) (by omega) (by omega) (by omega)
  refine ⟨Q', (and_top _ t).2 (by have : Q' / 16777216 % 256 = Q' / 16777216 := Nat.mod_eq_of_lt (by omega); omega), hQ, { F with l2 := fun x hx => ?_, l1 := fun x hx => ?_, l0 := fun x hx => ?_, qq := ?_, qt := t, l21 := (b2 1).trans (by rw [F.l21]; rfl) }⟩
  · have B := B x
    simp only [← b2, ← b1, ← b0] at B
    have hx : (Nat.lor w.l2 (Nat.lor (Nat.lor f4 f5) (Nat.lor f6 f7))).testBit x = true := hx
    have r := letr_le (Nat.lor w.l1 (Nat.lor f6 f7)) (Nat.lor w.l0 (Nat.lor f5 f7)) x
    show Lb n x ∧ Gen.deg T (φ x) = 4 + letr (Nat.lor w.l1 (Nat.lor f6 f7)) (Nat.lor w.l0 (Nat.lor f5 f7)) x
    have c : letr (Nat.lor w.l1 (Nat.lor f6 f7)) (Nat.lor w.l0 (Nat.lor f5 f7)) x = 0 ∨ letr (Nat.lor w.l1 (Nat.lor f6 f7)) (Nat.lor w.l0 (Nat.lor f5 f7)) x = 1 ∨
      letr (Nat.lor w.l1 (Nat.lor f6 f7)) (Nat.lor w.l0 (Nat.lor f5 f7)) x = 2 ∨ letr (Nat.lor w.l1 (Nat.lor f6 f7)) (Nat.lor w.l0 (Nat.lor f5 f7)) x = 3 := by omega
    rcases c with c | c | c | c <;> rw [c]
    · rcases B.1.1 ⟨hx, c⟩ with q | q
      · have := F.l2 x q.1; rwa [show letr w.l1 w.l0 x = 0 from q.2] at this
      · exact ⟨(h4 x q).1, (h4 x q).2.2⟩
    · rcases B.2.1.1 ⟨hx, c⟩ with q | q
      · have := F.l2 x q.1; rwa [show letr w.l1 w.l0 x = 1 from q.2] at this
      · exact ⟨(h5 x q).1, (h5 x q).2.2⟩
    · rcases B.2.2.1.1 ⟨hx, c⟩ with q | q
      · have := F.l2 x q.1; rwa [show letr w.l1 w.l0 x = 2 from q.2] at this
      · exact ⟨(h6 x q).1, (h6 x q).2.2⟩
    · rcases B.2.2.2.1.1 ⟨hx, c⟩ with q | q
      · have := F.l2 x q.1; rwa [show letr w.l1 w.l0 x = 3 from q.2] at this
      · exact ⟨(h7 x q).1, (h7 x q).2.2⟩
  · exact (b2 x).trans ((B x).2.2.2.2.1 ((b1 x).symm.trans hx))
  · exact (b2 x).trans ((B x).2.2.2.2.2 ((b0 x).symm.trans hx))
  · have E : ∀ (h f : ℕ), h < 4 → (∀ x, ((Nat.lor w.l2 (Nat.lor (Nat.lor f4 f5) (Nat.lor f6 f7))).testBit x = true ∧ letr (Nat.lor w.l1 (Nat.lor f6 f7)) (Nat.lor w.l0 (Nat.lor f5 f7)) x = h) ↔
        ((w.l2.testBit x = true ∧ letr w.l1 w.l0 x = h) ∨ f.testBit x = true)) →
        ((Icc 1 n).filter fun x => (Nat.lor w.l2 (Nat.lor (Nat.lor f4 f5) (Nat.lor f6 f7))).testBit x = true ∧ letr (Nat.lor w.l1 (Nat.lor f6 f7)) (Nat.lor w.l0 (Nat.lor f5 f7)) x = h).card =
        ((Icc 1 n).filter fun x => (w.l2.testBit x = true ∧ letr w.l1 w.l0 x = h) ∨ f.testBit x = true).card := fun h f _ H => by
      exact congrArg card (filter_congr fun x _ => H x)
    have B' := B
    simp only [← b2, ← b1, ← b0] at B'
    intro h hh
    show Q' / 2 ^ (8 * h) % 256 + ((Icc 1 n).filter fun x => (Nat.lor w.l2 (Nat.lor (Nat.lor f4 f5) (Nat.lor f6 f7))).testBit x = true ∧ letr (Nat.lor w.l1 (Nat.lor f6 f7)) (Nat.lor w.l0 (Nat.lor f5 f7)) x = h).card = Gen.num T (4 + h)
    have c : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 := by omega
    rcases c with rfl | rfl | rfl | rfl
    · rw [E 0 f4 hh fun x => (B' x).1, k0.1]; norm_num; omega
    · rw [E 1 f5 hh fun x => (B' x).2.1, k1.1]; norm_num; omega
    · rw [E 2 f6 hh fun x => (B' x).2.2.1, k2.1]; norm_num; omega
    · rw [E 3 f7 hh fun x => (B' x).2.2.2.1, k3.1]; norm_num; omega
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 0 in
/-- the case table of `settle`: `2 e1 + e0` = degree - 4 -/
theorem se_tab : ∀ (o l u k2 k1 k0 p0 p1 p2 p3 e1 e0 : Bool),
    ((o && !l) = true → (bif e1 then (bif e0 then p3 else p2) else (bif e0 then p1 else p0)) = true ∧ 4 * k2.toNat + 2 * k1.toNat + k0.toNat ≤ 4 + (2 * e1.toNat + e0.toNat)) →
    ((u && !l && !o) = true → 4 * k2.toNat + 2 * k1.toNat + k0.toNat = 4 + (2 * e1.toNat + e0.toNat)) →
    (fun U C : Bool => (fun g5 g6 g7 : Bool => (fun o4 o5 o6 o7 : Bool =>
      (((o4 && !(o5 || (o6 || o7))) || ((C && k2) && !(k1 || k0))) = true → (U || C) = true ∧ l = false ∧ 2 * e1.toNat + e0.toNat = 0) ∧
      (((o5 && !(o4 || (o6 || o7))) || ((C && g5) && !k1)) = true → (U || C) = true ∧ l = false ∧ 2 * e1.toNat + e0.toNat = 1) ∧
      (((o6 && !(o4 || (o5 || o7))) || ((C && g6) && !k0)) = true → (U || C) = true ∧ l = false ∧ 2 * e1.toNat + e0.toNat = 2) ∧
      (((o7 && !(o4 || (o5 || o6))) || (C && g7)) = true → (U || C) = true ∧ l = false ∧ 2 * e1.toNat + e0.toNat = 3) ∧
      ((U && !((o4 || o5) || (o6 || o7))) || (C && !k2)) = false)
      ((U && p0) && !g5) ((U && p1) && !g6) ((U && p2) && !g7) (U && p3)) (k2 && (k1 || k0)) (k2 && k1) ((k2 && k1) && k0)) (o && !l) ((u && !l) && !o) := by
  decide +kernel
/-- number of elements of a lane as a number of labels -/
theorem pc_card {X : ℕ} (h : Ok k X) (h' : Lo X) (hX : ∀ x, (ln X l).testBit x = true → Lb n x) : ln (pc (ones k) X) l = cl n (ln X l) := by
  rw [ln_pc h h', cl]
  have e : ((List.range 31).filter (ln X l).testBit).length = ((range 31).filter fun x => (ln X l).testBit x = true).card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    congr 1; ext x; simp
  rw [e]; congr 1; ext x
  simp only [mem_filter, mem_range, mem_Icc]
  exact ⟨fun q => ⟨hX x q.2, q.2⟩, fun q => ⟨lt31_of_lo h' q.2, q.2⟩⟩
theorem bit_u (F : Fit T s bud φ n w) (x : ℕ) : w.u.testBit x = true ↔ Lb n x := by
  rw [F.u, Nat.testBit_two_pow_sub_succ (x := 1) (Nat.one_lt_two_pow (by omega))]
  rcases x with _ | x
  · simp [Lb]
  · simp [Lb, Nat.testBit_succ]
theorem opn_lb (F : Fit T s bud φ n w) {x y : ℕ} (h : opn w x y) : Lb n x ∧ Lb n y := (F.dom _ _ h.1).symm
/-- a label without degree has a free place among the vertices of its degree -/
theorem fit_free (F : Fit T s bud φ n w) {x e : ℕ} (hx : Lb n x) (hl2 : w.l2.testBit x = false) (he : e < 4) (d : Gen.deg T (φ x) = 4 + e) :
    1 ≤ w.qq / 2 ^ (8 * e) % 256 := by
  have q := F.qq e he
  have : ((Icc 1 n).filter fun x => w.l2.testBit x = true ∧ letr w.l1 w.l0 x = e).card < Gen.num T (4 + e) := by
    rw [← card_image_of_injOn (f := φ) (fun a ha b hb q => F.inj a b (mem_Icc.1 (mem_filter.1 ha).1) (mem_Icc.1 (mem_filter.1 hb).1) q)]
    refine card_lt_card ((ssubset_iff_of_subset fun v hv => ?_).2 ⟨φ x, ?_, ?_⟩)
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
      have hy := (mem_filter.1 hy).2
      exact mem_filter.2 ⟨mem_univ _, by rw [(F.l2 y hy.1).2, hy.2]⟩
    · exact mem_filter.2 ⟨mem_univ _, d⟩
    · intro hv
      obtain ⟨y, hy, q⟩ := mem_image.1 hv
      have := F.inj y x (mem_Icc.1 (mem_filter.1 hy).1) hx q
      have := (mem_filter.1 hy).2.1; subst y; rw [hl2] at this; cases this
  omega
/-- forced degrees: a closed vertex has its known neighbours, an open one at least its known neighbours, and only degrees that are still to come -/
theorem settle_fit (X : Gen.Ctx T σ C0) (lone : Gen.Lone T (φ 1)) (h : Wf k P) (hx : ln P.x l = 0) (F : Fit T s bud φ n (vw P l)) :
    Fit T s bud φ n (vw (settle (ones k) P) l) ∧ ln (settle (ones k) P).x l = 0 := by
  have r := X.ht.toRegular
  have hl : l < 2 ^ k := Nat.lt_of_not_le fun h' => by
    have e : ln P.u l = 2 ^ (n + 1) - 2 := F.u
    rw [ln_of_ok h.oku h'] at e
    have := F.n8; have : 2 ^ 2 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have f : ln (seF (ones k) P) l = 2 ^ 32 - 1 := by unfold seF; rw [ln_nt_mk (ok_nz k _) (mk_nz k _) hl, ln_nz h.okx h.lox, if_pos hx, if_pos rfl]
  have z : ∀ X, ln (Nat.land (seF (ones k) P) X) l = ln X l := fun X => by rw [ln_land, f]; exact (Nat.and_comm _ _).trans (and_f X l)
  have hq := fit_qq F
  have pp : ∀ e x, e < 4 → x < 32 → (ln (seP (ones k) P e) l).testBit x = decide (1 ≤ ln P.qq l / 2 ^ (8 * e) % 256) := fun e x he hx => by
    rw [← byte_pos (ln_lt P.qq l) hq he, Bool.eq_iff_iff]
    unfold seP qp
    refine (bit_sp k _ _ l x (by show 8 * e + 7 < 32; omega) hx).trans ?_
    rw [ln_add fun l => ?_, ln_const (by decide), if_pos hl]
    · exact and_iff_right hl
    · rw [ln_const (by decide)]; have := h.lo' .qq l; have : ln P.qq l < 2 ^ 31 := this; split <;> omega
  -- one label
  have K : ∀ x, x < 32 → ∃ e, e < 4 ∧ Gen.deg T (φ x) = 4 + e ∧
      ((ln (se4 (ones k) P) l).testBit x = true → Lb n x ∧ (ln P.l2 l).testBit x = false ∧ e = 0) ∧
      ((ln (se5 (ones k) P) l).testBit x = true → Lb n x ∧ (ln P.l2 l).testBit x = false ∧ e = 1) ∧
      ((ln (se6 (ones k) P) l).testBit x = true → Lb n x ∧ (ln P.l2 l).testBit x = false ∧ e = 2) ∧
      ((ln (se7 (ones k) P) l).testBit x = true → Lb n x ∧ (ln P.l2 l).testBit x = false ∧ e = 3) ∧ (ln (seB (ones k) P) l).testBit x = false := by
    intro x h32
    have d4 := (X.reg (φ x)).1; have d7 := (X.reg (φ x)).2
    obtain ⟨e, he⟩ : ∃ e, Gen.deg T (φ x) = 4 + e := ⟨Gen.deg T (φ x) - 4, by omega⟩
    have x1 : (ln P.l2 l).testBit x = false → x ≠ 1 := fun q e => by rw [e] at q; exact Bool.false_ne_true (q.symm.trans F.l21)
    have e4 : e < 4 := by omega
    have eb : 2 * (decide (2 ≤ e)).toNat + (decide (e % 2 = 1)).toNat = e := by
      have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> rfl
    have t := se_tab ((ln P.o1 l).testBit x) ((ln P.l2 l).testBit x) ((ln P.u l).testBit x) ((ln P.k2 l).testBit x) ((ln P.k1 l).testBit x) ((ln P.k0 l).testBit x)
      (decide (1 ≤ ln P.qq l / 2 ^ (8 * 0) % 256)) (decide (1 ≤ ln P.qq l / 2 ^ (8 * 1) % 256)) (decide (1 ≤ ln P.qq l / 2 ^ (8 * 2) % 256)) (decide (1 ≤ ln P.qq l / 2 ^ (8 * 3) % 256))
      (decide (2 ≤ e)) (decide (e % 2 = 1))
    rw [eb] at t
    have O : (ln P.o1 l).testBit x = true → Lb n x := fun q => by obtain ⟨y, hy⟩ := (F.o1 x).1 q; exact (opn_lb F hy).1
    have t := t (fun q => by
      rw [Bool.and_eq_true, Bool.not_eq_true'] at q
      have lb := O q.1
      have a := fit_free F lb q.2 e4 he
      refine ⟨?_, ?_⟩
      · have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> exact decide_eq_true a
      · have a := kn_le (x := x) r F
        rw [← F.kn x lb (x1 q.2), ← F.dg lone lb (x1 q.2), he] at a; exact a) (fun q => by
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at q
      have lb := (bit_u F x).1 q.1.1
      have a := closed_deg r X.pure F lb fun y hy => by have := (F.o1 x).2 ⟨y, hy⟩; rw [show (vw P l).o1.testBit x = false from q.2] at this; cases this
      rw [← F.kn x lb (x1 q.1.2), ← F.dg lone lb (x1 q.1.2), he] at a; exact a.symm)
    have L : (((ln P.o1 l).testBit x && !(ln P.l2 l).testBit x) || (((ln P.u l).testBit x && !(ln P.l2 l).testBit x) && !(ln P.o1 l).testBit x)) = true → Lb n x := fun q => by
      rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at q
      rcases q with q | q
      · exact O q.1
      · exact (bit_u F x).1 q.1.1
    have p0 := pp 0 x (by omega) h32; have p1 := pp 1 x (by omega) h32; have p2 := pp 2 x (by omega) h32; have p3 := pp 3 x (by omega) h32
    refine ⟨e, e4, he, ?_⟩
    rw [← p0, ← p1, ← p2, ← p3] at t
    simp only [se4, se5, se6, se7, seB, z, seO4, seO5, seO6, seO7, seU, seC, bit_lor, bit_land, bit_dif]
    exact ⟨fun q => ⟨L (t.1 q).1, (t.1 q).2⟩, fun q => ⟨L (t.2.1 q).1, (t.2.1 q).2⟩, fun q => ⟨L (t.2.2.1 q).1, (t.2.2.1 q).2⟩, fun q => ⟨L (t.2.2.2.1 q).1, (t.2.2.2.1 q).2⟩, t.2.2.2.2⟩
  have h4 : ∀ x, (ln (se4 (ones k) P) l).testBit x = true → Lb n x ∧ (vw P l).l2.testBit x = false ∧ Gen.deg T (φ x) = 4 := fun x q => by
    obtain ⟨e, _, c, a, _⟩ := K x (bit_lt q); have a := a q; exact ⟨a.1, a.2.1, by rw [c, a.2.2]⟩
  have h5 : ∀ x, (ln (se5 (ones k) P) l).testBit x = true → Lb n x ∧ (vw P l).l2.testBit x = false ∧ Gen.deg T (φ x) = 5 := fun x q => by
    obtain ⟨e, _, c, _, a, _⟩ := K x (bit_lt q); have a := a q; exact ⟨a.1, a.2.1, by rw [c, a.2.2]⟩
  have h6 : ∀ x, (ln (se6 (ones k) P) l).testBit x = true → Lb n x ∧ (vw P l).l2.testBit x = false ∧ Gen.deg T (φ x) = 6 := fun x q => by
    obtain ⟨e, _, c, _, _, a, _⟩ := K x (bit_lt q); have a := a q; exact ⟨a.1, a.2.1, by rw [c, a.2.2]⟩
  have h7 : ∀ x, (ln (se7 (ones k) P) l).testBit x = true → Lb n x ∧ (vw P l).l2.testBit x = false ∧ Gen.deg T (φ x) = 7 := fun x q => by
    obtain ⟨e, _, c, _, _, _, a, _⟩ := K x (bit_lt q); have a := a q; exact ⟨a.1, a.2.1, by rw [c, a.2.2]⟩
  have hB : ln (seB (ones k) P) l = 0 := Nat.eq_of_testBit_eq fun x => by
    rw [Nat.zero_testBit]
    rcases Nat.lt_or_ge x 32 with q | q
    · obtain ⟨_, _, _, _, _, _, _, a⟩ := K x q; exact a
    · exact bit_ge q
  obtain ⟨o4, o5, o6, o7, -⟩ := se_ok h
  obtain ⟨l4, l5, l6, l7, -⟩ := se_lo h
  obtain ⟨Q', q0, q1, G⟩ := se_fit F h4 h5 h6 h7
  have E := settle_vw h hl Q' hB q0 (by
    rw [pc_card o4 l4 fun x q => (h4 x q).1, pc_card o5 l5 fun x q => (h5 x q).1, pc_card o6 l6 fun x q => (h6 x q).1, pc_card o7 l7 fun x q => (h7 x q).1]; exact q1) hq
  refine ⟨by rw [E]; exact G, ?_⟩
  exact (congrArg PL.x E).trans hx
end T25.Lane
