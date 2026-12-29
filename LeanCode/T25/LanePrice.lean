import T25.LaneGeo
import T25.LaneF2
/-! The prices of one iteration (`price`, T25/LaneStep.lean): a closed star whose neighbours all have a known degree is paid from the budgets.
`price_wk`: the words stay in their lanes. `price_fit`: a lane that shows a part of `T` still does, and it does not die:
what is paid is at most half of the slack of that vertex, and all slacks together are within the budgets. -/
noncomputable section
namespace T25.Lane
open T25.Hull27 T25.Hull27.Atlas Finset
section
/-! ## words with two fields of 15 bits and guard bits -/
theorem pair_ext {a b : Nat} (h : a % 65536 = b % 65536) (h' : a / 65536 = b / 65536) : a = b := by omega
theorem guard15 {y : Nat} (h : y < 32768) : y ||| 32768 = y + 32768 := by
  have := Nat.two_pow_add_eq_or_of_lt (i := 15) (b := y) (by omega) 1
  rw [Nat.or_comm]; exact this.symm.trans (Nat.add_comm _ _)
theorem w_or {b : Nat} (h : b % 65536 < 32768) (h' : b / 65536 < 32768) : Nat.lor b 2147516416 = b + 2147516416 := by
  refine pair_ext ?_ ?_
  · show (b ||| 2147516416) % 2 ^ 16 = _
    rw [Nat.or_mod_two_pow, show 2147516416 % 2 ^ 16 = 32768 from rfl, guard15 h]; omega
  · show (b ||| 2147516416) / 2 ^ 16 = _
    rw [Nat.or_div_two_pow, show 2147516416 / 2 ^ 16 = 32768 from rfl, guard15 h']; omega
theorem and15 (z : Nat) : z &&& 32767 = z % 32768 := Nat.and_two_pow_sub_one_eq_mod z 15
theorem and_g {z : Nat} (h : 32768 ≤ z) (h' : z < 65536) : z &&& 32768 = 32768 := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [← guard15 (by omega)]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, Nat.testBit_or]
  cases (32768 : Nat).testBit i <;> simp
theorem w_and {z : Nat} : Nat.land z 2147450879 = z % 65536 % 32768 + 65536 * (z / 65536 % 32768) := by
  refine pair_ext ?_ ?_
  · show (z &&& 2147450879) % 2 ^ 16 = _
    rw [Nat.and_mod_two_pow, show 2147450879 % 2 ^ 16 = 32767 from rfl, and15]; omega
  · show (z &&& 2147450879) / 2 ^ 16 = _
    rw [Nat.and_div_two_pow, show 2147450879 / 2 ^ 16 = 32767 from rfl, and15]; omega
theorem w_top {z : Nat} (h : z < 2 ^ 32) (h1 : 32768 ≤ z % 65536) (h2 : 32768 ≤ z / 65536) : Nat.land z 2147516416 = 2147516416 := by
  refine pair_ext ?_ ?_
  · show (z &&& 2147516416) % 2 ^ 16 = _
    rw [Nat.and_mod_two_pow, show 2147516416 % 2 ^ 16 = 32768 from rfl, and_g h1 (by omega)]
  · show (z &&& 2147516416) / 2 ^ 16 = _
    rw [Nat.and_div_two_pow, show 2147516416 / 2 ^ 16 = 32768 from rfl, and_g h2 (by omega)]
theorem w_pk {a c : Nat} (ha : a < 65536) : Nat.lor a (c <<< 16) = a + 65536 * c := by
  have := Nat.two_pow_add_eq_or_of_lt (i := 16) (b := a) ha c
  show a ||| c <<< 16 = _
  rw [Nat.or_comm, Nat.shiftLeft_eq, Nat.mul_comm c, ← this]; omega

/-! ## the subtraction -/
variable {k l : Nat}

/-- subtraction below guard bits: no lane borrows from the next one -/
theorem ln_guard {b S : Nat} (hS : ∀ l, ln S l < 2 ^ 31) (hS' : Ok k S) (l : Nat) :
    ln (Nat.sub (Nat.lor b (Nat.mul 2147516416 (ones k))) S) l = Nat.lor (ln b l) (if l < 2 ^ k then 2147516416 else 0) - ln S l := by
  have e : ∀ l, ln (Nat.lor b (Nat.mul 2147516416 (ones k))) l = Nat.lor (ln b l) (if l < 2 ^ k then 2147516416 else 0) := fun l => by rw [ln_lor, ln_const (by decide)]
  rw [ln_sub (fun l => ?_), e]
  rw [e]
  by_cases h : l < 2 ^ k
  · rw [if_pos h]
    have a : 2147516416 ≤ Nat.lor (ln b l) 2147516416 := Nat.right_le_or
    have := hS l; omega
  · rw [ln_of_ok hS' (by omega)]; exact Nat.zero_le _

theorem ln_cut {z : Nat} (hl : l < 2 ^ k) : ln (Nat.land z (Nat.mul 2147450879 (ones k))) l = Nat.land (ln z l) 2147450879 := by rw [ln_land, ln_const (by decide), if_pos hl]

/-- lanes with a guard bit missing -/
def gone (O z : Nat) : Nat := Nat.shiftRight (Nat.xor (Nat.land z (Nat.mul 2147516416 O)) (Nat.mul 2147516416 O)) 1
theorem mk_alive (z : Nat) : Mk (nt (ones k) (nz (ones k) (gone (ones k) z))) := mk_nt k (mk_nz k _)

/-- the lanes in which both guard bits are left -/
theorem ln_alive {z : Nat} (hl : l < 2 ^ k) (h : Nat.land (ln z l) 2147516416 = 2147516416) (X : Nat) :
    ln (Nat.land X (nt (ones k) (nz (ones k) (gone (ones k) z)))) l = ln X l := by
  have c := ok_const (c := 2147516416) (by decide) k
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Nat.xor (Nat.land z (Nat.mul 2147516416 (ones k))) (Nat.mul 2147516416 (ones k)) := ⟨_, rfl⟩
  have e : ∀ l', ln Y l' = Nat.xor (Nat.land (ln z l') (if l' < 2 ^ k then 2147516416 else 0)) (if l' < 2 ^ k then 2147516416 else 0) :=
    fun l' => by rw [hY, ln_xor, ln_land, ln_const (by decide)]
  have hO : Ok k Y := hY ▸ ok_xor (ok_landr _ c) c
  have low : ∀ l', ln Y l' % 2 ^ 1 = 0 := fun l' => by
    have t : (ln Y l').testBit 0 = false := by
      rw [e, xor_def, land_def]
      rw [Nat.testBit_xor, Nat.testBit_and]
      have : (if l' < 2 ^ k then 2147516416 else 0).testBit 0 = false := by split <;> decide
      rw [this]; simp
    rw [Nat.testBit_zero] at t; have := of_decide_eq_false t; omega
  have e' : ∀ l', ln (Nat.shiftRight Y 1) l' = ln Y l' >>> 1 := fun l' => by rw [ln_shr' (by decide), low]; simp
  have hL : Lo (Nat.shiftRight Y 1) := fun l' => by
    rw [e']; have := ln_lt Y l'
    rw [Nat.shiftRight_eq_div_pow]; omega
  have z0 : ln (Nat.shiftRight Y 1) l = 0 := by rw [e', e, if_pos hl, h]; decide
  unfold gone
  rw [← hY, ln_land_mk (mk_nt k (mk_nz k _)), ln_nt_mk (ok_nz k _) (mk_nz k _) hl, ln_nz (ok_shr hO 1) hL, z0, if_pos rfl, if_pos rfl, if_neg (by decide)]
end
section
variable {T : Atlas} {s : ℕ → Label → ℕ} {bud : ℕ → ℕ} {φ : ℕ → Label} {n k l x r0 r1 r2 : ℕ} {w P : PL} {C : Tab} {W : GenW.Cls} {v ok w0 c1 : Nat}

/-! ## one lane of `price2` -/
theorem price2_wk (h : Wk k P) : Wk k (price2 (ones k) P v ok w0 c1) := by
  have c := ok_const (c := 2147450879) (by decide) k
  have d := lo_const (c := 2147450879) (by decide) k
  obtain ⟨⟨q, t, o1, o2, l2, l1, l0, k2, k1, k0, qq, u, p, b0, b1, a, b, na, nb, x⟩, ⟨q', t', o1', o2', l2', l1', l0', k2', k1', k0', qq', u', p', b0', b1', a', b', na', nb', x'⟩, de⟩ := h
  refine ⟨⟨q, t, ok_landl o1 _, o2, l2, l1, l0, k2, k1, k0, qq, ok_landl u _, ok_landl (ok_dif p _) _, ok_landr _ c, ok_landr _ c, a, b, na, nb, ok_landl x _⟩,
    ⟨q', t', lo_landl o1' _, o2', l2', l1', l0', k2', k1', k0', qq', lo_landl u' _, lo_landl (lo_dif p' _) _, lo_landr _ d, lo_landr _ d, a', b', na', nb', lo_landl x' _⟩, fun l e => ?_⟩
  have m := mk_alive (k := k) (Nat.land (Nat.sub (Nat.lor P.b0 (Nat.mul 2147516416 (ones k))) (Nat.land ok (Nat.lor w0 (Nat.shiftLeft (Nat.land c1 (Nat.mul 32767 (ones k))) 16))))
    (Nat.sub (Nat.lor P.b1 (Nat.mul 2147516416 (ones k))) (Nat.land ok (Nat.land (Nat.shiftRight c1 16) (Nat.mul 32767 (ones k))))))
  have e := (ln_land_mk m P.u l).symm.trans e
  refine ⟨(ln_land_mk m P.o1 l).trans ?_, (ln_land_mk m P.x l).trans ?_⟩
  · split
    · rfl
    · rename_i g; rw [if_neg g] at e; exact (de l e).1
  · split
    · rfl
    · rename_i g; rw [if_neg g] at e; exact (de l e).2

theorem price_wk {B : Nat} (h : Wk k P) : Wk k (price (ones k) k B C P) := price2_wk h

theorem price2_lane (hl : l < 2 ^ k) (b1 : ln P.b0 l % 65536 < 32768) (b2 : ln P.b0 l / 65536 < 32768) (b3 : ln P.b1 l < 32768) (ho : Ok k ok) (hw : ∀ l, ln w0 l < 32768)
    (e0 : ln (Nat.land ok (Nat.lor w0 (Nat.shiftLeft (Nat.land c1 (Nat.mul 32767 (ones k))) 16))) l = r0 + 65536 * r1) (e1 : ln (Nat.land ok (Nat.land (Nat.shiftRight c1 16) (Nat.mul 32767 (ones k)))) l = r2)
    (h0 : r0 ≤ ln P.b0 l % 65536) (h1 : r1 ≤ ln P.b0 l / 65536) (h2 : r2 ≤ ln P.b1 l) :
    vw (price2 (ones k) P v ok w0 c1) l = { vw P l with b0 := (ln P.b0 l % 65536 - r0) + 65536 * (ln P.b0 l / 65536 - r1), b1 := ln P.b1 l - r2, p := ln (dif P.p (Nat.land v ok)) l } := by
  obtain ⟨S0, d0⟩ : ∃ X, X = Nat.land ok (Nat.lor w0 (Nat.shiftLeft (Nat.land c1 (Nat.mul 32767 (ones k))) 16)) := ⟨_, rfl⟩
  obtain ⟨S1, d1⟩ : ∃ X, X = Nat.land ok (Nat.land (Nat.shiftRight c1 16) (Nat.mul 32767 (ones k))) := ⟨_, rfl⟩
  have u : ∀ X l, ln (Nat.land X (Nat.mul 32767 (ones k))) l < 32768 := fun X l => by
    rw [ln_land, ln_const (by decide)]; split
    · exact lt_of_le_of_lt Nat.and_le_right (by decide)
    · exact lt_of_le_of_lt Nat.and_le_right (by decide)
  have o0 : Ok k S0 := d0 ▸ ok_landl ho _
  have o1 : Ok k S1 := d1 ▸ ok_landl ho _
  have t0 : ∀ l, ln S0 l < 2 ^ 31 := fun l => by
    rw [d0, ln_land]; refine lt_of_le_of_lt Nat.and_le_right ?_
    rw [ln_lor, ln_shl (by decide) (fun l => lt_trans (u c1 l) (by decide)), w_pk (lt_trans (hw l) (by decide))]
    have := hw l; have := u c1 l; omega
  have t1 : ∀ l, ln S1 l < 2 ^ 31 := fun l => by
    rw [d1, ln_land]; refine lt_of_le_of_lt Nat.and_le_right (lt_trans (u _ l) (by decide))
  obtain ⟨z0, f0⟩ : ∃ X, X = Nat.sub (Nat.lor P.b0 (Nat.mul 2147516416 (ones k))) S0 := ⟨_, rfl⟩
  obtain ⟨z1, f1⟩ : ∃ X, X = Nat.sub (Nat.lor P.b1 (Nat.mul 2147516416 (ones k))) S1 := ⟨_, rfl⟩
  have E : price2 (ones k) P v ok w0 c1 = { P with b0 := Nat.land z0 (Nat.mul 2147450879 (ones k)), b1 := Nat.land z1 (Nat.mul 2147450879 (ones k)), p := Nat.land (dif P.p (Nat.land v ok)) (nt (ones k) (nz (ones k) (gone (ones k) (Nat.land z0 z1)))), o1 := Nat.land P.o1 (nt (ones k) (nz (ones k) (gone (ones k) (Nat.land z0 z1)))), u := Nat.land P.u (nt (ones k) (nz (ones k) (gone (ones k) (Nat.land z0 z1)))), x := Nat.land P.x (nt (ones k) (nz (ones k) (gone (ones k) (Nat.land z0 z1)))) } := by
    rw [f0, f1, d0, d1]; rfl
  have g0 : ln z0 l = (ln P.b0 l % 65536 + 32768 - r0) + 65536 * (ln P.b0 l / 65536 + 32768 - r1) := by
    rw [f0, ln_guard t0 o0, if_pos hl, w_or b1 b2, d0, e0]; omega
  have g1 : ln z1 l = (ln P.b1 l + 32768 - r2) + 65536 * 32768 := by
    rw [f1, ln_guard t1 o1, if_pos hl, w_or (by omega) (by omega), d1, e1]; omega
  have A : ∀ X, ln (Nat.land X (nt (ones k) (nz (ones k) (gone (ones k) (Nat.land z0 z1))))) l = ln X l := ln_alive hl (by
    have a0 := w_top (ln_lt z0 l) (by rw [g0]; omega) (by rw [g0]; omega)
    have a1 := w_top (ln_lt z1 l) (by rw [g1]; omega) (by rw [g1]; omega)
    rw [ln_land]
    refine (Nat.and_assoc _ _ _).trans ?_
    refine (congrArg (Nat.land (ln z0 l)) a1).trans a0)
  have B0 : ln (Nat.land z0 (Nat.mul 2147450879 (ones k))) l = (ln P.b0 l % 65536 - r0) + 65536 * (ln P.b0 l / 65536 - r1) := by rw [ln_cut hl, w_and, g0]; omega
  have B1 : ln (Nat.land z1 (Nat.mul 2147450879 (ones k))) l = ln P.b1 l - r2 := by rw [ln_cut hl, w_and, g1]; omega
  rw [E]
  unfold vw PL.map
  dsimp only
  rw [A, A, A, A, B0, B1]

/-! ## a star is paid -/
theorem Fit.sold (F : Fit T s bud φ n w) (hb : ∀ j < 3, ∑ v, s j v ≤ bud j) (hx : w.p.testBit x = true) (h0 : 2 * r0 ≤ s 0 (φ x)) (h1 : 2 * r1 ≤ s 1 (φ x)) (h2 : 2 * r2 ≤ s 2 (φ x))
    {p' : Nat} (hp : ∀ y, p'.testBit y = true ↔ w.p.testBit y = true ∧ y ≠ x) :
    r0 ≤ w.b0 % 65536 ∧ r1 ≤ w.b0 / 65536 ∧ r2 ≤ w.b1 ∧ Fit T s bud φ n { w with b0 := (w.b0 % 65536 - r0) + 65536 * (w.b0 / 65536 - r1), b1 := w.b1 - r2, p := p' } := by
  have px := F.p x hx
  have hs : ((Icc 1 n).filter fun y => w.o1.testBit y = false ∧ p'.testBit y = false) = insert x ((Icc 1 n).filter fun y => w.o1.testBit y = false ∧ w.p.testBit y = false) := by
    ext y
    have := hp y
    rw [mem_insert, mem_filter, mem_filter, mem_Icc]
    by_cases c : y = x
    · subst c
      have q : p'.testBit y = false := by rw [← Bool.not_eq_true, this]; exact fun h => h.2 rfl
      exact ⟨fun _ => .inl rfl, fun _ => ⟨px.1, px.2, q⟩⟩
    · have q : p'.testBit y = w.p.testBit y := by rw [Bool.eq_iff_iff, this]; exact ⟨fun h => h.1, fun h => ⟨h, c⟩⟩
      rw [q]; exact ⟨fun h => .inr h, fun h => h.resolve_left c⟩
  have ni : x ∉ (Icc 1 n).filter fun y => w.o1.testBit y = false ∧ w.p.testBit y = false := fun h => by
    have := (mem_filter.1 h).2.2; rw [hx] at this; cases this
  have sum : ∀ j, ∑ y ∈ (Icc 1 n).filter (fun y => w.o1.testBit y = false ∧ p'.testBit y = false), s j (φ y) = s j (φ x) + ∑ y ∈ (Icc 1 n).filter (fun y => w.o1.testBit y = false ∧ w.p.testBit y = false), s j (φ y) := fun j => by
    rw [hs, sum_insert ni]
  have tot : ∀ j < 3, ∑ y ∈ (Icc 1 n).filter (fun y => w.o1.testBit y = false ∧ p'.testBit y = false), s j (φ y) ≤ bud j := fun j hj => by
    refine le_trans ?_ (hb j hj)
    rw [← sum_image (f := s j) (g := φ) fun y hy z hz e => F.inj y z (mem_Icc.1 (mem_filter.1 hy).1) (mem_Icc.1 (mem_filter.1 hz).1) e]
    exact sum_le_sum_of_subset (subset_univ _)
  have B0 := F.bs 0 (by decide); have B1 := F.bs 1 (by decide); have B2 := F.bs 2 (by decide)
  have T0 := tot 0 (by decide); have T1 := tot 1 (by decide); have T2 := tot 2 (by decide)
  rw [sum] at T0 T1 T2
  rw [if_pos rfl] at B0
  rw [if_neg (by decide), if_pos rfl] at B1
  rw [if_neg (by decide), if_neg (by decide)] at B2
  have bf := F.bf
  refine ⟨by omega, by omega, by omega, F.n8, F.n25, F.u, F.inj, F.dom, F.tr, F.edge, F.face, F.touch, F.o1, F.o2, F.o3, F.l2, F.l1, F.l0, F.kn, F.kz, F.qq, F.qt, fun y hy => F.p y ((hp y).1 hy).1,
    ?_, fun j hj => ?_, ?_, F.ro, F.r8, F.l21⟩
  · dsimp only; omega
  · dsimp only; rw [sum]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [if_pos rfl]; omega
    · rw [if_neg (by decide), if_pos rfl]; omega
    · rw [if_neg (by decide), if_neg (by decide)]; omega
  · rw [← Bool.not_eq_true, hp, F.r1]; exact fun h => Bool.false_ne_true h.1

theorem bit_labels (n y : Nat) : (2 ^ (n + 1) - 2).testBit y = decide (Lb n y) := by
  have : 2 ^ (n + 1) - 2 = 2 * (2 ^ n - 1) := by rw [pow_succ]; omega
  rw [this]
  unfold Lb
  cases y with
  | zero => rw [Nat.testBit_zero]; simp
  | succ y => rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide), Nat.testBit_two_pow_sub_one]; exact decide_eq_decide.2 (by omega)

/-- the star of a closed vertex whose neighbours all have a known degree -/
theorem star_of (r : T.Regular) (pure : T.Pure) (F : Fit T s bud φ n (vw P l)) (hp : (ln P.p l).testBit x = true)
    (hs : ∀ y, Lb n y → (ln P.l2 l).testBit y = false → (ln (P.q y) l).testBit x = false) {Nv : Nat} (hN : ∀ b, (ln Nv l).testBit b = true ↔ (ln (P.q x) l).testBit b = true) :
    StarAt T φ (φ x) l (fun i => Nat.lor (P.q i) (P.t i)) P.l1 P.l0 Nv := by
  have px := F.p x hp
  have hx : 1 ≤ x ∧ x ≤ 25 := ⟨px.1.1, px.1.2.trans F.n25⟩
  have no : ∀ y, ¬opn (vw P l) x y := fun y o => by
    have := (F.o1 x).2 ⟨y, o⟩; rw [px.2] at this; cases this
  have cc := fun y => no_open (y := y) r pure F no
  have nv : ∀ b, (ln Nv l).testBit b = true ↔ cov (vw P l) x b := fun b => (hN b).trans ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
  have nn : ∀ b, b ∈ nbd (vw P l) n x ↔ cov (vw P l) x b := fun b => by rw [mem_nbd F, ← cc b, or_self]
  have third : ∀ b c, cov (vw P l) x b → cov (vw P l) x c → T.turn (φ b) (φ x) = φ c → cov (vw P l) c b := fun b c hb hc e =>
    (face_of F ((cc b).1 hb) (F.dom _ _ hc).2 e.symm).2
  refine StarAt.of F.n25 (fun b c h1 h2 h3 h4 e => F.inj b c ⟨h1, h2⟩ ⟨h3, h4⟩ e) (fun b => ?_) (fun u e => ?_) (fun b c hb hc => ?_) (fun b hb => ?_)
  · rw [nv]
    refine ⟨fun h => ⟨(F.dom _ _ h).2, F.edge _ _ h⟩, fun ⟨hb, e⟩ => ?_⟩
    obtain ⟨y, hy, q⟩ := closed_all r pure F px.1 no e
    rw [← F.inj _ _ (nbd_lb F hy).2 hb q]; exact (nn y).1 hy
  · obtain ⟨y, hy, q⟩ := closed_all r pure F px.1 no e
    exact ⟨y, (nbd_lb F hy).2.1, (nbd_lb F hy).2.2, q⟩
  · rw [nv] at hb hc
    have lb := (F.dom _ _ hb).2; have lc := (F.dom _ _ hc).2
    have b25 : 1 ≤ b ∧ b ≤ 25 := ⟨lb.1, lb.2.trans F.n25⟩
    rw [bit_lor, Bool.or_eq_true]
    have tr : (ln (P.t b) l).testBit c = true ↔ cov (vw P l) c b := F.tr c b b25
    rw [tr]
    constructor
    · rintro (h | h)
      · exact F.edge b c ⟨b25, h⟩
      · exact r.rev (F.edge c b h)
    · intro e
      rcases Gen.clique_turn r (F.edge _ _ hb) (F.edge _ _ hc) e with t | t
      · exact .inr (third b c hb hc t)
      · exact .inl (third c b hc hb t).2
  · rw [nv] at hb
    have lb := (F.dom _ _ hb).2
    refine (F.l2 b ?_).2
    show (ln P.l2 l).testBit b = true
    by_contra q
    have := hs b lb (Bool.not_eq_true _ ▸ q)
    exact Bool.false_ne_true (this.symm.trans ((cc b).1 hb).2)
end
section
variable {T : Atlas} {s : ℕ → Label → ℕ} {bud : ℕ → ℕ} {φ : ℕ → Label} {n k l x : ℕ} {P : PL} {C : Tab} {W : GenW.Cls}

/-! ## the look-up, two passes -/
theorem ln_mk_or {X : Nat} (h : Mk X) (l : Nat) : ln X l = 0 ∨ ln X l = 2 ^ 32 - 1 := h l
theorem ln_dif_mk {X Y : Nat} (h : Mk X) (h' : Mk Y) (l : Nat) : ln (dif X Y) l = if ln Y l = 0 then ln X l else 0 := by
  unfold dif; rw [ln_xor, ln_land]
  rcases h l with a | a <;> rcases h' l with b | b <;> rw [a, b] <;> decide
/-- the lanes that got their answer -/
def got (O rq a key : Nat) : Nat := dif rq (nz O (Nat.land (Nat.xor a key) (Nat.mul 65535 O)))
theorem mk_got {rq a key : Nat} (h : Mk rq) : Mk (got (ones k) rq a key) := mk_dif h (mk_nz k _)
theorem ok_got {rq a key : Nat} (h : Ok k rq) : Ok k (got (ones k) rq a key) := ok_dif h _
theorem ln_got {rq a key : Nat} (h : Mk rq) (hl : l < 2 ^ k) (hk : ln key l < 2 ^ 16) (g : ln (got (ones k) rq a key) l ≠ 0) : ln rq l ≠ 0 ∧ ln a l % 2 ^ 16 = ln key l := by
  unfold got at g
  rw [ln_dif_mk h (mk_nz k _), ln_nz (ok_landr _ (ok_const (by decide) k)) (lo_landr _ (lo_const (by decide) k)), ln_land, ln_const (by decide), if_pos hl, ln_xor] at g
  by_cases c : Nat.land (Nat.xor (ln a l) (ln key l)) 65535 = 0
  · rw [if_pos (if_pos c)] at g
    refine ⟨g, ?_⟩
    have c' : (ln a l ^^^ ln key l) % 2 ^ 16 = 0 := (Nat.and_two_pow_sub_one_eq_mod _ 16).symm.trans c
    rw [Nat.xor_mod_two_pow] at c'
    rw [Nat.xor_eq_zero_iff.mp c', Nat.mod_eq_of_lt hk]
  · rw [if_neg (by rw [if_neg c]; decide)] at g; exact absurd rfl g

theorem look_two (hk : k ≤ 16) (hC : TabOk k C (gOf W)) {rq rq2 key g g2 : Nat} {a e : Nat × Nat} (hr : Mk rq) (hro : Ok k rq) (hl : l < 2 ^ k) (hkey : ln key l < 2 ^ 16)
    (h0 : ln rq l ≠ 0 → ln key l ≠ 0) (ea : a = look (ones k) k (Nat.shiftLeft 32 k) C rq key) (eg : g = got (ones k) rq a.1 key) (er : rq2 = dif rq g)
    (ee : e = look (ones k) k (Nat.shiftLeft 32 k) C rq2 key) (eg2 : g2 = got (ones k) rq2 e.1 key) :
    Ok k (Nat.lor g g2) ∧ (ln (Nat.lor g g2) l = 0 ∨ (ln (Nat.lor g g2) l = 2 ^ 32 - 1 ∧ ln rq l ≠ 0 ∧ ln (Nat.lor (Nat.land a.1 g) (Nat.land e.1 g2)) l = (gOf W (ln key l)).1 ∧
      ln (Nat.lor (Nat.land a.2 g) (Nat.land e.2 g2)) l = (gOf W (ln key l)).2)) := by
  have mg : Mk g := eg ▸ mk_got hr
  have mr : Mk rq2 := er ▸ mk_dif hr mg
  have mg2 : Mk g2 := eg2 ▸ mk_got mr
  refine ⟨ok_lor (eg ▸ ok_got hro) (eg2 ▸ ok_got (er ▸ ok_dif hro _)), ?_⟩
  rw [ln_lor, ln_lor, ln_lor, ln_land_mk mg, ln_land_mk mg, ln_land_mk mg2, ln_land_mk mg2]
  have r2 : ln rq2 l = if ln g l = 0 then ln rq l else 0 := by rw [er, ln_dif_mk hr mg]
  have A := (look_ok' hk hC rq key).2 l hl
  have E := (look_ok' hk hC rq2 key).2 l hl
  rw [← ea] at A; rw [← ee] at E
  by_cases c : ln g l = 0
  · rw [if_pos c] at r2
    rcases mg2 l with d | d
    · left; rw [c, d]; rfl
    · right
      obtain ⟨q1, q2⟩ := ln_got mr hl hkey (eg2 ▸ (by rw [d]; decide) : ln (got (ones k) rq2 e.1 key) l ≠ 0)
      rw [r2] at q1
      have E := E (by rw [q2]; exact h0 q1)
      rw [q2] at E
      rw [if_pos c, if_pos c, if_neg (by rw [d]; decide), if_neg (by rw [d]; decide), c, d, z_or, z_or, z_or]
      exact ⟨rfl, q1, congrArg Prod.fst E, congrArg Prod.snd E⟩
  · right
    rw [if_neg c] at r2
    have d : ln g2 l = 0 := by
      by_contra d
      exact (ln_got mr hl hkey (eg2 ▸ d)).1 r2
    obtain ⟨q1, q2⟩ := ln_got hr hl hkey (eg ▸ c : ln (got (ones k) rq a.1 key) l ≠ 0)
    have A := A (by rw [q2]; exact h0 q1)
    rw [q2] at A
    rw [if_neg c, if_neg c, if_pos d, if_pos d, d, or_z, or_z, or_z]
    exact ⟨(mg l).resolve_left c, q1, congrArg Prod.fst A, congrArg Prod.snd A⟩

/-- the lowest label -/
theorem ln_lwb_one {X : Nat} (h : Ok k X) (h' : Lo X) (h0 : ln X l ≠ 0) : ∃ x, (ln X l).testBit x = true ∧ ∀ b, (ln (lwb (ones k) X) l).testBit b = true ↔ b = x := by
  have ex := Nat.exists_testBit_of_ne_zero h0
  refine ⟨Nat.find ex, Nat.find_spec ex, fun b => ?_⟩
  rw [bit_lwb h h']
  constructor
  · rintro ⟨h1, h2⟩
    refine le_antisymm ?_ (Nat.find_min' ex h1)
    by_contra c
    have := h2 _ (not_le.1 c); rw [Nat.find_spec ex] at this; cases this
  · rintro rfl
    exact ⟨Nat.find_spec ex, fun c hc => Bool.not_eq_true _ ▸ Nat.find_min ex hc⟩

theorem ln_flag {X v : Nat} (h : Ok k X) (h' : Lo X) (hv : ∀ b, (ln v l).testBit b = true ↔ b = x) : ln (fl (ones k) (Nat.land X v)) l = ((ln X l).testBit x).toNat := by
  rw [ln_fl (ok_landl h _) (lo_landl h' _)]
  cases q : (ln X l).testBit x with
  | true =>
    rw [if_neg]; rfl
    intro z
    have := bit_land X v l x
    rw [z, q, (hv x).2 rfl, Nat.zero_testBit] at this; cases this
  | false =>
    rw [if_pos]; rfl
    apply Nat.eq_of_testBit_eq; intro b
    rw [bit_land, Nat.zero_testBit]
    by_cases c : b = x
    · rw [c, q]; rfl
    · rw [Bool.eq_false_of_not_eq_true (mt (hv b).1 c), Bool.and_false]

/-- **one price step in one lane** -/
theorem price_vw (r : T.Regular) (pure : T.Pure) (lone : Gen.Lone T (φ 1)) (hk : k ≤ 16) (hC : TabOk k C (gOf W)) (K : GenW.Slk T s (φ 1) W) (hb : ∀ j < 3, ∑ v, s j v ≤ bud j)
    (F : Fit T s bud φ n (vw P l)) (h : Wk k P) (hl : l < 2 ^ k) : ∃ b0 b1 p, vw (price (ones k) k (Nat.shiftLeft 32 k) C P) l = { vw P l with b0 := b0, b1 := b1, p := p } ∧
      Fit T s bud φ n { vw P l with b0 := b0, b1 := b1, p := p } := by
  obtain ⟨⟨oq, ot, oo1, oo2, ol2, ol1, ol0, ok2, ok1, ok0, oqq, ou, op, ob0, ob1, oa, ob, ona, onb, ox⟩, ⟨lq, lt, lo1, lo2, ll2, ll1, ll0, lk2, lk1, lk0, lqq, lu, lp, lb0, lb1, la, lb, lna, lnb, lx⟩, de⟩ := h
  obtain ⟨rd, erd⟩ : ∃ X, X = dif (Nat.land P.p P.l2) (sel (ones k) P.q (dif P.u P.l2)) := ⟨_, rfl⟩
  obtain ⟨v, ev⟩ : ∃ X, X = lwb (ones k) rd := ⟨_, rfl⟩
  obtain ⟨Nv, eNv⟩ : ∃ X, X = sel (ones k) P.q v := ⟨_, rfl⟩
  obtain ⟨f1, ef1⟩ : ∃ X, X = fl (ones k) (Nat.land P.l1 v) := ⟨_, rfl⟩
  obtain ⟨f0, ef0⟩ : ∃ X, X = fl (ones k) (Nat.land P.l0 v) := ⟨_, rfl⟩
  obtain ⟨rq, erq⟩ : ∃ X, X = nz (ones k) rd := ⟨_, rfl⟩
  obtain ⟨key, ekey⟩ : ∃ X, X = keyW (ones k) (fun x => Nat.lor (P.q x) (P.t x)) P.l1 P.l0 Nv f1 f0 := ⟨_, rfl⟩
  obtain ⟨wm, ewm⟩ : ∃ X, X = Nat.lor (nz (ones k) (Nat.land v (Nat.mul 508 (ones k)))) (nt (ones k) (nz (ones k) (Nat.land Nv (Nat.land P.l1 P.l0)))) := ⟨_, rfl⟩
  obtain ⟨a, ea⟩ : ∃ X, X = look (ones k) k (Nat.shiftLeft 32 k) C rq key := ⟨_, rfl⟩
  obtain ⟨g, eg⟩ : ∃ X, X = got (ones k) rq a.1 key := ⟨_, rfl⟩
  obtain ⟨rq2, er⟩ : ∃ X, X = dif rq g := ⟨_, rfl⟩
  obtain ⟨e, ee⟩ : ∃ X, X = look (ones k) k (Nat.shiftLeft 32 k) C rq2 key := ⟨_, rfl⟩
  obtain ⟨g2, eg2⟩ : ∃ X, X = got (ones k) rq2 e.1 key := ⟨_, rfl⟩
  obtain ⟨c0, ec0⟩ : ∃ X, X = Nat.lor (Nat.land a.1 g) (Nat.land e.1 g2) := ⟨_, rfl⟩
  obtain ⟨c1, ec1⟩ : ∃ X, X = Nat.lor (Nat.land a.2 g) (Nat.land e.2 g2) := ⟨_, rfl⟩
  obtain ⟨w0, ew0⟩ : ∃ X, X = Nat.land wm (Nat.land (Nat.shiftRight c0 16) (Nat.mul 32767 (ones k))) := ⟨_, rfl⟩
  have Eq : price (ones k) k (Nat.shiftLeft 32 k) C P = price2 (ones k) P v (Nat.lor g g2) w0 c1 := by
    rw [ew0, ec1, ec0, eg2, ee, er, eg, ea, ewm, ekey, erq, ef1, ef0, eNv, ev, erd]; rfl
  have ord : Ok k rd := erd ▸ ok_dif (ok_landl op _) _
  have lrd : Lo rd := erd ▸ lo_dif (lo_landl lp _) _
  have oNv : Ok k Nv := eNv ▸ ok_sel k _ _
  have lNv : Lo Nv := eNv ▸ lo_sel k lq _
  have hN : ∀ i, Ok k (Nat.lor (P.q i) (P.t i)) ∧ Lo (Nat.lor (P.q i) (P.t i)) := fun i => ⟨ok_lor (oq i) (ot i), lo_lor (lq i) (lt i)⟩
  have hf1 : ∀ l, ln f1 l ≤ 1 := fun l => ef1 ▸ fl_le l
  have hf0 : ∀ l, ln f0 l ≤ 1 := fun l => ef0 ▸ fl_le l
  have of1 : Ok k f1 := ef1 ▸ ok_fl k _
  have of0 : Ok k f0 := ef0 ▸ ok_fl k _
  have hkey : ln key l < 2 ^ 16 := ekey ▸ (key_lt hN ol1 ll1 ol0 ll0 oNv lNv hf1 hf0 of1 of0).2 l
  have mwm : Mk wm := ewm ▸ mk_lor (mk_nz k _) (mk_nt k (mk_nz k _))
  have hrq : ln rq l ≠ 0 ↔ ln rd l ≠ 0 := by
    rw [erq, ln_nz ord lrd]; split
    · rename_i q; rw [q]
    · rename_i q; exact ⟨fun _ => q, fun _ => by decide⟩
  have w15 : ∀ l, ln (Nat.land (Nat.shiftRight c0 16) (Nat.mul 32767 (ones k))) l < 32768 := fun l => by
    rw [ln_land, ln_const (by decide)]; split
    · exact lt_of_le_of_lt Nat.and_le_right (by decide)
    · exact lt_of_le_of_lt Nat.and_le_right (by decide)
  have hw0 : ∀ l, ln w0 l < 32768 := fun l => by rw [ew0, ln_land]; exact lt_of_le_of_lt Nat.and_le_right (w15 l)
  have bf := F.bf
  have bf1 : ln P.b0 l % 65536 < 32768 := bf.1
  have bf2 : ln P.b0 l / 65536 < 32768 := bf.2.1
  have bf3 : ln P.b1 l < 32768 := bf.2.2
  -- the star of the lane
  have star : ln rd l ≠ 0 → ∃ x, (ln P.p l).testBit x = true ∧ (∀ b, (ln v l).testBit b = true ↔ b = x) ∧ StarAt T φ (φ x) l (fun i => Nat.lor (P.q i) (P.t i)) P.l1 P.l0 Nv ∧
      (T.nbr (φ x)).card = 4 + 2 * ln f1 l + ln f0 l := fun h0 => by
    obtain ⟨x, hx, hv⟩ := ln_lwb_one ord lrd h0
    rw [← ev] at hv
    rw [erd, bit_dif, bit_land, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, bit_sel] at hx
    obtain ⟨⟨hp, h2⟩, hs⟩ := hx
    have px := F.p x hp
    refine ⟨x, hp, hv, star_of r pure F hp (fun y hy q => ?_) (fun b => ?_), ?_⟩
    · rw [← Bool.not_eq_true]; intro q'
      refine hs ⟨hl, y, hy.1, hy.2.trans F.n25, ?_, q'⟩
      rw [bit_dif, q, show (ln P.u l).testBit y = true by rw [show ln P.u l = 2 ^ (n + 1) - 2 from F.u, bit_labels]; exact decide_eq_true hy]; rfl
    · rw [eNv, bit_sel]
      refine ⟨fun ⟨_, i, _, _, h3, h4⟩ => ?_, fun h => ⟨hl, x, px.1.1, px.1.2.trans F.n25, (hv x).2 rfl, h⟩⟩
      rw [← (hv i).1 h3]; exact h4
    · rw [ef1, ef0, ln_flag ol1 ll1 hv, ln_flag ol0 ll0 hv, ← F.dg lone px.1 (fun q => by rw [q] at hp; exact Bool.false_ne_true (F.r1.symm.trans hp)), (F.l2 x h2).2]; unfold letr; exact (add_assoc _ _ _).symm
  have L := look_two hk hC (erq ▸ mk_nz k rd) (erq ▸ ok_nz k rd) hl hkey (fun q => by
    obtain ⟨x, -, -, S, hh⟩ := star (hrq.1 q)
    have h7 : (T.nbr (φ x)).card ≤ 7 := by have := hf1 l; have := hf0 l; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) (r.degree (φ x)))
    obtain ⟨y, -, -, H⟩ := S.cyc r pure (mem_nbr.mp hu) h7
    rw [ekey]; exact keyW_ne hN ol1 ll1 ol0 ll0 oNv lNv hf1 hf0 of1 of0 hl H hh) ea eg er ee eg2
  rw [← ec0, ← ec1] at L
  obtain ⟨ook, L⟩ := L
  rcases L with L | ⟨L1, L2, L3, L4⟩
  · -- no price
    have Z : ∀ X, ln (Nat.land (Nat.lor g g2) X) l = 0 := fun X => by rw [ln_land, L]; exact Nat.zero_and _
    refine ⟨_, _, _, (congrArg (vw · l) Eq).trans (price2_lane (r0 := 0) (r1 := 0) (r2 := 0) hl bf1 bf2 bf3 ook hw0 (Z _) (Z _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)), ?_⟩
    have e1 : (ln P.b0 l % 65536 - 0) + 65536 * (ln P.b0 l / 65536 - 0) = ln P.b0 l := by omega
    have e2 : ln (dif P.p (Nat.land v (Nat.lor g g2))) l = ln P.p l := by
      unfold dif; rw [ln_xor, ln_land, ln_land, L, and_z, and_z, xor_z]
    rw [e1, e2]; exact F
  · -- the star of `x` is paid
    obtain ⟨x, hp, hv, S, hh⟩ := star (hrq.1 L2)
    have x1 : φ x ≠ φ 1 := fun q => by
      have := F.inj _ _ (F.p x hp).1 ⟨le_rfl, le_trans (by decide) F.n8⟩ q
      rw [this] at hp; exact Bool.false_ne_true (F.r1.symm.trans hp)
    have pr := S.le r pure lone K x1 hN ol1 ll1 ol0 ll0 oNv lNv hf1 hf0 of1 of0 hl hh
    rw [← ekey] at pr
    rw [gOf_eq] at L3 L4
    have wl := wtOf_lt W (ln key l); have pl := p0Of_lt W (ln key l); have ql := p1Of_lt W (ln key l)
    have full : ∀ X, ln (Nat.land (Nat.lor g g2) X) l = ln X l := fun X => by rw [ln_land, L1]; exact (Nat.and_comm _ _).trans (and_f X l)
    have w0l : ln w0 l = if ln wm l = 0 then 0 else wtOf W (ln key l) := by
      rw [ew0, ln_land, ln_shr (c := 32767) (i := 16) (by decide) (by decide), if_pos hl, L3]
      have : Nat.land ((ln key l + 2 ^ 16 * wtOf W (ln key l)) >>> 16) 32767 = wtOf W (ln key l) := by
        refine (Nat.and_two_pow_sub_one_eq_mod _ 15).trans ?_
        rw [Nat.shiftRight_eq_div_pow]; omega
      rw [this]
      rcases mwm l with c | c
      · rw [c, if_pos rfl]; exact Nat.zero_and _
      · rw [c, if_neg (by decide)]; exact (Nat.and_comm _ _).trans (and_full (by omega))
    have wle : 2 * ln w0 l ≤ s 0 (φ x) := by
      rw [w0l]; split
      · exact Nat.zero_le _
      · rename_i c
        refine pr.2.2 ?_
        by_contra q
        rw [not_or, not_not] at q
        refine c ?_
        rw [ewm, ln_lor, ln_nz (ok_landr _ (ok_const (by decide) k)) (lo_landr _ (lo_const (by decide) k)), ln_nt_mk (ok_nz k _) (mk_nz k _) hl, ln_nz (ok_landl oNv _) (lo_landl lNv _), if_pos, if_neg]
        · rfl
        · rw [if_neg]; decide
          rw [ln_land, ln_land]; exact S.seven.1 q.2
        · apply Nat.eq_of_testBit_eq; intro b
          rw [bit_land, Nat.zero_testBit, ln_const (by decide), if_pos hl]
          by_cases d : b = x
          · rw [d]
            have : (508 : Nat).testBit x = false := by
              rw [← Bool.not_eq_true]; intro t
              have x9 : x < 9 := by
                by_contra m
                rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 508 < 2 ^ 9) (Nat.pow_le_pow_right (by decide) (not_lt.1 m)))] at t; cases t
              have x2 : 2 ≤ x := by
                by_contra m
                rcases (by omega : x = 0 ∨ x = 1) with e | e <;> rw [e] at t <;> exact absurd t (by decide)
              exact q.1 (F.r8 x x2 (by omega))
            rw [this, Bool.and_false]
          · rw [Bool.eq_false_of_not_eq_true (mt (hv b).1 d)]; rfl
    have hc1 : ln (Nat.land c1 (Nat.mul 32767 (ones k))) l = p0Of W (ln key l) := by
      rw [ln_land, ln_const (by decide), if_pos hl, L4]
      exact (Nat.and_two_pow_sub_one_eq_mod _ 15).trans (by omega)
    have c15 : ∀ l, ln (Nat.land c1 (Nat.mul 32767 (ones k))) l < 2 ^ (32 - 16) := fun l => by
      rw [ln_land, ln_const (by decide)]; split
      · exact lt_of_le_of_lt Nat.and_le_right (by decide)
      · exact lt_of_le_of_lt Nat.and_le_right (by decide)
    have e0 : ln (Nat.land (Nat.lor g g2) (Nat.lor w0 (Nat.shiftLeft (Nat.land c1 (Nat.mul 32767 (ones k))) 16))) l = ln w0 l + 65536 * p0Of W (ln key l) := by
      rw [full, ln_lor, ln_shl (by decide) c15, hc1, w_pk (lt_trans (hw0 l) (by decide))]
    have e1 : ln (Nat.land (Nat.lor g g2) (Nat.land (Nat.shiftRight c1 16) (Nat.mul 32767 (ones k)))) l = p1Of W (ln key l) := by
      rw [full, ln_shr (c := 32767) (i := 16) (by decide) (by decide), if_pos hl, L4]
      refine (Nat.and_two_pow_sub_one_eq_mod _ 15).trans ?_
      rw [Nat.shiftRight_eq_div_pow]; omega
    obtain ⟨m0, m1, m2, F'⟩ := F.sold hb hp wle pr.1 pr.2.1 (p' := ln (dif P.p (Nat.land v (Nat.lor g g2))) l) (fun y => by
      rw [bit_dif, bit_land, Bool.and_eq_true, Bool.not_eq_true']
      refine and_congr_right fun hy => ?_
      have y32 := bit_lt hy
      rw [L1, show Nat.testBit (2 ^ 32 - 1) y = true by rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true y32, Bool.and_true, ← Bool.not_eq_true, hv])
    exact ⟨_, _, _, (congrArg (vw · l) Eq).trans (price2_lane hl bf1 bf2 bf3 ook hw0 e0 e1 m0 m1 m2), F'⟩

theorem price_fit (r : T.Regular) (pure : T.Pure) (lone : Gen.Lone T (φ 1)) (hk : k ≤ 16) (hC : TabOk k C (gOf W)) (K : GenW.Slk T s (φ 1) W) (hb : ∀ j < 3, ∑ v, s j v ≤ bud j)
    (F : Fit T s bud φ n (vw P l)) (h : Wk k P) (hl : l < 2 ^ k) : Fit T s bud φ n (vw (price (ones k) k (Nat.shiftLeft 32 k) C P) l) ∧
    ln (price (ones k) k (Nat.shiftLeft 32 k) C P).x l = ln P.x l ∧ ln (price (ones k) k (Nat.shiftLeft 32 k) C P).a l = ln P.a l ∧ ln (price (ones k) k (Nat.shiftLeft 32 k) C P).b l = ln P.b l ∧
    ln (price (ones k) k (Nat.shiftLeft 32 k) C P).na l = ln P.na l ∧ ln (price (ones k) k (Nat.shiftLeft 32 k) C P).nb l = ln P.nb l := by
  obtain ⟨b0, b1, p, e, F'⟩ := price_vw r pure lone hk hC K hb F h hl
  exact ⟨e ▸ F', congrArg PL.x e, congrArg PL.a e, congrArg PL.b e, congrArg PL.na e, congrArg PL.nb e⟩
end
end T25.Lane
