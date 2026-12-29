import T25.LaneThird
import T25.LaneSettle
/-! `choose`: the third vertex of the open dart is always among the choices. -/
namespace T25.Lane
open T25.Hull27 T25.Hull27.Atlas Finset
variable {T : Atlas} {s : ℕ → Label → ℕ} {bud : ℕ → ℕ} {φ : ℕ → Label} {n k l a b c : ℕ} {P : PL} {w : PL} {σ : Label → ℕ} {C0 : Gen.Cls}

/-! ## the words -/
def cq (O : Nat) (s : PL) (h : Nat) : Nat := qp O (Nat.add s.qq (Nat.mul 2139062143 O)) h
def cL1 (O : Nat) (s : PL) : Nat := Nat.lor s.l1 (dif (Nat.lor (cq O s 3) (cq O s 2)) s.l2)
def cL0 (O : Nat) (s : PL) : Nat := Nat.lor s.l0 (dif (Nat.lor (cq O s 3) (dif (cq O s 1) (cq O s 2))) s.l2)
def cb0 (O : Nat) (s : PL) : Nat := dif s.k0 (cL0 O s)
def cr0 (O : Nat) (s : PL) : Nat := Nat.xor (cL0 O s) s.k0
def cr1 (O : Nat) (s : PL) : Nat := Nat.xor (Nat.xor (cL1 O s) s.k1) (cb0 O s)
def cb1 (O : Nat) (s : PL) : Nat := Nat.lor (dif (Nat.lor s.k1 (cb0 O s)) (cL1 O s)) (Nat.land s.k1 (cb0 O s))
def ch (O : Nat) (s : PL) : Nat := Nat.xor s.k2 (cb1 O s)
def cR0 (O : Nat) (s : PL) : Nat := dif (ch O s) (Nat.lor (cr0 O s) (cr1 O s))
def cR1 (O : Nat) (s : PL) : Nat := dif (Nat.land (ch O s) (cr0 O s)) (cr1 O s)
def cR2 (O : Nat) (s : PL) : Nat := dif (Nat.land (ch O s) (cr1 O s)) (cr0 O s)
def cCL (O : Nat) (s : PL) : Nat := Nat.lor (Nat.lor s.o2 (Nat.land s.l2 (cR0 O s))) (Nat.land (dif s.k2 s.l2)
      (Nat.lor (Nat.lor (dif (cq O s 0) (Nat.lor s.k1 s.k0)) (dif (Nat.land (cq O s 1) s.k0) s.k1)) (Nat.lor (dif (Nat.land (cq O s 2) s.k1) s.k0) (Nat.land (cq O s 3) (Nat.land s.k1 s.k0)))))
def cX (O : Nat) (s : PL) : Nat := mux (nz O (Nat.land s.o1 (cR0 O s))) (Nat.land s.o1 (cR0 O s)) (mux (nz O (Nat.land s.o1 (cR1 O s))) (Nat.land s.o1 (cR1 O s))
  (mux (nz O (Nat.land s.o1 (cR2 O s))) (Nat.land s.o1 (cR2 O s)) s.o1))
def cA (O : Nat) (s : PL) : Nat := lwb O (cX O s)
def cB (O : Nat) (s : PL) : Nat := lwb O (dif (sel O s.t (cA O s)) (sel O s.q (cA O s)))
/-- lanes without choices -/
def cF (O : Nat) (s : PL) : Nat := nt O (nz O s.x)
def cC (O : Nat) (s : PL) : Nat := dif s.o1 (Nat.lor (cA O s) (cB O s))
def cNa (O : Nat) (s : PL) : Nat := Nat.lor (sel O s.q (cA O s)) (sel O s.t (cA O s))
def cNb (O : Nat) (s : PL) : Nat := Nat.lor (sel O s.q (cB O s)) (sel O s.t (cB O s))
def cOA (O : Nat) (s : PL) : Nat := dif (sel O s.q (cA O s)) (sel O s.t (cA O s))
def cOB (O : Nat) (s : PL) : Nat := dif (sel O s.t (cB O s)) (sel O s.q (cB O s))
def cba (O : Nat) (s : PL) : Nat := Nat.lor (sel O s.q (dif (sel O s.t (cA O s)) (cB O s))) (sel O s.t (dif (cNa O s) (cB O s)))
def cbb (O : Nat) (s : PL) : Nat := Nat.lor (sel O s.q (dif (cNb O s) (cA O s))) (sel O s.t (dif (sel O s.q (cB O s)) (cA O s)))
def cra (O : Nat) (s : PL) : Nat := nz O (dif (cA O s) (cR0 O s))
def crb (O : Nat) (s : PL) : Nat := nz O (dif (cB O s) (cR0 O s))
def cca (O : Nat) (s : PL) : Nat := nz O (Nat.land (cA O s) (cCL O s))
def ccb (O : Nat) (s : PL) : Nat := nz O (Nat.land (cB O s) (cCL O s))
/-- third vertices with two new edges -/
def cM (O : Nat) (s : PL) : Nat :=
  Nat.land (dif (dif (dif (cC O s) (cNa O s)) (cNb O s)) (Nat.lor (Nat.lor (cR0 O s) (cR1 O s)) (Nat.lor (cba O s) (cbb O s)))) (Nat.land (cra O s) (crb O s))
def cN (O : Nat) (s : PL) : Nat := Nat.land (cF O s) (Nat.lor (Nat.lor (cM O s) (Nat.lor (Nat.land (dif (Nat.land (dif (cC O s) (cNa O s)) (cOB O s)) (Nat.lor (cR0 O s) (cba O s))) (Nat.land (cra O s) (ccb O s)))
            (Nat.land (dif (dif (Nat.land (cC O s) (cOA O s)) (cNb O s)) (Nat.lor (cR0 O s) (cbb O s))) (Nat.land (crb O s) (cca O s)))))
          (Nat.lor (Nat.land (Nat.land (Nat.land (cC O s) (cOA O s)) (Nat.land (cOB O s) (cCL O s))) (Nat.land (cca O s) (ccb O s)))
            (Nat.land (Nat.land (Nat.add s.u (Nat.mul 2 O)) (Nat.mul 67108862 O)) (Nat.land (cra O s) (crb O s)))))
theorem choose_eq (O : Nat) (s : PL) : choose O s = ({ s with a := mux (cF O s) (cA O s) s.a, b := mux (cF O s) (cB O s) s.b, na := mux (cF O s) (cNa O s) s.na, nb := mux (cF O s) (cNb O s) s.nb, x := Nat.lor s.x (cN O s) },
    cN O s, Nat.land (Nat.land (cM O s) s.o2) (cF O s)) := rfl

/-! ## sizes -/
theorem ok_add {X : Nat} {c : Nat} (h : Ok k X) (h' : Lo X) (hc : c ≤ 2 ^ 31) : Ok k (Nat.add X (Nat.mul c (ones k))) := by
  have b : ∀ l, ln X l + ln (Nat.mul c (ones k)) l < 2 ^ 32 := fun l => by
    have := h' l; rw [ln_const (by omega)]; split <;> omega
  exact ok_of_ln fun l hl => by rw [ln_add b, ln_of_ok h hl, ln_const (by omega), if_neg (Nat.not_lt.2 hl)]
theorem ln_addc {X : Nat} {c : Nat} (h' : Lo X) (hc : c ≤ 2 ^ 31) (hl : l < 2 ^ k) : ln (Nat.add X (Nat.mul c (ones k))) l = ln X l + c := by
  rw [ln_add (fun l => by have := h' l; rw [ln_const (by omega)]; split <;> omega), ln_const (by omega), if_pos hl]
theorem Wk.g (h : Wk k P) (i : Ix) : Ok k (P.get i) ∧ Lo (P.get i) := ⟨all_iff.1 h.ok i, all_iff.1 h.lo i⟩
/-- within the width, bit 31 free -/
def Gd (k X : Nat) : Prop := Ok k X ∧ Lo X
theorem Gd.land {X : Nat} (h : Gd k X) (Y : Nat) : Gd k (Nat.land X Y) := ⟨ok_landl h.1 Y, lo_landl h.2 Y⟩
theorem Gd.landr {Y : Nat} (X : Nat) (h : Gd k Y) : Gd k (Nat.land X Y) := ⟨ok_landr X h.1, lo_landr X h.2⟩
theorem Gd.lor {X Y : Nat} (h : Gd k X) (h' : Gd k Y) : Gd k (Nat.lor X Y) := ⟨ok_lor h.1 h'.1, lo_lor h.2 h'.2⟩
theorem Gd.dif {X : Nat} (h : Gd k X) (Y : Nat) : Gd k (dif X Y) := ⟨ok_dif h.1 Y, lo_dif h.2 Y⟩
theorem Gd.lwb {X : Nat} (h : Gd k X) : Gd k (lwb (ones k) X) := ⟨ok_lwb _ h.1, lo_lwb _ h.2⟩
theorem Gd.mux {a b : Nat} (m : Nat) (h : Gd k a) (h' : Gd k b) : Gd k (mux m a b) := ⟨ok_mux m h.1 h'.1, lo_mux m h.2 h'.2⟩
theorem Gd.sel {r : Nat → Nat} (h : ∀ i, Gd k (r i)) (Y : Nat) : Gd k (sel (ones k) r Y) := ⟨ok_sel k r Y, lo_sel k (fun i => (h i).2) Y⟩
section
variable (h : Wk k P)
include h
theorem gX : Gd k (cX (ones k) P) := by
  have o : Gd k P.o1 := h.g .o1
  exact .mux _ (o.land _) (.mux _ (o.land _) (.mux _ (o.land _) o))
theorem gA : Gd k (cA (ones k) P) := (gX h).lwb
theorem gQ (Y : Nat) : Gd k (sel (ones k) P.q Y) := .sel (fun i => h.g (.q i)) Y
theorem gT (Y : Nat) : Gd k (sel (ones k) P.t Y) := .sel (fun i => h.g (.t i)) Y
theorem gB : Gd k (cB (ones k) P) := ((gT h _).dif _).lwb
theorem gC : Gd k (cC (ones k) P) := Gd.dif (h.g .o1) _
theorem gNa : Gd k (cNa (ones k) P) := (gQ h _).lor (gT h _)
theorem gNb : Gd k (cNb (ones k) P) := (gQ h _).lor (gT h _)
theorem gM : Gd k (cM (ones k) P) := ((((gC h).dif _).dif _).dif _).land _
theorem gN : Gd k (cN (ones k) P) := by
  refine .landr _ (.lor (.lor (gM h) (.lor ((((gC h).dif _).land _).dif _ |>.land _) ((((gC h).land _).dif _).dif _ |>.land _))) (.lor ((((gC h).land _).land _).land _) (.land (.landr _ ⟨ok_const (by decide) k, lo_const (by decide) k⟩) _)))
end
theorem ln_cF (h : Wk k P) (hl : l < 2 ^ k) : ln (cF (ones k) P) l = if ln P.x l = 0 then 2 ^ 32 - 1 else 0 := by
  unfold cF
  rw [ln_nt_mk (ok_nz k _) (mk_nz k _) hl, ln_nz (X := P.x) (h.g .x).1 (h.g .x).2]
  split <;> simp
theorem mk_cF (k : Nat) (P : PL) : Mk (cF (ones k) P) := mk_nt k (mk_nz k _)
theorem bit_nz {X x : Nat} (h : Gd k X) (hx : x < 32) : (ln (nz (ones k) X) l).testBit x = decide (ln X l ≠ 0) := by
  rw [mk_bit (mk_nz k X) l hx, ln_nz h.1 h.2]; split <;> simp_all
theorem ln_zero_of {X : Nat} (h : ∀ x, (ln X l).testBit x = false) : ln X l = 0 := Nat.eq_of_testBit_eq fun x => by rw [h, Nat.zero_testBit]
theorem ne_of_bit {x i : Nat} (h : x.testBit i = true) : x ≠ 0 := fun e => by rw [e, Nat.zero_testBit] at h; cases h
/-- the bits of a chosen vertex are bits of `o1` -/
theorem bit_cX {x : Nat} (h : (ln (cX (ones k) P) l).testBit x = true) : (ln P.o1 l).testBit x = true := by
  unfold cX at h
  simp only [ln_mux (mk_nz k _)] at h
  split at h
  · split at h
    · split at h
      · exact h
      · rw [bit_land, Bool.and_eq_true] at h; exact h.1
    · rw [bit_land, Bool.and_eq_true] at h; exact h.1
  · rw [bit_land, Bool.and_eq_true] at h; exact h.1
theorem cX_ne (h : Wk k P) (ho : ln P.o1 l ≠ 0) : ln (cX (ones k) P) l ≠ 0 := by
  have o : Gd k P.o1 := h.g .o1
  unfold cX
  simp only [ln_mux (mk_nz k _), ln_nz (o.land _).1 (o.land _).2]
  repeat' split
  all_goals simp_all
theorem bit_lwb_le {X x : Nat} (h : Gd k X) (hx : (ln (lwb (ones k) X) l).testBit x = true) : (ln X l).testBit x = true := ((bit_lwb h.1 h.2 l x).1 hx).1
/-- the lowest bit -/
theorem lwb_pow {X : Nat} (h : Gd k X) (hx : ln X l ≠ 0) : ∃ a, ln (lwb (ones k) X) l = 2 ^ a ∧ (ln X l).testBit a = true := by
  classical
  have e : ∃ a, (ln X l).testBit a = true := by
    by_contra q; exact hx (ln_zero_of fun x => by rw [← Bool.not_eq_true]; exact fun k => q ⟨x, k⟩)
  refine ⟨Nat.find e, Nat.eq_of_testBit_eq fun x => ?_, Nat.find_spec e⟩
  rw [Nat.testBit_two_pow, Bool.eq_iff_iff, bit_lwb h.1 h.2, decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine le_antisymm (Nat.find_min' e h1) (Nat.le_of_not_lt fun q => ?_)
    have := h2 _ q; rw [Nat.find_spec e] at this; cases this
  · rintro rfl
    exact ⟨Nat.find_spec e, fun c hc => by rw [← Bool.not_eq_true]; exact Nat.find_min e hc⟩
/-- the row of a single vertex -/
theorem sel_one {Y : Nat} (r : Nat → Nat) (hl : l < 2 ^ k) (ha : 1 ≤ a ∧ a ≤ 25) (hY : ln Y l = 2 ^ a) : ln (sel (ones k) r Y) l = ln (r a) l := by
  refine Nat.eq_of_testBit_eq fun x => ?_
  rw [Bool.eq_iff_iff, bit_sel, hY]
  constructor
  · rintro ⟨-, i, -, -, h1, h2⟩
    rw [Nat.testBit_two_pow, decide_eq_true_iff] at h1; subst h1; exact h2
  · exact fun h => ⟨hl, a, ha.1, ha.2, Nat.testBit_two_pow_self, h⟩

theorem choose_wk (h : Wk k P) : Wk k (choose (ones k) P).1 := by
  rw [choose_eq]
  have ga : Gd k (mux (cF (ones k) P) (cA (ones k) P) P.a) := .mux _ (gA h) (h.g .a)
  have gb : Gd k (mux (cF (ones k) P) (cB (ones k) P) P.b) := .mux _ (gB h) (h.g .b)
  have gna : Gd k (mux (cF (ones k) P) (cNa (ones k) P) P.na) := .mux _ (gNa h) (h.g .na)
  have gnb : Gd k (mux (cF (ones k) P) (cNb (ones k) P) P.nb) := .mux _ (gNb h) (h.g .nb)
  have gx : Gd k (Nat.lor P.x (cN (ones k) P)) := .lor (h.g .x) (gN h)
  have G : ∀ i, Gd k ((choose (ones k) P).1.get i) := fun i => by
    rw [choose_eq]
    exact match i with
      | .q j => h.g (.q j) | .t j => h.g (.t j) | .o1 => h.g .o1 | .o2 => h.g .o2 | .l2 => h.g .l2 | .l1 => h.g .l1 | .l0 => h.g .l0 | .k2 => h.g .k2 | .k1 => h.g .k1 | .k0 => h.g .k0 | .qq => h.g .qq | .u => h.g .u | .p => h.g .p | .b0 => h.g .b0 | .b1 => h.g .b1
      | .a => ga | .b => gb | .na => gna | .nb => gnb | .x => gx
  rw [choose_eq] at G
  refine ⟨all_iff.2 fun i => (G i).1, all_iff.2 fun i => (G i).2, fun l hu => ?_⟩
  · obtain ⟨ho, hx⟩ := h.de l hu
    refine ⟨ho, ?_⟩
    show ln (Nat.lor P.x (cN (ones k) P)) l = 0
    have A0 : ln (cA (ones k) P) l = 0 := ln_zero_of fun x => by
      rw [← Bool.not_eq_true]; intro q
      have := bit_cX (bit_lwb_le (gX h) q)
      rw [ho, Nat.zero_testBit] at this; cases this
    have C0 : ln (cC (ones k) P) l = 0 := ln_zero_of fun x => by unfold cC; rw [bit_dif, ho, Nat.zero_testBit]; rfl
    have ra : ln (cra (ones k) P) l = 0 := by
      unfold cra
      rw [ln_nz ((gA h).dif _).1 ((gA h).dif _).2, if_pos]
      exact ln_zero_of fun x => by rw [bit_dif, A0, Nat.zero_testBit]; rfl
    rw [ln_lor, hx]
    have : ln (cN (ones k) P) l = 0 := ln_zero_of fun x => by
      unfold cN cM
      simp only [bit_land, bit_lor, bit_dif, C0, ra, Nat.zero_testBit, Bool.false_and, Bool.and_false, Bool.or_false]
    rw [this]; rfl

theorem choose_old (h : Wk k P) (hx : ln P.x l ≠ 0) : vw (choose (ones k) P).1 l = vw P l := by
  have hl : l < 2 ^ k := by by_contra q; exact hx (ln_of_ok (h.g .x).1 (Nat.le_of_not_lt q))
  have F0 : ln (cF (ones k) P) l = 0 := by rw [ln_cF h hl, if_neg hx]
  have N0 : ln (cN (ones k) P) l = 0 := by unfold cN; rw [ln_land, F0]; exact Nat.zero_and _
  rw [choose_eq]
  refine get_ext fun i => ?_
  unfold vw
  rw [get_map, get_map]
  cases i <;> first
    | rfl
    | (show ln (mux _ _ _) l = _; rw [ln_mux (mk_cF k P), if_pos F0]; rfl)
    | (show ln (Nat.lor P.x _) l = _; rw [ln_lor, N0]; exact Nat.or_zero _)

/-! ## room and closing vertices -/
def tL1 (l2 l1 q6 q7 : Bool) : Bool := l1 || ((q7 || q6) && !l2)
def tL0 (l2 l0 q5 q6 q7 : Bool) : Bool := l0 || ((q7 || (q5 && !q6)) && !l2)
def tH (k2 k1 k0 L1 L0 : Bool) : Bool := k2 ^^ (((k1 || (k0 && !L0)) && !L1) || (k1 && (k0 && !L0)))
def tR0 (k2 k1 k0 L1 L0 : Bool) : Bool := tH k2 k1 k0 L1 L0 && !((L0 ^^ k0) || ((L1 ^^ k1) ^^ (k0 && !L0)))
def tR1 (k2 k1 k0 L1 L0 : Bool) : Bool := (tH k2 k1 k0 L1 L0 && (L0 ^^ k0)) && !((L1 ^^ k1) ^^ (k0 && !L0))
def tCL (o2 l2 R0 k2 k1 k0 q4 q5 q6 q7 : Bool) : Bool :=
  (o2 || (l2 && R0)) || ((k2 && !l2) && (((q4 && !(k1 || k0)) || ((q5 && k0) && !k1)) || (((q6 && k1) && !k0) || (q7 && (k1 && k0)))))
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
/-- `d` = degree - 4; the largest degree that is possible for a label without degree is at least the true one -/
theorem ch_tab : ∀ (l2 l1 l0 k2 k1 k0 q4 q5 q6 q7 : Bool) (d : Fin 4), (l1 = true → l2 = true) → (l0 = true → l2 = true) → (l2 = true → d.1 = 2 * l1.toNat + l0.toNat) →
    (l2 = false → (if d.1 = 0 then q4 else if d.1 = 1 then q5 else if d.1 = 2 then q6 else q7) = true) → 4 * k2.toNat + 2 * k1.toNat + k0.toNat ≤ 4 + d.1 →
    (4 * k2.toNat + 2 * k1.toNat + k0.toNat + 1 ≤ 4 + d.1 → tR0 k2 k1 k0 (tL1 l2 l1 q6 q7) (tL0 l2 l0 q5 q6 q7) = false) ∧
    (4 * k2.toNat + 2 * k1.toNat + k0.toNat + 2 ≤ 4 + d.1 → tR1 k2 k1 k0 (tL1 l2 l1 q6 q7) (tL0 l2 l0 q5 q6 q7) = false) ∧
    (4 + d.1 = 4 * k2.toNat + 2 * k1.toNat + k0.toNat → tCL false l2 (tR0 k2 k1 k0 (tL1 l2 l1 q6 q7) (tL0 l2 l0 q5 q6 q7)) k2 k1 k0 q4 q5 q6 q7 = true) := by
  decide +kernel
section
variable (O : Nat) (s : PL) (l x : Nat)
theorem bit_cL1 : (ln (cL1 O s) l).testBit x = tL1 ((ln s.l2 l).testBit x) ((ln s.l1 l).testBit x) ((ln (cq O s 2) l).testBit x) ((ln (cq O s 3) l).testBit x) := by
  simp only [cL1, bit_dif, bit_lor]; rfl
theorem bit_cL0 : (ln (cL0 O s) l).testBit x = tL0 ((ln s.l2 l).testBit x) ((ln s.l0 l).testBit x) ((ln (cq O s 1) l).testBit x) ((ln (cq O s 2) l).testBit x) ((ln (cq O s 3) l).testBit x) := by
  simp only [cL0, bit_dif, bit_lor]; rfl
theorem bit_cR0 : (ln (cR0 O s) l).testBit x = tR0 ((ln s.k2 l).testBit x) ((ln s.k1 l).testBit x) ((ln s.k0 l).testBit x) ((ln (cL1 O s) l).testBit x) ((ln (cL0 O s) l).testBit x) := by
  simp only [cR0, ch, cb1, cr0, cr1, cb0, bit_dif, bit_lor, bit_land, bit_xor]; rfl
theorem bit_cR1 : (ln (cR1 O s) l).testBit x = tR1 ((ln s.k2 l).testBit x) ((ln s.k1 l).testBit x) ((ln s.k0 l).testBit x) ((ln (cL1 O s) l).testBit x) ((ln (cL0 O s) l).testBit x) := by
  simp only [cR1, ch, cb1, cr0, cr1, cb0, bit_dif, bit_lor, bit_land, bit_xor]; rfl
theorem bit_cCL : (ln (cCL O s) l).testBit x = tCL ((ln s.o2 l).testBit x) ((ln s.l2 l).testBit x) ((ln (cR0 O s) l).testBit x) ((ln s.k2 l).testBit x) ((ln s.k1 l).testBit x) ((ln s.k0 l).testBit x)
    ((ln (cq O s 0) l).testBit x) ((ln (cq O s 1) l).testBit x) ((ln (cq O s 2) l).testBit x) ((ln (cq O s 3) l).testBit x) := by
  simp only [cCL, bit_dif, bit_lor, bit_land]; rfl
end
theorem bit_cq (h : Wk k P) (hl : l < 2 ^ k) (F : Fit T s bud φ n (vw P l)) {i x : Nat} (hi : i < 4) (hx : x < 32) : (ln (cq (ones k) P i) l).testBit x = decide (1 ≤ ln P.qq l / 2 ^ (8 * i) % 256) := by
  have e : (ln (Nat.add P.qq (Nat.mul 2139062143 (ones k))) l).testBit (8 * i + 7) = decide (1 ≤ ln P.qq l / 2 ^ (8 * i) % 256) := by
    rw [ln_addc (X := P.qq) (h.g .qq).2 (by decide) hl]
    exact byte_pos (ln_lt _ _) (fit_qq F) hi
  unfold cq qp
  rw [Bool.eq_iff_iff, ← e]
  exact (bit_sp k (8 * i + 7) _ l x (by omega) hx).trans ⟨fun q => q.2, fun q => ⟨hl, q⟩⟩

theorem room (X : Gen.Ctx T σ C0) (lone : Gen.Lone T (φ 1)) (h : Wk k P) (hl : l < 2 ^ k) (F : Fit T s bud φ n (vw P l)) {x : ℕ} (hx : Lb n x) (x1 : x ≠ 1) :
    (Rm T φ n (vw P l) 1 x → (ln (cR0 (ones k) P) l).testBit x = false) ∧ (Rm T φ n (vw P l) 2 x → (ln (cR1 (ones k) P) l).testBit x = false) ∧
    (((ln P.o2 l).testBit x = false → Cl T φ n (vw P l) x) → (ln (cCL (ones k) P) l).testBit x = true) := by
  have hx32 : x < 32 := by have := F.n25; have := hx.2; omega
  have c4 : 4 ≤ (T.nbr (φ x)).card := X.ht.degree _
  have c7 := F.low lone hx x1
  have dg := F.dg lone hx x1
  have kle := kn_le X.ht.toRegular F (x := x)
  have kn := F.kn x hx x1
  have t := ch_tab ((ln P.l2 l).testBit x) ((ln P.l1 l).testBit x) ((ln P.l0 l).testBit x) ((ln P.k2 l).testBit x) ((ln P.k1 l).testBit x) ((ln P.k0 l).testBit x)
    ((ln (cq (ones k) P 0) l).testBit x) ((ln (cq (ones k) P 1) l).testBit x) ((ln (cq (ones k) P 2) l).testBit x) ((ln (cq (ones k) P 3) l).testBit x) ⟨(T.nbr (φ x)).card - 4, by omega⟩
    (F.l1 x) (F.l0 x) (fun q => by have := dg.symm.trans (F.l2 x q).2; show _ - 4 = _; rw [this, Nat.add_sub_cancel_left]; rfl)
    (fun q => by
      have u := fun i hi (d : (T.nbr (φ x)).card = 4 + i) => (bit_cq h hl F hi hx32).trans (decide_eq_true (unk_byte F hx q hi (dg.trans d)))
      show (if (T.nbr (φ x)).card - 4 = 0 then _ else if (T.nbr (φ x)).card - 4 = 1 then _ else if (T.nbr (φ x)).card - 4 = 2 then _ else _) = true
      split
      · exact u 0 (by omega) (by omega)
      · split
        · exact u 1 (by omega) (by omega)
        · split
          · exact u 2 (by omega) (by omega)
          · exact u 3 (by omega) (by omega))
  have K : 4 * ((ln P.k2 l).testBit x).toNat + 2 * ((ln P.k1 l).testBit x).toNat + ((ln P.k0 l).testBit x).toNat = (nbd (vw P l) n x).card := kn
  rw [K, show 4 + ((T.nbr (φ x)).card - 4) = (T.nbr (φ x)).card by omega] at t
  obtain ⟨t0, t1, t2⟩ := t kle
  rw [← bit_cL1, ← bit_cL0, ← bit_cR0] at t0 t2
  rw [← bit_cL1, ← bit_cL0, ← bit_cR1] at t1
  refine ⟨t0, t1, fun q => ?_⟩
  rw [bit_cCL]
  cases o : (ln P.o2 l).testBit x
  · exact t2 (q o)
  · rfl

theorem bit_full {x : Nat} {X : Nat} (h : ln X l = 2 ^ 32 - 1) (hx : x < 32) : (ln X l).testBit x = true := by
  rw [h, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hx
theorem bit_nzp {X Y x : Nat} (h : Gd k (dif X Y)) (hx : x < 32) (hX : ln X l = 2 ^ a) (hY : (ln Y l).testBit a = false) : (ln (nz (ones k) (dif X Y)) l).testBit x = true := by
  rw [bit_nz h hx, decide_eq_true_iff]
  exact ne_of_bit (i := a) (by rw [bit_dif, hX, hY, Nat.testBit_two_pow_self]; rfl)
theorem bit_nzl {X Y x : Nat} (h : Gd k (Nat.land X Y)) (hx : x < 32) (hX : ln X l = 2 ^ a) (hY : (ln Y l).testBit a = true) : (ln (nz (ones k) (Nat.land X Y)) l).testBit x = true := by
  rw [bit_nz h hx, decide_eq_true_iff]
  exact ne_of_bit (i := a) (by rw [bit_land, hX, hY, Nat.testBit_two_pow_self]; rfl)

/-- the words that `Fit` does not see -/
theorem Fit.ch (F : Fit T s bud φ n w) (a b na nb x : ℕ) : Fit T s bud φ n { w with a := a, b := b, na := na, nb := nb, x := x } :=
  ⟨F.n8, F.n25, F.u, F.inj, F.dom, F.tr, F.edge, F.face, F.touch, F.o1, F.o2, F.o3, F.l2, F.l1, F.l0, F.kn, F.kz, F.qq, F.qt, F.p, F.bf, F.bs, F.r1, F.ro, F.r8, F.l21⟩

theorem choose_fit (X : Gen.Ctx T σ C0) (lone : Gen.Lone T (φ 1)) (h : Wk k P) (hl : l < 2 ^ k) (hx : ln P.x l = 0) (F : Fit T s bud φ n (vw P l)) (ho : ln P.o1 l ≠ 0)
    (he : ln (choose (ones k) P).2.2 l = 0) :
    ∃ a b c, (ln (choose (ones k) P).1.x l).testBit c = true ∧ Fit T s bud φ n { vw (choose (ones k) P).1 l with x := 2 ^ c } ∧ Cho T φ n { vw (choose (ones k) P).1 l with x := 2 ^ c } a b c := by
  have r := X.ht.toRegular
  have n25 := F.n25
  rw [choose_eq] at he ⊢
  -- the dart
  obtain ⟨a, hA, ha⟩ := lwb_pow (gX h) (cX_ne h ho)
  change ln (cA (ones k) P) l = 2 ^ a at hA
  have oa : (vw P l).o1.testBit a = true := bit_cX ha
  obtain ⟨y0, hy0⟩ := (F.o1 a).1 oa
  have la := (opn_lb F hy0).1
  have la' : 1 ≤ a ∧ a ≤ 25 := ⟨la.1, la.2.trans n25⟩
  have qa : ∀ y, (ln (sel (ones k) P.q (cA (ones k) P)) l).testBit y = true ↔ cov (vw P l) a y := fun y => by
    rw [sel_one _ hl la' hA]; exact ⟨fun q => ⟨la', q⟩, fun q => q.2⟩
  have ta : ∀ y, (ln (sel (ones k) P.t (cA (ones k) P)) l).testBit y = true ↔ cov (vw P l) y a := fun y => by
    rw [sel_one _ hl la' hA]; exact F.tr y a la'
  have dB : ∀ y, (ln (dif (sel (ones k) P.t (cA (ones k) P)) (sel (ones k) P.q (cA (ones k) P))) l).testBit y = true ↔ opn (vw P l) a y := fun y => by
    rw [bit_dif, Bool.and_eq_true, ta, Bool.not_eq_true', ← Bool.not_eq_true, qa]; rfl
  obtain ⟨b, hB, hb⟩ := lwb_pow ((gT h (cA (ones k) P)).dif (sel (ones k) P.q (cA (ones k) P))) (ne_of_bit ((dB y0).2 hy0))
  have hab : opn (vw P l) a b := (dB b).1 hb
  have lb := (opn_lb F hab).2
  have lb' : 1 ≤ b ∧ b ≤ 25 := ⟨lb.1, lb.2.trans n25⟩
  change ln (cB (ones k) P) l = 2 ^ b at hB
  have qb : ∀ y, (ln (sel (ones k) P.q (cB (ones k) P)) l).testBit y = true ↔ cov (vw P l) b y := fun y => by
    rw [sel_one _ hl lb' hB]; exact ⟨fun q => ⟨lb', q⟩, fun q => q.2⟩
  have tb : ∀ y, (ln (sel (ones k) P.t (cB (ones k) P)) l).testBit y = true ↔ cov (vw P l) y b := fun y => by
    rw [sel_one _ hl lb' hB]; exact F.tr y b lb'
  have bNa : ∀ y, (ln (cNa (ones k) P) l).testBit y = true ↔ y ∈ nbd (vw P l) n a := fun y => by
    unfold cNa; rw [bit_lor, Bool.or_eq_true, qa, ta, mem_nbd F]
  have bNb : ∀ y, (ln (cNb (ones k) P) l).testBit y = true ↔ y ∈ nbd (vw P l) n b := fun y => by
    unfold cNb; rw [bit_lor, Bool.or_eq_true, qb, tb, mem_nbd F]
  have bA : ∀ y, (ln (cA (ones k) P) l).testBit y = true ↔ y = a := fun y => by rw [hA, Nat.testBit_two_pow, decide_eq_true_iff]; exact eq_comm
  have bB : ∀ y, (ln (cB (ones k) P) l).testBit y = true ↔ y = b := fun y => by rw [hB, Nat.testBit_two_pow, decide_eq_true_iff]; exact eq_comm
  have bF : ln (cF (ones k) P) l = 2 ^ 32 - 1 := by rw [ln_cF h hl, if_pos hx]
  have ff : ∀ {b : Bool} {p : Prop}, (b = true ↔ p) → ¬p → b = false := fun h n => by rw [← Bool.not_eq_true, h]; exact n
  -- what is left to show for a choice c
  have fin : ∀ c, c ≤ 25 → (ln (cN (ones k) P) l).testBit c = true →
      ((Lb n c ∧ φ c = T.turn (φ a) (φ b)) ∨ (c = n + 1 ∧ ∀ x, Lb n x → φ x ≠ T.turn (φ a) (φ b))) →
      ((vw P l).o2.testBit c = true → c ∈ nbd (vw P l) n a ∨ c ∈ nbd (vw P l) n b) →
      ∃ a b c, (ln (Nat.lor P.x (cN (ones k) P)) l).testBit c = true ∧
        Fit T s bud φ n { vw { P with a := mux (cF (ones k) P) (cA (ones k) P) P.a, b := mux (cF (ones k) P) (cB (ones k) P) P.b, na := mux (cF (ones k) P) (cNa (ones k) P) P.na, nb := mux (cF (ones k) P) (cNb (ones k) P) P.nb, x := Nat.lor P.x (cN (ones k) P) } l with x := 2 ^ c } ∧
        Cho T φ n { vw { P with a := mux (cF (ones k) P) (cA (ones k) P) P.a, b := mux (cF (ones k) P) (cB (ones k) P) P.b, na := mux (cF (ones k) P) (cNa (ones k) P) P.na, nb := mux (cF (ones k) P) (cNb (ones k) P) P.nb, x := Nat.lor P.x (cN (ones k) P) } l with x := 2 ^ c } a b c := by
    intro c c25 hc third o3
    have m : ∀ X Y, ln (mux (cF (ones k) P) X Y) l = ln X l := fun X Y => by rw [ln_mux (mk_cF k P), if_neg (by rw [bF]; decide)]
    refine ⟨a, b, c, by rw [bit_lor, hc, Bool.or_true], F.ch _ _ _ _ _, ?_⟩
    exact { wa := (m _ _).trans hA, wb := (m _ _).trans hB, wx := rfl, op := hab, na := fun y => by show (ln (mux _ _ _) l).testBit y = true ↔ _; rw [m]; exact bNa y, nb := fun y => by show (ln (mux _ _ _) l).testBit y = true ↔ _; rw [m]; exact bNb y, c25 := c25, third := third, o3 := o3 }
  have ne := opn_ne1 r X.pure F hab
  have Ra := room X lone h hl F la ne.1
  have Rb := room X lone h hl F lb ne.2
  have ra : Rm T φ n (vw P l) 1 a → ∀ x < 32, (ln (cra (ones k) P) l).testBit x = true := fun q x hx => bit_nzp ((gA h).dif _) hx hA (Ra.1 q)
  have rb : Rm T φ n (vw P l) 1 b → ∀ x < 32, (ln (crb (ones k) P) l).testBit x = true := fun q x hx => bit_nzp ((gB h).dif _) hx hB (Rb.1 q)
  have ca : ((ln P.o2 l).testBit a = false → Cl T φ n (vw P l) a) → ∀ x < 32, (ln (cca (ones k) P) l).testBit x = true := fun q x hx => bit_nzl ((gA h).land _) hx hA (Ra.2.2 q)
  have cb : ((ln P.o2 l).testBit b = false → Cl T φ n (vw P l) b) → ∀ x < 32, (ln (ccb (ones k) P) l).testBit x = true := fun q x hx => bit_nzl ((gB h).land _) hx hB (Rb.2.2 q)
  rcases third_ex T φ n a b with ⟨c, lc, ec⟩ | hv
  · obtain ⟨⟨c1, c2, c3, c4, c5⟩, d1, d2, d3, d4, d5, d6⟩ := third_old r X.pure F hab lc ec
    have c25 := lc.2.trans n25
    have c32 : c < 32 := by omega
    have Rc := room X lone h hl F lc fun q => by rw [q] at c5; exact Bool.false_ne_true (F.ro.symm.trans c5)
    have eF := bit_full (x := c) bF c32
    have eA : (ln (cA (ones k) P) l).testBit c = false := ff (bA c) c1
    have eB : (ln (cB (ones k) P) l).testBit c = false := ff (bB c) c2
    have eC : (ln (cC (ones k) P) l).testBit c = true := by
      unfold cC; rw [bit_dif, bit_lor, eA, eB]; exact (Bool.and_true _).trans c5
    -- the two bad sets
    have ba : ¬cov (vw P l) a c → (ln (cba (ones k) P) l).testBit c = false := fun q => by
      have := d1 q
      rw [← Bool.not_eq_true]; unfold cba; rw [bit_lor, Bool.or_eq_true, bit_sel, bit_sel]
      rintro (⟨-, i, i1, i2, h1, h2⟩ | ⟨-, i, i1, i2, h1, h2⟩)
      · rw [bit_dif, Bool.and_eq_true, ta, Bool.not_eq_true', ← Bool.not_eq_true, bB] at h1
        exact this.2.2.1 i h1.1 h1.2 ⟨⟨i1, i2⟩, h2⟩
      · rw [bit_dif, Bool.and_eq_true, bNa, Bool.not_eq_true', ← Bool.not_eq_true, bB] at h1
        exact this.2.2.2 i h1.1 h1.2 ((F.tr c i ⟨i1, i2⟩).1 h2)
    have bb : ¬cov (vw P l) c b → (ln (cbb (ones k) P) l).testBit c = false := fun q => by
      have := d2 q
      rw [← Bool.not_eq_true]; unfold cbb; rw [bit_lor, Bool.or_eq_true, bit_sel, bit_sel]
      rintro (⟨-, i, i1, i2, h1, h2⟩ | ⟨-, i, i1, i2, h1, h2⟩)
      · rw [bit_dif, Bool.and_eq_true, bNb, Bool.not_eq_true', ← Bool.not_eq_true, bA] at h1
        exact this.2.2.1 i h1.1 h1.2 ⟨⟨i1, i2⟩, h2⟩
      · rw [bit_dif, Bool.and_eq_true, qb, Bool.not_eq_true', ← Bool.not_eq_true, bA] at h1
        exact this.2.2.2 i h1.1 h1.2 ((F.tr c i ⟨i1, i2⟩).1 h2)
    by_cases q1 : cov (vw P l) a c <;> by_cases q2 : cov (vw P l) c b
    · -- both edges are known
      have eOA : (ln (cOA (ones k) P) l).testBit c = true := by unfold cOA; rw [bit_dif, (qa c).2 q1, ff (ta c) c3]; rfl
      have eOB : (ln (cOB (ones k) P) l).testBit c = true := by unfold cOB; rw [bit_dif, (tb c).2 q2, ff (qb c) c4]; rfl
      refine fin c c25 ?_ (.inl ⟨lc, ec⟩) fun _ => .inl ((mem_nbd F).2 (.inl q1))
      unfold cN
      simp only [bit_land, bit_lor, eF, eC, eOA, eOB, Rc.2.2 (d6 q1 q2), ca (d4 q1) c c32, cb (d5 q2) c c32, Bool.true_and, Bool.true_or, Bool.or_true]
    · have eOA : (ln (cOA (ones k) P) l).testBit c = true := by unfold cOA; rw [bit_dif, (qa c).2 q1, ff (ta c) c3]; rfl
      have eN : (ln (cNb (ones k) P) l).testBit c = false := ff (bNb c) fun m => ((mem_nbd F).1 m).elim c4 q2
      have := d2 q2
      refine fin c c25 ?_ (.inl ⟨lc, ec⟩) fun _ => .inl ((mem_nbd F).2 (.inl q1))
      unfold cN
      simp only [bit_land, bit_lor, bit_dif, eF, eC, eOA, eN, Rc.1 this.2.1, bb q2, rb this.1 c c32, ca (d4 q1) c c32, Bool.true_and, Bool.true_or, Bool.or_true, Bool.not_false, Bool.or_false]
    · have eOB : (ln (cOB (ones k) P) l).testBit c = true := by unfold cOB; rw [bit_dif, (tb c).2 q2, ff (qb c) c4]; rfl
      have eN : (ln (cNa (ones k) P) l).testBit c = false := ff (bNa c) fun m => ((mem_nbd F).1 m).elim q1 c3
      have := d1 q1
      refine fin c c25 ?_ (.inl ⟨lc, ec⟩) fun _ => .inr ((mem_nbd F).2 (.inr q2))
      unfold cN
      simp only [bit_land, bit_lor, bit_dif, eF, eC, eOB, eN, Rc.1 this.2.1, ba q1, ra this.1 c c32, cb (d5 q2) c c32, Bool.true_and, Bool.true_or, Bool.or_true, Bool.not_false, Bool.or_false]
    · have eN : (ln (cNa (ones k) P) l).testBit c = false := ff (bNa c) fun m => ((mem_nbd F).1 m).elim q1 c3
      have eN' : (ln (cNb (ones k) P) l).testBit c = false := ff (bNb c) fun m => ((mem_nbd F).1 m).elim c4 q2
      have t1 := d1 q1; have t2 := d2 q2
      have eM : (ln (cM (ones k) P) l).testBit c = true := by
        unfold cM
        simp only [bit_land, bit_lor, bit_dif, eC, eN, eN', Rc.1 t1.2.1, Rc.2.1 (d3 q1 q2), ba q1, bb q2, ra t1.1 c c32, rb t2.1 c c32, Bool.true_and, Bool.not_false, Bool.or_false]
      refine fin c c25 ?_ (.inl ⟨lc, ec⟩) fun o => ?_
      · unfold cN
        simp only [bit_land, bit_lor, eF, eM, Bool.true_and, Bool.true_or]
      · have := congrArg (fun z => z.testBit c) he
        simp only [bit_land, eF, eM, Bool.true_and, Bool.and_true, Nat.zero_testBit] at this
        rw [show (ln P.o2 l).testBit c = true from o] at this; cases this
  · obtain ⟨m25, r1, r2⟩ := third_new r X.pure F hab hv
    have c32 : n + 1 < 32 := by omega
    refine fin (n + 1) m25 ?_ (.inr ⟨rfl, hv⟩) fun o => ?_
    · have u : ln P.u l = 2 ^ (n + 1) - 2 := F.u
      have p2 : 2 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (n := 2) (i := 1) (by decide) (by omega)
      have e1 : (ln (Nat.add P.u (Nat.mul 2 (ones k))) l).testBit (n + 1) = true := by
        rw [ln_addc (X := P.u) (h.g .u).2 (by decide) hl, u, Nat.sub_add_cancel p2, Nat.testBit_two_pow_self]
      have e2 : (ln (Nat.mul 67108862 (ones k)) l).testBit (n + 1) = true := by
        rw [ln_const (by decide), if_pos hl]
        have : ∀ i : Fin 26, 1 ≤ i.1 → Nat.testBit 67108862 i.1 = true := by decide +kernel
        exact this ⟨n + 1, by omega⟩ (by show 1 ≤ n + 1; omega)
      unfold cN
      simp only [bit_land, bit_lor, bit_full bF c32, e1, e2, ra r1 _ c32, rb r2 _ c32, Bool.true_and, Bool.or_true]
    · obtain ⟨y, _, _, k1, _⟩ := (F.o2 (n + 1)).1 o
      have := (opn_lb F k1).1.2; omega
end T25.Lane
