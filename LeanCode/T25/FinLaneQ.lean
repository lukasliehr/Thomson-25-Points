import T25.FinLane
import T25.LaneE1b
import T25.LaneE2
/-! The test of finished hulls in lanes, part 3: the queue of requests. Whatever the program does with the queue, the sum in a lane plus the values of the waiting
requests is at most the sum of the values of all requests that came in. -/
namespace T25.Lane.Hl
variable {k l : Nat} {w : Nat → Nat} {P : Nat → Prop}
/-- 16 bits in every lane -/
structure W16 (k X : Nat) : Prop where
  ok : Ok k X
  lt : ∀ l, ln X l < 2 ^ 16
theorem W16.lo {X : Nat} (h : W16 k X) : Lo X := fun l => Nat.lt_of_lt_of_le (h.lt l) (by decide)
theorem w16_zero (k : Nat) : W16 k 0 := ⟨ok_zero k, fun l => by rw [ln_zero]; decide⟩
/-- the value of a key; `w` = table (0: not in the table) -/
def vl (w : Nat → Nat) (κ : Nat) : Nat := if κ = 0 ∨ w κ = 0 then 0 else 33554432 + 8 * w κ
/-- the answer of the look-up -/
def gv (w : Nat → Nat) (κ : Nat) : Nat × Nat := if w κ = 0 then (0, 0) else (κ + 65536 * w κ, 0)
theorem vl_zero (w : Nat → Nat) : vl w 0 = 0 := if_pos (.inl rfl)

theorem ln_dif_mk {m : Nat} (hm : Mk m) (X l : Nat) : ln (dif X m) l = if ln m l = 0 then ln X l else 0 := by
  unfold dif
  rw [ln_xor, ln_land_mk hm]; split
  · exact Nat.xor_zero _
  · exact Nat.xor_self _
theorem put_lane {H K : Nat} (hH : W16 k H) (l : Nat) :
    (ln H l = 0 ∧ ln (Nat.lor H (dif K (nz (ones k) H))) l = ln K l ∧ ln (Nat.land K (nz (ones k) H)) l = 0) ∨
    (ln H l ≠ 0 ∧ ln (Nat.lor H (dif K (nz (ones k) H))) l = ln H l ∧ ln (Nat.land K (nz (ones k) H)) l = ln K l) := by
  rw [ln_lor, ln_dif_mk (mk_nz k H), ln_land_mk (mk_nz k H), ln_nz hH.ok hH.lo]
  by_cases h : ln H l = 0
  · left; rw [if_pos h, if_pos rfl, if_pos rfl, h]; exact ⟨rfl, Nat.zero_or _, rfl⟩
  · right; rw [if_neg h, if_neg (by decide), if_neg (by decide)]; exact ⟨h, Nat.or_zero _, rfl⟩
theorem put_w16 {H K : Nat} (hH : W16 k H) (hK : W16 k K) : W16 k (Nat.lor H (dif K (nz (ones k) H))) ∧ W16 k (Nat.land K (nz (ones k) H)) := by
  refine ⟨⟨ok_lor hH.ok (ok_dif hK.ok _), fun l => ?_⟩, ok_landl hK.ok _, fun l => ?_⟩
  · rcases put_lane (K := K) hH l with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> rw [e]; exact hK.lt l; exact hH.lt l
  · rcases put_lane (K := K) hH l with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e]; exact Nat.two_pow_pos _; exact hK.lt l
theorem putQ_ok {H K : Nat} {f : Nat → Nat → Nat} (hH : W16 k H) (hK : W16 k K)
    (h : ∀ H' K', W16 k H' → W16 k K' → vl w (ln H' l) + vl w (ln K' l) = vl w (ln H l) + vl w (ln K l) → P (f H' K')) : P (putQ (ones k) H K f) := by
  have q := put_w16 hH hK
  refine h _ _ q.1 q.2 ?_
  rcases put_lane (K := K) hH l with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
  · rw [e1, e2, e0, Nat.add_comm]
  · rw [e1, e2]

/-- state of the queue: `n` = sum of the values of all requests so far -/
structure Qw (k l : Nat) (w : Nat → Nat) (a b c d S n : Nat) : Prop where
  wa : W16 k a
  wb : W16 k b
  wc : W16 k c
  wd : W16 k d
  s : ∀ i, ln S i < 2 ^ 31
  le : ln S l + vl w (ln a l) + vl w (ln b l) + vl w (ln c l) + vl w (ln d l) ≤ n
theorem Qw.mono {a b c d S n m : Nat} (h : Qw k l w a b c d S n) (hn : n ≤ m) : Qw k l w a b c d S m := { h with le := Nat.le_trans h.le hn }
theorem qw_zero (k l : Nat) (w : Nat → Nat) : Qw k l w 0 0 0 0 0 0 :=
  ⟨w16_zero k, w16_zero k, w16_zero k, w16_zero k, fun i => by rw [ln_zero]; decide, by rw [ln_zero, vl_zero]⟩

theorem pushQ_ok {a b c d S n K : Nat} {f : Nat → Nat → Nat → Nat → Nat} (h : Qw k l w a b c d S n) (hK : W16 k K)
    (hf : ∀ a b c d, Qw k l w a b c d S (n + vl w (ln K l)) → P (f a b c d)) : P (pushQ (ones k) a b c d K f) := by
  unfold pushQ
  refine putQ_ok (w := w) (l := l) h.wa hK fun a1 K1 A1 B1 e1 => putQ_ok (w := w) (l := l) h.wb B1 fun a2 K2 A2 B2 e2 => putQ_ok (w := w) (l := l) h.wc B2 fun a3 K3 A3 B3 e3 =>
    putQ_ok (w := w) (l := l) h.wd B3 fun a4 K4 A4 B4 e4 => hf _ _ _ _ ⟨A1, A2, A3, A4, h.s, ?_⟩
  have := h.le; omega

theorem ln_valQ (k r i : Nat) : ln (valQ (ones k) r) i = if i < 2 ^ k then 33554432 + 8 * (Nat.land (ln r i >>> 16) 65535) else 0 := by
  have h1 : ∀ i, ln (Nat.land (Nat.shiftRight r 16) (Nat.mul 65535 (ones k))) i = if i < 2 ^ k then Nat.land (ln r i >>> 16) 65535 else 0 := fun i =>
    ln_shr (c := 65535) (i := 16) (by decide) (by decide) k r i
  have hb : ∀ x, Nat.land x 65535 ≤ 65535 := fun x => Nat.and_le_right
  have h2 : ∀ i, ln (Nat.mul 8 (Nat.land (Nat.shiftRight r 16) (Nat.mul 65535 (ones k)))) i = if i < 2 ^ k then 8 * Nat.land (ln r i >>> 16) 65535 else 0 := fun i => by
    rw [ln_mul fun i => by rw [h1]; have := hb (ln r i >>> 16); split <;> omega, h1]; split <;> rfl
  unfold valQ
  rw [ln_add fun i => by rw [ln_const (by decide), h2]; have := hb (ln r i >>> 16); split <;> omega, ln_const (by decide), h2]; split <;> rfl

/-- one pass: an answered request leaves the queue and its value (or less) enters the sum -/
theorem lookQ_ok (hk : k ≤ 16) {C : Tab} (hC : TabOk k C (gv w)) (hw : ∀ κ, w κ < 2 ^ 16) {a b c d S n : Nat} {f : Nat → Nat → Nat → Nat → Nat → Nat}
    (h : Qw k l w a b c d S n) (hf : ∀ a b c d S, Qw k l w a b c d S n → P (f a b c d S)) : P (lookQ (ones k) k (Nat.shiftLeft 32 k) C a b c d S f) := by
  unfold lookQ
  dsimp only
  have R := look_ok' hk hC (nz (ones k) a) a
  revert R
  generalize (look (ones k) k (Nat.shiftLeft 32 k) C (nz (ones k) a) a).1 = r
  intro R
  have R2 : ∀ i, i < 2 ^ k → ln r i % 2 ^ 16 ≠ 0 → ln r i = (gv w (ln r i % 2 ^ 16)).1 := fun i hi h0 => congrArg Prod.fst (R.2 i hi h0)
  clear R
  -- the lanes with an answer
  have okD : Ok k (Nat.land (Nat.xor r a) (Nat.mul 65535 (ones k))) := ok_landr _ (ok_const (by decide) k)
  have loD : Lo (Nat.land (Nat.xor r a) (Nat.mul 65535 (ones k))) := lo_landr _ (lo_const (by decide) k)
  have mg : Mk (dif (nz (ones k) a) (nz (ones k) (Nat.land (Nat.xor r a) (Nat.mul 65535 (ones k))))) := mk_dif (mk_nz k _) (mk_nz k _)
  have okg : Ok k (dif (nz (ones k) a) (nz (ones k) (Nat.land (Nat.xor r a) (Nat.mul 65535 (ones k))))) := ok_dif (ok_nz k _) _
  have ans : ∀ i, ln (dif (nz (ones k) a) (nz (ones k) (Nat.land (Nat.xor r a) (Nat.mul 65535 (ones k))))) i ≠ 0 →
      33554432 + 8 * (Nat.land (ln r i >>> 16) 65535) = vl w (ln a i) := by
    intro i
    rw [ln_dif_mk (mk_nz k _), ln_nz okD loD, ln_nz h.wa.ok h.wa.lo]
    by_cases h1 : ln a i = 0
    · rw [if_pos h1]; intro q; exact absurd (by split <;> rfl) q
    by_cases h2 : ln (Nat.land (Nat.xor r a) (Nat.mul 65535 (ones k))) i = 0
    · intro _
      have hi : i < 2 ^ k := Nat.lt_of_not_le fun q => h1 (ln_of_ok h.wa.ok q)
      rw [ln_land, ln_xor, ln_const (by decide), if_pos hi, land_def, xor_def, show 65535 = 2 ^ 16 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.xor_mod_two_pow] at h2
      have e := Nat.xor_eq_zero_iff.1 h2
      rw [Nat.mod_eq_of_lt (h.wa.lt i)] at e
      have q := R2 i hi (by rw [e]; exact h1)
      rw [e] at q
      unfold gv at q
      have hx := hw (ln a i); have ha := h.wa.lt i
      by_cases h3 : w (ln a i) = 0
      · rw [if_pos h3] at q; rw [q] at e; exact absurd e.symm h1
      · rw [if_neg h3] at q
        unfold vl; rw [if_neg (by rintro (q | q); exact h1 q; exact h3 q), q]
        have e2 : (ln a i + 65536 * w (ln a i)) >>> 16 = w (ln a i) := by rw [Nat.shiftRight_eq_div_pow]; omega
        rw [show ((ln a i + 65536 * w (ln a i), 0) : Nat × Nat).1 = ln a i + 65536 * w (ln a i) from rfl, e2, land_def, show 65535 = 2 ^ 16 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
    · rw [if_neg h2, if_neg (by decide)]; intro q; exact absurd rfl q
  generalize dif (nz (ones k) a) (nz (ones k) (Nat.land (Nat.xor r a) (Nat.mul 65535 (ones k)))) = g at *
  clear okD loD R2
  -- the new sum
  have hv : ∀ i, ln (Nat.land g (valQ (ones k) r)) i = if ln g i = 0 then 0 else ln (valQ (ones k) r) i := fun i => by
    rw [show Nat.land g (valQ (ones k) r) = Nat.land (valQ (ones k) r) g from Nat.land_comm _ _]; exact ln_land_mk mg _ _
  have hb : ∀ i, ln (Nat.land g (valQ (ones k) r)) i < 2 ^ 26 := fun i => by
    rw [hv, ln_valQ]; have : Nat.land (ln r i >>> 16) 65535 ≤ 65535 := Nat.and_le_right
    split; decide; split <;> omega
  have hs : ∀ i, ln (Nat.add S (Nat.land g (valQ (ones k) r))) i = ln S i + ln (Nat.land g (valQ (ones k) r)) i := ln_add fun i => by have := h.s i; have := hb i; omega
  have hS : ∀ i, ln (Nat.land (Nat.add S (Nat.land g (valQ (ones k) r))) (Nat.mul 2147483647 (ones k))) i ≤ ln S i + ln (Nat.land g (valQ (ones k) r)) i := fun i => by
    rw [ln_land, hs]; exact Nat.and_le_left
  have hS' : ∀ i, ln (Nat.land (Nat.add S (Nat.land g (valQ (ones k) r))) (Nat.mul 2147483647 (ones k))) i < 2 ^ 31 := lo_landr _ (lo_const (by decide) k)
  generalize Nat.land (Nat.add S (Nat.land g (valQ (ones k) r))) (Nat.mul 2147483647 (ones k)) = S' at *
  have ha : W16 k (dif a g) := ⟨ok_dif h.wa.ok _, fun i => by rw [ln_dif_mk mg]; split; exact h.wa.lt i; decide⟩
  have key : ln S' l + vl w (ln (dif a g) l) ≤ ln S l + vl w (ln a l) := by
    have h1 := hS l
    rw [hv] at h1
    rw [ln_dif_mk mg]
    by_cases q : ln g l = 0
    · rw [if_pos q] at h1 ⊢; omega
    · have hl : l < 2 ^ k := Nat.lt_of_not_le fun q' => q (ln_of_ok okg q')
      rw [if_neg q, ln_valQ, if_pos hl, ans l q] at h1
      rw [if_neg q, vl_zero]; omega
  refine putQ_ok (w := w) (l := l) ha h.wb fun a1 b1 A1 B1 e1 => putQ_ok (w := w) (l := l) B1 h.wc fun b2 c2 B2 C2 e2 => putQ_ok (w := w) (l := l) C2 h.wd fun c3 d3 C3 D3 e3 =>
    hf _ _ _ _ _ ⟨A1, B2, C3, D3, hS', ?_⟩
  have := h.le; omega

/-- what the loops need from a pass of the look-up -/
def LkOk (k l : Nat) (w : Nat → Nat) (P : Nat → Prop) (L : Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Nat → Nat) → Nat) : Prop :=
  ∀ a b c d S n f, Qw k l w a b c d S n → (∀ a b c d S, Qw k l w a b c d S n → P (f a b c d S)) → P (L a b c d S f)
theorem iteN_ok {b : Bool} {t e : Nat} (h1 : P t) (h2 : P e) : P (iteN b t e) := by cases b; exact h2; exact h1
variable {L : Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Nat → Nat) → Nat}
theorem feed_ok (hL : LkOk k l w P L) (m : Nat) {K : Nat} (hK : W16 k K) {f : Nat → Nat → Nat → Nat → Nat → Nat} {n : Nat}
    (hf : ∀ a b c d S, Qw k l w a b c d S (n + vl w (ln K l)) → P (f a b c d S)) (t : Nat) : ∀ a b c d S, Qw k l w a b c d S n → P (feed (ones k) m L K f t a b c d S) := by
  induction t with
  | zero => intro a b c d S h; exact pushQ_ok h hK fun a b c d h => hf _ _ _ _ _ h
  | succ t ih => intro a b c d S h; exact iteN_ok (pushQ_ok h hK fun a b c d h => hf _ _ _ _ _ h) (hL _ _ _ _ _ _ _ h ih)
theorem drain_ok (hL : LkOk k l w P L) (m : Nat) {f : Nat → Nat} {n : Nat} (hf : ∀ S, (∀ i, ln S i < 2 ^ 31) → ln S l ≤ n → P (f S)) (t : Nat) :
    ∀ a b c d S, Qw k l w a b c d S n → P (drain (ones k) m L f t a b c d S) := by
  have q {a b c d S} (h : Qw k l w a b c d S n) : P (f S) := hf S h.s (by have := h.le; omega)
  induction t with
  | zero => intro a b c d S h; exact q h
  | succ t ih => intro a b c d S h; exact iteN_ok (q h) (hL _ _ _ _ _ _ _ h ih)
end T25.Lane.Hl
