module
public import T25.LaneE1
/-! Lanes, part 2: the look-up in a table. In every lane where the key comes back, the answer is the table entry of that key.
Nothing about the network is needed: the way back takes both answer words from the same lane, and there the entry was compared with the key that had arrived. -/
@[expose] public section
namespace T25.Lane
/-- `G` = what the table says for a key -/
def TabOk (k : Nat) (C : Tab) (G : Nat → Nat × Nat) : Prop :=
  ∀ e ∈ C.e, Ok k e.1 ∧ Ok k e.2 ∧ ∀ c, c < 2 ^ k → ln e.1 c % 2 ^ 16 ≠ 0 → (ln e.1 c, ln e.2 c) = G (ln e.1 c % 2 ^ 16)
/-! ## the entries -/
theorem ln_low {k : Nat} (R a c : Nat) (hc : c < 2 ^ k) :
    ln (nt (ones k) (nz (ones k) (Nat.land (Nat.xor R a) (Nat.mul 65535 (ones k))))) c = if ln R c % 2 ^ 16 = ln a c % 2 ^ 16 then 2 ^ 32 - 1 else 0 := by
  have h1 : Ok k (Nat.land (Nat.xor R a) (Nat.mul 65535 (ones k))) := ok_landr _ (ok_const (by decide) k)
  have h2 : Lo (Nat.land (Nat.xor R a) (Nat.mul 65535 (ones k))) := lo_landr _ (lo_const (by decide) k)
  rw [ln_nt_mk (ok_nz k _) (mk_nz k _) hc, ln_nz h1 h2]
  have e : ln (Nat.land (Nat.xor R a) (Nat.mul 65535 (ones k))) c = (ln R c % 2 ^ 16) ^^^ (ln a c % 2 ^ 16) := by
    rw [ln_land, ln_xor, ln_const (by decide), if_pos hc, land_def, xor_def, show 65535 = 2 ^ 16 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.xor_mod_two_pow]
  rw [e]
  by_cases h : ln R c % 2 ^ 16 = ln a c % 2 ^ 16
  · rw [if_pos h, h, Nat.xor_self]; rfl
  · rw [if_neg h, if_neg fun h' => h (Nat.xor_eq_zero_iff.1 h')]; rfl
theorem ok_bkt {k R : Nat} {e : List (Nat × Nat)} (he : ∀ a ∈ e, Ok k a.1 ∧ Ok k a.2) : Ok k (bkt (ones k) R e).1 ∧ Ok k (bkt (ones k) R e).2 := by
  induction e with
  | nil => exact ⟨ok_zero k, ok_zero k⟩
  | cons a e ih =>
    have h1 := he a (List.mem_cons_self ..)
    have h2 := ih fun b hb => he b (List.mem_cons_of_mem _ hb)
    exact ⟨ok_lor (ok_landl h1.1 _) h2.1, ok_lor (ok_landl h1.2 _) h2.2⟩
/-- one entry more -/
theorem bkt_cons {k R c : Nat} (hc : c < 2 ^ k) (a : Nat × Nat) (e : List (Nat × Nat)) :
    ln (bkt (ones k) R (a :: e)).1 c = (if ln R c % 2 ^ 16 = ln a.1 c % 2 ^ 16 then ln a.1 c else 0) ||| ln (bkt (ones k) R e).1 c ∧
    ln (bkt (ones k) R (a :: e)).2 c = (if ln R c % 2 ^ 16 = ln a.1 c % 2 ^ 16 then ln a.2 c else 0) ||| ln (bkt (ones k) R e).2 c := by
  have h := ln_low (k := k) R a.1 c hc
  constructor
  · show ln (Nat.lor (Nat.land a.1 (nt (ones k) (nz (ones k) (Nat.land (Nat.xor R a.1) (Nat.mul 65535 (ones k)))))) _) c = _
    rw [ln_lor, ln_land, h]; split
    · rw [land_def, and_full (ln_lt _ _)]; rfl
    · rw [land_def, Nat.and_zero]; rfl
  · show ln (Nat.lor (Nat.land a.2 (nt (ones k) (nz (ones k) (Nat.land (Nat.xor R a.1) (Nat.mul 65535 (ones k)))))) _) c = _
    rw [ln_lor, ln_land, h]; split
    · rw [land_def, and_full (ln_lt _ _)]; rfl
    · rw [land_def, Nat.and_zero]; rfl
/-- what comes out in the lane `c` -/
theorem bkt_lane {k R c : Nat} (hc : c < 2 ^ k) {v : Nat × Nat} (e : List (Nat × Nat))
    (he : ∀ a ∈ e, ln R c % 2 ^ 16 = ln a.1 c % 2 ^ 16 → (ln a.1 c, ln a.2 c) = v) :
    (ln (bkt (ones k) R e).1 c = 0 ∧ ln (bkt (ones k) R e).2 c = 0) ∨
    (ln (bkt (ones k) R e).1 c = v.1 ∧ ln (bkt (ones k) R e).2 c = v.2 ∧ v.1 % 2 ^ 16 = ln R c % 2 ^ 16) := by
  induction e with
  | nil => exact .inl ⟨ln_zero c, ln_zero c⟩
  | cons a e ih =>
    have h1 := he a (List.mem_cons_self ..)
    have h2 := ih fun b hb => he b (List.mem_cons_of_mem _ hb)
    have h := bkt_cons (R := R) hc a e
    rw [h.1, h.2]
    by_cases q : ln R c % 2 ^ 16 = ln a.1 c % 2 ^ 16
    · have h1 := h1 q
      rw [if_pos q, if_pos q]
      subst h1
      right
      rcases h2 with h2 | h2
      · rw [h2.1, h2.2]; exact ⟨Nat.or_zero _, Nat.or_zero _, q.symm⟩
      · rw [h2.1, h2.2.1]; exact ⟨Nat.or_self _, Nat.or_self _, q.symm⟩
    · rw [if_neg q, if_neg q, Nat.zero_or, Nat.zero_or]; exact h2
theorem bkt_zero {k R c : Nat} (hc : c < 2 ^ k) (h0 : ln R c % 2 ^ 16 = 0) (e : List (Nat × Nat)) : ln (bkt (ones k) R e).1 c % 2 ^ 16 = 0 := by
  induction e with
  | nil => show ln 0 c % 2 ^ 16 = 0; rw [ln_zero, Nat.zero_mod]
  | cons a e ih =>
    rw [(bkt_cons (R := R) hc a e).1, Nat.or_mod_two_pow, ih, Nat.or_zero]
    split
    · rename_i q; rw [← q, h0]
    · rfl
/-! ## the way back -/
/-- one stage back: every lane takes its word from a fixed lane -/
theorem bak_step {k m j : Nat} (hm : Mk m) (ho : Ok k m) (hj : j ≤ k) : ∃ s : Nat → Nat, (∀ l, l < 2 ^ k → s l < 2 ^ k) ∧ ∀ X, Ok k X →
    Ok k (Nat.xor X (Nat.land (Nat.xor X (rot (Nat.shiftLeft 32 k) (Nat.shiftLeft 32 j) X)) m)) ∧
    ∀ l, l < 2 ^ k → ln (Nat.xor X (Nat.land (Nat.xor X (rot (Nat.shiftLeft 32 k) (Nat.shiftLeft 32 j) X)) m)) l = ln X (s l) := by
  have hp : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hj
  have hp0 := Nat.two_pow_pos j
  refine ⟨fun l => if ln m l = 0 then l else if 2 ^ j ≤ l then l - 2 ^ j else l + (2 ^ k - 2 ^ j), fun l hl => ?_, fun X hX => ⟨ok_xor hX (ok_landr _ ho), fun l hl => ?_⟩⟩
  · dsimp only; split
    · exact hl
    · split <;> omega
  · rw [ln_xor, ln_land_mk hm]
    dsimp only
    split
    · exact Nat.xor_zero _
    · have r : ln (rot (Nat.shiftLeft 32 k) (Nat.shiftLeft 32 j) X) l = if 2 ^ j ≤ l then ln X (l - 2 ^ j) else ln X (l + (2 ^ k - 2 ^ j)) := by
        unfold rot
        have e1 : Nat.shiftLeft 32 j = 32 * 2 ^ j := Nat.shiftLeft_eq 32 j
        have e2 : Nat.shiftLeft 32 k = 32 * 2 ^ k := Nat.shiftLeft_eq 32 k
        rw [e1, e2, sub_def, ← Nat.mul_sub, ln_lor, ln_up, ln_down]
        split
        · rw [ln_of_ok hX (show 2 ^ k ≤ l + (2 ^ k - 2 ^ j) by omega)]; exact Nat.or_zero _
        · exact Nat.zero_or _
      rw [ln_xor, r, xor_def, xor_def, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      split <;> rfl
theorem bak_lane {k : Nat} (ms : List Nat) (hm : ∀ m ∈ ms, Mk m ∧ Ok k m) {j : Nat} (hj : j ≤ k) : ∃ s : Nat → Nat, (∀ l, l < 2 ^ k → s l < 2 ^ k) ∧ ∀ X, Ok k X →
    Ok k (bakL (Nat.shiftLeft 32 k) ms j X) ∧ ∀ l, l < 2 ^ k → ln (bakL (Nat.shiftLeft 32 k) ms j X) l = ln X (s l) := by
  induction ms generalizing j with
  | nil => exact ⟨id, fun _ h => h, fun X hX => ⟨hX, fun l _ => rfl⟩⟩
  | cons m ms ih =>
    have h1 := hm m (List.mem_cons_self ..)
    obtain ⟨s, hs, H⟩ := bak_step h1.1 h1.2 (Nat.le_trans (Nat.pred_le j) hj)
    obtain ⟨t, ht, T⟩ := ih (fun b hb => hm b (List.mem_cons_of_mem _ hb)) (Nat.le_trans (Nat.pred_le j) hj)
    refine ⟨fun l => s (t l), fun l hl => hs _ (ht l hl), fun X hX => ?_⟩
    have a := H X hX
    have b := T _ a.1
    exact ⟨b.1, fun l hl => (b.2 l hl).trans (a.2 _ (ht l hl))⟩
/-! ## the way there: only the masks count -/
theorem req_masks {k B : Nat} {K : Nat → List Nat → Nat × Nat} {P : Nat × Nat → Prop} (hK : ∀ R ms, (∀ m ∈ ms, Mk m ∧ Ok k m) → P (K R ms)) (n : Nat) :
    ∀ j R ms, j + n ≤ 16 → (∀ m ∈ ms, Mk m ∧ Ok k m) → P (reqL (ones k) k B K n j R ms) := by
  induction n with
  | zero => intro j R ms _ h; exact hK R ms h
  | succ n ih =>
    intro j R ms hj h
    refine ih (j + 1) _ (_ :: ms) (by omega) fun m hm => ?_
    rcases List.mem_cons.1 hm with e | hm
    · subst e; exact ⟨mk_sp k _ R (by show 16 + j < 32; omega), ok_sp k _ R (by show 16 + j < 32; omega)⟩
    · exact h m hm
/-- the look-up: the key that comes back is the key of the entry (nothing is needed about the requests) -/
theorem look_ok' {k : Nat} (hk : k ≤ 16) {C : Tab} {G : Nat → Nat × Nat} (hC : TabOk k C G) (rq key : Nat) :
    (Ok k (look (ones k) k (Nat.shiftLeft 32 k) C rq key).1 ∧ Ok k (look (ones k) k (Nat.shiftLeft 32 k) C rq key).2) ∧
    ∀ l, l < 2 ^ k → ln (look (ones k) k (Nat.shiftLeft 32 k) C rq key).1 l % 2 ^ 16 ≠ 0 →
      (ln (look (ones k) k (Nat.shiftLeft 32 k) C rq key).1 l, ln (look (ones k) k (Nat.shiftLeft 32 k) C rq key).2 l) =
        G (ln (look (ones k) k (Nat.shiftLeft 32 k) C rq key).1 l % 2 ^ 16) := by
  refine req_masks (P := fun a => (Ok k a.1 ∧ Ok k a.2) ∧ ∀ l, l < 2 ^ k → ln a.1 l % 2 ^ 16 ≠ 0 → (ln a.1 l, ln a.2 l) = G (ln a.1 l % 2 ^ 16)) ?_ k 0 _ [] (by omega)
    (fun m hm => absurd hm List.not_mem_nil)
  intro R ms hms
  obtain ⟨s, hs, H⟩ := bak_lane ms hms (Nat.le_refl k)
  have ho := ok_bkt (R := R) fun a ha => ⟨(hC a ha).1, (hC a ha).2.1⟩
  have h1 := H _ ho.1
  have h2 := H _ ho.2
  refine ⟨⟨h1.1, h2.1⟩, fun l hl h0 => ?_⟩
  dsimp only at h0 ⊢
  rw [h1.2 l hl] at h0 ⊢
  rw [h2.2 l hl]
  have hc := hs l hl
  by_cases hz : ln R (s l) % 2 ^ 16 = 0
  · exact absurd (bkt_zero hc hz _) h0
  · rcases bkt_lane (R := R) (v := G (ln R (s l) % 2 ^ 16)) hc C.e fun a ha q => by rw [q]; exact (hC a ha).2.2 _ hc (by rw [← q]; exact hz) with h | h
    · rw [h.1] at h0; exact absurd rfl h0
    · rw [h.1, h.2.1, h.2.2]
theorem look_ok {k : Nat} (hk : k ≤ 12) {C : Tab} {G : Nat → Nat × Nat} (hC : TabOk k C G) {rq key : Nat} (_hr : Ok k rq) (_hm : Mk rq)
    (_hy : ∀ l, ln key l < 2 ^ 16) (_hy' : Ok k key) {l : Nat} (hl : l < 2 ^ k) (h0 : ln key l ≠ 0)
    (he : ln (look (ones k) k (Nat.shiftLeft 32 k) C rq key).1 l % 2 ^ 16 = ln key l) :
    ln (look (ones k) k (Nat.shiftLeft 32 k) C rq key).1 l = (G (ln key l)).1 ∧ ln (look (ones k) k (Nat.shiftLeft 32 k) C rq key).2 l = (G (ln key l)).2 := by
  have h := (look_ok' (Nat.le_trans hk (by decide)) hC rq key).2 l hl (by rw [he]; exact h0)
  rw [he] at h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
end T25.Lane
