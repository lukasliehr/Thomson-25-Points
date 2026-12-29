import T25.TrS1

namespace T25.Ref.Cell.Tr
open Finset CAP T25.Pd

variable {R : Rg} {l a b nu : ℕ} {C : Cs}

/-! ### The list of the forms -/

abbrev Lst (R : Rg) (l a b nu : ℕ) (C : Cs) (W : ℕ) := List.Forall₂ (Rep (rgR R l a b nu C) W)

theorem prsF_cons (of id l a b : ℕ) (q p : Pn) (L : List Pn) (F : List Fe → Bool) (acc : List Fe) : prsF of id l a b q (p :: L) F acc =
    cond (Nat.beq (slot 48 l (ix p.i q.i)) 0) (prsF of id l a b q L F acc)
      (pairF of id (slot 48 l (ix p.i q.i) * slot 40 a (ix p.i q.i)) (slot 48 l (ix p.i q.i) * slot 40 b (ix p.i q.i)) p q fun f => prsF of id l a b q L F (f :: acc)) := by
  unfold prsF
  simp only [frcN_eq]
  rfl
theorem allF_cons (of id u l a b nu : ℕ) (q : Pn) (L : List Pn) (F : List Fe → Bool) (acc : List Fe) : allF of id u l a b nu (q :: L) F acc =
    ptF of id u (Nat.shiftLeft (slot 40 nu q.i) 80) q fun f => prsF of id l a b q L (allF of id u l a b nu L F) (f :: acc) := rfl
theorem pl_succ (g W n : ℕ) : pl g W (n + 1) = pnv g W n :: pl g W n := rfl
theorem pnv_i (g W n : ℕ) : (pnv g W n).i = n := rfl

theorem prs_ex (W : ℕ) (q : Fin 25) (k : ℕ) (hk : k ≤ q) : ∀ (F : List Fe → Bool) (acc : List Fe) (ss : List S), Lst R l a b nu C W ss acc → ss.Nodup →
    (∀ s ∈ ss, ¬(s.2 = q ∧ (s.1 : ℕ) < k)) → ∃ (acc' : List Fe) (ss' : List S), prsF offS idm l a b (pnv R.g W q) (pl R.g W k) F acc = F acc' ∧
      Lst R l a b nu C W ss' acc' ∧ ss'.Nodup ∧ (∀ s ∈ ss, s ∈ ss') ∧ (∀ s ∈ ss', s ∈ ss ∨ (s.2 = q ∧ (s.1 : ℕ) < k)) ∧
      ∀ s : S, s.2 = q → (s.1 : ℕ) < k → s ∉ ss' → slot 48 l (ix s.1 s.2) = 0 := by
  induction k with
  | zero => intro F acc ss h1 h2 _; exact ⟨acc, ss, rfl, h1, h2, fun _ h => h, fun _ h => Or.inl h, fun _ _ h => absurd h (by omega)⟩
  | succ k ih =>
    intro F acc ss h1 h2 h3
    have q0 := q.isLt
    obtain ⟨i, i0⟩ : ∃ i : Fin 25, (i : ℕ) = k := ⟨⟨k, by omega⟩, rfl⟩
    have hi : i < q := Fin.lt_def.mpr (by omega)
    rw [pl_succ, ← i0, prsF_cons, pnv_i, pnv_i, i0]
    by_cases z : slot 48 l (ix k q) = 0
    · obtain ⟨acc', ss', e, g1, g2, g3, g4, g5⟩ := ih (by omega) F acc ss h1 h2 fun s hs h => h3 s hs ⟨h.1, by omega⟩
      refine ⟨acc', ss', ?_, g1, g2, g3, fun s hs => (g4 s hs).imp id fun h => ⟨h.1, by omega⟩, fun s e1 e2 e3 => ?_⟩
      · rw [show Nat.beq (slot 48 l (ix k q)) 0 = true from Nat.beq_eq.mpr z, Bool.cond_true]; exact e
      · by_cases h : (s.1 : ℕ) = k
        · rw [e1, h]; exact z
        · exact g5 s e1 (by omega) e3
    · obtain ⟨f, rf, ef⟩ := pair_rep (R := R) (l := l) (a := a) (b := b) (nu := nu) (C := C) W hi
      rw [i0] at ef
      have new : (i, q) ∉ ss := fun h => h3 _ h ⟨rfl, by change (i : ℕ) < k + 1; omega⟩
      obtain ⟨acc', ss', e, g1, g2, g3, g4, g5⟩ := ih (by omega) F (f :: acc) ((i, q) :: ss) (.cons rf h1) (List.nodup_cons.mpr ⟨new, h2⟩) (by
        intro s hs h
        rcases List.mem_cons.mp hs with hs | hs
        · rw [hs] at h; exact absurd h.2 (by change ¬((i : ℕ) < k); omega)
        · exact h3 s hs ⟨h.1, by omega⟩)
      refine ⟨acc', ss', ?_, g1, g2, fun s hs => g3 s (List.mem_cons_of_mem _ hs), fun s hs => ?_, fun s e1 e2 e3 => ?_⟩
      · rw [show Nat.beq (slot 48 l (ix k q)) 0 = false from by rw [← Bool.not_eq_true, Nat.beq_eq]; exact z, Bool.cond_false, ef]; exact e
      · rcases g4 s hs with h | h
        · rcases List.mem_cons.mp h with h | h
          · exact Or.inr (by rw [h]; exact ⟨rfl, by change (i : ℕ) < k + 1; omega⟩)
          · exact Or.inl h
        · exact Or.inr ⟨h.1, by omega⟩
      · by_cases h : (s.1 : ℕ) = k
        · have es : (i, q) = s := Prod.ext (Fin.ext (i0.trans h.symm)) e1.symm
          have := g3 (i, q) List.mem_cons_self
          rw [es] at this; exact absurd this e3
        · exact g5 s e1 (by omega) e3

theorem all_ex (W : ℕ) (n : ℕ) (hn : n ≤ 25) : ∀ (F : List Fe → Bool) (acc : List Fe) (ss : List S), Lst R l a b nu C W ss acc → ss.Nodup →
    (∀ s ∈ ss, n ≤ (s.2 : ℕ)) → ∃ (acc' : List Fe) (ss' : List S),
      allF offS idm (Nat.shiftLeft (ones 352 225) 42) l a b nu (pl R.g W n) F acc = F acc' ∧
      Lst R l a b nu C W ss' acc' ∧ ss'.Nodup ∧ (∀ s ∈ ss, s ∈ ss') ∧
      ∀ s : S, s.1 ≤ s.2 → (s.2 : ℕ) < n → s ∉ ss' → s.1 < s.2 ∧ slot 48 l (ix s.1 s.2) = 0 := by
  induction n with
  | zero => intro F acc ss h1 h2 _; exact ⟨acc, ss, rfl, h1, h2, fun _ h => h, fun _ _ h => absurd h (by omega)⟩
  | succ n ih =>
    intro F acc ss h1 h2 h3
    obtain ⟨q, q0⟩ : ∃ q : Fin 25, (q : ℕ) = n := ⟨⟨n, by omega⟩, rfl⟩
    obtain ⟨f, rf, ef⟩ := pt_rep (R := R) (l := l) (a := a) (b := b) (nu := nu) (C := C) W q
    have new : (q, q) ∉ ss := fun h => absurd (h3 _ h) (by change ¬(n + 1 ≤ (q : ℕ)); omega)
    obtain ⟨acc1, ss1, e1, g1, g2, g3, g4, g5⟩ := prs_ex (R := R) (l := l) (a := a) (b := b) (nu := nu) (C := C) W q n q0.ge
      (allF offS idm (Nat.shiftLeft (ones 352 225) 42) l a b nu (pl R.g W n) F) (f :: acc) ((q, q) :: ss) (.cons rf h1) (List.nodup_cons.mpr ⟨new, h2⟩) (by
        intro s hs h
        rcases List.mem_cons.mp hs with hs | hs
        · rw [hs] at h; exact absurd h.2 (by change ¬((q : ℕ) < n); omega)
        · have := h3 s hs
          rw [h.1] at this
          omega)
    obtain ⟨acc2, ss2, e2, k1, k2, k3, k4⟩ := ih (by omega) F acc1 ss1 g1 g2 (by
      intro s hs
      rcases g4 s hs with h | h
      · rcases List.mem_cons.mp h with h | h
        · rw [h]; exact q0.ge
        · have := h3 s h; omega
      · rw [h.1]; exact q0.ge)
    refine ⟨acc2, ss2, ?_, k1, k2, fun s hs => k3 s (g3 s (List.mem_cons_of_mem _ hs)), fun s o hs ns => ?_⟩
    · rw [pl_succ, allF_cons, pnv_i]
      rw [q0] at ef e1
      rw [ef, e1, e2]
    · by_cases h : (s.2 : ℕ) = n
      · have sq : s.2 = q := Fin.ext (h.trans q0.symm)
        have ne : s.1 ≠ s.2 := by
          intro e
          refine ns (k3 s (g3 s ?_))
          rw [show s = (q, q) from Prod.ext (e.trans sq) sq]
          exact List.mem_cons_self
        have lt := lt_of_le_of_ne o ne
        exact ⟨lt, g5 s sq (by have := Fin.lt_def.mp lt; omega) fun h => ns (k3 s h)⟩
      · exact k4 s o (by omega) ns

end T25.Ref.Cell.Tr
