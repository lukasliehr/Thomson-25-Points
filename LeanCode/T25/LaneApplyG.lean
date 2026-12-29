import T25.LaneSettle
import T25.LaneApplyW
/-! `apply`, second part: the closed and open darts after the face a → b → c → a (no lanes). -/
namespace T25.Lane
open T25.Hull27 T25.Hull27.Atlas Finset
variable {T : Atlas} {s : ℕ → Label → ℕ} {bud : ℕ → ℕ} {φ : ℕ → Label} {n a b c x y : ℕ} {w w' : PL} {α β : Bool}

/-- what is needed of the state and the choice -/
structure Fc (n : ℕ) (w : PL) (a b c : ℕ) : Prop where
  dom : ∀ x y, cov w x y → Lb n x ∧ Lb n y
  n25 : n ≤ 25
  ba : cov w b a
  nab : ¬cov w a b
  nbc : ¬cov w b c
  nca : ¬cov w c a
  ab : a ≠ b
  bc : b ≠ c
  ac : a ≠ c
  la : Lb n a
  lb : Lb n b
  c1 : 1 ≤ c
  c25 : c ≤ 25

/-- the closed darts of `w'` -/
def Cv (w w' : PL) (a b c : ℕ) : Prop := ∀ x y, cov w' x y ↔ cov w x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = a)

theorem new_opn (K : Fc n w a b c) (V : Cv w w' a b c) (x y : ℕ) : opn w' x y ↔ (opn w x y ∧ ¬(x = a ∧ y = b) ∧ ¬(x = b ∧ y = c) ∧ ¬(x = c ∧ y = a)) ∨
    (x = a ∧ y = c ∧ ¬cov w a c) ∨ (x = c ∧ y = b ∧ ¬cov w c b) := by
  unfold opn; rw [V, V]
  constructor
  · rintro ⟨h1, h2⟩
    rw [not_or, not_or, not_or] at h2
    rcases h1 with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨⟨h1, h2.1⟩, h2.2⟩
    · exact absurd K.ba h2.1
    · exact .inr (.inr ⟨rfl, rfl, h2.1⟩)
    · exact .inr (.inl ⟨rfl, rfl, h2.1⟩)
  · rintro (⟨h1, h2⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩)
    · exact ⟨.inl h1.1, by rw [not_or, not_or, not_or]; exact ⟨h1.2, h2⟩⟩
    · refine ⟨.inr (.inr (.inr ⟨rfl, rfl⟩)), ?_⟩
      rintro (q | q | q | q)
      · exact h q
      · exact K.bc q.2.symm
      · exact K.ab q.1
      · exact K.ac q.1
    · refine ⟨.inr (.inr (.inl ⟨rfl, rfl⟩)), ?_⟩
      rintro (q | q | q | q)
      · exact h q
      · exact K.ac q.1.symm
      · exact K.bc q.1.symm
      · exact K.ab q.2.symm

/-! ## number of open darts -/
def od (w : PL) (x : ℕ) : Finset ℕ := (Icc 1 25).filter fun y => opn w x y
/-- all closed darts lie between labels -/
def Dm (w : PL) : Prop := ∀ x y, cov w x y → Lb 25 x ∧ Lb 25 y
theorem Fc.dm (K : Fc n w a b c) : Dm w := fun x y h => ⟨⟨(K.dom x y h).1.1, (K.dom x y h).1.2.trans K.n25⟩, ⟨(K.dom x y h).2.1, (K.dom x y h).2.2.trans K.n25⟩⟩
theorem Fc.dm' (K : Fc n w a b c) (V : Cv w w' a b c) : Dm w' := fun x y h => by
  have a5 := K.n25; have la := K.la; have lb := K.lb; have c1 := K.c1; have c5 := K.c25
  unfold Lb at *
  rcases (V x y).1 h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact K.dm x y h
  all_goals omega
theorem mem_od (D : Dm w) : y ∈ od w x ↔ opn w x y := by
  unfold od; rw [mem_filter, mem_Icc]; exact ⟨fun h => h.2, fun h => ⟨(D _ _ h.1).1, h⟩⟩
theorem od1 (D : Dm w) : (∃ y, opn w x y) ↔ 1 ≤ (od w x).card := by
  rw [Nat.one_le_iff_ne_zero, card_ne_zero]; exact ⟨fun ⟨y, h⟩ => ⟨y, (mem_od D).2 h⟩, fun ⟨y, h⟩ => ⟨y, (mem_od D).1 h⟩⟩
theorem od2 (D : Dm w) : (∃ y z, y ≠ z ∧ opn w x y ∧ opn w x z) ↔ 2 ≤ (od w x).card := by
  rw [show 2 ≤ (od w x).card ↔ 1 < (od w x).card from Iff.rfl, one_lt_card]
  exact ⟨fun ⟨y, z, h, h1, h2⟩ => ⟨y, (mem_od D).2 h1, z, (mem_od D).2 h2, h⟩, fun ⟨y, h1, z, h2, h⟩ => ⟨y, z, h, (mem_od D).1 h1, (mem_od D).1 h2⟩⟩
theorem od3 (D : Dm w) : (∀ y z t, opn w x y → opn w x z → opn w x t → y = z ∨ y = t ∨ z = t) ↔ (od w x).card ≤ 2 := by
  rw [← not_lt, two_lt_card]
  constructor
  · rintro h ⟨y, h1, z, h2, t, h3, h4, h5, h6⟩
    rcases h y z t ((mem_od D).1 h1) ((mem_od D).1 h2) ((mem_od D).1 h3) with q | q | q
    · exact h4 q
    · exact h5 q
    · exact h6 q
  · intro h y z t h1 h2 h3
    by_contra q; rw [not_or, not_or] at q
    exact h ⟨y, (mem_od D).2 h1, z, (mem_od D).2 h2, t, (mem_od D).2 h3, q.1, q.2.1, q.2.2⟩
/-- the number of open darts after the new face -/
theorem od_new (K : Fc n w a b c) (V : Cv w w' a b c) (hα : α = true ↔ ¬cov w a c) (hβ : β = true ↔ ¬cov w c b) (x : ℕ) :
    (od w' x).card + (dD a b c α β x).toNat = (od w x).card + (dI c α β x).toNat := by
  have D := K.dm
  have D' := K.dm' V
  have O := new_opn K V
  have ob : opn w a b := ⟨K.ba, K.nab⟩
  have ab := K.ab; have bc := K.bc; have ac := K.ac
  have a1 : c ∈ od w b ↔ β = false := by
    rw [mem_od D, ← Bool.not_eq_true, hβ, not_not]; exact ⟨fun h => h.1, fun h => ⟨h, K.nbc⟩⟩
  have a2 : a ∈ od w c ↔ α = false := by
    rw [mem_od D, ← Bool.not_eq_true, hα, not_not]; exact ⟨fun h => h.1, fun h => ⟨h, K.nca⟩⟩
  have a3 : b ∈ od w a := (mem_od D).2 ob
  have a4 : c ∉ od w a := fun h => K.nca ((mem_od D).1 h).1
  have a5 : b ∉ od w c := fun h => K.nbc ((mem_od D).1 h).1
  unfold dD dI
  by_cases xa : x = a
  · subst xa
    simp only [ab, ac, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.or_false, Bool.toNat_false, Nat.add_zero]
    have e : od w' x = if α = true then insert c ((od w x).erase b) else (od w x).erase b := by
      ext y
      rw [mem_od D', O]
      split
      · rename_i h; rw [mem_insert, mem_erase, mem_od D]
        have := hα.1 h
        constructor
        · rintro (⟨h1, h2, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩)
          · exact .inr ⟨fun q => h2 ⟨rfl, q⟩, h1⟩
          · exact .inl h
          · exact absurd h ac
        · rintro (rfl | ⟨h1, h2⟩)
          · exact .inr (.inl ⟨rfl, rfl, this⟩)
          · exact .inl ⟨h2, fun q => h1 q.2, fun q => ab q.1, fun q => ac q.1⟩
      · rename_i h; rw [mem_erase, mem_od D]
        rw [hα, not_not] at h
        constructor
        · rintro (⟨h1, h2, -⟩ | ⟨-, -, q⟩ | ⟨h, -⟩)
          · exact ⟨fun q => h2 ⟨rfl, q⟩, h1⟩
          · exact absurd h q
          · exact absurd h ac
        · rintro ⟨h1, h2⟩; exact .inl ⟨h2, fun q => h1 q.2, fun q => ab q.1, fun q => ac q.1⟩
    have q := card_erase_add_one a3
    rw [e]; cases α
    · simpa using q
    · simp only [if_true, Bool.not_true, Bool.toNat_false, Nat.add_zero]
      rw [card_insert_of_notMem fun h => a4 (mem_of_mem_erase h)]; exact q
  by_cases xb : x = b
  · subst xb
    simp only [xa, bc, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.or_false, Bool.false_or, Bool.toNat_false, Nat.add_zero]
    have e : od w' x = (od w x).erase c := by
      ext y
      rw [mem_od D', O, mem_erase, mem_od D]
      constructor
      · rintro (⟨h1, -, h2, -⟩ | ⟨h, -⟩ | ⟨h, -⟩)
        · exact ⟨fun q => h2 ⟨rfl, q⟩, h1⟩
        · exact absurd h xa
        · exact absurd h bc
      · rintro ⟨h1, h2⟩; exact .inl ⟨h2, fun q => xa q.1, fun q => h1 q.2, fun q => bc q.1⟩
    rw [e]; cases β
    · have q := card_erase_add_one (a1.2 rfl); simpa using q
    · rw [erase_eq_of_notMem (fun h => by cases a1.1 h)]; simp
  by_cases xc : x = c
  · subst xc
    simp only [xa, xb, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.false_or]
    have e : od w' x = if β = true then insert b ((od w x).erase a) else (od w x).erase a := by
      ext y
      rw [mem_od D', O]
      split
      · rename_i h; rw [mem_insert, mem_erase, mem_od D]
        have := hβ.1 h
        constructor
        · rintro (⟨h1, -, -, h2⟩ | ⟨h, -⟩ | ⟨-, h, -⟩)
          · exact .inr ⟨fun q => h2 ⟨rfl, q⟩, h1⟩
          · exact absurd h xa
          · exact .inl h
        · rintro (rfl | ⟨h1, h2⟩)
          · exact .inr (.inr ⟨rfl, rfl, this⟩)
          · exact .inl ⟨h2, fun q => xa q.1, fun q => xb q.1, fun q => h1 q.2⟩
      · rename_i h; rw [mem_erase, mem_od D]
        rw [hβ, not_not] at h
        constructor
        · rintro (⟨h1, -, -, h2⟩ | ⟨h, -⟩ | ⟨-, -, q⟩)
          · exact ⟨fun q => h2 ⟨rfl, q⟩, h1⟩
          · exact absurd h xa
          · exact absurd h q
        · rintro ⟨h1, h2⟩; exact .inl ⟨h2, fun q => xa q.1, fun q => xb q.1, fun q => h1 q.2⟩
    have i : ∀ s : Finset ℕ, b ∉ s → (if β = true then insert b s else s).card = s.card + β.toNat := fun s hs => by
      cases β
      · rfl
      · rw [if_pos rfl, card_insert_of_notMem hs]; rfl
    rw [e, i _ fun h => a5 (mem_of_mem_erase h)]
    cases α
    · have q := card_erase_add_one (a2.2 rfl)
      cases β <;> simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.toNat_true, Bool.toNat_false] <;> omega
    · rw [erase_eq_of_notMem (fun h => by cases a2.1 h)]
      cases β <;> simp
  · simp only [xa, xb, xc, decide_false, Bool.false_and, Bool.or_false, Bool.toNat_false, Nat.add_zero]
    refine congrArg card ?_
    ext y
    rw [mem_od D', O, mem_od D]
    exact ⟨fun h => h.elim (fun h => h.1) fun h => h.elim (fun h => absurd h.1 xa) fun h => absurd h.1 xc, fun h => .inl ⟨h, fun q => xa q.1, fun q => xb q.1, fun q => xc q.1⟩⟩

/-! ## known neighbours -/
/-- the number of known neighbours after the new face; `n'` = number of labels -/
theorem nbd_new (K : Fc n w a b c) (V : Cv w w' a b c) (hα : α = true ↔ ¬cov w a c) (hβ : β = true ↔ ¬cov w c b) {n' : ℕ} (hn : ∀ x, Lb n' x ↔ Lb n x ∨ x = c) (x : ℕ) :
    (nbd w' n' x).card = (nbd w n x).card + (dE a b c α β x).toNat + (dF c β x).toNat := by
  have ab := K.ab; have bc := K.bc; have ac := K.ac
  have m : ∀ y x, y ∈ nbd w n x ↔ cov w x y ∨ cov w y x := fun y x => by
    unfold nbd; rw [mem_filter, mem_Icc]
    exact ⟨fun h => h.2, fun h => ⟨h.elim (fun h => (K.dom _ _ h).2) fun h => (K.dom _ _ h).1, h⟩⟩
  have m' : ∀ y x, y ∈ nbd w' n' x ↔ cov w' x y ∨ cov w' y x := fun y x => by
    unfold nbd; rw [mem_filter, mem_Icc]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have dm : ∀ x y, cov w' x y → Lb n' x ∧ Lb n' y := fun x y h => by
      rw [hn, hn]
      rcases (V x y).1 h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨.inl (K.dom _ _ h).1, .inl (K.dom _ _ h).2⟩
      · exact ⟨.inl K.la, .inl K.lb⟩
      · exact ⟨.inl K.lb, .inr rfl⟩
      · exact ⟨.inr rfl, .inl K.la⟩
    exact h.elim (fun h => (dm _ _ h).2) fun h => (dm _ _ h).1
  have c1 : c ∈ nbd w n a ↔ α = false := by
    rw [m, ← Bool.not_eq_true, hα, not_not]; exact or_iff_left K.nca
  have c2 : c ∈ nbd w n b ↔ β = false := by
    rw [m, ← Bool.not_eq_true, hβ, not_not]; exact or_iff_right K.nbc
  have c3 : a ∈ nbd w n c ↔ α = false := by
    rw [m, ← Bool.not_eq_true, hα, not_not]; exact or_iff_right K.nca
  have c4 : b ∈ nbd w n c ↔ β = false := by
    rw [m, ← Bool.not_eq_true, hβ, not_not]; exact or_iff_left K.nbc
  have i : ∀ (s : Finset ℕ) (z : ℕ) (γ : Bool), (z ∈ s ↔ γ = false) → (insert z s).card = s.card + γ.toNat := fun s z γ h => by
    cases γ
    · rw [insert_eq_of_mem (h.2 rfl)]; rfl
    · rw [card_insert_of_notMem fun q => by cases h.1 q]; rfl
  have k1 := K.ba
  unfold dE dF
  by_cases xa : x = a
  · subst xa
    have e : nbd w' n' x = insert c (nbd w n x) := by
      ext y; rw [m', V, V, mem_insert, m]
      constructor
      · rintro ((h | h | h | h) | (h | h | h | h))
        · exact .inr (.inl h)
        · rw [h.2]; exact .inr (.inr k1)
        · exact absurd h.1 ab
        · exact absurd h.1 ac
        · exact .inr (.inr h)
        · exact absurd h.2 ab
        · exact absurd h.2 ac
        · exact .inl h.1
      · rintro (rfl | h | h)
        · exact .inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))
        · exact .inl (.inl h)
        · exact .inr (.inl h)
    rw [e, i _ _ α c1]; simp [ab, ac]
  by_cases xb : x = b
  · subst xb
    have e : nbd w' n' x = insert c (nbd w n x) := by
      ext y; rw [m', V, V, mem_insert, m]
      constructor
      · rintro ((h | h | h | h) | (h | h | h | h))
        · exact .inr (.inl h)
        · exact absurd h.1 xa
        · exact .inl h.2
        · exact absurd h.1 bc
        · exact .inr (.inr h)
        · rw [h.1]; exact .inr (.inl k1)
        · exact absurd h.2 bc
        · exact absurd h.2 xa
      · rintro (rfl | h | h)
        · exact .inl (.inr (.inr (.inl ⟨rfl, rfl⟩)))
        · exact .inl (.inl h)
        · exact .inr (.inl h)
    rw [e, i _ _ β c2]; simp [xa, bc]
  by_cases xc : x = c
  · subst xc
    have e : nbd w' n' x = insert a (insert b (nbd w n x)) := by
      ext y; rw [m', V, V, mem_insert, mem_insert, m]
      constructor
      · rintro ((h | h | h | h) | (h | h | h | h))
        · exact .inr (.inr (.inl h))
        · exact absurd h.1 xa
        · exact absurd h.1 xb
        · exact .inl h.2
        · exact .inr (.inr (.inr h))
        · exact absurd h.2 xb
        · exact .inr (.inl h.1)
        · exact absurd h.2 xa
      · rintro (rfl | rfl | h | h)
        · exact .inl (.inr (.inr (.inr ⟨rfl, rfl⟩)))
        · exact .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))
        · exact .inl (.inl h)
        · exact .inr (.inl h)
    rw [e, i _ _ α (by rw [mem_insert, or_iff_right ab]; exact c3), i _ _ β c4]; simp [xa, xb]; omega
  · have e : nbd w' n' x = nbd w n x := by
      ext y; rw [m', V, V, m]; simp [xa, xb, xc]
    rw [e]; simp [xa, xb, xc]
end T25.Lane
