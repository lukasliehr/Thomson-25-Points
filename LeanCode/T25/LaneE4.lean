import T25.GenFlip
import T25.ClassRing
import T25.EightWin
/-! E4: the neighbours of a vertex in cyclic order, without chords (no lanes, no search). -/
namespace T25.Gen
open Hull27 Hull27.Atlas Finset
variable {T : Atlas} {v u : Label}

theorem ringAt_inj_mod (r : T.Regular) (e : T.edge v u) {i j : ℕ} (hi : i < (T.nbr v).card) (h : T.ringAt v u j = T.ringAt v u i) : i = j % (T.nbr v).card := by
  have h4 := r.degree v
  refine ringAt_injOn r e (by simpa using hi) (by simpa using Nat.mod_lt j (by omega)) ?_
  rw [Cls.ring_mod r e]; exact h.symm

/-- three pairwise adjacent vertices bound a face: with `v`, the two others are consecutive in the cycle of `v` -/
theorem clique_turn (r : T.Regular) {a b : Label} (ha : T.edge v a) (hb : T.edge v b) (h : T.edge a b) : T.turn a v = b ∨ T.turn b v = a := by
  rcases r.clique v a b ha h (r.rev hb) with t | t
  · exact Or.inr t.c.next
  · exact Or.inl t.b.next

/-- no chords: a triangle with `v` is a face (`Regular.clique`), and `v` has at least four neighbours -/
theorem ring_adj (r : T.Regular) (pure : T.Pure) (e : T.edge v u) {i j : ℕ} (hi : i < (T.nbr v).card) (hj : j < (T.nbr v).card) :
    T.edge (T.ringAt v u i) (T.ringAt v u j) ↔ j = (i + 1) % (T.nbr v).card ∨ j = (i + (T.nbr v).card - 1) % (T.nbr v).card := by
  have h4 := r.degree v
  constructor
  · intro h
    rcases clique_turn r (ringAt_edge r e i) (ringAt_edge r e j) h with t | t <;> rw [← ringAt_succ] at t
    · exact Or.inl (ringAt_inj_mod r e hj t)
    · refine Or.inr ?_
      have := ringAt_inj_mod r e hi t
      rcases Nat.lt_or_ge (j + 1) (T.nbr v).card with c | c
      · rw [Nat.mod_eq_of_lt c] at this; subst this
        rw [show j + 1 + (T.nbr v).card - 1 = j + (T.nbr v).card by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      · rw [show j + 1 = (T.nbr v).card by omega, Nat.mod_self] at this; subst this
        rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rintro (h | h) <;> subst h <;> rw [Cls.ring_mod r e]
    · exact C8.ring_edge r pure e i
    · refine r.rev ?_
      have := C8.ring_edge r pure e (i + (T.nbr v).card - 1)
      rwa [show i + (T.nbr v).card - 1 + 1 = i + (T.nbr v).card by omega, ringAt_add_card r e] at this

/-- another start, the other direction -/
theorem ring_turn (r : T.Regular) (_pure : T.Pure) (e : T.edge v u) {k s : ℕ} (_hk : k < (T.nbr v).card) (hs : s = 1 ∨ s = (T.nbr v).card - 1) :
    ∃ u', T.edge v u' ∧ (((List.range (T.nbr v).card).map fun i => (T.nbr (T.ringAt v u ((k + s * i) % (T.nbr v).card))).card) = T.word v u' ∨
      ((List.range (T.nbr v).card).map fun i => (T.nbr (T.ringAt v u ((k + s * i) % (T.nbr v).card))).card) = (T.word v u').reverse) := by
  have h4 := r.degree v
  rcases hs with rfl | rfl
  · refine ⟨T.ringAt v u k, ringAt_edge r e k, Or.inl (List.map_congr_left fun i _ => ?_)⟩
    rw [Cls.ring_mod r e, ringAt_add, one_mul, add_comm]
  · refine ⟨T.ringAt v u (k + 1), ringAt_edge r e _, Or.inr (List.ext_getElem (by simp [Atlas.word]) fun i h1 h2 => ?_)⟩
    have h3 : i < (T.nbr v).card := by simpa using h1
    rw [List.getElem_reverse]
    simp only [Atlas.word, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    rw [ringAt_add, ← Cls.ring_mod r e ((T.nbr v).card - 1 - i + (k + 1))]
    have : (k + ((T.nbr v).card - 1) * i) % (T.nbr v).card = ((T.nbr v).card - 1 - i + (k + 1)) % (T.nbr v).card := by
      have q : k + ((T.nbr v).card - 1) * i + (T.nbr v).card = ((T.nbr v).card - 1 - i + (k + 1)) + (T.nbr v).card * i := by
        obtain ⟨m, hm⟩ : ∃ m, (T.nbr v).card = m + 1 := ⟨(T.nbr v).card - 1, by omega⟩
        rw [hm, Nat.add_sub_cancel, Nat.add_mul, one_mul]; omega
      rw [← Nat.add_mod_right, q, Nat.add_mul_mod_self_left]
    rw [this]

end T25.Gen
