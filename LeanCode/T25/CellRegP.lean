import T25.CellRegPK
import T25.CellRegS

/-! # The scalar part of a region from its pieces -/

namespace T25.Ref.Cell
open CAP

theorem al_of {f : ℕ → Bool} : ∀ {n : ℕ}, (∀ k < n, f k = true) → al f n = true
  | 0, _ => rfl
  | n + 1, h => Bool.and_eq_true_iff.mpr ⟨h n n.lt_succ_self, al_of fun k hk => h k (hk.trans n.lt_succ_self)⟩

/-- **Five pieces** of nearly equal cost. -/
theorem rgK_of {K : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool} {R : Rg} {l a b nu : ℕ} {C : Cs} (h : rgH R nu C = true) (h0 : rgP K R l a b C 0 12 = true)
    (h1 : rgP K R l a b C 12 5 = true) (h2 : rgP K R l a b C 17 3 = true) (h3 : rgP K R l a b C 20 3 = true) (h4 : rgP K R l a b C 23 2 = true) :
    rgK K R l a b nu C = true := by
  have p : ∀ {u n : ℕ}, rgP K R l a b C u n = true → ∀ i, u ≤ i → i < u + n → al (prK K R l a b C i) i = true := fun {u n} q i h1 h2 => by
    have := al_sound q (k := i - u) (by omega)
    rw [frcN_eq] at this
    change al (prK K R l a b C (u + (i - u))) (u + (i - u)) = true at this
    rwa [Nat.add_sub_cancel' h1] at this
  obtain ⟨a1, a2⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨a1, Bool.and_eq_true_iff.mpr ⟨a2, al_of fun i hi => ?_⟩⟩
  rcases lt_or_ge i 12 with c | c
  · exact p h0 i (by omega) (by omega)
  rcases lt_or_ge i 17 with c | c
  · exact p h1 i (by omega) (by omega)
  rcases lt_or_ge i 20 with c | c
  · exact p h2 i (by omega) (by omega)
  rcases lt_or_ge i 23 with c | c
  · exact p h3 i (by omega) (by omega)
  · exact p h4 i (by omega) (by omega)
end T25.Ref.Cell
#print axioms T25.Ref.Cell.rgK_of
