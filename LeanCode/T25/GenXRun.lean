import T25.GenXFix
import T25.GenWRun

/-! # Soundness of the loop of the faster checker -/

noncomputable section
namespace T25.GenX
open T25.Gen T25.GenW CAP
open Hull27 Hull27.Atlas Finset
open scoped Classical

variable {T : Atlas} {s : ℕ → Label → ℕ} {v0 : Label} {C0 : Gen.Cls} {C : GenW.Cls} {G : ℕ → ℕ → List ℕ → Prop}
  {w b t D F : ℕ} {hs : List ℕ} {r A : Ag} {ok : ℕ → ℕ → ℕ → List ℕ → Bool} {K : ℕ → ℕ → List ℕ → Ag → Ag}

/-- The rest `K` of the program loses no state with the property `G`. -/
def Good (G : ℕ → ℕ → List ℕ → Prop) (K : ℕ → ℕ → List ℕ → Ag → Ag) : Prop := ∀ w b hs r, G w b hs ∨ r.has G → (K w b hs r).has G

theorem popX_ok (hK : Good G K) (h : A.has G) : (popX K A).has G := by
  cases A with
  | nil => exact h.elim
  | cons w b hs r => exact hK w b hs r h

theorem bankB_tail {c v : ℕ} (hK : Good G K) (hr : r.has G) : (bankB K c v w hs r).has G := has_sel (hK _ _ _ _ (Or.inr hr)) (popX_ok hK hr)

theorem bankX_ok (X : Ctx T z0 C0) (L : Slk T s v0 C) (hK : Good (St T s v0) K) (h : St T s v0 w b hs ∨ r.has (St T s v0)) :
    (bankX C D K t w b hs r).has (St T s v0) := by
  rcases h with S | hr
  · unfold bankX
    rw [sel_eq, nbeq]
    split_ifs with e
    · obtain ⟨v, e1, S2, e2⟩ := bank_new X L S (of_decide_eq_true e)
      refine has_sel ?_ (hK _ _ _ _ (Or.inl (e1 ▸ S2)))
      show (bankB K C.c (Nat.add b _) (Nat.add w (KR D t)) hs r).has _
      rw [← e1]; unfold bankB
      rw [e2]; exact hK _ _ _ _ (Or.inl S2)
    · exact hK _ _ _ _ (Or.inl S)
  · exact has_sel (has_sel (bankB_tail hK hr) (hK _ _ _ _ (Or.inr hr))) (hK _ _ _ _ (Or.inr hr))

theorem fixX_ok (X : Ctx T z0 C0) (hK : Good (St T s v0) K) (h : St T s v0 w b hs ∨ r.has (St T s v0)) :
    (fixX F K t w b hs r).has (St T s v0) := by
  rcases h with S | hr
  · unfold fixX
    rw [sel_eq, nbeq]
    split_ifs with e
    · exact hK _ _ _ _ (Or.inl (fix_new X S (of_decide_eq_true e)))
    · exact hK _ _ _ _ (Or.inl S)
  · exact has_sel (hK _ _ _ _ (Or.inr hr)) (hK _ _ _ _ (Or.inr hr))

theorem stepO_ok (X : Ctx T z0 C0) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s v0 w b hs) (h : St T s v0 w b hs ∨ r.has (St T s v0)) :
    (stepO ok t w b hs r).has (St T s v0) := by
  rcases h with S | hr
  · obtain ⟨i, hi, e1⟩ := land248 t
    obtain ⟨j, hj, e2⟩ := land248 (Nat.shiftRight t 5)
    refine has_sel (has_sel ?_ ?_) (fin_ok X hok S _ _)
    · show (thr (nth _ hs) (Nat.land (Nat.shiftRight t 5) 248) (del _ hs) w b r (Ag.cons w b hs r)).has _
      rw [e2]; exact thr_ok X S _ _ _
    · rw [e1]; exact split_ok X S hi r
  · exact has_sel (has_sel (thr2_tail hr (Or.inr hr)) (split_tail hr)) (GenW.fin_tail hr _)

theorem stepX_ok (X : Ctx T z0 C0) (L : Slk T s v0 C) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s v0 w b hs) (hK : Good (St T s v0) K) :
    Good (St T s v0) (stepX C D F ok K t) := fun _ _ _ _ h =>
  has_sel (bankX_ok X L hK h) (has_sel (fixX_ok X hK h) (popX_ok hK (stepO_ok X hok h)))

theorem goX_ok (X : Ctx T z0 C0) (L : Slk T s v0 C) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s v0 w b hs) (f : ℕ) :
    ∀ S, Good (St T s v0) (goX C D F ok f S) := by
  induction f with
  | zero => exact fun _ _ _ _ _ h => h
  | succ f ih => exact fun S w b hs r h => stepX_ok (t := Nat.land S 8191) X L hok (ih (Nat.shiftRight S 13)) w b hs r h

theorem runsX_ok (X : Ctx T z0 C0) (L : Slk T s v0 C) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s v0 w b hs) (l : List ℕ) :
    ∀ A, A.has (St T s v0) → (runsX C D F ok l A).has (St T s v0) := by
  induction l with
  | nil => intro A h; exact h
  | cons t l ih =>
    intro A h
    cases A with
    | nil => exact h.elim
    | cons w b hs r => exact ih _ (goX_ok X L hok 200 t w b hs r h)

/-- If the checker ends with an empty agenda, no state of the first agenda is a part of `T`. -/
theorem runsX_sound (X : Ctx T z0 C0) (L : Slk T s v0 C) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s v0 w b hs) {l : List ℕ} {A : Ag}
    (h : (runsX C D F ok l A).done = true) : ¬A.has (St T s v0) := by
  intro hA
  have := runsX_ok (D := D) (F := F) X L hok l A hA
  cases hr : runsX C D F ok l A with
  | nil => rw [hr] at this; exact this
  | cons w b hs r => rw [hr] at h; exact Bool.false_ne_true h

end T25.GenX
