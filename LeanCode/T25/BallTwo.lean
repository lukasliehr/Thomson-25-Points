import T25.BallNear

/-! # Two comparisons for one table

`BallAt T t ρ`: a minimizer with `|Y - X t|² ≤ ρ` whose nearest table is `t` is a copy of the critical configuration. A second comparison with a smaller radius has
better constants, so its regions are smaller. The large ball is then proved with the first comparison, and its leaves may end in the small ball (`goalM_self`). -/

namespace T25.Start
open Finset CAP T25.Ref T25.Ref.Cert T25.Ref.Cell T25.Ref.Cell.K
open scoped RealInnerProductSpace

variable {n : ℕ} {T : Tabs n} {t : Fin n}

def BallAt (T : Tabs n) (t : Fin n) (ρ : ℝ) : Prop :=
  ∀ p, Critical p → ∀ Y, minimizes Y → mass (Y - T.X t) ≤ ρ → Glue.Near T.X T.R t Y → Congruent Y (conf p)

theorem BallAt.step (h : BallAt T t (T.R t)) : Glue.StepN T.X T.R t := h

/-- The goal of a leaf: only configurations whose nearest table is `t` are needed. -/
def GoalM (T : Tabs n) (t : Fin n) (C Q : ℕ) : Prop := ∀ p, Critical p → ∀ Y, minimizes Y → Glue.Near T.X T.R t Y → InB C Q Y → Congruent Y (conf p)

theorem GoalM.mono {C Q Q' : ℕ} (h : GoalM T t C Q') (l : Q ≤ Q') : GoalM T t C Q := fun p cr Y hY hn hb => h p cr Y hY hn (inB_mono hb l)

theorem GoalN.toM {C Q : ℕ} (h : GoalN C Q) : GoalM T t C Q := fun p cr Y hY _ hb => h p cr Y hY hb

/-- `√Q + 2⁻³⁴ e ≤ r / 100000` for `Q` in units `2⁻⁴⁰`: `s` is an upper bound of `√Q` in units `2⁻²⁰`. -/
def selfK (s Q e r : ℕ) : Bool := Nat.ble Q (Nat.mul s s) && Nat.ble (Nat.mul 100000 (Nat.add (Nat.mul s 16384) e)) (Nat.mul r 17179869184)

/-- The small ball of the same table as a goal. -/
theorem goalM_self {S : SD} (hx : (T.D t).x = S.x) (hs : startK S (T.D t).v = true) {s Q r : ℕ} (h : BallAt T t (((r : ℝ) / 100000) ^ 2))
    (hk : selfK s Q (Nat.add S.dn 5) r = true) : GoalM T t S.c Q := fun p cr Y hY hn hb => by
  have cen := cen_mass (T.unit t) hx hs
  rw [inB_eq] at cen
  unfold InB at hb
  rw [inB_eq] at hb
  have k := Bool.and_eq_true_iff.mp hk
  have k1 := Nat.le_of_ble_eq_true k.1
  have k2 := Nat.le_of_ble_eq_true k.2
  simp only [Nat.mul_eq, Nat.add_eq] at k1 k2
  have k1 : ((Q : ℕ) : ℝ) ≤ ((s * s : ℕ) : ℝ) := Nat.cast_le.mpr k1
  have k2 : ((100000 * (s * 16384 + (S.dn + 5)) : ℕ) : ℝ) ≤ ((r * 17179869184 : ℕ) : ℝ) := Nat.cast_le.mpr k2
  push_cast at k1 k2
  have a : mass (Y - rc S.c) ≤ ((s : ℝ) / 2 ^ 20) ^ 2 := hb.trans (by rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith)
  have b : mass (rc S.c - T.X t) ≤ (((S.dn : ℝ) + 5) / 2 ^ 34) ^ 2 := by rw [mass_comm]; exact cen
  have c := Target.mass_triangle (by positivity) (by positivity) a b
  rw [sub_add_sub_cancel] at c
  refine h p cr Y hY (c.trans (pow_le_pow_left₀ (by positivity) ?_ 2)) hn
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **A checked leaf** of the table `t`. -/
def AccM (T : Tabs n) (t : Fin n) (S : SD) (L : Lf) : Prop :=
  ∃ (R : ℕ → Rg) (G U : ℕ → ℕ → Bool), (∀ r, RegSound (R r)) ∧ (∀ C Q, G C Q = true → GoalM T t C Q) ∧ (∀ C Q, U C Q = true → Copy T t S C Q) ∧
    (leafN (envOf (rows S)) (tbl S) R G U L = true ∨ ∃ v, leafV (envOf (rows S)) (tbl S) R U L v = true)

theorem accM_group {S : SD} {B : Tbl} {ss : List ℕ} {R : ℕ → Rg} {G U : ℕ → ℕ → Bool} {Ls : List Lf} (h : envK ss (fun E => Ls.all (leafN E B R G U)) = true)
    (eT : B = tbl S) (es : ss = rows S) (hR : ∀ r, RegSound (R r)) (hG : ∀ C Q, G C Q = true → GoalM T t C Q) (hU : ∀ C Q, U C Q = true → Copy T t S C Q) :
    ∀ L ∈ Ls, AccM T t S L := fun L hL => by
  rw [envK_eq, eT, es] at h
  exact ⟨R, G, U, hR, hG, hU, Or.inl (List.all_eq_true.mp h L hL)⟩

theorem accMV_group {S : SD} {B : Tbl} {ss : List ℕ} {R : ℕ → Rg} {U : ℕ → ℕ → Bool} {Ls : List (Lf × Stp)} (h : envK ss (fun E => Ls.all fun p => leafV E B R U p.1 p.2) = true)
    (eT : B = tbl S) (es : ss = rows S) (hR : ∀ r, RegSound (R r)) (hU : ∀ C Q, U C Q = true → Copy T t S C Q) :
    ∀ L ∈ Ls.map Prod.fst, AccM T t S L := fun L hL => by
  rw [envK_eq, eT, es] at h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hL
  exact ⟨R, fun _ _ => false, U, hR, fun _ _ h => absurd h Bool.false_ne_true, hU, Or.inr ⟨p.2, List.all_eq_true.mp h p hp⟩⟩

theorem tabC_x {D E : Dat} (h : D.x = E.x) : tabC D = tabC E := by
  funext i; unfold tabC rawV xP; rw [h]

/-- The same list with another comparison `D` of the table `t` (the same centre). -/
noncomputable def Tabs.change (T : Tabs n) (t : Fin n) (D : Dat) (hu : ∀ i : Fin 25, unitOk D i = true) : Tabs n :=
  ⟨Function.update T.D t D, T.r, fun s i => by
    by_cases h : s = t
    · subst h; rw [Function.update_self]; exact hu i
    · rw [Function.update_of_ne h]; exact T.unit s i⟩

theorem change_x {D : Dat} {hu : ∀ i : Fin 25, unitOk D i = true} (hD : D.x = (T.D t).x) (s : Fin n) : ((T.change t D hu).D s).x = (T.D s).x := by
  unfold Tabs.change
  by_cases h : s = t
  · subst h; simp only [Function.update_self]; exact hD
  · simp only [Function.update_of_ne h]

theorem change_X {D : Dat} {hu : ∀ i : Fin 25, unitOk D i = true} (hD : D.x = (T.D t).x) : (T.change t D hu).X = T.X := by
  funext s; exact tabC_x (change_x hD s)

theorem change_self {D : Dat} {hu : ∀ i : Fin 25, unitOk D i = true} : (T.change t D hu).D t = D := Function.update_self ..

/-- `copy_tab` for a start region from the comparison `D`. -/
theorem copy_tabD {D : Dat} (hu : ∀ i : Fin 25, unitOk D i = true) (hD : D.x = (T.D t).x) {S : SD} (hx : D.x = S.x) (hs : startK S D.v = true) {s : Fin n} {z : Target.Cert}
    {C Q : ℕ} (h : Target.imageK z (T.D s).x C = true) (hq : nearK (T.r t) (T.r s) S.q (Nat.add S.dn 5) z.e Q = true) : Copy T t S C Q := by
  have a := copy_tab (T := T.change t D hu) (t := t) (S := S) (s := s) (z := z) (C := C) (Q := Q) (by rw [change_self]; exact hx) (by rw [change_self]; exact hs)
    (by rw [change_x hD]; exact h) hq
  intro Y hY hn
  exact a Y hY (by rw [change_X hD]; exact hn)

/-- `goalM_self` for a start region from the comparison `D`. -/
theorem goalM_selfD {D : Dat} (hu : ∀ i : Fin 25, unitOk D i = true) (hD : D.x = (T.D t).x) {S : SD} (hx : D.x = S.x) (hs : startK S D.v = true) {s Q r : ℕ}
    (h : BallAt T t (((r : ℝ) / 100000) ^ 2)) (hk : selfK s Q (Nat.add S.dn 5) r = true) : GoalM T t S.c Q := by
  have a := goalM_self (T := T.change t D hu) (t := t) (S := S) (s := s) (Q := Q) (r := r) (by rw [change_self]; exact hx) (by rw [change_self]; exact hs)
    (by unfold BallAt; rw [change_X hD]; exact h) hk
  intro p cr Y hY hn hb
  exact a p cr Y hY (by rw [change_X hD]; exact hn) hb

/-- **A ball of a table** with any comparison `D` that has the same centre. -/
theorem ballAt_of_leaves (sep : Sep) {D : Dat} {S : SD} {P : PSD.Params} {cols m c : ℕ} {R2 : ℝ} (K : TabOk D P cols S.g m c R2 (fun _ => 5700) (fun _ => 20000))
    (hD : D.x = (T.D t).x) (hx : D.x = S.x) (hla : D.la = S.lam + 1100) (hp : D.W.kap = S.pen) (hs : startK S D.v = true) (hR : ((S.rn : ℝ) / 100000) ^ 2 ≤ R2)
    {cov : CovData} {lo hi : ℕ} {Ls : List Lf} (hc : covDataK cov (lanes lo) (lanes hi) = true)
    (hr : rootK S.lo S.hi lo hi = true) (hk : linkK S.lo S.hi cov.leaves Ls = true) (hl : ∀ L ∈ Ls, AccM T t S L) : BallAt T t (((S.rn : ℝ) / 100000) ^ 2) := by
  intro p cr Y hY hm hn
  have e0 : T.X t = tabC D := (tabC_x hD).symm
  rw [e0] at hm
  obtain ⟨Q, l, I⟩ := start' sep K hx hla hp hs hR hY hm
  have hn' : Glue.Near T.X T.R t (Q ∘ Y) := fun s σ O => by
    have a := hn s σ (Q.trans O)
    have e : (Q.trans O) ∘ Y ∘ σ = O ∘ (Q ∘ Y) ∘ σ := rfl
    rw [e] at a
    rw [e0] at a ⊢
    exact (sub_le_sub_right l _).trans a
  obtain ⟨L, hL, H⟩ := leaf_of_start I hc hr hk
  obtain ⟨R, G, U, hR, hG, hU, h⟩ := hl L hL
  have hU' : ∀ C q, U C q = true → Pwr (tbl S).c (tbl S).q C q (Q ∘ Y) := fun C q h => hU C q h (Q ∘ Y) I.min.1.2 hn'
  rcases h with h | ⟨v, h⟩
  · obtain ⟨C, Qr, c1, c2⟩ := leafN_sound I.st hR I.tab I.ball H hU' h
    exact Glue.congruent_iso Q (hG C Qr c1 p cr (Q ∘ Y) I.min hn' c2)
  · obtain ⟨C, Qr, c1, c2⟩ := leaf_sound I.st hR I.tab I.ball H h
    exact (endV_sound I.st hR I.tab I.ball c2 H hU' c1).elim
end T25.Start
#print axioms T25.Start.ballAt_of_leaves
#print axioms T25.Start.goalM_self
#print axioms T25.Start.copy_tabD
#print axioms T25.Start.goalM_selfD
