import T25.BallLeavesK
import T25.BallStart
import T25.CellLeaf
import T25.CellCov
import T25.CellTargetSound
import T25.EndTab

/-! # The ball of a table from its leaves, for any list of tables

`Tabs n` is a list of tables with their radii (unit `10 ^ (-5)`). `ball_of_leaves` shows `Glue.Step` for one table: a minimizer in its ball is a copy of the
critical configuration or lies in the ball of an earlier table. The hypotheses are the first comparison (`TabOk`), the start (`startK`), the cover of
the box of the soft directions, and the leaves (`Acc`) with their regions. A leaf ends in a ball (`C`, `Q`) that has a goal (`Goal`): it lies in the ball of an
earlier table (`goal_tab`), in the end ball (`goal_end`); or its last step is a contradiction. -/

namespace T25.Start
open Finset CAP T25.Ref T25.Ref.Cert T25.Ref.Cell T25.Ref.Cell.K

/-- The tables of the ball part, with the radii of their balls, unit `10 ^ (-5)`. -/
structure Tabs (n : ℕ) where
  D : Fin n → Dat
  r : Fin n → ℕ
  unit : ∀ t, ∀ i : Fin 25, unitOk (D t) i = true
/-- The table `t`. -/
noncomputable def Tabs.X {n : ℕ} (T : Tabs n) (t : Fin n) : Config := tabC (T.D t)
/-- The square of the radius of the ball `t`. -/
noncomputable def Tabs.R {n : ℕ} (T : Tabs n) (t : Fin n) : ℝ := ((T.r t : ℝ) / 100000) ^ 2

/-- The last ball of a leaf of the table `t` has a goal. -/
def Goal {n : ℕ} (T : Tabs n) (t : Fin n) (C Q : ℕ) : Prop := ∀ p, Critical p → ∀ Y, minimizes Y → InB C Q Y →
  Congruent Y (conf p) ∨ ∃ s, s < t ∧ Glue.Phys (T.X s) (T.R s) Y

variable {n : ℕ} {T : Tabs n} {t : Fin n}

theorem inB_mono {C q q' : ℕ} {Y : Config} (h : InB C q Y) (l : q ≤ q') : InB C q' Y :=
  le_trans h (div_le_div_of_nonneg_right (by exact_mod_cast l) (by positivity))
theorem Goal.mono {C Q Q' : ℕ} (h : Goal T t C Q') (l : Q ≤ Q') : Goal T t C Q := fun p cr Y hY hb => h p cr Y hY (inB_mono hb l)

/-- The goal of a ball inside the ball of an earlier table. -/
theorem goal_tab {s : Fin n} (hs : s < t) {z : Target.Cert} {C Q : ℕ} (h : Target.imageK z (T.D s).x C = true) (hr : Target.radiusK z Q (T.r s) = true) :
    Goal T t C Q := fun _ _ _ _ hb => Or.inr ⟨s, hs, Target.target_any (T.unit s) h hr hb⟩

/-- The goal of a ball inside the end ball: `E` is the table of the end ball, `r` its radius as for the other tables. -/
theorem goal_end {E : Dat} (hu : ∀ i : Fin 25, unitOk E i = true) {r : ℕ}
    (he : ∀ p, Critical p → ∀ Y, minimizes Y → mass (Y - tabC E) ≤ ((r : ℝ) / 100000) ^ 2 → Congruent Y (conf p)) {z : Target.Cert} {C Q : ℕ}
    (h : Target.imageK z E.x C = true) (hr : Target.radiusK z Q r = true) : Goal T t C Q := fun p cr Y hY hb => by
  obtain ⟨σ, O, l⟩ := Target.target_any hu h hr hb
  exact Or.inl (congruent_perm σ (Glue.congruent_iso O (he p cr _ (Glue.minimizes_iso (minimizes_perm hY σ) O) l)))

/-- **A checked leaf** of the table `t`. -/
def Acc (T : Tabs n) (t : Fin n) (S : SD) (L : Lf) : Prop :=
  ∃ (R : ℕ → Rg) (G : ℕ → ℕ → Bool), (∀ r, RegSound (R r)) ∧ (∀ C Q, G C Q = true → Goal T t C Q) ∧ leaf (envOf (rows S)) (tbl S) R G L = true

/-- The test of the last ball by a list of balls with goals. -/
theorem goal_any {tg : List (ℕ × ℕ)} (h : ∀ x ∈ tg, Goal T t x.1 x.2) (C Q : ℕ) (g : (tg.any fun p => Nat.beq C p.1 && Nat.ble Q p.2) = true) : Goal T t C Q := by
  obtain ⟨p, hp, e⟩ := List.any_eq_true.mp g
  have e := bt e
  rw [Nat.eq_of_beq_eq_true e.1]
  exact (h p hp).mono (nb e.2)

/-- The list of the leaves of a module. -/
theorem acc_group {S : SD} {B : Tbl} {ss : List ℕ} {R : ℕ → Rg} {G : ℕ → ℕ → Bool} {Ls : List Lf} (h : envK ss (fun E => Ls.all (leaf E B R G)) = true)
    (eT : B = tbl S) (es : ss = rows S) (hR : ∀ r, RegSound (R r)) (hG : ∀ C Q, G C Q = true → Goal T t C Q) : ∀ L ∈ Ls, Acc T t S L := fun L hL => by
  rw [envK_eq, eT, es] at h
  exact ⟨R, G, hR, hG, List.all_eq_true.mp h L hL⟩

/-- **The ball of a table.** -/
theorem ball_of_leaves (sep : Sep) {S : SD} {P : PSD.Params} {cols m c : ℕ} {R2 : ℝ} (K : TabOk (T.D t) P cols S.g m c R2 (fun _ => 5700) (fun _ => 20000))
    (hx : (T.D t).x = S.x) (hla : (T.D t).la = S.lam + 1100) (hp : (T.D t).W.kap = S.pen) (hs : startK S (T.D t).v = true) (hR : ((S.rn : ℝ) / 100000) ^ 2 ≤ R2)
    (hrn : T.r t ≤ S.rn) {cov : CovData} {lo hi : ℕ} {Ls : List Lf} (hc : covDataK cov (lanes lo) (lanes hi) = true)
    (hr : rootK S.lo S.hi lo hi = true) (hk : linkK S.lo S.hi cov.leaves Ls = true) (hl : ∀ L ∈ Ls, Acc T t S L) : Glue.Step T.X T.R t := by
  intro p cr Y hY hm
  have hm' : mass (Y - tabC (T.D t)) ≤ ((S.rn : ℝ) / 100000) ^ 2 := hm.trans (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr hrn) (by positivity)) 2)
  obtain ⟨Q, I⟩ := start sep K hx hla hp hs hR hY hm'
  let s3 : Fin 3 → ℕ := ![S.r0.s, S.r1.s, S.r2.s]
  have b0 := I.slab 0 S.r0.s rfl
  have b1 := I.slab 1 S.r1.s rfl
  have b2 := I.slab 2 S.r2.s rfl
  have g0 := I.slab 3 S.g0 rfl
  have g1 := I.slab 4 S.g1 rfl
  have g2 := I.slab 5 S.g2 rfl
  have r1 := bt (bt hr).1
  have r2 := bt (bt hr).2
  have up : ∀ {s a b a' b' : ℕ}, InS s a b (Q ∘ Y) → a' ≤ a → b ≤ b' → InS s a' b' (Q ∘ Y) := fun h l1 l2 => by
    have l1 : ((_ : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr l1
    have l2 : ((_ : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr l2
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have b0 := up b0 (nb r1.1) (nb r2.1)
  have b1 := up b1 (nb (bt r1.2).1) (nb (bt r2.2).1)
  have b2 := up b2 (nb (bt r1.2).2) (nb (bt r2.2).2)
  have box : Cell.K.InBox (lanes lo) (lanes hi) fun i => 2 ^ 20 * ∑ r ∈ range 75, (kz (s3 i) r : ℝ) * yc (Q ∘ Y) r := fun i => by
    fin_cases i
    · exact ⟨by have := b0.1; change ((slot 48 lo 0 : ℕ) : ℝ) ≤ 2 ^ 20 * ∑ r ∈ range 75, (kz S.r0.s r : ℝ) * yc (Q ∘ Y) r + 2 ^ 47; linarith,
        by have := b0.2; change 2 ^ 20 * ∑ r ∈ range 75, (kz S.r0.s r : ℝ) * yc (Q ∘ Y) r + 2 ^ 47 ≤ ((slot 48 hi 0 : ℕ) : ℝ); linarith⟩
    · exact ⟨by have := b1.1; change ((slot 48 lo 1 : ℕ) : ℝ) ≤ 2 ^ 20 * ∑ r ∈ range 75, (kz S.r1.s r : ℝ) * yc (Q ∘ Y) r + 2 ^ 47; linarith,
        by have := b1.2; change 2 ^ 20 * ∑ r ∈ range 75, (kz S.r1.s r : ℝ) * yc (Q ∘ Y) r + 2 ^ 47 ≤ ((slot 48 hi 1 : ℕ) : ℝ); linarith⟩
    · exact ⟨by have := b2.1; change ((slot 48 lo 2 : ℕ) : ℝ) ≤ 2 ^ 20 * ∑ r ∈ range 75, (kz S.r2.s r : ℝ) * yc (Q ∘ Y) r + 2 ^ 47; linarith,
        by have := b2.2; change 2 ^ 20 * ∑ r ∈ range 75, (kz S.r2.s r : ℝ) * yc (Q ∘ Y) r + 2 ^ 47 ≤ ((slot 48 hi 2 : ℕ) : ℝ); linarith⟩
  obtain ⟨q, hq, hb⟩ := covData_sound cov hc box
  have k := bt (List.all_eq_true.mp hk q hq)
  obtain ⟨L, hL, e⟩ := List.any_eq_true.mp k.2
  have e1 := Nat.eq_of_beq_eq_true (bt e).1
  have e2 := Nat.eq_of_beq_eq_true (bt e).2
  have k1 := bt (bt k.1).1
  have k2 := bt (bt k.1).2
  obtain ⟨R, G, hR, hG, h⟩ := hl L hL
  have hb0 := hb 0
  have hb1 := hb 1
  have hb2 := hb 2
  have H : ∀ k s, (rows S)[k]? = some s → InS s (slot 48 L.lo k) (slot 48 L.hi k) (Q ∘ Y) := by
    intro k s hk
    rw [e1, e2]
    rcases k with _ | _ | _ | _ | _ | _ | k
    · cases hk
      exact ⟨by have : ((slot 48 q.1 0 : ℕ) : ℝ) ≤ 2 ^ 20 * ∑ r ∈ range 75, (kz S.r0.s r : ℝ) * yc (Q ∘ Y) r + 2 ^ 47 := hb0.1
                linarith,
        by have : 2 ^ 20 * ∑ r ∈ range 75, (kz S.r0.s r : ℝ) * yc (Q ∘ Y) r + 2 ^ 47 ≤ ((slot 48 q.2 0 : ℕ) : ℝ) := hb0.2
           linarith⟩
    · cases hk
      exact ⟨by have : ((slot 48 q.1 1 : ℕ) : ℝ) ≤ 2 ^ 20 * ∑ r ∈ range 75, (kz S.r1.s r : ℝ) * yc (Q ∘ Y) r + 2 ^ 47 := hb1.1
                linarith,
        by have : 2 ^ 20 * ∑ r ∈ range 75, (kz S.r1.s r : ℝ) * yc (Q ∘ Y) r + 2 ^ 47 ≤ ((slot 48 q.2 1 : ℕ) : ℝ) := hb1.2
           linarith⟩
    · cases hk
      exact ⟨by have : ((slot 48 q.1 2 : ℕ) : ℝ) ≤ 2 ^ 20 * ∑ r ∈ range 75, (kz S.r2.s r : ℝ) * yc (Q ∘ Y) r + 2 ^ 47 := hb2.1
                linarith,
        by have : 2 ^ 20 * ∑ r ∈ range 75, (kz S.r2.s r : ℝ) * yc (Q ∘ Y) r + 2 ^ 47 ≤ ((slot 48 q.2 2 : ℕ) : ℝ) := hb2.2
           linarith⟩
    · cases hk; exact up g0 (nb k1.1) (nb k2.1)
    · cases hk; exact up g1 (nb (bt k1.2).1) (nb (bt k2.2).1)
    · cases hk; exact up g2 (nb (bt k1.2).2) (nb (bt k2.2).2)
    · simp [rows] at hk
  obtain ⟨C, Qr, c1, c2⟩ := leaf_sound I.st hR I.tab I.ball H h
  rcases hG C Qr c1 p cr (Q ∘ Y) I.min c2 with h | ⟨s, hs, τ, Q', m'⟩
  · exact Or.inl (Glue.congruent_iso Q h)
  · exact Or.inr ⟨s, hs, τ, Q.trans Q', by simpa [Function.comp_def] using m'⟩

/-- **The main theorem from the parts**: the known statements, the hulls, the way of every remaining hull into the balls of the tables, the balls. -/
theorem thomson25_of_tabs (T : Tabs n) {FL : List ℕ} (known : Known) (hulls : Known → SHull FL)
    (near : Known → ∀ r ∈ FL, SNear (Glue.Balls T.X T.R) r) (ball : Sep → ∀ t, Glue.Step T.X T.R t) : Thm25 :=
  thomson25_of (Dom := Glue.Balls T.X T.R) (FL := FL) ⟨known, hulls, near, Glue.ends (ball fun Y hY i j h => by
    have := (known.s07 Y hY).2 i j h; norm_num at this ⊢; exact this)⟩
end T25.Start
#print axioms T25.Start.ball_of_leaves
#print axioms T25.Start.thomson25_of_tabs
