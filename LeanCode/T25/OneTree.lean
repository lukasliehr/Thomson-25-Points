import T25.OneTabCov

/-! # Search trees with long and short edges

`Cw` is a subdivision of a box as in `CovKer`, with a third kind of node: one edge is long (above `con%`) or it is not. The leaves are given boxes
(pieces, or nodes of the tree with a theorem of their own): the box of the leaf is equal to the given one (`eq`), or it lies in it after an automorphism (`lf`).
`nearAt_of_tree`: if all given boxes lead to a table, so does the box of the root. -/
noncomputable section
namespace T25.Tab
open Finset T25.One T25.One.K T25.Cov T25.Cov.K CaseGeometry

inductive Cw where
  | eq (p : Nat)
  | lf (p a : Nat)
  | nd (k m : Nat) (x y : Cw)
  | ls (k : Nat) (x y : Cw)

noncomputable def cwK (R : RW) (P : List Pc) (M : List Au) (D : List Nat) : Cw → Nat → Bool
  | .eq p, c => Nat.blt p (List.length P) && Nat.beq (List.getD P p ⟨0, []⟩).st c
  | .lf p a, c => (Nat.blt p (List.length P) && Nat.blt a (List.length M)) && (pcK (List.getD P p ⟨0, []⟩) && lfK (List.getD P p ⟨0, []⟩) (List.getD M a ⟨0, 0⟩) D c)
  | .nd k m a b, c => (Nat.blt k 69 && (Nat.blt (loS (sta c k)) m && Nat.blt m (hiS (sta c k)))) &&
      (cwK R P M D a (put c k (Nat.add (loS (sta c k)) (Nat.mul 64 m))) && cwK R P M D b (put c k (Nat.add m (Nat.mul 64 (hiS (sta c k))))))
  | .ls k a b, c => (Nat.blt k 69 && (Nat.blt (loS (sta c k)) 20 && Nat.blt 21 (hiS (sta c k)))) &&
      (cwK R P M D a (put c k (Nat.add (loS (sta c k)) 1280)) && cwK R P M D b (put c k (shS (sta c k))))

/-- The long part of an interval. -/
theorem cell_lgS {s : ℕ} {Y : Config} {y z : Label} (c : Cell s Y y z) (h : con% < chord Y y z) : Cell (loS s + 1280) Y y z := by
  have b : loS s < 64 := Nat.mod_lt _ (by norm_num)
  have e1 : loS (loS s + 1280) = loS s := by show (s % 64 + 1280) % 64 = s % 64; omega
  have e2 : hiS (loS s + 1280) = 20 := by show (s % 64 + 1280) / 64 = 20; omega
  rcases c with ⟨a, _⟩ | ⟨_, b, l, _⟩
  · exact absurd h (not_lt.mpr a)
  · unfold Cell
    rw [e1, e2]
    exact .inr ⟨h, b, l, fun g => absurd g (by norm_num)⟩

theorem cw_sound {r : ℕ} {R : RW} (ok : Ok r R) {P : List Pc} {M : List Au} {N : List ℕ} (hM : ∀ m ∈ M, auK R m = true) {Y : Config} {σ : Equiv.Perm Label} :
    ∀ (T : Cw) (c : ℕ), cwK R P M N T c = true → Cells R c Y σ → Inv N c →
      ∃ p ∈ P, ∃ g : Equiv.Perm Label, (∀ i j : Label, ad R (g i) (g j) = ad R i j) ∧ Cells R p.st Y (g.trans σ) := by
  intro T
  induction T with
  | eq p =>
    intro c h H _
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    have h1 : p < P.length := Nat.blt_eq.mp h1
    rw [List.getD_eq_getElem _ _ h1] at h2
    exact ⟨P[p], List.getElem_mem h1, Equiv.refl _, fun _ _ => rfl, (Nat.eq_of_beq_eq_true h2).symm ▸ H⟩
  | lf p a =>
    intro c h H inv
    obtain ⟨h1, h4⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h1
    have h1 : p < P.length := Nat.blt_eq.mp h1
    have h3 : a < M.length := Nat.blt_eq.mp h3
    rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h3] at h4
    obtain ⟨h4, h5⟩ := Bool.and_eq_true_iff.mp h4
    obtain ⟨g, ga, gc⟩ := au_sound ok (hM _ (List.getElem_mem h3))
    exact ⟨P[p], List.getElem_mem h1, g, ga, gc h4 h5 inv H⟩
  | nd k m a b ia ib =>
    intro c h H inv
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h2
    obtain ⟨h1, h4⟩ := Bool.and_eq_true_iff.mp h1
    obtain ⟨h4, h5⟩ := Bool.and_eq_true_iff.mp h4
    have h4 := Nat.blt_eq.mp h4
    have h5 := Nat.blt_eq.mp h5
    obtain ⟨l1, l2, e1, e2, e3, e4⟩ := halves (sta_lt c k) h4 h5
    rcases split_cells (Nat.blt_eq.mp h1) h4 h5 (inv k (Nat.blt_eq.mp h1)).1.2 H with H | H
    · exact ia _ h2 H (inv.put l1 (e1.trans_lt (h4.trans_eq e2.symm)) e1.ge (e2.le.trans h5.le))
    · exact ib _ h3 H (inv.put l2 (e3.trans_lt (h5.trans_eq e4.symm)) (h4.le.trans e3.ge) e4.le)
  | ls k a b ia ib =>
    intro c h H inv
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h2, h3⟩ := Bool.and_eq_true_iff.mp h2
    obtain ⟨h1, h4⟩ := Bool.and_eq_true_iff.mp h1
    obtain ⟨h4, h5⟩ := Bool.and_eq_true_iff.mp h4
    have hk := Nat.blt_eq.mp h1
    have h4 : loS (sta c k) < 20 := Nat.blt_eq.mp h4
    have h5 : 21 < hiS (sta c k) := Nat.blt_eq.mp h5
    rcases le_or_gt (chord Y (σ (lb27 (R.es.getD k e00).y)) (σ (lb27 (R.es.getD k e00).z))) (con% : ℝ) with q | q
    · obtain ⟨-, l2, -, -, e3, e4⟩ := halves (sta_lt c k) (h4.trans (by norm_num : 20 < 21)) h5
      exact ib _ h3 (put_cells l2 H (cell_shS (H k hk) q)) (inv.put l2 (e3.trans_lt (h5.trans_eq e4.symm)) ((h4.trans (by norm_num : 20 < 21)).le.trans e3.ge) e4.le)
    · obtain ⟨l1, -, e1, e2, -, -⟩ := halves (sta_lt c k) h4 ((by norm_num : 20 < 21).trans h5)
      exact ia _ h2 (put_cells l1 H (cell_lgS (H k hk) q)) (inv.put l1 (e1.trans_lt (h4.trans_eq e2.symm)) e1.ge (e2.le.trans ((by norm_num : 20 < 21).trans h5).le))

/-- A box with a subdivision into boxes that lead to tables. -/
theorem nearAt_of_tree {TT : List K.Tb} {r : ℕ} {R : RW} (ok : Ok r R) {P : List Pc} {M : List Au} (hM : ∀ m ∈ M, auK R m = true) {N : List ℕ} {T : Cw} {c : ℕ}
    (hS : (bvK N c && cwK R P M N T c) = true) (X : ∀ p ∈ P, NearAt TT R p.st) : NearAt TT R c := by
  intro Y hY A σ f cc
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hS
  obtain ⟨p, hp, g, ga, gc⟩ := cw_sound (Y := Y) (σ := σ) ok hM T c h2 cc (box_inv h1)
  exact X p hp _ hY A (g.trans σ) (fun i j => by rw [Equiv.trans_apply, Equiv.trans_apply, f, ga]) gc

/-- The box without any restriction. -/
theorem valley_of_full {TT : List K.Tb} {r : ℕ} {R : RW} (ok : Ok r R) {c : ℕ} (h : fullK c = true) (X : NearAt TT R c) : Valley TT r :=
  valley_of_starts (Starts.full ok h) fun _ e => List.mem_singleton.mp e ▸ X
end T25.Tab
#print axioms T25.Tab.nearAt_of_tree
#print axioms T25.Tab.valley_of_full
