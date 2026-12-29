import T25.LaneJoin
import T25.LaneLoopOk
/-! The iteration of the program with flat pools (`It.io` of `step`) is a step for the loop. -/
namespace T25.Lane
open T25.Hull27 T25.Hull27.Atlas Finset
variable {T : Atlas} {s : ℕ → Label → ℕ} {bud : ℕ → ℕ} {φ : ℕ → Label} {n k : ℕ} {w : PL} {σ : Label → ℕ} {C0 : Gen.Cls} {W : GenW.Cls} {v0 : Label}

theorem fl_q' (s : PL) : ∀ i, 1 ≤ i → i ≤ 25 → s.fl.pl.q i = s.q i
  | 0, h, _ => absurd h (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | 6, _, _ => rfl
  | 7, _, _ => rfl
  | 8, _, _ => rfl
  | 9, _, _ => rfl
  | 10, _, _ => rfl
  | 11, _, _ => rfl
  | 12, _, _ => rfl
  | 13, _, _ => rfl
  | 14, _, _ => rfl
  | 15, _, _ => rfl
  | 16, _, _ => rfl
  | 17, _, _ => rfl
  | 18, _, _ => rfl
  | 19, _, _ => rfl
  | 20, _, _ => rfl
  | 21, _, _ => rfl
  | 22, _, _ => rfl
  | 23, _, _ => rfl
  | 24, _, _ => rfl
  | 25, _, _ => rfl
  | _ + 26, _, h => absurd h (by omega)
theorem fl_t' (s : PL) : ∀ i, 1 ≤ i → i ≤ 25 → s.fl.pl.t i = s.t i
  | 0, h, _ => absurd h (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | 6, _, _ => rfl
  | 7, _, _ => rfl
  | 8, _, _ => rfl
  | 9, _, _ => rfl
  | 10, _, _ => rfl
  | 11, _, _ => rfl
  | 12, _, _ => rfl
  | 13, _, _ => rfl
  | 14, _, _ => rfl
  | 15, _, _ => rfl
  | 16, _, _ => rfl
  | 17, _, _ => rfl
  | 18, _, _ => rfl
  | 19, _, _ => rfl
  | 20, _, _ => rfl
  | 21, _, _ => rfl
  | 22, _, _ => rfl
  | 23, _, _ => rfl
  | 24, _, _ => rfl
  | 25, _, _ => rfl
  | _ + 26, _, h => absurd h (by omega)
theorem gl_q' (s : FF) : ∀ i, 1 ≤ i → i ≤ 25 → s.gl.ff.q i = s.q i
  | 0, h, _ => absurd h (by decide)
  | 1, _, _ => rfl
  | 2, _, _ => rfl
  | 3, _, _ => rfl
  | 4, _, _ => rfl
  | 5, _, _ => rfl
  | 6, _, _ => rfl
  | 7, _, _ => rfl
  | 8, _, _ => rfl
  | 9, _, _ => rfl
  | 10, _, _ => rfl
  | 11, _, _ => rfl
  | 12, _, _ => rfl
  | 13, _, _ => rfl
  | 14, _, _ => rfl
  | 15, _, _ => rfl
  | 16, _, _ => rfl
  | 17, _, _ => rfl
  | 18, _, _ => rfl
  | 19, _, _ => rfl
  | 20, _, _ => rfl
  | 21, _, _ => rfl
  | 22, _, _ => rfl
  | 23, _, _ => rfl
  | 24, _, _ => rfl
  | 25, _, _ => rfl
  | _ + 26, _, h => absurd h (by omega)
theorem cov_fl (w : PL) : cov w.fl.pl = cov w := by
  funext x y
  refine propext ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩
  · have := h.2; rwa [fl_q' w x h.1.1 h.1.2] at this
  · rw [fl_q' w x h.1.1 h.1.2]; exact h.2
theorem opn_fl (w : PL) : opn w.fl.pl = opn w := by funext x y; unfold opn; rw [cov_fl]
theorem nbd_fl (w : PL) (n x : ℕ) : nbd w.fl.pl n x = nbd w n x := by unfold nbd; simp only [cov_fl]
theorem Fit.fl (F : Fit T s bud φ n w) : Fit T s bud φ n w.fl.pl where
  n8 := F.n8
  n25 := F.n25
  u := F.u
  inj := F.inj
  dom := by rw [cov_fl]; exact F.dom
  tr := fun x y h => by rw [cov_fl, fl_t' w y h.1 h.2]; exact F.tr x y h
  edge := by rw [cov_fl]; exact F.edge
  face := by rw [cov_fl]; exact F.face
  touch := by rw [cov_fl]; exact F.touch
  o1 := by rw [opn_fl]; exact F.o1
  o2 := by rw [opn_fl]; exact F.o2
  o3 := by rw [opn_fl]; exact F.o3
  l2 := F.l2
  l1 := F.l1
  l0 := F.l0
  kn := fun x h x1 => by rw [nbd_fl]; exact F.kn x h x1
  kz := F.kz
  qq := F.qq
  qt := F.qt
  p := F.p
  bf := F.bf
  bs := F.bs
  r1 := F.r1
  ro := F.ro
  r8 := F.r8
  l21 := F.l21
theorem Cho.fl {a b c : ℕ} (H : Cho T φ n w a b c) : Cho T φ n w.fl.pl a b c where
  wa := H.wa
  wb := H.wb
  wx := H.wx
  op := by rw [opn_fl]; exact H.op
  na := fun y => by rw [nbd_fl]; exact H.na y
  nb := fun y => by rw [nbd_fl]; exact H.nb y
  c25 := H.c25
  third := H.third
  o3 := by rw [nbd_fl, nbd_fl]; exact H.o3
theorem loc_liv (T : Atlas) (s : ℕ → Label → ℕ) (bud : ℕ → ℕ) (v0 : Label) : Loc (Liv T s bud v0) := fun _ ⟨φ, n, h1, F, h⟩ =>
  ⟨φ, n, h1, F.fl, h.imp (fun h => h) fun ⟨a, b, c, H⟩ => ⟨a, b, c, H.fl⟩⟩
theorem loc_fin (T : Atlas) : LocF (Fin T) := fun w ⟨φ, h1, h2, h3, h4, h5⟩ =>
  ⟨φ, h1, fun x y hx => by rw [gl_q' w x hx.1 hx.2]; exact h2 x y hx, fun x y hx hy => by rw [gl_q' w x hx.1 hx.2]; exact h3 x y hx hy, h4, h5⟩

/-- one iteration of the program: tables `Ct k` for the width `2 ^ k`, distances of the moves from the number `it` of the iteration -/
noncomputable def ioS (Ct : ℕ → Tab) (k O it : Nat) (P Z A : FL) (F : T25.Lane.GL) : Io :=
  It.io O (step O k (Nat.shiftLeft 32 k) (Ct k) (Nat.shiftLeft 32 (Nat.mod it k)) (Nat.shiftLeft 32 (Nat.mod (Nat.add it 3) k)) (Nat.shiftLeft 32 (Nat.mod (Nat.add it 6) k)) P.pl Z.pl A.pl F.ff)
theorem io_ok (X : Gen.Ctx T σ C0) (lone : Gen.Lone T v0) {Ct : ℕ → Tab} {kn km : ℕ} (hk : km ≤ 16) (hC : ∀ k, kn ≤ k → k ≤ km → TabOk k (Ct k) (gOf W)) (K : GenW.Slk T s v0 W)
    (hb : ∀ j < 3, ∑ v, s j v ≤ bud j) {I : Nat → Nat → Nat → FL → FL → FL → T25.Lane.GL → Io} (hI : ∀ k it P Z A F, kn ≤ k → k ≤ km → I k (ones k) it P Z A F = ioS Ct k (ones k) it P Z A F) :
    StepOk (Liv T s bud v0) (Fin T) I kn km := by
  have e : ∀ i, Nat.shiftLeft 32 i = 32 * 2 ^ i := fun i => Nat.shiftLeft_eq 32 i
  refine ⟨fun {k} it {P Z A F} h1 h2 hP hZ hA hF => ?_, fun {k} it {P Z A F} h1 h2 hP hZ hA hF he h => ?_⟩
  · rw [hI k it P Z A F h1 h2]; unfold ioS; rw [e (Nat.mod it k), e (Nat.mod (Nat.add it 3) k), e (Nat.mod (Nat.add it 6) k)]
    obtain ⟨a, b, c, d⟩ := step_wf hP hZ hA hF (Nat.shiftLeft 32 k) (Ct k) (2 ^ Nat.mod it k) (2 ^ Nat.mod (Nat.add it 3) k) (2 ^ Nat.mod (Nat.add it 6) k)
    exact ⟨a.fl, b.fl, c.fl, d.gl⟩
  · rw [hI k it P Z A F h1 h2] at he ⊢; unfold ioS at he ⊢; rw [e (Nat.mod it k), e (Nat.mod (Nat.add it 3) k), e (Nat.mod (Nat.add it 6) k)] at he ⊢
    have q := step_ok X lone (h2.trans hk) (hC k h1 h2) K hb hP hZ hA hF (2 ^ Nat.mod it k) (2 ^ Nat.mod (Nat.add it 3) k) (2 ^ Nat.mod (Nat.add it 6) k) he h
    exact q.imp (Ex.fl (loc_liv T s bud v0)) (Or.imp (Ex.fl (loc_liv T s bud v0)) (Or.imp (Ex.fl (loc_liv T s bud v0)) (ExF.gl (loc_fin T))))
end T25.Lane
