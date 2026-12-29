import T25.ShellLeaf
import T25.ShellLeafPK
import T25.CpLinP

/-! Shells with leaves and pairs of copies. -/

namespace T25.Start
open Finset CAP T25.Pd T25.Ref T25.Ref.Cert
open scoped RealInnerProductSpace
variable {n : ℕ} {T : Tabs n} {t : Fin n}
open T25.Ref.Cell T25.Ref.Cell.K

/-- **A shell with leaves.** The comparison `D` on the shell has the same centre as the table of the list; `s`, `l` are the numbers of the additional polynomial, `S` those
of the start region. -/
theorem shell_of_leavesP (sep : Sep) {D : Dat} {S : SD} {E : Xt} {P : PSD.Params} {cols m K : ℕ} {R2 : ℝ} {s : Sh} {l : Lin} {Pa : List Start.Pa}
    (H : TabX D E P cols S.g m K R2 (fun _ => 5700) (fun _ => 20000)) (h : shellPP D E K S.rn s l Pa = true) (hR : (l.b : ℝ) / 2 ^ 20 ≤ R2)
    (hD : D.x = (T.D t).x) (hx : D.x = S.x) (hla : D.la = S.lam + 1100) (hp : D.W.kap = S.pen) (hs : startK S D.v = true)
    (hI : ∀ p ∈ l.I, CopyC T t s.c s.q p.C p.Q) (hW : ∀ p ∈ l.W, (∀ k ∈ p.L, CopyC T t s.c s.q k.C k.Q) ∧ ∀ k ∈ p.L', CopyC T t s.c s.q k.C k.Q)
    (hP : ∀ p ∈ Pa, (∀ k ∈ p.L, CopyC T t s.c s.q k.C k.Q) ∧ ∀ k ∈ p.L', CopyC T t s.c s.q k.C k.Q)
    (inner : StepA T t ((l.a : ℝ) / 2 ^ 20))
    {cov : CovData} {lo hi : ℕ} {Ls : List Lf} (hc : covDataK cov (lanes lo) (lanes hi) = true)
    (hr : rootK S.lo S.hi lo hi = true) (hk : linkK S.lo S.hi cov.leaves Ls = true) (hl : ∀ L ∈ Ls, AccM T t S L) : StepA T t ((l.b : ℝ) / 2 ^ 20) := by
  intro p cr Y hY hm hn
  have b1 := bt h
  have b2 := bt b1.1
  have b3 := bt b1.2
  have b4 := bt b3.2
  have hu := H.unit
  have e0 : T.X t = tabC D := (tabC_x hD).symm
  change mass (Y - T.X t) ≤ _ at hm
  rw [e0] at hm
  have near' : ∀ Q : V ≃ₗᵢ[ℝ] V, mass (Q ∘ Y - tabC D) ≤ mass (Y - tabC D) → Glue.Near T.X T.R t (Q ∘ Y) := fun Q lq s σ O => by
    have a := hn s σ (Q.trans O)
    have e : (Q.trans O) ∘ Y ∘ σ = O ∘ (Q ∘ Y) ∘ σ := rfl
    rw [e] at a
    rw [e0] at a ⊢
    exact (sub_le_sub_right lq _).trans a
  by_contra cg
  obtain ⟨Q, G, lq, nr⟩ := H.nearG hY.1.2 (stationary_of_minimizes hY) (hm.trans hR) fun i j hij => ⟨by
      have := sep Y hY i j hij.ne; norm_num at this ⊢; exact this.le, by
      have := norm_sub_le (Y i) (Y j)
      rw [hY.1.2, hY.1.2] at this; unfold chord; norm_num at this ⊢; exact this⟩
  have hQ := Glue.minimizes_iso hY Q
  have hn' := near' Q lq
  have far : (l.a : ℝ) / 2 ^ 20 ≤ mass (Q ∘ Y - tabC D) := by
    by_contra far
    have k := (not_le.mp far).le
    rw [← e0] at k
    exact cg (Glue.congruent_iso Q (inner p cr (Q ∘ Y) hQ k hn'))
  have hmQ := lq.trans hm
  have dn1 : ((s.dn : ℕ) : ℝ) ≤ (262139 : ℕ) := Nat.cast_le.mpr (nb b2.2)
  have cen := (cen_sum hu b2.1).trans (pow_le_pow_left₀ (by positivity) (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast at dn1; norm_num; linarith : ((s.dn : ℝ) + 5) / 2 ^ 34 ≤ 1 / 2 ^ 16) 2)
  have hh : mass (Q ∘ Y - T.X t) ≤ 1 / 2 := by rw [e0]; exact hmQ.trans (hR.trans H.r2)
  have ex := linXP_sound b4.1 cen (fun p hp => hI p hp (Q ∘ Y) hQ.1.2 hh hn')
    (fun p hp => ⟨fun k hk => (hW p hp).1 k hk (Q ∘ Y) hQ.1.2 hh hn', fun k hk => (hW p hp).2 k hk (Q ∘ Y) hQ.1.2 hh hn'⟩)
    (fun p hp => ⟨fun k hk => (hP p hp).1 k hk (Q ∘ Y) hQ.1.2 hh hn', fun k hk => (hP p hp).2 k hk (Q ∘ Y) hQ.1.2 hh hn'⟩) far hmQ
  have b5 := bt b4.2
  have cC : ((conS D K : ℕ) : ℝ) ≤ (s.C : ℕ) := Nat.cast_le.mpr (nb b3.1)
  have g1 := nb b5.1
  have g1 : (wiH l.W + paH Pa) * 1048576 + s.C * 67108864 ≤ l.T * l.a * l.b := g1
  have g1 : (((wiH l.W : ℕ) : ℝ) + ((paH Pa : ℕ) : ℝ)) * 1048576 + s.C * 67108864 ≤ (l.T : ℝ) * l.a * l.b := by exact_mod_cast g1
  have g2 := nb b5.2
  have g2 : l.b * 10000000000 ≤ S.rn * S.rn * 1048576 := g2
  have g2 : (l.b : ℝ) * 10000000000 ≤ (S.rn : ℝ) * S.rn * 1048576 := by exact_mod_cast g2
  have hb : (l.b : ℝ) / 2 ^ 20 ≤ ((S.rn : ℝ) / 100000) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
  have pay : extra E (Q ∘ Y - tabC D) + pairSum (fun i j => ((CAP.slot 34 K (cls D i j) : ℕ) : ℝ) / 2 ^ 34) ≤ 0 := by
    rw [conS_eq]
    have v4 := div_le_div_of_nonneg_right cC (by positivity : (0 : ℝ) ≤ 2 ^ 34)
    have g3 := div_le_div_of_nonneg_right g1 (by positivity : (0 : ℝ) ≤ 2 ^ 60)
    have e : ((((wiH l.W : ℕ) : ℝ) + ((paH Pa : ℕ) : ℝ)) * 1048576 + s.C * 67108864) / 2 ^ 60 = ((wiH l.W : ℕ) : ℝ) / 2 ^ 40 + ((paH Pa : ℕ) : ℝ) / 2 ^ 40 + (s.C : ℝ) / 2 ^ 34 := by ring
    rw [e] at g3
    linarith
  obtain ⟨Q', l', I⟩ := startA sep hu hx hla hp hs hY (hm.trans hb) ⟨Q, G, lq, by linarith⟩
  have hn2 := near' Q' l'
  obtain ⟨L, hL, HL⟩ := leaf_of_start I hc hr hk
  obtain ⟨R, G', U, hRg, hG, hU, h⟩ := hl L hL
  have hU' : ∀ C q, U C q = true → Pwr (tbl S).c (tbl S).q C q (Q' ∘ Y) := fun C q h => hU C q h (Q' ∘ Y) I.min.1.2 hn2
  rcases h with h | ⟨v, h⟩
  · obtain ⟨C, Qr, c1, c2⟩ := leafN_sound I.st hRg I.tab I.ball HL hU' h
    exact cg (Glue.congruent_iso Q' (hG C Qr c1 p cr (Q' ∘ Y) I.min hn2 c2))
  · obtain ⟨C, Qr, c1, c2⟩ := leaf_sound I.st hRg I.tab I.ball HL h
    exact (endV_sound I.st hRg I.tab I.ball c2 HL hU' c1).elim

end T25.Start
#print axioms T25.Start.shell_of_leavesP
