import T25.CpKind
import T25.CsP

/-! **The comparison with a table on a shell**: the conclusion of `TabOk.compare` with the additional polynomial and with a constant for every class of pairs. -/

namespace T25.Ref.Cert
open Finset CAP.PSD
open scoped RealInnerProductSpace

/-- **All checks of a comparison on a shell.** -/
structure TabS (D : Dat) (E : Xs) (P : Params) (cols g n K : ℕ) (R2 : ℝ) (lo hi : ℕ → ℕ) : Prop where
  ok : D.Ok
  pn : P.n = 225
  pw : D.W.w = P.w ∧ D.W.a = P.a
  mix : ∀ i j : Fin 25, i < j → mixS D E i j = true
  one : ∀ i : Fin 25, oneS D E i = true
  psd : check P D.rows cols = true
  unit : ∀ i : Fin 25, unitOk D i = true
  cho : ∀ i j : Fin 25, i < j → chordOk D i j = true
  lt : ∀ i j : Fin 25, i < j → cls D i j < n
  cl : ClassC D g n K R2 lo hi
  win : WinsOk D n hi
  r2 : R2 ≤ 1 / 2
  R2 : R2 * 2 ^ 16 ≤ D.R2

namespace TabS
variable {D : Dat} {E : Xs} {P : Params} {cols g n K : ℕ} {R2 : ℝ} {lo hi : ℕ → ℕ}

theorem norm (H : TabS D E P cols g n K R2 lo hi) (i : Fin 25) : ‖tabC D i‖ = 1 := tab_unit (H.unit i)

/-- **The comparison** of an aligned stationary configuration with the table. -/
theorem compare (H : TabS D E P cols g n K R2 lo hi) {Y : Config} (hY : ∀ i, ‖Y i‖ = 1) (sy : stationary Y)
    (G : Gauge (tabC D) (Y - tabC D)) (hR : mass (Y - tabC D) ≤ R2)
    (hw : ∀ i j : Fin 25, i < j → (lo (cls D i j) : ℝ) / 10000 ≤ chord Y i j ∧ chord Y i j ≤ (hi (cls D i j) : ℝ) / 10000) :
    TabOk.lam D * mass (Y - tabC D) ≤ (1 + 2 * (g / 100 : ℝ)) * (energy Y - energy (tabC D)) +
      TabOk.pen D * soft (softV D) (Y - tabC D) - (1 + (g / 100 : ℝ)) * ∑ i, ⟪force (tabC D) i, (Y - tabC D) i⟫ +
      extraS E (Y - tabC D) + pairSum (fun i j => ((CAP.slot 34 K (cls D i j) : ℕ) : ℝ) / 2 ^ 34) := by
  have c := fun (i j : Fin 25) (h : i < j) => chord_in (H.unit i) (H.unit j) (H.cho i j h)
  have low := table_low H.norm hY sy hR (wf D) (c := fun i j => ((CAP.slot 34 K (cls D i j) : ℕ) : ℝ) / 2 ^ 34)
    (lo := fun i j => (lo (cls D i j) : ℝ) / 10000) (hi := fun i j => (hi (cls D i j) : ℝ) / 10000)
    (fun i j h => ⟨(hw i j h).1, (hw i j h).2, H.cl _ (H.lt i j h) _ (c i j h).1 (c i j h).2⟩)
  have pos := posS_ok H.ok H.pn H.pw H.mix H.one H.psd H.norm (fun i => tab_close (H.unit i))
    (fun i j h => winOk_sound (H.win _ (H.lt i j h)) (c i j h).1) H.r2 H.R2 (Y - tabC D) (fun i => by rw [Pi.sub_apply, add_sub_cancel]; exact hY i) G hR
    fun i j hij => by
      have h := (hw i j hij).2
      rwa [chord, show Y i - Y j = tabC D i - tabC D j + ((Y - tabC D) i - (Y - tabC D) j) by simp only [Pi.sub_apply]; abel] at h
  unfold TabOk.lam TabOk.pen
  linarith

/-- **The comparison** of any stationary configuration near the table: after a rotation, which does not increase the distance. -/
theorem near (H : TabS D E P cols g n K R2 lo hi) {Y : Config} (hY : ∀ i, ‖Y i‖ = 1) (sy : stationary Y)
    (hR : mass (Y - tabC D) ≤ R2)
    (hw : ∀ i j : Fin 25, i < j → (lo (cls D i j) : ℝ) / 10000 ≤ chord Y i j ∧ chord Y i j ≤ (hi (cls D i j) : ℝ) / 10000) :
    ∃ Q : V ≃ₗᵢ[ℝ] V, mass (Q ∘ Y - tabC D) ≤ mass (Y - tabC D) ∧
      TabOk.lam D * mass (Q ∘ Y - tabC D) ≤ (1 + 2 * (g / 100 : ℝ)) * (energy Y - energy (tabC D)) +
        TabOk.pen D * soft (softV D) (Q ∘ Y - tabC D) - (1 + (g / 100 : ℝ)) * ∑ i, ⟪force (tabC D) i, (Q ∘ Y - tabC D) i⟫ +
        extraS E (Q ∘ Y - tabC D) + pairSum (fun i j => ((CAP.slot 34 K (cls D i j) : ℕ) : ℝ) / 2 ^ 34) := by
  obtain ⟨Q, G, l⟩ := align_near H.norm hY
  refine ⟨Q, l, ?_⟩
  have h := H.compare (Y := Q ∘ Y) (fun i => by rw [Function.comp_apply, Q.norm_map, hY]) (stationary_map sy Q) G (l.trans hR)
    fun i j h => by rw [chord_map]; exact hw i j h
  rwa [energy_map] at h
end TabS
end T25.Ref.Cert
#print axioms T25.Ref.Cert.TabS.near
