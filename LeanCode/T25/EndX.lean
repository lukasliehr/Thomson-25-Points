import T25.RgnX
import T25.CmpXpolish009
import T25.EndTab
import T25.BallGen
import CAPNumeral.Hex

/-! # The end ball around the critical configuration

A minimizer at a distance at most 0.0330 from the critical configuration is a copy of it: the step `RgnX.ball` leads it into the ball of radius 0.00901, where the first
comparison without a penalty (`CmpXpolish009`) has a positive gain. -/

namespace T25.EndX
open CAP T25.Ref T25.Ref.Cert T25.Ref.Cell
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def z : Target.Cert := ⟨17592186044420, 46, hex% "2000000000084000000000110000000000440000000001200000000000400004000011000000000043ffffc00001200000000000", 32886290143373735477794918486186756128, 32886290143373735477794918486186756128, hex% "166d001dff0065ca000003019a8a01794600b8420003b000776f001a3500b10b001e9f0021b2001634009c10001a6000a85d00f661004472006817001e9d0021b2001634009c10003ee000c91600180c000003010dd4037b9d001a6000a85d00f661000003000c9f0006e70038b70099ea00506c001a3500b10b001e9f00166d001dff0065ca001f220006b2000e85000003004b8702a74d00344800556e0091f500344800556e0091f50038b70099ea00506c001f220006b2000e85003ee000c91600180c000003004003000004004472006817001e9d00b8420003b000776f", 390114⟩
theorem image : Target.imageK z CmpXpolish009.tab.x RgnX.rg.g = true := by decide +kernel
theorem radius : Target.radiusK z 88644736 901 = true := by decide +kernel
theorem coor : EndT.coorAll CmpXpolish009.tab = true := by decide +kernel
theorem win : Nat.rec (motive := fun _ => Bool) true (fun k ih => and (EndT.winB CmpXpolish009.tab (fun _ => 5700) (fun _ => 20000) 142 k) ih) 160 = true := by decide +kernel

/-- The small ball, measured from the table. -/
theorem small {p : PN} (h : Critical p) {Y : Config} (hY : minimizes Y) (hm : mass (Y - tabC CmpXpolish009.tab) ≤ ((901 : ℕ) / 100000 : ℝ) ^ 2) : Congruent Y (conf p) := by
  have w : ∀ n, Nat.rec (motive := fun _ => Bool) true (fun k ih => and (EndT.winB CmpXpolish009.tab (fun _ => 5700) (fun _ => 20000) 142 k) ih) n = true →
      ∀ k < n, EndT.winB CmpXpolish009.tab (fun _ => 5700) (fun _ => 20000) 142 k = true := by
    intro n
    induction n with
    | zero => intro _ k hk; exact absurd hk (Nat.not_lt_zero _)
    | succ n ih =>
      intro h k hk
      have h' := Bool.and_eq_true_iff.mp h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with q | rfl
      · exact ih h'.2 k q
      · exact h'.1
  exact EndT.end_table' CmpXpolish009.ok rfl (by decide +kernel) (w _ win) (by norm_num) coor h hY (by norm_num) (by norm_num) hm

/-- **The end ball**: the goal of every leaf that ends near the critical configuration. -/
theorem end_ball (sep : Start.Sep) {p : PN} (h : Critical p) {Y : Config} (hY : minimizes Y) (hm : mass (Y - rc RgnX.rg.g) ≤ (1197368162 : ℕ) / 2 ^ 40) : Congruent Y (conf p) := by
  obtain ⟨Q, _, l⟩ := RgnX.ball Y (Start.stat_of sep hY) hm
  have l : InB RgnX.rg.g 88644736 (Q ∘ Y) := by unfold InB; rw [ball_norm]; exact l
  obtain ⟨σ, O, l⟩ := Target.target_any CmpXpolish009.ok.unit image radius l
  have m := Glue.minimizes_iso hY Q
  exact Glue.congruent_iso Q (congruent_perm σ (Glue.congruent_iso O (small h (Glue.minimizes_iso (minimizes_perm m σ) O) l)))

/-- The same as a goal of the leaves. -/
theorem goal (sep : Start.Sep) {n : ℕ} (T : Start.Tabs n) (t : Fin n) {Q : ℕ} (hQ : Q ≤ 1197368162) : Start.Goal T t RgnX.rg.g Q := fun p cr Y hY hb =>
  Or.inl (end_ball sep cr hY (by have := Start.inB_mono hb hQ; unfold InB at this; rwa [ball_norm] at this))
/-- The small ball as a table of the list. -/
theorem step (_ : Start.Sep) {count : ℕ} {X : Fin count → Config} {R : Fin count → ℝ} {t : Fin count} (hc : X t = tabC CmpXpolish009.tab) (hr : R t ≤ ((901 : ℕ) / 100000 : ℝ) ^ 2) :
    Glue.Step X R t := fun p cr Y hY hm => Or.inl (small cr hY (hc ▸ hm.trans hr))
end T25.EndX
#print axioms T25.EndX.end_ball
#print axioms T25.EndX.goal
