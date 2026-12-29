import T25.BallOneK
import T25.CellLeaf
import T25.CellRegS
import T25.TrB
import T25.BallGlue

/-! # A ball that is excluded by one region with the same centre

`one_excl`: if the region `R` is sound and the kernel test `oneK` passes, then no stationary configuration with energy at most `U` has a distance at
most `√q / 2 ^ 20` from the table `c`. The alignment with the table is part of the proof. -/

namespace T25.Ref

/-- Alignment with a table whose rows need not be unit vectors. -/
theorem align_any {X : Config} {Y : Config} (hy : ∀ i, ‖Y i‖ = 1) :
    ∃ Q : V ≃ₗᵢ[ℝ] V, Gauge X (Q ∘ Y - X) ∧ mass (Q ∘ Y - X) ≤ mass (Y - X) := align_any' hy
end T25.Ref

namespace T25.Ref.Cell.One1
open Finset CAP T25.Pd
open scoped RealInnerProductSpace

theorem rect_slot {m n w i j : ℕ} {f : ℕ → ℕ → ℕ} (hi : i < m) (hj : j < n) (hb : ∀ a < m, ∀ b < n, f a b < 2 ^ w) :
    slot w (packSum (w * n) m fun a => packSum w n (f a)) (n * i + j) = f i j := by
  have hrow : ∀ a < m, packSum w n (f a) < 2 ^ (w * n) := fun a ha => packSum_lt w n (f a) (hb a ha)
  rw [← T25.Pd.slot_slot hj, slot_packSum (w * n) m _ hrow i hi, slot_packSum w n (f i) (hb i hi) j hj]

theorem pk3_slot {g : ℕ → ℕ → ℕ} (hg : ∀ i < 25, ∀ j < 3, g i j < 2 ^ 22) {i j : ℕ} (hi : i < 25) (hj : j < 3) : slot 22 (pk3 g) (3 * i + j) = g i j := by
  have : pk3 g = packSum (22 * 3) 25 fun a => packSum 22 3 (g a) := by
    unfold pk3
    exact (Tr.sm_pack 66 25 _).trans (packSum_congr _ _ fun i _ => Tr.sm_pack 22 3 (g i))
  rw [this]; exact rect_slot hi hj hg

theorem kk_pos {c i : ℕ} (h : nodeOk c i) {a : ℕ} (ha : a < 3) : 0 < kk c i a := by
  have := abs_le.mp (zz_le h ha)
  have t : (-(2 ^ 20) : ℝ) ≤ (zz c i a : ℝ) := this.1
  have t : (-(2 ^ 20) : ℤ) ≤ zz c i a := by exact_mod_cast t
  unfold zz at t
  omega

/-- The value of a functional whose lanes are the numbers `g`. -/
theorem fun_val {g : ℕ → ℕ → ℕ} (hg : ∀ i < 25, ∀ j < 3, g i j < 2 ^ 22) (Y : Config) : ∑ r ∈ range 75, (kz (pk3 g) r : ℝ) * yc Y r =
    ∑ i : Fin 25, (((g i 0 : ℝ) - 2097152) * Y i 0 + ((g i 1 : ℝ) - 2097152) * Y i 1 + ((g i 2 : ℝ) - 2097152) * Y i 2) := by
  rw [show (75 : ℕ) = 3 * 25 from rfl, sum3n, ← sum25]
  refine sum_congr rfl fun i _ => ?_
  have hi := i.isLt
  have a := pk3_slot hg hi (show 0 < 3 by norm_num)
  have b := pk3_slot hg hi (show 1 < 3 by norm_num)
  have c := pk3_slot hg hi (show 2 < 3 by norm_num)
  rw [add_zero] at a
  have y0 : yc Y (3 * i) = Y i 0 := by
    unfold yc; rw [show 3 * (i : ℕ) / 3 = i by omega, show 3 * (i : ℕ) % 3 = 0 by omega, cof0]
  have y1 : yc Y (3 * i + 1) = Y i 1 := by
    unfold yc; rw [show (3 * (i : ℕ) + 1) / 3 = i by omega, show (3 * (i : ℕ) + 1) % 3 = 1 by omega, cof1]
  have y2 : yc Y (3 * i + 2) = Y i 2 := by
    unfold yc; rw [show (3 * (i : ℕ) + 2) / 3 = i by omega, show (3 * (i : ℕ) + 2) % 3 = 2 by omega, cof2]
  unfold kz
  rw [a, b, c, y0, y1, y2]
  push_cast; ring

/-- The gauge in coordinates. -/
theorem gauge_sum {c : ℕ} {Y : Config} (h : Gauge (rc c) (Y - rc c)) (k l : Fin 3) :
    ∑ i : Fin 25, (Y i k * rc c i l - Y i l * rc c i k) = 0 := by
  have := h k l
  rw [← sub_eq_zero, ← sum_sub_distrib] at this
  rw [← this]
  exact sum_congr rfl fun i _ => by simp only [Pi.sub_apply, PiLp.sub_apply]; ring

theorem mid_slot {k : ℕ} (hk : k < 3) : slot 48 mid k = 140737488355328 := by
  interval_cases k <;> decide +kernel

theorem ins_zero {s k : ℕ} {Y : Config} (hk : k < 3) (h : ∑ r ∈ range 75, (kz s r : ℝ) * yc Y r = 0) : InS s (slot 48 mid k) (slot 48 mid k) Y := by
  rw [mid_slot hk, InS, h]; norm_num

variable {c : ℕ} {Y : Config}

theorem g0_lt (hn : ∀ i < 25, nodeOk c i) : ∀ i < 25, ∀ j < 3, ga0 c i j < 2 ^ 22 := fun i hi j hj => by
  have a := kk_pos (hn i hi) (show 2 < 3 by norm_num)
  have b := kk_lt c i 1
  unfold kk at a b
  interval_cases j
  · change 2097152 < _; norm_num
  · change 4194304 - slot 22 c (3 * i + 2) < _; omega
  · exact b
theorem g1_lt (hn : ∀ i < 25, nodeOk c i) : ∀ i < 25, ∀ j < 3, ga1 c i j < 2 ^ 22 := fun i hi j hj => by
  have a := kk_pos (hn i hi) (show 0 < 3 by norm_num)
  have b := kk_lt c i 2
  unfold kk at a b
  rw [add_zero] at a
  interval_cases j
  · exact b
  · change 2097152 < _; norm_num
  · change 4194304 - slot 22 c (3 * i) < _; omega
theorem g2_lt (hn : ∀ i < 25, nodeOk c i) : ∀ i < 25, ∀ j < 3, ga2 c i j < 2 ^ 22 := fun i hi j hj => by
  have a := kk_pos (hn i hi) (show 1 < 3 by norm_num)
  have b := kk_lt c i 0
  unfold kk at a b
  rw [add_zero] at b
  interval_cases j
  · change 4194304 - slot 22 c (3 * i + 1) < _; omega
  · exact b
  · change 2097152 < _; norm_num

theorem neg_cast {k : ℕ} (h : k ≤ 4194304) : ((4194304 - k : ℕ) : ℝ) - 2097152 = -((k : ℝ) - 2097152) := by rw [Nat.cast_sub h]; push_cast; ring

theorem lt4 (c i a : ℕ) : slot 22 c (3 * i + a) ≤ 4194304 := (slot_lt 22 c _).le
theorem lt0 (c i : ℕ) : slot 22 c (3 * i) ≤ 4194304 := (slot_lt 22 c _).le
theorem rr (c : ℕ) (i : Fin 25) (a : Fin 3) : ((slot 22 c (3 * (i : ℕ) + (a : ℕ)) : ℕ) : ℝ) - 2097152 = 2 ^ 20 * rc c i a := by
  fin_cases a
  · change ((slot 22 c (3 * (i : ℕ) + 0) : ℕ) : ℝ) - 2097152 = 2 ^ 20 * rc c i 0
    rw [rc0]; unfold zz kk; push_cast; ring
  · change ((slot 22 c (3 * (i : ℕ) + 1) : ℕ) : ℝ) - 2097152 = 2 ^ 20 * rc c i 1
    rw [rc1]; unfold zz kk; push_cast; ring
  · change ((slot 22 c (3 * (i : ℕ) + 2) : ℕ) : ℝ) - 2097152 = 2 ^ 20 * rc c i 2
    rw [rc2]; unfold zz kk; push_cast; ring
theorem r0 (c : ℕ) (i : Fin 25) : ((slot 22 c (3 * (i : ℕ)) : ℕ) : ℝ) - 2097152 = 2 ^ 20 * rc c i 0 := rr c i 0
theorem r1 (c : ℕ) (i : Fin 25) : ((slot 22 c (3 * (i : ℕ) + 1) : ℕ) : ℝ) - 2097152 = 2 ^ 20 * rc c i 1 := rr c i 1
theorem r2 (c : ℕ) (i : Fin 25) : ((slot 22 c (3 * (i : ℕ) + 2) : ℕ) : ℝ) - 2097152 = 2 ^ 20 * rc c i 2 := rr c i 2
theorem ga00 (c i : ℕ) : ga0 c i 0 = 2097152 := rfl
theorem ga01 (c i : ℕ) : ga0 c i 1 = 4194304 - slot 22 c (3 * i + 2) := rfl
theorem ga02 (c i : ℕ) : ga0 c i 2 = slot 22 c (3 * i + 1) := rfl
theorem ga10 (c i : ℕ) : ga1 c i 0 = slot 22 c (3 * i + 2) := rfl
theorem ga11 (c i : ℕ) : ga1 c i 1 = 2097152 := rfl
theorem ga12 (c i : ℕ) : ga1 c i 2 = 4194304 - slot 22 c (3 * i) := rfl
theorem ga20 (c i : ℕ) : ga2 c i 0 = 4194304 - slot 22 c (3 * i + 1) := rfl
theorem ga21 (c i : ℕ) : ga2 c i 1 = slot 22 c (3 * i) := rfl
theorem ga22 (c i : ℕ) : ga2 c i 2 = 2097152 := rfl

theorem slab0 (hn : ∀ i < 25, nodeOk c i) (h : Gauge (rc c) (Y - rc c)) : ∑ r ∈ range 75, (kz (pk3 (ga0 c)) r : ℝ) * yc Y r = 0 := by
  rw [fun_val (g0_lt hn), ← mul_zero ((2 : ℝ) ^ 20), ← gauge_sum h 2 1, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [ga00, ga01, ga02, neg_cast (lt4 c i 2), r2, r1]; push_cast; ring
theorem slab1 (hn : ∀ i < 25, nodeOk c i) (h : Gauge (rc c) (Y - rc c)) : ∑ r ∈ range 75, (kz (pk3 (ga1 c)) r : ℝ) * yc Y r = 0 := by
  rw [fun_val (g1_lt hn), ← mul_zero ((2 : ℝ) ^ 20), ← gauge_sum h 0 2, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [ga10, ga11, ga12, neg_cast (lt0 c i), r2, r0]; push_cast; ring
theorem slab2 (hn : ∀ i < 25, nodeOk c i) (h : Gauge (rc c) (Y - rc c)) : ∑ r ∈ range 75, (kz (pk3 (ga2 c)) r : ℝ) * yc Y r = 0 := by
  rw [fun_val (g2_lt hn), ← mul_zero ((2 : ℝ) ^ 20), ← gauge_sum h 1 0, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [ga20, ga21, ga22, neg_cast (lt4 c i 1), r1, r0]; push_cast; ring

theorem slabs (hn : ∀ i < 25, nodeOk c i) (h : Gauge (rc c) (Y - rc c)) : ∀ k s, [pk3 (ga0 c), pk3 (ga1 c), pk3 (ga2 c)][k]? = some s →
    InS s (slot 48 mid k) (slot 48 mid k) Y := by
  intro k s e
  rcases k with _ | _ | _ | k
  · change some (pk3 (ga0 c)) = some s at e
    have e := Option.some.inj e; subst e; exact ins_zero (by norm_num) (slab0 hn h)
  · change some (pk3 (ga1 c)) = some s at e
    have e := Option.some.inj e; subst e; exact ins_zero (by norm_num) (slab1 hn h)
  · change some (pk3 (ga2 c)) = some s at e
    have e := Option.some.inj e; subst e; exact ins_zero (by norm_num) (slab2 hn h)
  · simp at e

/-- A configuration is stationary, has unit rows, the energy and the separation of a minimizer: all this is kept by an isometry. -/
theorem stat_map (S : Stat Y) (Q : V ≃ₗᵢ[ℝ] V) : Stat (Q ∘ Y) :=
  ⟨fun i => by rw [Function.comp_apply, Q.norm_map, S.n], stationary_map S.s Q, by rw [energy_map]; exact S.e, fun i j h => by
    rw [Function.comp_apply, Function.comp_apply, ← map_sub, Q.norm_map]; exact S.c i j h⟩

theorem noT_in (q : ℕ) (Y : Config) (l : List ℕ) : TabIn (noT c q) l Y := by
  have f (r : ℕ) (hr : r < 75) : kz (noT c q).f r = 0 := by
    change (slot 22 (Nat.mul 2097152 (ones 22 75)) r : ℤ) - 2097152 = 0
    rw [nm, ones_eq _ _ (by norm_num), ← packSum_const, slot_packSum 22 75 _ (fun _ _ => by norm_num) r hr]; norm_num
  have z : ∑ r ∈ range 75, (kz (noT c q).f r : ℝ) / 2 ^ 20 * (yc Y r - kz (noT c q).c r / 2 ^ 20) = 0 :=
    sum_eq_zero fun r hr => by rw [f r (mem_range.mp hr)]; simp
  unfold TabIn
  rw [z]
  simp [noT]

/-- **The exclusion of a ball by one region.** -/
theorem one_excl {R : Rg} {q ta t t0 : ℕ} (hR : RegSound R) (h : oneK R c q ta t t0 = true) (S : Stat Y)
    (hm : mass (Y - rc c) ≤ (q : ℝ) / 2 ^ 40) : False := by
  obtain ⟨Q, g, m⟩ := align_any (X := rc c) S.n
  have h := (bt h).2
  rw [envK_eq] at h
  obtain ⟨_, _, _, _, _, hn, _⟩ := asm_sound c (bt h).2
  have B : InB c q (Q ∘ Y) := by unfold InB; rw [ball_norm]; exact m.trans hm
  exact (nxt_sound (noT_in q _ _) B (stat_map S Q) hR B (slabs hn g) h).1 rfl
end T25.Ref.Cell.One1
