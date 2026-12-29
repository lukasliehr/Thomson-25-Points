import T25.CellStep
import T25.TrK
import T25.LiftForm

/-! # The forms of a region as a family of features, and the block matrix of `M` and `N`

`SqOk` for a region follows from a matrix `N` with `2 (u, d) ≤ (u, N u) + (d, M d)` and a bound of the matrix of the traces, `Lift.lift`. This file has
the general part and the first condition; the second is in `T25/TrF.lean`, `T25/TrM.lean`, `T25/TrS.lean`. -/

namespace T25.Ref.Cell.Tr
open Finset CAP
open scoped RealInnerProductSpace

abbrev I := Fin 25 × Fin 3
abbrev S := Fin 25 × Fin 25

noncomputable def delta (i p : Fin 25) : ℝ := if i = p then 1 else 0
noncomputable def incidence (s : S) (p : Fin 25) : ℝ := delta s.1 p - (if s.1 = s.2 then 0 else delta s.2 p)
noncomputable def localF (R : RegR) (s : S) (a b : Fin 3) : ℝ :=
  if s.1 = s.2 then (if a = b then R.ν s.1 else 0)
  else if s.1 < s.2 then
    let g := R.g s.1 - R.g s.2
    R.l s.1 s.2 * (R.A s.1 s.2 * g a * g b - if a = b then R.B s.1 s.2 * ‖g‖ ^ 2 else 0)
  else 0
noncomputable def phi (R : RegR) := Lift.prodF incidence (localF R)
noncomputable def flat (d : Config) (r : I) : ℝ := d r.1 r.2

theorem contract (s : S) (u : Fin 25 → ℝ) : ∑ p, incidence s p * u p = u s.1 - (if s.1 = s.2 then 0 else u s.2) := by
  by_cases h : s.1 = s.2 <;> simp [incidence, delta, h, sub_mul, sum_sub_distrib, ite_mul]

theorem symF (R : RegR) (s : S) (a b : Fin 3) : localF R s a b = localF R s b a := by
  by_cases e : a = b
  · subst b; rfl
  · simp only [localF, if_neg e, if_neg (Ne.symm e)]
    split_ifs <;> ring

theorem feature_eq (R : RegR) (s : S) (d : Config) :
    Lift.zf (phi R) (flat d) s = (if s.1 = s.2 then R.ν s.1 * ‖d s.1‖ ^ 2 else if s.1 < s.2 then
      zp (R.l s.1 s.2) (R.A s.1 s.2) (R.B s.1 s.2) (R.g s.1 - R.g s.2) (d s.1 - d s.2) else 0) := by
  rw [phi, Lift.zf_prod]
  simp only [flat, contract]
  by_cases eq : s.1 = s.2
  · simp [localF, eq, Fin.sum_univ_three, nq3] <;> ring
  · by_cases lt : s.1 < s.2
    · simp [localF, eq, lt, zp, Fin.sum_univ_three, nq3, in3] <;> ring
    · simp [localF, eq, lt]

theorem feature_sum (R : RegR) (d : Config) : ∑ s, (Lift.zf (phi R) (flat d) s) ^ 2 = R.sq d := by
  rw [Fintype.sum_prod_type, RegR.sq, pairSum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hd : (∑ j : Fin 25, if i = j then (R.ν i * ‖d i‖ ^ 2) ^ 2 else 0) = (R.ν i * ‖d i‖ ^ 2) ^ 2 := by simp
  rw [← hd, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · subst j; simp [feature_eq]
  · by_cases lt : i < j <;> simp [feature_eq, h, lt]

noncomputable def unflat (w : I → ℝ) (n : ℕ) : ℝ := if n < 75 then w (Fin.ofNat 25 (n / 3), Fin.ofNat 3 (n % 3)) else 0

theorem norm_flat (d : Config) : (∑ r : I, (flat d r) ^ 2) = ∑ i, ‖d i‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  simp [flat, nq3, Fin.sum_univ_three]

/-- The metric of a region, as in `T25/CellStep2.lean`. -/
def mrow (M r : ℕ) : ℕ := Nat.land (Nat.shiftRight M (36 * (75 * r - r * (r - 1) / 2))) (mask (36 * (75 - r)))
def mzM (M r s : ℕ) : ℤ := if r ≤ s ∧ s < 75 then (slot 36 (mrow M r) (s - r) : ℤ) - 34359738368 else 0

noncomputable def energyM (m : ℕ) (v : I → ℝ) := U (mzM m) (unflat v) / 2 ^ 29
theorem energyM_hom (m : ℕ) (c : ℝ) (w : I → ℝ) : energyM m (fun i => c * w i) = c ^ 2 * (energyM m w) := by
  have h (r : ℕ) : unflat (fun i => c * w i) r = c * unflat w r := by
    by_cases hr : r < 75 <;> simp [unflat, hr]
  unfold energyM U
  simp only [h, ← mul_div_assoc, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
theorem energyM_flat (m : ℕ) (d : Config) (k : ℝ) : energyM m (flat d) = U (mzM m) (vec (co d) k) / 2 ^ 29 := by
  unfold energyM U
  refine congrArg (fun x : ℝ => x / 2 ^ 29) ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : i < 75 <;> by_cases hj : j < 75
  · simp [unflat, vec, flat, co, hi, hj]
  all_goals have hh : ¬ max i j < 75 := by omega
            simp [mzM, hh]

/-! ### The index of a coordinate -/

def nx (r : I) : ℕ := 3 * (r.1 : ℕ) + (r.2 : ℕ)
theorem nx_lt (r : I) : nx r < 75 := by have := r.1.isLt; have := r.2.isLt; unfold nx; omega
def eI : I ≃ Fin 75 := finProdFinEquiv
theorem eI_val (r : I) : ((eI r : Fin 75) : ℕ) = nx r := by change (r.2 : ℕ) + 3 * (r.1 : ℕ) = _; rw [nx, add_comm]
theorem sum_nx (f : ℕ → ℝ) : ∑ n ∈ range 75, f n = ∑ r : I, f (nx r) := by
  rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp eI]
  exact sum_congr rfl fun r _ => congrArg f (eI_val r)
theorem unflat_nx (v : I → ℝ) (r : I) : unflat v (nx r) = v r := by
  rw [unflat, if_pos (nx_lt r)]
  have h1 := r.1.isLt
  have h2 := r.2.isLt
  congr 1
  apply Prod.ext <;> apply Fin.ext <;> simp only [Fin.val_ofNat, nx] <;> omega

/-! ### Packed matrices -/

/-- The entry of a packed matrix. -/
theorem two_slot {n w i j : ℕ} {f : ℕ → ℕ → ℕ} (hi : i < n) (hj : j < n) (hb : ∀ a < n, ∀ b < n, f a b < 2 ^ w) :
    slot w (packSum (w * n) n fun a => packSum w n (f a)) (n * i + j) = f i j := by
  have hrow : ∀ a < n, packSum w n (f a) < 2 ^ (w * n) := fun a ha => packSum_lt w n (f a) (hb a ha)
  rw [← T25.Pd.slot_slot hj, slot_packSum (w * n) n _ hrow i hi, slot_packSum w n (f i) (hb i hi) j hj]

/-- All lanes of a matrix that passes the test are below `2 ^ (z + 1)`. -/
theorem pd_lane {P : T25.Pd.Par} {A : ℕ} (h : T25.Pd.pd P A = true) {q : ℕ} (hq : q < P.n * P.n) : slot P.w A q < 2 ^ (P.z + 1) := by
  unfold T25.Pd.pd at h
  simp only [T25.Pd.frcN_eq, Bool.and_eq_true] at h
  obtain ⟨g, h1, -⟩ := h
  have G := T25.Pd.parOk_good g
  have w0 := G.w0
  have h1 : A &&& ((2 ^ P.w - 2 ^ (P.z + 1)) * ones P.w (P.n * P.n)) = 0 := Nat.eq_of_beq_eq_true h1
  have al : ones P.w (P.n * P.n) = packSum P.w (P.n * P.n) (fun _ => 1) := ones_eq _ _ w0
  have A' : A &&& ((2 ^ P.w - 1) * packSum P.w (P.n * P.n) (fun _ => 1)) = packSum P.w (P.n * P.n) (slot P.w A) := by
    rw [T25.Pd.and_ones le_rfl]; exact packSum_congr _ _ fun j _ => Nat.mod_eq_of_lt (slot_lt _ _ _)
  refine slots_lt_of_and_hi P.w (P.z + 1) (P.n * P.n) (slot P.w A) G.z1 (fun j _ => slot_lt _ _ _) ?_ q hq
  rw [← A', ← al, Nat.and_assoc, Nat.and_comm ((2 ^ P.w - 1) * _), ← Nat.and_assoc, h1, Nat.zero_and]

theorem sm_pack (w n : ℕ) (f : ℕ → ℕ) : sm (fun k => Nat.shiftLeft (f k) (Nat.mul w k)) n = packSum w n f := by
  rw [sm_eq, packSum]; exact sum_congr rfl fun k _ => by rw [sl]; rfl
theorem pack_shift (w a n : ℕ) (f : ℕ → ℕ) (h0 : ∀ j < a, f j = 0) : packSum w (a + n) f = packSum w n (fun s => f (a + s)) * 2 ^ (w * a) := by
  rw [packSum, sum_range_add, sum_eq_zero fun j hj => by rw [h0 j (mem_range.mp hj), Nat.zero_mul], zero_add, packSum, sum_mul]
  exact sum_congr rfl fun s _ => by rw [Nat.mul_add, pow_add]; ring

/-! ### The block matrix -/

theorem wv_symm (W r c : ℕ) : wv W r c = wv W c r := by
  unfold wv
  rcases lt_trichotomy r c with h | h | h
  · rw [show Nat.ble c r = false from by rw [← Bool.not_eq_true, Nat.ble_eq]; omega, show Nat.ble r c = true from Nat.ble_eq.mpr h.le]; rfl
  · rw [h]
  · rw [show Nat.ble r c = false from by rw [← Bool.not_eq_true, Nat.ble_eq]; omega, show Nat.ble c r = true from Nat.ble_eq.mpr h.le]; rfl
theorem wv_lt (W r c : ℕ) : wv W r c < 2 ^ 43 := slot_lt _ _ _

/-- The lanes of the block matrix. -/
noncomputable def fb (M W i j : ℕ) : ℕ :=
  if i < 75 then (if j < 75 then (if i ≤ j then slot 36 (mrow M i) (j - i) * 2 ^ 31 else 0) else (if j = 75 + i then 2 ^ 66 - 2 ^ 60 else 2 ^ 66))
  else (if i ≤ j then wv W (j - 75) (i - 75) * 2 ^ 24 else 0)

theorem fb_lt (M W i j : ℕ) : fb M W i j < 2 ^ 82 := by
  unfold fb
  have a := slot_lt 36 (mrow M i) (j - i)
  have b := wv_lt W (j - 75) (i - 75)
  split_ifs <;> first | omega | norm_num

theorem topR_eq (M W : ℕ) {i : ℕ} (hi : i < 75) : topR M i = packSum 82 150 (fb M W i) := by
  have e1 : packSum 82 75 (fb M W i) = packSum 82 (75 - i) (fun s => slot 36 (mrow M i) s) * 2 ^ (82 * i + 31) := by
    have := pack_shift 82 i (75 - i) (fb M W i) fun j hj => by
      unfold fb; rw [if_pos hi, if_pos (by omega), if_neg (by omega)]
    rw [show i + (75 - i) = 75 by omega] at this
    rw [this, packSum, packSum, sum_mul, sum_mul]
    refine sum_congr rfl fun s hs => ?_
    have hs := mem_range.mp hs
    unfold fb
    rw [if_pos hi, if_pos (by omega), if_pos (by omega), show i + s - i = s by omega, pow_add]; ring
  have e2 : packSum 82 75 (fun j => fb M W i (75 + j)) = 2 ^ 66 * packSum 82 75 (fun _ => 1) - 2 ^ (82 * i + 60) := by
    refine Nat.eq_sub_of_add_eq ?_
    have : 2 ^ (82 * i + 60) = ∑ j ∈ range 75, if j = i then 2 ^ 60 * 2 ^ (82 * j) else 0 := by
      rw [sum_ite_eq' (range 75) i, if_pos (mem_range.mpr hi), pow_add, Nat.mul_comm]
    rw [this, packSum, packSum, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold fb
    rw [if_pos hi, if_neg (by omega)]
    by_cases h : j = i
    · rw [if_pos (by omega), if_pos h, ← Nat.add_mul]; norm_num
    · rw [if_neg (by omega), if_neg h]; ring
  have s : packSum 82 150 (fb M W i) = packSum 82 75 (fb M W i) + packSum 82 75 (fun j => fb M W i (75 + j)) * 2 ^ 6150 := by
    rw [packSum, show 150 = 75 + 75 from rfl, sum_range_add, packSum, packSum, sum_mul]
    refine congrArg₂ (· + ·) rfl ?_
    exact sum_congr rfl fun j _ => by rw [Nat.mul_add, pow_add]; ring
  rw [s, e1, e2]
  unfold topR
  rw [frcN_eq, na, sl, sl, ns, sl, sl, ones_eq _ _ (by norm_num), one_mul, sm_pack]
  rw [Nat.mul_comm (2 ^ 66)]
  rfl

theorem botR_eq (M W : ℕ) {i : ℕ} (hi : i < 75) : botR W i = packSum 82 150 (fb M W (75 + i)) := by
  have := pack_shift 82 (75 + i) (75 - i) (fb M W (75 + i)) fun j hj => by
    unfold fb; rw [if_neg (by omega), if_neg (by omega)]
  rw [show 75 + i + (75 - i) = 150 by omega] at this
  rw [this]
  unfold botR
  rw [sl, sm_pack, packSum, packSum, sum_mul, sum_mul]
  refine sum_congr rfl fun s _ => ?_
  unfold fb
  rw [if_neg (by omega), if_pos (by omega), show 75 + i + s - 75 = i + s by omega, show 75 + i - 75 = i by omega,
    show Nat.add (Nat.mul 82 (Nat.add 75 i)) 24 = 82 * (75 + i) + 24 from rfl, pow_add]
  change wv W (i + s) i * _ * _ = _
  ring

theorem blk_eq (M W : ℕ) : blk M W = packSum (82 * 150) 150 fun i => packSum 82 150 (fb M W i) := by
  unfold blk
  rw [na, sl, sm_pack, sm_pack]
  have s : ∀ f : ℕ → ℕ, packSum (82 * 150) 150 f = packSum 12300 75 f + packSum 12300 75 (fun j => f (75 + j)) * 2 ^ 922500 := by
    intro f
    rw [packSum, show range 150 = range (75 + 75) from rfl, sum_range_add, packSum, packSum, sum_mul]
    refine congrArg₂ (· + ·) rfl ?_
    exact sum_congr rfl fun j _ => by rw [show 82 * 150 * (75 + j) = 12300 * j + 922500 by ring, pow_add]; ring
  rw [s]
  refine congrArg₂ (· + ·) ?_ (congrArg₂ (· * ·) ?_ rfl)
  · exact packSum_congr _ _ fun i hi => topR_eq M W hi
  · exact packSum_congr _ _ fun i hi => botR_eq M W hi

/-- The entries of `N`. -/
noncomputable def NR (W : ℕ) (r c : I) : ℝ := ((wv W (nx r) (nx c) : ℝ) - 2 ^ 42) / 2 ^ 36
theorem NR_symm (W : ℕ) (r c : I) : NR W r c = NR W c r := by rw [NR, NR, wv_symm]

theorem blk_ent (M W : ℕ) {i j : ℕ} (hi : i < 150) (hj : j < 150) :
    (T25.Pd.ent (par 150) (blk M W) i j : ℝ) = (fb M W (min i j) (max i j) : ℝ) - 2 ^ 66 := by
  have h : slot 82 (blk M W) (150 * min i j + max i j) = fb M W (min i j) (max i j) := by
    rw [blk_eq]; exact two_slot (min_lt_of_left_lt hi) (max_lt hi hj) fun a _ b _ => fb_lt M W a b
  change (((slot 82 (blk M W) (150 * min i j + max i j) : ℕ) : ℤ) - 2 ^ 66 : ℤ) = (_ : ℝ)
  rw [h]; push_cast; ring

theorem ent_top (M W : ℕ) {i j : ℕ} (hi : i < 75) (hj : j < 75) :
    (T25.Pd.ent (par 150) (blk M W) i j : ℝ) = 2 ^ 31 * (mzM M (min i j) (max i j) : ℝ) := by
  rw [blk_ent M W (by omega) (by omega), fb, if_pos (min_lt_of_left_lt hi), if_pos (max_lt hi hj), if_pos min_le_max, mzM, if_pos ⟨min_le_max, max_lt hi hj⟩]
  push_cast; ring
theorem ent_bot (M W : ℕ) (r c : I) : (T25.Pd.ent (par 150) (blk M W) (75 + nx r) (75 + nx c) : ℝ) = 2 ^ 60 * NR W r c := by
  have hr := nx_lt r
  have hc := nx_lt c
  rw [blk_ent M W (by omega) (by omega), fb, if_neg (by omega), if_pos min_le_max, NR]
  have e : wv W (max (75 + nx r) (75 + nx c) - 75) (min (75 + nx r) (75 + nx c) - 75) = wv W (nx r) (nx c) := by
    rcases le_total (nx r) (nx c) with h | h
    · rw [max_eq_right (by omega), min_eq_left (by omega), show 75 + nx c - 75 = nx c by omega, show 75 + nx r - 75 = nx r by omega, wv_symm]
    · rw [max_eq_left (by omega), min_eq_right (by omega), show 75 + nx c - 75 = nx c by omega, show 75 + nx r - 75 = nx r by omega]
  rw [e]; push_cast; ring
theorem ent_cross (M W : ℕ) (r c : I) : (T25.Pd.ent (par 150) (blk M W) (nx r) (75 + nx c) : ℝ) = if r = c then -(2 ^ 60 : ℝ) else 0 := by
  have hr := nx_lt r
  have hc := nx_lt c
  rw [blk_ent M W (by omega) (by omega), min_eq_left (by omega), max_eq_right (by omega), fb, if_pos hr, if_neg (by omega)]
  by_cases h : r = c
  · rw [if_pos h, if_pos (by rw [h])]; norm_num
  · rw [if_neg h, if_neg]
    · norm_num
    · intro e
      exact h (eI.injective (Fin.ext (by rw [eI_val, eI_val]; omega)))

/-- **`N` is at least the inverse of `M`.** -/
theorem blk_le {M W : ℕ} (h : T25.Pd.pd (par 150) (blk M W) = true) (a d : I → ℝ) :
    2 * 1 * ∑ i, a i * d i ≤ (∑ i, ∑ j, a i * NR W i j * a j) + energyM M d := by
  set A := blk M W with hA
  let v : Fin (75 + 75) → ℝ := Fin.append (fun i => d (eI.symm i)) (fun i => a (eI.symm i))
  have q := T25.Pd.pd_sound h (fun i : ℕ => v (Fin.ofNat 150 i))
  have hf : 0 ≤ ∑ i ∈ range 150, ∑ j ∈ range 150, (T25.Pd.ent (par 150) A i j : ℝ) * v (Fin.ofNat 150 i) * v (Fin.ofNat 150 j) :=
    (by positivity : (0 : ℝ) ≤ 2 ^ (par 150).e * ∑ i ∈ range (par 150).n, (v (Fin.ofNat 150 i)) ^ 2).trans q
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range 150, (T25.Pd.ent (par 150) A i j : ℝ) * v (Fin.ofNat 150 i) * v (Fin.ofNat 150 j)) 150] at hf
  simp only [← Fin.sum_univ_eq_sum_range (fun j => (T25.Pd.ent (par 150) A _ j : ℝ) * v (Fin.ofNat 150 _) * v (Fin.ofNat 150 j)) 150, Fin.ofNat_val_eq_self] at hf
  have hf : 0 ≤ ∑ i : Fin (75 + 75), ∑ j : Fin (75 + 75), (T25.Pd.ent (par 150) A i j : ℝ) * v i * v j := hf
  simp only [v, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd, sum_add_distrib] at hf
  have mapSum (f : Fin 75 → Fin 75 → ℝ) : ∑ i, ∑ j, f i j = ∑ i : I, ∑ j : I, f (eI i) (eI j) := by
    rw [← Equiv.sum_comp eI]; exact sum_congr rfl fun i _ => (Equiv.sum_comp eI _).symm
  simp only [mapSum, Equiv.symm_apply_apply, eI_val] at hf
  have y (i j : I) : (T25.Pd.ent (par 150) A (75 + nx i) (nx j) : ℝ) = if j = i then -(2 ^ 60 : ℝ) else 0 := by
    rw [← ent_cross M W j i]; simp only [T25.Pd.ent, min_comm, max_comm, hA]
  simp only [hA, ent_top M W (nx_lt _) (nx_lt _), ent_bot, ent_cross] at hf
  simp only [hA] at y
  simp only [y, ite_mul, zero_mul, sum_ite_eq, sum_ite_eq', mem_univ, if_true] at hf
  have en : energyM M d = (∑ i : I, ∑ j : I, (mzM M (min (nx i) (nx j)) (max (nx i) (nx j)) : ℝ) * d i * d j) / 2 ^ 29 := by
    unfold energyM U
    refine congrArg (fun x : ℝ => x / 2 ^ 29) ?_
    rw [r64, sum_range_succ]
    have zz (r : ℕ) : mzM M (min r 75) (max r 75) = 0 := by simp [mzM]
    have zz' (r : ℕ) : mzM M (min 75 r) (max 75 r) = 0 := by simp [mzM]
    simp only [zz', Int.cast_zero, zero_mul, sum_const_zero, add_zero]
    refine (sum_nx _).trans (sum_congr rfl fun i _ => ?_)
    rw [sum_range_succ, zz]; simp only [Int.cast_zero, zero_mul, add_zero]
    rw [sum_nx]; simp only [unflat_nx]
  rw [en]
  have hr : ∀ (c : ℝ) (M : I → I → ℝ) (v : I → ℝ), (∑ i, ∑ j, c * M i j * v i * v j) = c * (∑ i, ∑ j, M i j * v i * v j) := by
    intro c M v
    simp only [mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [hr] at hf
  have h1 : (∑ i, -(2 ^ 60 : ℝ) * d i * a i) = -(2 ^ 60 : ℝ) * ∑ i, a i * d i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  have h2 : (∑ i, -(2 ^ 60 : ℝ) * a i * d i) = -(2 ^ 60 : ℝ) * ∑ i, a i * d i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  simp only [h1, h2] at hf
  simp_rw [mul_comm (a _) (NR W _ _)]
  linarith only [hf]

end T25.Ref.Cell.Tr
