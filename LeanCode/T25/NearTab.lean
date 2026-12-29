import T25.OneTabCov
import T25.BallGlue
import T25.RefTab

/-! # From the tables of the entry to the balls

`linkK` compares a table of the list (products rounded to 14 bits, bound `b`) with the exact table `tabC D` of the ball part and proves that the bound
leads into the ball of radius `r / 10000` around it. `snear_of_valley` is the statement that the main theorem needs for a remaining hull. -/
noncomputable section
namespace T25.Tab
open Finset T25.Face.K T25.One T25.One.K T25.Tab.K T25.Ref T25.Ref.Cert CaseGeometry
open scoped RealInnerProductSpace

/-- The product of two integer vectors with 34 bits. -/
def dotI (a b : V3 Int) : Int := Int.add (Int.add (Int.mul a.x b.x) (Int.mul a.y b.y)) (Int.mul a.z b.z)
/-- The difference between an exact product and an entry of the table, times `2 ^ 68`. -/
def dfI (D : Dat) (t : List Nat) (i j : Nat) : Int := Int.sub (dotI (xP D i) (xP D j)) (Int.mul (Int.subNatNat (fld (t.getD i 0) j) 16384) 18014398509481984)
/-- The sum of the squares of the differences. -/
def errN (D : Dat) (t : List Nat) : Nat := sumN (fun i => sumN (fun j => sqN (dfI D t i j).natAbs) i) 25
/-- The matrix of the moments is at least `m / 1000`, by completion of squares (sharper than `momOk`). -/
def momS (D : Dat) (m : Nat) : Bool :=
  let l := Int.ofNat (Nat.add (Nat.mul m 295147905179352825856) 72057594037927936)
  let A := Int.sub (Int.mul 1000 (mom D V3.x V3.x)) l
  let B := Int.sub (Int.mul 1000 (mom D V3.y V3.y)) l
  let C := Int.sub (Int.mul 1000 (mom D V3.z V3.z)) l
  let d := Int.mul 1000 (mom D V3.x V3.y)
  let e := Int.mul 1000 (mom D V3.x V3.z)
  let f := Int.mul 1000 (mom D V3.y V3.z)
  decide (0 < A) && (decide (0 < A * B - d * d) && decide ((A * f - d * e) * (A * f - d * e) ≤ (A * B - d * d) * (A * C - e * e)))

theorem psd3 {A B C d e f : ℝ} (h1 : 0 < A) (h2 : 0 < A * B - d * d) (h3 : (A * f - d * e) * (A * f - d * e) ≤ (A * B - d * d) * (A * C - e * e)) (a b c : ℝ) :
    0 ≤ A * a ^ 2 + B * b ^ 2 + C * c ^ 2 + 2 * (d * (a * b) + e * (a * c) + f * (b * c)) := by
  have k : (A * B - d * d) * (A * (A * a ^ 2 + B * b ^ 2 + C * c ^ 2 + 2 * (d * (a * b) + e * (a * c) + f * (b * c)))) =
      (A * B - d * d) * (A * a + d * b + e * c) ^ 2 + ((A * B - d * d) * b + (A * f - d * e) * c) ^ 2 +
        ((A * B - d * d) * (A * C - e * e) - (A * f - d * e) * (A * f - d * e)) * c ^ 2 := by ring
  have p : 0 ≤ (A * B - d * d) * (A * (A * a ^ 2 + B * b ^ 2 + C * c ^ 2 + 2 * (d * (a * b) + e * (a * c) + f * (b * c)))) := by
    rw [k]
    have := mul_nonneg h2.le (sq_nonneg (A * a + d * b + e * c))
    have := mul_nonneg (sub_nonneg.mpr h3) (sq_nonneg c)
    positivity
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right p h2) h1

theorem mom_lin {X m : ℝ} (h : |2 ^ 68 * X - m| ≤ 25 * 2 ^ 36) (s t : ℝ) : 2 ^ 68 * (X * (s * t)) ≥ m * (s * t) - 25 * 2 ^ 35 * (s ^ 2 + t ^ 2) := by
  have a : |(2 ^ 68 * X - m) * (s * t)| ≤ 25 * 2 ^ 36 * ((s ^ 2 + t ^ 2) / 2) := by
    rw [abs_mul]
    refine mul_le_mul h ?_ (abs_nonneg _) (by positivity)
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (s + t), sq_nonneg (s - t)]
  have := (abs_le.mp a).1
  nlinarith

/-- The frame bound of the table. -/
theorem tab_frameS {D : Dat} {m : ℕ} (hu : ∀ i : Label, unitOk D i = true) (h : momS D m = true) : Frame (m / 1000) (tabC D) := by
  have hX : ∀ i, ‖tabC D i‖ = 1 := fun i => tab_unit (hu i)
  have cx := fun i => (tab_close (hu i)).1
  have cy := fun i => (tab_close (hu i)).2.1
  have cz := fun i => (tab_close (hu i)).2.2
  have xx := mom_near hX (f := V3.x) (g := V3.x) (k := 0) (l := 0) cx cx
  have yy := mom_near hX (f := V3.y) (g := V3.y) (k := 1) (l := 1) cy cy
  have zz := mom_near hX (f := V3.z) (g := V3.z) (k := 2) (l := 2) cz cz
  have xy := mom_near hX (f := V3.x) (g := V3.y) (k := 0) (l := 1) cx cy
  have xz := mom_near hX (f := V3.x) (g := V3.z) (k := 0) (l := 2) cx cz
  have yz := mom_near hX (f := V3.y) (g := V3.z) (k := 1) (l := 2) cy cz
  have h' := h
  simp only [momS, Bool.and_eq_true, decide_eq_true_eq] at h'
  obtain ⟨h1, h2, h3⟩ := h'
  have cl : ∀ z : ℤ, ((Int.sub (Int.mul 1000 z) (Int.ofNat (Nat.add (Nat.mul m 295147905179352825856) 72057594037927936)) : ℤ) : ℝ) = 1000 * (z : ℝ) - (m * 2 ^ 68 + 2 ^ 56) := by
    intro z
    have : Int.sub (Int.mul 1000 z) (Int.ofNat (Nat.add (Nat.mul m 295147905179352825856) 72057594037927936)) =
        1000 * z - ((m * 295147905179352825856 + 72057594037927936 : ℕ) : ℤ) := rfl
    rw [this]; push_cast; norm_num
  have cm : ∀ z : ℤ, ((Int.mul 1000 z : ℤ) : ℝ) = 1000 * (z : ℝ) := fun z => by rw [show Int.mul 1000 z = 1000 * z from rfl]; push_cast; ring
  have h1 := (Int.cast_lt (R := ℝ)).mpr h1
  have h2 := (Int.cast_lt (R := ℝ)).mpr h2
  have h3 := (Int.cast_le (R := ℝ)).mpr h3
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_zero, cl, cm] at h1 h2 h3
  intro v
  have e : ∑ i, ⟪tabC D i, v⟫ ^ 2 = (∑ i, tabC D i 0 * tabC D i 0) * v 0 ^ 2 + (∑ i, tabC D i 1 * tabC D i 1) * v 1 ^ 2 +
      (∑ i, tabC D i 2 * tabC D i 2) * v 2 ^ 2 + 2 * ((∑ i, tabC D i 0 * tabC D i 1) * (v 0 * v 1) +
      (∑ i, tabC D i 0 * tabC D i 2) * (v 0 * v 2) + (∑ i, tabC D i 1 * tabC D i 2) * (v 1 * v 2)) := by
    simp only [sum_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [Cert.inner_xyz]; ring
  rw [e, norm_xyz]
  have q := psd3 h1 h2 h3 (v 0) (v 1) (v 2)
  have a1 := mom_lin xx (v 0) (v 0)
  have a2 := mom_lin yy (v 1) (v 1)
  have a3 := mom_lin zz (v 2) (v 2)
  have b1 := mom_lin xy (v 0) (v 1)
  have b2 := mom_lin xz (v 0) (v 2)
  have b3 := mom_lin yz (v 1) (v 2)
  have s0 := sq_nonneg (v 0); have s1 := sq_nonneg (v 1); have s2 := sq_nonneg (v 2)
  norm_num at *
  linarith

/-- The bound `b` of the table leads into the ball: `M / 1000` is the bound of the second moments, `r / 10000` the radius, `A` a free number. -/
def linkK (D : Dat) (T : Tb) (M r A : Nat) : Bool :=
  allN (fun i => unitOk D i) 25 && (momS D M && (Nat.blt 0 A && (Nat.ble r (Nat.mul 10 M) &&
    (Nat.blt (Nat.mul 12 (Nat.mul 20 (Nat.mul M r))) (Nat.add (Nat.mul 200 (Nat.mul M M)) (Nat.mul 12 (Nat.mul r r))) &&
    Nat.ble (Nat.add (Nat.mul 200000000 (Nat.add (Nat.mul (Nat.mul (Nat.add A 1) T.b) (Nat.pow 2 123))
        (Nat.mul (Nat.mul A (Nat.add A 1)) (Nat.add (Nat.mul 32769 (errN D T.r)) (Nat.mul 9830700 (Nat.pow 2 89))))))
        (Nat.mul (Nat.mul A (Nat.pow 2 151)) (Nat.mul r r)))
      (Nat.mul (Nat.mul A (Nat.pow 2 151)) (Nat.mul 20 (Nat.mul M r)))))))

theorem dotI_cast (a b : V3 Int) : ((dotI a b : ℤ) : ℝ) = (a.x : ℝ) * b.x + a.y * b.y + a.z * b.z := by
  have : dotI a b = a.x * b.x + a.y * b.y + a.z * b.z := rfl
  rw [this]; push_cast; rfl

/-- The products of the exact table are close to the integer products. -/
theorem dot_near {D : Dat} {i j : Label} (hi : unitOk D i = true) (hj : unitOk D j = true) :
    |2 ^ 68 * ⟪tabC D i, tabC D j⟫ - dotI (xP D i) (xP D j)| ≤ 2 ^ 37 := by
  obtain ⟨a0, a1, a2⟩ := tab_close hi
  obtain ⟨b0, b1, b2⟩ := tab_close hj
  have u := abs_unit (tab_unit hi)
  have v := abs_unit (tab_unit hj)
  have e : ⟪tabC D i, tabC D j⟫ = tabC D i 0 * tabC D j 0 + tabC D i 1 * tabC D j 1 + tabC D i 2 * tabC D j 2 := Cert.inner_xyz _ _
  rw [dotI_cast, e]
  have one : ∀ {x y p q : ℝ}, |x| ≤ 1 → |y| ≤ 1 → |2 ^ 34 * x - p| ≤ 1 → |2 ^ 34 * y - q| ≤ 1 → |2 ^ 68 * (x * y) - p * q| ≤ 2 ^ 35 + 1 := by
    intro x y p q hx hy hp hq
    have k : 2 ^ 68 * (x * y) - p * q = (2 ^ 34 * x - p) * (2 ^ 34 * y) + (2 ^ 34 * x) * (2 ^ 34 * y - q) - (2 ^ 34 * x - p) * (2 ^ 34 * y - q) := by ring
    have h1 : |(2 ^ 34 * x - p) * (2 ^ 34 * y)| ≤ 2 ^ 34 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 34)]
      calc _ ≤ 1 * (2 ^ 34 * 1 : ℝ) := by gcongr
        _ = 2 ^ 34 := by ring
    have h2 : |(2 ^ 34 * x) * (2 ^ 34 * y - q)| ≤ 2 ^ 34 := by
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 34)]
      calc _ ≤ (2 ^ 34 * 1 : ℝ) * 1 := by gcongr
        _ = 2 ^ 34 := by ring
    have h3 : |(2 ^ 34 * x - p) * (2 ^ 34 * y - q)| ≤ 1 := by
      rw [abs_mul]; exact mul_le_one₀ hp (abs_nonneg _) hq
    rw [k]
    have h1 := abs_le.mp h1; have h2 := abs_le.mp h2; have h3 := abs_le.mp h3
    rw [abs_le]; constructor <;> norm_num at * <;> linarith
  have c0 := abs_le.mp (one (u 0) (v 0) a0 b0)
  have c1 := abs_le.mp (one (u 1) (v 1) a1 b1)
  have c2 := abs_le.mp (one (u 2) (v 2) a2 b2)
  rw [abs_le]; constructor <;> norm_num at * <;> linarith

/-- One entry of the table. -/
theorem ent_near {D : Dat} (hu : ∀ i : Label, unitOk D i = true) (t : List ℕ) (i j : Label) :
    (((fld (t.getD i.val 0) j.val : ℕ) : ℝ) / 16384 - 1 - ⟪tabC D i, tabC D j⟫) ^ 2 ≤ (32769 * ((sqN (dfI D t i j).natAbs : ℕ) : ℝ) + 32769 * 2 ^ 89) / 2 ^ 151 := by
  have h := dot_near (hu i) (hu j)
  have e : ((sqN (dfI D t i j).natAbs : ℕ) : ℝ) = ((dfI D t i j : ℤ) : ℝ) ^ 2 := by
    have n : (((dfI D t i j).natAbs : ℕ) : ℝ) = |((dfI D t i j : ℤ) : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    show (((dfI D t i j).natAbs * (dfI D t i j).natAbs : ℕ) : ℝ) = _
    rw [Nat.cast_mul, n, abs_mul_abs_self, sq]
  have d : ((dfI D t i j : ℤ) : ℝ) = dotI (xP D i) (xP D j) - (((fld (t.getD i.val 0) j.val : ℕ) : ℝ) - 16384) * 2 ^ 54 := by
    have : dfI D t i j = dotI (xP D i) (xP D j) - (((fld (t.getD i.val 0) j.val : ℕ) : ℤ) - 16384) * 18014398509481984 := by
      unfold dfI; rw [Int.subNatNat_eq_coe]; rfl
    rw [this]; push_cast; norm_num
  rw [e]
  generalize ((dfI D t i j : ℤ) : ℝ) = x at *
  generalize ((dotI (xP D i) (xP D j) : ℤ) : ℝ) = z at *
  generalize ⟪tabC D i, tabC D j⟫ = p at *
  generalize ((fld (t.getD i.val 0) j.val : ℕ) : ℝ) = f at *
  set δ := 2 ^ 68 * p - z with hδ
  have k : f / 16384 - 1 - p = -(x + δ) / 2 ^ 68 := by rw [d, hδ]; field_simp; ring
  have δ2 : δ ^ 2 ≤ 2 ^ 74 := by
    rw [← sq_abs]
    calc _ ≤ (2 ^ 37 : ℝ) ^ 2 := by gcongr
      _ = 2 ^ 74 := by norm_num
  rw [k, div_pow, neg_sq, div_le_div_iff₀ (by positivity) (by positivity)]
  have m : (x + δ) ^ 2 * 32768 ≤ 32769 * x ^ 2 + 32769 * 32768 * δ ^ 2 := by nlinarith [sq_nonneg (x - 32768 * δ)]
  have m2 : (x + δ) ^ 2 * 32768 ≤ 32769 * x ^ 2 + 32769 * 2 ^ 89 := by nlinarith
  calc (x + δ) ^ 2 * 2 ^ 151 = ((x + δ) ^ 2 * 32768) * 2 ^ 136 := by ring
    _ ≤ (32769 * x ^ 2 + 32769 * 2 ^ 89) * 2 ^ 136 := by gcongr
    _ = _ := by ring

/-- The distance between the rounded and the exact products of a table. -/
theorem tab_err {TT : List Tb} {k : ℕ} {D : Dat} (hs : ∀ i j, tv TT k i j = tv TT k j i) (hu : ∀ i : Label, unitOk D i = true) :
    pairs (fun i j => (tv TT k i j - product (tabC D) i j) ^ 2) ≤ (32769 * (errN D (TT.getD k t00).r : ℝ) + 9830700 * 2 ^ 89) / 2 ^ 151 := by
  have E : (errN D (TT.getD k t00).r : ℝ) = pairs fun i j => ((sqN (dfI D (TT.getD k t00).r j i).natAbs : ℕ) : ℝ) := by
    rw [pairs_nat (fun i j => ((sqN (dfI D (TT.getD k t00).r i j).natAbs : ℕ) : ℝ)) _ fun i j _ => rfl]
    simp only [errN, sumN_eq]; push_cast; rfl
  have h : pairs (fun i j => (tv TT k i j - product (tabC D) i j) ^ 2) ≤
      pairs fun i j => 32769 / 2 ^ 151 * ((sqN (dfI D (TT.getD k t00).r j i).natAbs : ℕ) : ℝ) + 32769 * 2 ^ 89 / 2 ^ 151 :=
    pairs_mono fun i j _ => by
      have a := ent_near hu (TT.getD k t00).r j i
      have s : product (tabC D) i j = ⟪tabC D j, tabC D i⟫ := real_inner_comm ..
      rw [hs i j, s]
      refine a.trans (le_of_eq ?_)
      ring
  rw [pairs_add, pairs_mul, pairs_const, ← E] at h
  refine h.trans (le_of_eq ?_)
  ring

/-- **The bound of the table leads into the ball.** -/
theorem link_ball {TT : List Tb} {k : ℕ} {D : Dat} {M r A : ℕ} (hs : ∀ i j, tv TT k i j = tv TT k j i) (h : linkK D (TT.getD k t00) M r A = true)
    {Y : Config} (hY : ∀ i, ‖Y i‖ = 1) {ρ : Equiv.Perm Label} (n : pairs (fun i j => (product Y (ρ i) (ρ j) - tv TT k i j) ^ 2) < bv TT k) :
    Glue.Phys (tabC D) ((r : ℝ) / 10000) Y := by
  simp only [linkK, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hu : ∀ i : Label, unitOk D i = true := fun i => allN_sound h1 i i.isLt
  have A0 : (0 : ℝ) < A := by exact_mod_cast Nat.blt_eq.mp h3
  have h4 := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true h4)
  have h5 := (Nat.cast_lt (α := ℝ)).mpr (Nat.blt_eq.mp h5)
  have h6 := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true h6)
  simp only [Nat.mul_eq, Nat.add_eq, Nat.pow_eq] at h4 h5 h6
  push_cast at h4 h5 h6
  have b : bv TT k = ((TT.getD k t00).b : ℝ) / 2 ^ 28 := rfl
  have e := tab_err hs hu
  generalize (errN D (TT.getD k t00).r : ℝ) = E at *
  generalize ((TT.getD k t00).b : ℝ) = B at *
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have g := gram_of_near (a := 1 / (A : ℝ)) (G := (M : ℝ) / 1000 * (r / 10000) - (r / 10000) ^ 2 / 2) (by positivity) e (by
    rw [b, one_div_one_div]
    have p : (0 : ℝ) < A * 2 ^ 151 * 200000000 := by positivity
    refine le_of_mul_le_mul_right ?_ p
    have l : ((1 + 1 / (A : ℝ)) * (B / 2 ^ 28) + (1 + (A : ℝ)) * ((32769 * E + 9830700 * 2 ^ 89) / 2 ^ 151)) * (A * 2 ^ 151 * 200000000) =
        200000000 * ((A + 1) * B * 2 ^ 123 + A * (A + 1) * (32769 * E + 9830700 * 2 ^ 89)) := by field_simp; ring
    have m : ((M : ℝ) / 1000 * (r / 10000) - (r / 10000) ^ 2 / 2) * (A * 2 ^ 151 * 200000000) = A * 2 ^ 151 * (20 * (M * r)) - A * 2 ^ 151 * (r * r) := by ring
    rw [l, m]; linarith) n
  exact Glue.phys_of_gram (fun i => tab_unit (hu i)) (tab_frameS hu h2) hY g (by nlinarith) (by positivity) le_rfl (by linarith)

/-- The table `k` of the list leads into the ball of radius `R` around `X`. -/
def Linked (TT : List Tb) (k : ℕ) (X : Config) (R : ℝ) : Prop :=
  ∀ Y : Config, (∀ i, ‖Y i‖ = 1) → ∀ ρ : Equiv.Perm Label, pairs (fun i j => (product Y (ρ i) (ρ j) - tv TT k i j) ^ 2) < bv TT k → Glue.Phys X R Y
theorem Linked.of {TT : List Tb} (hT : TT.all symK = true) {k : ℕ} (hk : k < TT.length) {D : Dat} {M r A : ℕ} (h : linkK D (TT.getD k t00) M r A = true) :
    Linked TT k (tabC D) ((r : ℝ) / 10000) := fun _ hY _ n => link_ball (sym_tv hT hk) h hY n

/-- A table that is given by its coordinates only. -/
def dX (x : Nat) : Dat := { x := x, o := 0, s := 0, v := 0, u := 0, b := 0, y := fun _ => 0, c := 0, rows := 0, W := ⟨0, 0, 0⟩, R2 := 0, la := 0 }
theorem tabC_x {D : Dat} {x : ℕ} (h : D.x = x) : tabC (dX x) = tabC D := by subst h; rfl
/-- All tables of a list with their numbers `(x, M, r, A)`. -/
def linksK : List Tb → List (Nat × Nat × Nat × Nat) → Bool
  | [], [] => true
  | T :: TT, (x, M, r, A) :: l => linkK (dX x) T M r A && linksK TT l
  | _, _ => false
theorem links_sound : ∀ {TT : List Tb} {l : List (ℕ × ℕ × ℕ × ℕ)}, linksK TT l = true → TT.length = l.length ∧
    ∀ k < TT.length, linkK (dX (l.getD k (0, 0, 0, 0)).1) (TT.getD k t00) (l.getD k (0, 0, 0, 0)).2.1 (l.getD k (0, 0, 0, 0)).2.2.1 (l.getD k (0, 0, 0, 0)).2.2.2 = true
  | [], [], _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | T :: TT, (x, M, r, A) :: l, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨e, s⟩ := links_sound h2
    refine ⟨by simp [e], fun k hk => ?_⟩
    cases k with
    | zero => exact h1
    | succ k => exact s k (by simpa using hk)
/-- Every table of a tested list leads into its ball. -/
theorem linked_all {TT : List Tb} {l : List (ℕ × ℕ × ℕ × ℕ)} (hT : TT.all symK = true) (h : linksK TT l = true) {k : ℕ} (hk : k < TT.length) :
    Linked TT k (tabC (dX (l.getD k (0, 0, 0, 0)).1)) (((l.getD k (0, 0, 0, 0)).2.2.1 : ℝ) / 10000) := .of hT hk ((links_sound h).2 k hk)

/-- **A remaining hull leads into the balls.** -/
theorem snear_of_valley {TT : List Tb} {r n : ℕ} (v : Valley TT r) {X : Fin n → Config} {R : Fin n → ℝ} (hn : TT.length = n) (L : ∀ t : Fin n, Linked TT t (X t) (R t)) :
    SNear (Glue.Balls X R) r := by
  subst hn
  intro Y hY A hA
  obtain ⟨k, hk, ρ, h⟩ := v Y hY A hA
  exact ⟨Equiv.refl _, ⟨k, hk⟩, L ⟨k, hk⟩ Y hY.1.2 ρ h⟩
end T25.Tab
#print axioms T25.Tab.link_ball
#print axioms T25.Tab.snear_of_valley
#print axioms T25.Tab.linked_all
