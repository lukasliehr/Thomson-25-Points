import T25.OneG

/-! # From a piece to one table of a list

`Tab.near_of`: if the weighted mean of labelled tables passes `tabK`, a configuration whose products are close to the mean is close to one of the tables.
`Tab.Near TT Y` is the conclusion for a whole hull: some table of the list, in some labelling, is closer than its own bound. -/
noncomputable section
namespace T25.Tab
open Finset T25.Face.K T25.One T25.One.K T25.Tab.K CaseGeometry

/-- The products of an active table in the labels of the hull, and its bound. -/
def tw (TT : List Tb) (w : Tw) (i j : Label) : ℝ := (ent TT w (max i j).val (min i j).val : ℝ) / 16384 - 1
def bw (TT : List Tb) (w : Tw) : ℝ := ((TT.getD w.k t00).b : ℝ) / 2 ^ 28

theorem pairs_sum' (f : Label → Label → ℝ) : pairs f = ∑ q : Label × Label, if q.1 < q.2 then f q.1 q.2 else 0 := (Fintype.sum_prod_type' _).symm
theorem pairs_cs (f g : Label → Label → ℝ) : (pairs fun i j => f i j * g i j) ^ 2 ≤ (pairs fun i j => f i j ^ 2) * pairs fun i j => g i j ^ 2 := by
  simp only [pairs_sum']
  have h := sum_mul_sq_le_sq_mul_sq univ (fun q : Label × Label => if q.1 < q.2 then f q.1 q.2 else 0) (fun q => if q.1 < q.2 then g q.1 q.2 else 0)
  have e : ∀ c : Prop, ∀ [Decidable c], ∀ a b : ℝ, (if c then a else 0) * (if c then b else 0) = if c then a * b else 0 := fun c _ a b => by split_ifs <;> simp
  have e2 : ∀ c : Prop, ∀ [Decidable c], ∀ a : ℝ, (if c then a else 0) ^ 2 = if c then a ^ 2 else 0 := fun c _ a => by split_ifs <;> simp
  simpa only [e, e2] using h

theorem dfN_sq (x y : ℕ) : ((sqN (dfN x y) : ℕ) : ℝ) = ((x : ℝ) - y) ^ 2 := by
  have k : ((dfN x y : ℕ) : ℝ) = |(x : ℝ) - y| := by
    unfold dfN
    rcases le_total x y with h | h
    · have h' : (x : ℝ) ≤ y := by exact_mod_cast h
      rw [show Nat.sub x y = 0 from Nat.sub_eq_zero_of_le h, show Nat.sub y x = y - x from rfl, abs_of_nonpos (sub_nonpos.mpr h')]
      simp only [Nat.add_eq, Nat.zero_add]; rw [Nat.cast_sub h]; ring
    · have h' : (y : ℝ) ≤ x := by exact_mod_cast h
      rw [show Nat.sub y x = 0 from Nat.sub_eq_zero_of_le h, show Nat.sub x y = x - y from rfl, abs_of_nonneg (sub_nonneg.mpr h')]
      simp only [Nat.add_eq, Nat.add_zero]; rw [Nat.cast_sub h]
  show ((dfN x y * dfN x y : ℕ) : ℝ) = _
  rw [Nat.cast_mul, k, abs_mul_abs_self]; ring

/-- The sums of a list over its tables. -/
theorem list_sums (TT : List Tb) (m i j : ℕ) (x : ℝ) : ∀ L : List Tw,
    (L.map fun w => (w.n : ℝ) * (x - ((ent TT w i j : ℝ) / 16384 - 1)) ^ 2).sum =
      (sn L : ℝ) * (x - ((m : ℝ) / 16384 - 1)) ^ 2 - 2 * ((x - ((m : ℝ) / 16384 - 1)) * (((aE TT i j L : ℝ) - sn L * m) / 16384)) + (vE TT m i j L : ℝ) / 2 ^ 28
  | [] => by simp [sn, aE, vE]
  | w :: L => by
    have h := list_sums TT m i j x L
    have d := dfN_sq (ent TT w i j) m
    simp only [List.map_cons, List.sum_cons, h, sn, aE, vE, Nat.add_eq, Nat.mul_eq]
    push_cast
    rw [d]
    ring
theorem sb_eq (TT : List Tb) : ∀ L : List Tw, (sb TT L : ℝ) = 2 ^ 28 * (L.map fun w => (w.n : ℝ) * bw TT w).sum
  | [] => by simp [sb]
  | w :: L => by simp only [sb, List.map_cons, List.sum_cons, Nat.add_eq, Nat.mul_eq]; push_cast; rw [sb_eq TT L, bw]; ring
theorem list_pairs (f : Tw → Label → Label → ℝ) : ∀ L : List Tw, pairs (fun i j => (L.map fun w => f w i j).sum) = (L.map fun w => pairs (f w)).sum
  | [] => by simp [pairs]
  | w :: L => by simp only [List.map_cons, List.sum_cons, pairs_add, list_pairs f L]

/-- **A distance below `g` from the mean puts one of the tables below its bound.** -/
theorem near_of {TT : List Tb} {L : List Tw} {N : ℕ} {t : List ℕ} {g s : ℕ} (H : tabK TT L N t g s = true) {G : Label → Label → ℝ}
    (h : pairs (fun i j => (G i j - tau t i j) ^ 2) < (g : ℝ) / 2 ^ 28) :
    ∃ w ∈ L, prmK w.p = true ∧ w.k < TT.length ∧ pairs (fun i j => (G i j - tw TT w i j) ^ 2) < bw TT w := by
  simp only [tabK, Bool.and_eq_true, List.all_eq_true] at H
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := H
  have h1 := Nat.eq_of_beq_eq_true h1
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.le_of_ble_eq_true h2
  have h4 := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true h4)
  have h5 := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_ble_eq_true h5)
  simp only [Nat.mul_eq, Nat.add_eq] at h4 h5
  push_cast at h4 h5
  by_contra! no
  -- all tables are far
  have far : (L.map fun w => (w.n : ℝ) * bw TT w).sum ≤ (L.map fun w => (w.n : ℝ) * pairs (fun i j => (G i j - tw TT w i j) ^ 2)).sum :=
    List.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (no w hw (h3 w hw |>.1) (Nat.le_of_ble_eq_true (h3 w hw).2)) (Nat.cast_nonneg _)
  set ρ : Label → Label → ℝ := fun i j => ((aE TT (max i j).val (min i j).val L : ℝ) - N * (fld (t.getD (max i j).val 0) (min i j).val : ℕ)) / 16384 with hρ
  set V : Label → Label → ℝ := fun i j => (vE TT (fld (t.getD (max i j).val 0) (min i j).val) (max i j).val (min i j).val L : ℝ) with hV
  have one : ∀ i j, (L.map fun w => (w.n : ℝ) * (G i j - tw TT w i j) ^ 2).sum =
      (N : ℝ) * (G i j - tau t i j) ^ 2 + (-2 * ((G i j - tau t i j) * ρ i j) + 1 / 2 ^ 28 * V i j) := fun i j => by
    have := list_sums TT (fld (t.getD (max i j).val 0) (min i j).val) (max i j).val (min i j).val (G i j) L
    rw [h1] at this
    simp only [tw, tau, hρ, hV]
    rw [this]; ring
  have sum : (L.map fun w => (w.n : ℝ) * pairs (fun i j => (G i j - tw TT w i j) ^ 2)).sum =
      N * pairs (fun i j => (G i j - tau t i j) ^ 2) + (-2 * pairs (fun i j => (G i j - tau t i j) * ρ i j) + 1 / 2 ^ 28 * pairs V) := by
    rw [show (fun w : Tw => (w.n : ℝ) * pairs (fun i j => (G i j - tw TT w i j) ^ 2)) = fun w => pairs (fun i j => (w.n : ℝ) * (G i j - tw TT w i j) ^ 2) from
      funext fun w => (pairs_mul _ _).symm, ← list_pairs, pairs_congr fun i j _ => one i j, pairs_add, pairs_add, pairs_mul, pairs_mul, pairs_mul]
  -- the numbers of the test
  have R : (rrK TT L N t : ℝ) = 2 ^ 28 * pairs fun i j => ρ i j ^ 2 := by
    rw [← pairs_mul, pairs_nat (fun i j => ((sqN (dfN (aE TT i j L) (N * fld (t.getD i 0) j)) : ℕ) : ℝ)) _ fun i j ij => by
      rw [dfN_sq]; simp only [hρ, max_eq_right ij.le, min_eq_left ij.le]; push_cast; ring]
    simp only [rrK, sumN_eq, Nat.mul_eq]; push_cast; rfl
  have VV : (vvK TT L t : ℝ) = pairs V := by
    rw [pairs_nat (fun i j => ((vE TT (fld (t.getD i 0) j) i j L : ℕ) : ℝ)) V fun i j ij => by simp only [hV, max_eq_right ij.le, min_eq_left ij.le]]
    simp only [vvK, sumN_eq]; push_cast; rfl
  rw [R] at h4
  rw [VV, sb_eq] at h5
  have cs := pairs_cs (fun i j => G i j - tau t i j) ρ
  have r0 : 0 ≤ pairs fun i j => ρ i j ^ 2 := by
    refine le_of_eq_of_le ?_ (pairs_mono (f := fun _ _ => 0) fun i j _ => sq_nonneg (ρ i j)); rw [pairs_const]; ring
  generalize pairs (fun i j => (G i j - tau t i j) ^ 2) = x at *
  generalize pairs (fun i j => (G i j - tau t i j) * ρ i j) = y at *
  generalize (pairs fun i j => ρ i j ^ 2) = r at *
  generalize pairs V = v at *
  generalize (L.map fun w => (w.n : ℝ) * bw TT w).sum = b at *
  rw [sum] at far
  have y1 : y ^ 2 ≤ ((s : ℝ) / 2 ^ 28) ^ 2 := by
    refine cs.trans ((mul_le_mul_of_nonneg_right h.le r0).trans ?_)
    rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have y2 := (abs_le_of_sq_le_sq' y1 (by positivity)).1
  have x2 : (N : ℝ) * x < N * (g / 2 ^ 28) := mul_lt_mul_of_pos_left h (by linarith)
  have g2 : (2 : ℝ) ^ 28 * (N * (g / 2 ^ 28)) = N * g := by field_simp
  have s2 : (2 : ℝ) ^ 28 * (s / 2 ^ 28) = s := by field_simp
  have v2 : (2 : ℝ) ^ 28 * (1 / 2 ^ 28 * v) = v := by field_simp
  have far := mul_le_mul_of_nonneg_left far (by positivity : (0 : ℝ) ≤ 2 ^ 28)
  have x3 := mul_lt_mul_of_pos_left x2 (by positivity : (0 : ℝ) < 2 ^ 28)
  have y3 := mul_le_mul_of_nonneg_left y2 (by positivity : (0 : ℝ) ≤ 2 ^ 28)
  rw [mul_add, mul_add, v2] at far
  rw [g2] at x3
  rw [mul_neg, s2] at y3
  linarith

/-! ### Labellings -/
/-- Table number `k` of the list: the product of its labels `i`, `j`, and its bound. -/
def tv (TT : List Tb) (k : ℕ) (i j : Label) : ℝ := (fld ((TT.getD k t00).r.getD i.val 0) j.val : ℝ) / 16384 - 1
def bv (TT : List Tb) (k : ℕ) : ℝ := ((TT.getD k t00).b : ℝ) / 2 ^ 28
/-- Some table of the list, in some labelling, is closer than its bound. -/
def Near (TT : List Tb) (Y : Config) : Prop :=
  ∃ k < TT.length, ∃ ρ : Equiv.Perm Label, pairs (fun i j => (product Y (ρ i) (ρ j) - tv TT k i j) ^ 2) < bv TT k

theorem sym_tv {TT : List Tb} (h : TT.all symK = true) {k : ℕ} (hk : k < TT.length) (i j : Label) : tv TT k i j = tv TT k j i := by
  have s := List.all_eq_true.mp h (TT.getD k t00) (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk)
  have e : ∀ a b : Label, b < a → tv TT k a b = tv TT k b a := fun a b ab => by
    unfold tv; rw [Nat.eq_of_beq_eq_true (allN_sound (allN_sound s a a.isLt) b (Fin.lt_def.mp ab))]
  rcases lt_trichotomy i j with l | l | l
  · exact (e j i l).symm
  · rw [l]
  · exact e i j l

theorem pairs_perm (π : Equiv.Perm Label) (f : Label → Label → ℝ) (h : ∀ i j, f i j = f j i) : pairs (fun i j => f (π i) (π j)) = pairs f := by
  have a := offdiag f h
  have b := offdiag (fun i j => f (π i) (π j)) fun i j => h _ _
  have c : (∑ i, ∑ j, if i ≠ j then f (π i) (π j) else 0) = ∑ i, ∑ j, if i ≠ j then f i j else 0 := by
    refine (sum_congr rfl fun i _ => ?_).trans (Equiv.sum_comp π fun i => ∑ j, if i ≠ j then f i j else 0)
    refine (sum_congr rfl fun j _ => ?_).trans (Equiv.sum_comp π fun j => if π i ≠ j then f (π i) j else 0)
    simp only [ne_eq, π.injective.eq_iff]
  linarith

theorem bits_sub (p : ℕ) : ∀ n b : ℕ, (K.bits p n).testBit b = true → ∃ i < n, lbl p i = b
  | 0, b, h => by simp [K.bits] at h
  | n + 1, b, h => by
    rw [K.bits, show Nat.lor (K.bits p n) (Nat.pow 2 (lbl p n)) = K.bits p n ||| 2 ^ lbl p n from rfl, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow] at h
    rcases h with h | h
    · obtain ⟨i, hi, e⟩ := bits_sub p n b h; exact ⟨i, by omega, e⟩
    · exact ⟨n, by omega, by simpa using h⟩
/-- The label map of an active table is a permutation. -/
theorem prm_sound {p : ℕ} (h : prmK p = true) : ∃ π : Equiv.Perm Label, ∀ i : Label, (π i).val = lbl p i.val := by
  have b := Nat.eq_of_beq_eq_true h
  have full : ∀ b < 25, ∃ i < 25, lbl p i = b := fun c hc => bits_sub p 25 c (by
    rw [b]; have : ∀ c < 25, Nat.testBit 33554431 c = true := by decide
    exact this c hc)
  choose! g g1 g2 using full
  have inj : Function.Injective fun c : Label => (⟨g c, g1 c c.isLt⟩ : Label) := fun a c h => by
    have h := congrArg (fun z : Label => lbl p z.val) h
    exact Fin.ext (by simpa only [g2 a a.isLt, g2 c c.isLt] using h)
  let γ : Equiv.Perm Label := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)
  refine ⟨γ.symm, fun i => ?_⟩
  have e : γ (γ.symm i) = i := γ.apply_symm_apply i
  have e := congrArg Fin.val e
  change g (γ.symm i).val = i.val at e
  rw [← e, g2 _ (γ.symm i).isLt]

/-- **What a piece gives**: a minimizer with the hull `R` and its edges in the box of the piece is near one of the tables. -/
theorem near_piece (kn : Known) {TT : List Tb} (hT : TT.all symK = true) {R : RW} (hR : rowK R = true) {g s : ℕ} {t : List ℕ} {P : PC} {L : List Tw}
    (hP : pieceG g R t P = true) (hL : tabK TT L P.n t g s = true) {Y : Config} (hY : minimizes Y) (A : Faceted Y) {σ : Equiv.Perm Label}
    (f : Fits R A σ) (c : Cells R P.st Y σ) : Near TT Y := by
  have q := G.pieceG_near kn hR hP hY A f c
  have n : (0 : ℝ) ≤ 3 * P.n := by positivity
  have h : pairs (fun i j => (product Y (σ i) (σ j) - tau t i j) ^ 2) < (g : ℝ) / 2 ^ 28 := by
    by_contra! z; exact absurd q (not_lt.mpr (mul_nonneg n (by linarith)))
  obtain ⟨w, -, hp, hk, d⟩ := near_of hL h
  obtain ⟨π, hπ⟩ := prm_sound hp
  refine ⟨w.k, hk, π.symm.trans σ, ?_⟩
  have e : ∀ i j : Label, tw TT w i j = tv TT w.k (π i) (π j) := fun i j => by
    have k : ∀ a b : Label, (ent TT w a.val b.val : ℝ) / 16384 - 1 = tv TT w.k (π a) (π b) := fun a b => by unfold ent tv; rw [hπ, hπ]
    unfold tw; rw [k]
    rcases le_total i j with l | l
    · rw [max_eq_right l, min_eq_left l, sym_tv hT hk]
    · rw [max_eq_left l, min_eq_right l]
  have ps (a b : Label) : product Y a b = product Y b a := real_inner_comm ..
  rw [← pairs_perm π _ fun i j => by rw [sym_tv hT hk i j, ps]]
  refine lt_of_eq_of_lt (pairs_congr fun i j _ => ?_) d
  rw [e]; simp [Equiv.trans_apply]

/-- Every minimizer with the hull `R` and its edges in the cells of `st` is near one of the tables. -/
def NearAt (TT : List Tb) (R : RW) (st : ℕ) : Prop :=
  ∀ Y, minimizes Y → ∀ A : Faceted Y, ∀ σ : Equiv.Perm Label, Fits R A σ → Cells R st Y σ → Near TT Y
theorem NearAt.of_piece (kn : Known) {TT : List Tb} (hT : TT.all symK = true) {R : RW} (hR : rowK R = true) {g s : ℕ} {t : List ℕ} {P : PC} {L : List Tw}
    (hP : pieceG g R t P = true) (hL : tabK TT L P.n t g s = true) : NearAt TT R P.st := fun _ hY A _ f c => near_piece kn hT hR hP hL hY A f c
end T25.Tab
#print axioms T25.Tab.near_of
#print axioms T25.Tab.NearAt.of_piece
