import T25.EightCap

/-! # Every hull degree is below 9

Three kinds of certificates: no degree is 10 or more (`card_lt`), no vertex of degree at least 9 besides another one of degree at least 8 (`card_pair`),
and `shut_cap9`: exactly one vertex of degree 9 and all others at most 7, stars checked word by word (the letter 3 stands for the degrees 7 and 9). -/
noncomputable section
namespace T25.C8
open Finset T25.Hull27 T25.Cls CaseGeometry
open scoped Classical

variable {T : Atlas} {C : CD} {O : List ℕ} {n K : ℕ → ℕ} {a8 a9 P8 k8 P9 k9 s : ℕ}

/-- linear lower bound of the gains, with two additional gains at two different vertices -/
theorem gain_two {N : Label → ℕ} {g : ℕ → ℕ} {α t δ ε m l : ℕ} (deg : ∀ x, 4 ≤ N x) (cnt : ∑ x, N x = 138)
    (low : ∀ h, 4 ≤ h → α + t * h ≤ g h + 4 * t) (top : ∀ h, 4 ≤ h → m ≤ h → α + t * h + δ ≤ g h + 4 * t)
    (mid : ∀ h, 4 ≤ h → l ≤ h → α + t * h + ε ≤ g h + 4 * t) {v u : Label} (ne : v ≠ u) (no : m ≤ N v) (nu : l ≤ N u) :
    25 * α + 38 * t + δ + ε ≤ ∑ x, g (N x) := by
  have s : ∑ x, (α + t * N x + ((if x = v then δ else 0) + (if x = u then ε else 0))) ≤ ∑ x, (g (N x) + 4 * t) := by
    refine sum_le_sum fun x _ => ?_
    by_cases e : x = v
    · subst e; rw [if_pos rfl, if_neg ne]; exact top _ (deg x) no
    · by_cases f : x = u
      · subst f; rw [if_neg e, if_pos rfl, zero_add]; exact mid _ (deg x) nu
      · rw [if_neg e, if_neg f]; exact low _ (deg x)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, cnt, sum_const, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, smul_eq_mul,
    sum_ite_eq' univ v, sum_ite_eq' univ u, if_pos (mem_univ v), if_pos (mem_univ u)] at s
  omega

/-- **A certificate against a vertex of degree at least `m` and another one of degree at least `l`.** -/
theorem card_pair {α t δ ε m l : ℕ} (ok : OK C) (W : StarsOK C a8 a9 P8 k8 P9 k9 s)
    (low : ∀ h, 4 ≤ h → α + t * h ≤ C.g h + 4 * t) (top : ∀ h, 4 ≤ h → m ≤ h → α + t * h + δ ≤ C.g h + 4 * t)
    (mid : ∀ h, 4 ≤ h → l ≤ h → α + t * h + ε ≤ C.g h + 4 * t)
    (neg : C.R ≤ (25 * α + 38 * t + δ + ε : ℕ) * (2 ^ 30 * 1000000)) (h07 : Known) :
    ∀ Y, minimizes Y → ∀ (A : Faceted Y) (v u : Label), v ≠ u → m ≤ (A.atlas.nbr v).card → (A.atlas.nbr u).card < l := by
  refine fun Y hY A v u ne hv => not_le.mp fun hu => ?_
  obtain ⟨deg, cnt⟩ := degrees h07 hY A
  have a := total h07 ok W hY A
  have b : ((25 * α + 38 * t + δ + ε : ℕ) : ℤ) ≤ (∑ x, C.g (A.atlas.nbr x).card : ℕ) := Int.ofNat_le.mpr (gain_two deg cnt low top mid ne hv hu)
  exact absurd (neg.trans (mul_le_mul_of_nonneg_right b (by norm_num))) (not_le.mpr a)

/-- `CapOK` with degrees up to 9 -/
structure CapOK9 (C : CD) (O : List ℕ) (n K : ℕ → ℕ) : Prop where
  z : C.z = 0
  small : ∀ h ∈ O, 4 ≤ h ∧ h ≤ 9
  room : ∀ h ∈ O, ∀ e < 4, n e ≤ byt (K h) e + (if min (h - 4) 3 = e then 1 else 0) ∨ h ≤ byt (K h) e
  words : ∀ h ∈ O, words (leaf C.D (C.Lb h) (C.B h) 0 0 h) (K h) h 0 0 0 = true
  labs : ∀ h ∈ O, labs C.D.d C.m 0 (C.g h) (C.B h) C.Q [0, 1, 2, 3] (min (h - 4) 3) 256 = true
  big : ∀ h ∈ O, ∀ a < 256, tb (C.B h) 32 4294967295 a < 7 * 2 ^ 24 ∨ 9 * 2 ^ 24 ≤ tb (C.B h) 32 4294967295 a

theorem CapOK9.stars (W : CapOK9 C O n K) (r : T.Regular) (mem : ∀ v, (T.nbr v).card ∈ O)
    (cap : ∀ e < 4, (univ.filter fun x => dc T x = e).card ≤ n e) : StarsC T C.D C.Lb C.B := by
  intro v u e
  have h4 := nbr_pos r v
  have ok := W.words _ (mem v)
  have z : pack (fun _ => 0) = 0 := rfl
  rw [← z] at ok
  have s := words_sound (T.nbr v).card 0 0 (fun _ => 0) ok (wd T v u) (fun i _ => dc_lt T _) (fun d hd => by
    rw [zero_add]
    have l : cnt (wd T v u) (T.nbr v).card d ≤ (T.nbr v).card := (card_filter_le _ _).trans_eq (card_range _)
    rcases W.room _ (mem v) d hd with b | b
    · have a := cnt_le r e d
      have c := cap d hd
      rw [dc] at a; omega
    · omega)
  rw [zero_add, pow_zero, one_mul] at s
  exact leaf_sound (by omega) (fun i _ => dc_lt T _) s

theorem CapOK9.loc (W : CapOK9 C O n K) (r : T.Regular) (pure : T.Pure) (mem : ∀ v, (T.nbr v).card ∈ O)
    (cap : ∀ e < 4, (univ.filter fun x => dc T x = e).card ≤ n e) : Loc C T (lc T C.Lb) := by
  have S := W.stars r mem cap
  have h4 v := nbr_pos r v
  have low v : (∀ o ∈ [0, 1, 2, 3], dc T v + 4 * o + 16 * lc T C.Lb v ∈ C.Q) ∧
      2 * (C.m + wt C.D.d (16 * lc T C.Lb v)) * 3141593 + ((dc T v + 4) * 0 + C.g (T.nbr v).card) * 1000000 ≤
        tb (C.B (T.nbr v).card) 32 4294967295 (lc T C.Lb v) * 1000000 := by
    obtain ⟨u, hu⟩ : (T.nbr v).Nonempty := card_pos.mp (by have := h4 v; omega)
    have a := starc_le r pure S (fun _ _ => false) (Atlas.mem_nbr.mp hu)
    have b : ∑ x ∈ T.nbr v, cval T C.D (lc T C.Lb) (fun _ _ => false) v x ≤ ∑ _x ∈ T.nbr v, (2 ^ 24 - 1) :=
      sum_le_sum fun x _ => Nat.le_sub_one_of_lt (ent_lt _ _)
    rw [sum_const, smul_eq_mul] at b
    have c : (T.nbr v).card * (2 ^ 24 - 1) ≤ 9 * (2 ^ 24 - 1) := Nat.mul_le_mul_right _ (W.small _ (mem v)).2
    exact labs_sound (W.labs _ (mem v)) _ (lc_lt v) ((W.big _ (mem v) _ (lc_lt v)).resolve_right (by omega))
  refine ⟨fun v o ho => (low v).1 o (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega), fun v x e => winc_used r pure S e, fun y v => ?_⟩
  obtain ⟨u, hu⟩ : (T.nbr v).Nonempty := card_pos.mp (by have := h4 v; omega)
  have a := starc_le r pure S y (Atlas.mem_nbr.mp hu)
  have b := (low v).2
  rw [W.z]
  rw [mul_zero] at b ⊢
  exact b.trans (Nat.mul_le_mul_right _ a)

/-- the sum over the vertices, if one has degree 9 and all others at most 7 -/
theorem sum_iso {Y : Config} (A : Faceted Y) (lo : ∀ v, 4 ≤ (A.atlas.nbr v).card) (hi : ∀ v, (A.atlas.nbr v).card ≤ 7 ∨ (A.atlas.nbr v).card = 9) (g : ℕ → ℕ) :
    ∑ v, g (A.atlas.nbr v).card = nd A 4 * g 4 + nd A 5 * g 5 + nd A 6 * g 6 + nd A 7 * g 7 + nd A 9 * g 9 := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := ({4, 5, 6, 7, 9} : Finset ℕ)) (g := fun v => (A.atlas.nbr v).card) (fun v _ => by
    have := lo v; have := hi v; simp only [mem_insert, mem_singleton]; omega)]
  have e (h : ℕ) : ∑ v ∈ univ.filter (fun v => (A.atlas.nbr v).card = h), g (A.atlas.nbr v).card = nd A h * g h := by
    rw [sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2], sum_const, smul_eq_mul]; rfl
  simp only [e]
  simp only [sum_insert, sum_singleton, mem_insert, mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
  ring

/-- no minimizer with one vertex of degree 9 and all others at most 7 has the numbers `Q n4 n7` of vertices of degree 4 and 7 -/
def Shut9 (Q : ℕ → ℕ → Prop) : Prop :=
  ∀ Y, minimizes Y → ∀ A : Faceted Y, (∀ v, (A.atlas.nbr v).card ≤ 7 ∨ (A.atlas.nbr v).card = 9) → nd A 9 = 1 → ¬ Q (nd A 4) (nd A 7)

/-- **A certificate for exactly one vertex of degree 9.** -/
theorem shut_cap9 {G : ℕ} {Q : ℕ → ℕ → Prop} (ok : OK C) (W : CapOK9 C O n K) (neg : C.R ≤ (G : ℤ) * (2 ^ 30 * 1000000))
    (ar : ∀ a b c d : ℕ, a + b + c + d = 24 → a * 4 + b * 5 + c * 6 + d * 7 = 129 → Q a d →
      ((4 ∈ O ∨ a = 0) ∧ (5 ∈ O ∨ b = 0) ∧ (6 ∈ O ∨ c = 0) ∧ (7 ∈ O ∨ d = 0) ∧ 9 ∈ O) ∧ (a ≤ n 0 ∧ b ≤ n 1 ∧ c ≤ n 2 ∧ d + 1 ≤ n 3) ∧
      G ≤ a * C.g 4 + b * C.g 5 + c * C.g 6 + d * C.g 7 + C.g 9) (h07 : Known) : Shut9 Q := by
  intro Y hY A le one q
  obtain ⟨deg, cnt⟩ := degrees h07 hY A
  have e1 := sum_iso A deg le (fun _ => 1)
  have e2 := sum_iso A deg le (fun h => h)
  have e3 := sum_iso A deg le C.g
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at e1
  rw [cnt] at e2
  rw [one] at e1 e2 e3
  beta_reduce at e1 e2
  obtain ⟨⟨o4, o5, o6, o7, o9⟩, ⟨n0, n1, n2, n3⟩, b⟩ := ar (nd A 4) (nd A 5) (nd A 6) (nd A 7) (by omega) (by omega) q
  have mem v : (A.atlas.nbr v).card ∈ O := by
    have a := deg v; have c := le v
    have k h (e : (A.atlas.nbr v).card = h) := nd_pos A e
    obtain h | h | h | h | h : (A.atlas.nbr v).card = 4 ∨ (A.atlas.nbr v).card = 5 ∨ (A.atlas.nbr v).card = 6 ∨ (A.atlas.nbr v).card = 7 ∨
      (A.atlas.nbr v).card = 9 := by omega
    all_goals have p := k _ h; rw [h]
    · exact o4.resolve_right (by omega)
    · exact o5.resolve_right (by omega)
    · exact o6.resolve_right (by omega)
    · exact o7.resolve_right (by omega)
    · exact o9
  have l : (univ.filter fun x => dc A.atlas x = 0).card ≤ nd A 4 ∧ (univ.filter fun x => dc A.atlas x = 1).card ≤ nd A 5 ∧
      (univ.filter fun x => dc A.atlas x = 2).card ≤ nd A 6 ∧ (univ.filter fun x => dc A.atlas x = 3).card ≤ nd A 7 + nd A 9 := by
    refine ⟨card_le_card fun x hx => ?_, card_le_card fun x hx => ?_, card_le_card fun x hx => ?_, (card_le_card fun x hx => ?_).trans (card_union_le _ _)⟩ <;>
    · have a := (mem_filter.mp hx).2
      have b := deg x; have c := le x
      unfold dc at a
      simp only [mem_union, mem_filter, mem_univ, true_and]
      omega
  obtain ⟨l0, l1, l2, l3⟩ := l
  have caps : ∀ e < 4, (univ.filter fun x => dc A.atlas x = e).card ≤ n e := fun e he => by
    have : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact l0.trans n0
    · exact l1.trans n1
    · exact l2.trans n2
    · exact l3.trans (by omega)
  have cap := h07.s19 Y hY
  have fac := h07.s15 Y hY A
  have hh : (0 : ℝ) ≤ cap% := by norm_num
  have r := A.regular hY.1 hh cap fac deg
  have pure := A.pure_atlas hY.1 hh cap fac
  have t := total_loc h07 ok (W.loc r pure mem caps) hY A
  have c : G ≤ ∑ x, C.g (A.atlas.nbr x).card := by rw [e3, one_mul]; exact b
  exact absurd (neg.trans (mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr c) (by norm_num))) (not_le.mpr t)

/-- **Every hull degree is below 9.** -/
theorem below9 {Q : ℕ → ℕ → Prop} (ten : ∀ Y, minimizes Y → ∀ (A : Faceted Y) (v : Label), (A.atlas.nbr v).card < 10)
    (pair : ∀ Y, minimizes Y → ∀ (A : Faceted Y) (v u : Label), v ≠ u → 9 ≤ (A.atlas.nbr v).card → (A.atlas.nbr u).card < 8)
    (one : Shut9 Q) (all : ∀ x y, Q x y) : ∀ Y, minimizes Y → ∀ (A : Faceted Y) (v : Label), (A.atlas.nbr v).card < 9 := by
  refine fun Y hY A v => not_le.mp fun no => ?_
  have e : (A.atlas.nbr v).card = 9 := by have := ten Y hY A v; omega
  have le u : (A.atlas.nbr u).card ≤ 7 ∨ (A.atlas.nbr u).card = 9 := by
    by_cases h : v = u
    · exact .inr (h ▸ e)
    · exact .inl (by have := pair Y hY A v u h no; omega)
  refine one Y hY A le ?_ (all _ _)
  rw [nd, card_eq_one]
  refine ⟨v, eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨mem_univ v, e⟩, fun u hu => ?_⟩⟩
  by_contra h
  have := pair Y hY A v u (fun q => h q.symm) no
  have := (mem_filter.mp hu).2
  omega

theorem Shut9.or {P Q : ℕ → ℕ → Prop} (h : Shut9 P) (k : Shut9 Q) : Shut9 fun x y => P x y ∨ Q x y := fun Y hY A le one q =>
  q.elim (h Y hY A le one) (k Y hY A le one)
theorem Shut9.mono {P Q : ℕ → ℕ → Prop} (h : Shut9 P) (k : ∀ x y, Q x y → P x y) : Shut9 Q := fun Y hY A le one q => h Y hY A le one (k _ _ q)
end T25.C8
#print axioms T25.C8.card_pair
#print axioms T25.C8.shut_cap9
#print axioms T25.C8.below9
