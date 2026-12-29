import T25.LaneTab
/-! What the prices of the lanes say about the slacks of `GenW.Slk`: twice every price is at most the slack. -/
noncomputable section
namespace T25.Lane
open T25.Hull27 T25.Hull27.Atlas T25.Gen Finset
open T25.GenW (tabVal4 pk tabVal4_lt)

/-- budget `j` of a class -/
def budOf (W : GenW.Cls) (j : Nat) : Nat := 2147483647 - W.c / 2 ^ (32 * j) % 2 ^ 32

theorem budOf_ok {T : Atlas} {s : Nat → Label → Nat} {v0 : Label} {W : GenW.Cls} (K : GenW.Slk T s v0 W) {j : Nat} (hj : j < 4) : ∑ v, s j v ≤ budOf W j := by
  obtain ⟨B, hc, hB, sum⟩ := K.bud
  have h := CAP.slot_packSum 32 4 (fun j => 2147483647 - B j) (fun j _ => by norm_num; omega) j hj
  rw [CAP.slot_eq] at h
  unfold budOf
  rw [hc, show pk (fun j => 2147483647 - B j) / 2 ^ (32 * j) % 2 ^ 32 = 2147483647 - B j from h]
  have := sum j hj; have := hB j hj; omega

/-- prices of different stars: half the budget is enough -/
theorem sum_half {α : Type} [Fintype α] [DecidableEq α] {s g : α → Nat} {B : Nat} (S : Finset α) (h : ∀ v ∈ S, 2 * g v ≤ s v) (hB : ∑ v, s v ≤ B) : ∑ v ∈ S, g v ≤ B / 2 := by
  have : 2 * ∑ v ∈ S, g v ≤ B := by
    rw [mul_sum]; exact (sum_le_sum h).trans ((sum_le_sum_of_subset (subset_univ S)).trans hB)
  omega

theorem hfT_fw {t : Tr} {j : Nat} {w : List Nat} {n : Nat} (h : tabVal4 t 3 w.length (wnum w) j ≤ n) : 2 * hfT t j w ≤ n ∧ 2 * hfT t j w.reverse ≤ n := by
  have a := min_le_left (tabVal4 t 3 w.length (wnum w) j) (tabVal4 t 3 w.length (wnum w.reverse) j)
  have b := min_le_right (tabVal4 t 3 w.reverse.length (wnum w.reverse) j) (tabVal4 t 3 w.reverse.length (wnum w.reverse.reverse) j)
  rw [List.length_reverse, List.reverse_reverse] at b
  unfold hfT; rw [List.length_reverse, List.reverse_reverse]; omega

/-- the three prices of a key -/
def wtOf (W : GenW.Cls) (x : Nat) : Nat := if (keyDeg x).count 7 = 0 then hfT W.t2 0 (keyDeg x) else hfT W.t1 0 (keyDeg x)
def p0Of (W : GenW.Cls) (x : Nat) : Nat := hfT W.t2 1 (keyDeg x)
def p1Of (W : GenW.Cls) (x : Nat) : Nat := hfT W.t2 2 (keyDeg x)
theorem wtOf_lt (W : GenW.Cls) (x : Nat) : wtOf W x < 2 ^ 15 := by unfold wtOf; split <;> exact hfT_lt _ _ _
theorem p0Of_lt (W : GenW.Cls) (x : Nat) : p0Of W x < 2 ^ 15 := hfT_lt _ _ _
theorem p1Of_lt (W : GenW.Cls) (x : Nat) : p1Of W x < 2 ^ 15 := hfT_lt _ _ _
theorem gOf_eq (W : GenW.Cls) (x : Nat) : gOf W x = (x + 2 ^ 16 * wtOf W x, p0Of W x + 2 ^ 16 * p1Of W x) := rfl

/-- `v` has a neighbour of degree 7 -/
def Nb7 (T : Atlas) (v : Label) : Prop := ∃ w, T.edge v w ∧ Gen.deg T w = 7

/-- all vertices but one have at most 7 neighbours -/
theorem lone_card {T : Atlas} {v0 v : Label} (lone : Gen.Lone T v0) (hv : v ≠ v0) : (T.nbr v).card ≤ 7 := by
  by_contra q; exact hv (lone v (by omega)).1

theorem price_word {T : Atlas} {s : Nat → Label → Nat} {v0 v u : Label} {W : GenW.Cls} (r : T.Regular) (lone : Gen.Lone T v0) (K : GenW.Slk T s v0 W) (hv : v ≠ v0) (e : T.edge v u)
    {x : Nat} (hd : ∀ d ∈ ((T.word v u).map (min · 7)), 4 ≤ d ∧ d ≤ 7) (hx : x = keyOf ((T.word v u).map (min · 7)) ∨ x = keyOf ((T.word v u).map (min · 7)).reverse) :
    2 * p0Of W x ≤ s 1 v ∧ 2 * p1Of W x ≤ s 2 v ∧ (T.edge v v0 ∨ ¬Nb7 T v → 2 * wtOf W x ≤ s 0 v) := by
  have c7 := lone_card lone hv
  have len : (T.word v u).length = (T.nbr v).card := by simp [Atlas.word]
  have len : ((T.word v u).map (min · 7)).length = Gen.deg T v := by rw [List.length_map, len, Gen.deg_low c7]
  have h4 : 4 ≤ ((T.word v u).map (min · 7)).length := by rw [len, Gen.deg_low c7]; exact r.degree v
  have h7 : ((T.word v u).map (min · 7)).length ≤ 7 := by rw [len, Gen.deg_low c7]; exact c7
  have lw : Gen.letters T v (Gen.deg T v) u = (T.word v u).map (min · 7) := by rw [Gen.deg_low c7, letters_ring, Atlas.word, List.map_map]; rfl
  have hk : keyDeg x = ((T.word v u).map (min · 7)) ∨ keyDeg x = ((T.word v u).map (min · 7)).reverse := hx.imp (fun h => by rw [h, keyDeg_keyOf h4 h7 hd])
    (fun h => by rw [h, keyDeg_keyOf (by rw [List.length_reverse]; exact h4) (by rw [List.length_reverse]; exact h7) (fun d q => hd d (List.mem_reverse.mp q))])
  have t2 : ∀ j < 4, tabVal4 W.t2 3 ((T.word v u).map (min · 7)).length (wnum ((T.word v u).map (min · 7))) j ≤ s j v := fun j hj => by
    have := K.le2 j hj v u hv e; rwa [lw, ← len] at this
  have t1 : T.edge v v0 → ∀ j < 4, tabVal4 W.t1 3 ((T.word v u).map (min · 7)).length (wnum ((T.word v u).map (min · 7))) j ≤ s j v := fun h0 j hj => by
    have := K.le1 j hj v u h0 e; rwa [lw, ← len] at this
  have pick : ∀ {t : Tr} {j n : Nat}, tabVal4 t 3 ((T.word v u).map (min · 7)).length (wnum ((T.word v u).map (min · 7))) j ≤ n → 2 * hfT t j (keyDeg x) ≤ n := fun {t j n} h => by
    rcases hk with q | q <;> rw [q]
    · exact (hfT_fw h).1
    · exact (hfT_fw h).2
  refine ⟨pick (t2 1 (by norm_num)), pick (t2 2 (by norm_num)), fun h => ?_⟩
  have cnt : (keyDeg x).count 7 = ((T.word v u).map (min · 7)).count 7 := by rcases hk with q | q <;> rw [q]; exact List.count_reverse
  have seven : 0 < ((T.word v u).map (min · 7)).count 7 ↔ Nb7 T v := by
    rw [List.count_pos_iff]
    constructor
    · intro m
      obtain ⟨d, hd, q⟩ := List.mem_map.mp m
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hd
      exact ⟨_, ringAt_edge r e i, q⟩
    · rintro ⟨w, ew, q⟩
      have : w ∈ (range (T.nbr v).card).image (T.ringAt v u) := by rw [ringAt_image r e]; exact mem_nbr.mpr ew
      obtain ⟨i, hi, f⟩ := mem_image.mp this
      exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr (mem_range.mp hi), rfl⟩, by rw [f]; exact q⟩
  unfold wtOf
  rw [cnt]
  by_cases c : ((T.word v u).map (min · 7)).count 7 = 0
  · rw [if_pos c]; exact pick (t2 0 (by norm_num))
  · rw [if_neg c]
    have n7 : Nb7 T v := seven.mp (by omega)
    exact pick (t1 (h.resolve_right (fun q => q n7)) 0 (by norm_num))

/-- **the prices of a star that a lane shows** -/
theorem StarAt.le {T : Atlas} {φ : Nat → Label} {s : Nat → Label → Nat} {v0 v : Label} {W : GenW.Cls} {k l : Nat} {N : Nat → Nat} {l1 l0 Nv f1 f0 : Nat}
    (S : StarAt T φ v l N l1 l0 Nv) (r : T.Regular) (pure : T.Pure) (lone : Gen.Lone T v0) (K : GenW.Slk T s v0 W) (hv : v ≠ v0) (hN : ∀ i, Ok k (N i) ∧ Lo (N i))
    (h1 : Ok k l1) (h2 : Lo l1) (h3 : Ok k l0) (h4 : Lo l0) (h5 : Ok k Nv) (h6 : Lo Nv) (hf1 : ∀ l, ln f1 l ≤ 1) (hf0 : ∀ l, ln f0 l ≤ 1) (ho1 : Ok k f1) (ho0 : Ok k f0)
    (hl : l < 2 ^ k) (hh : (T.nbr v).card = 4 + 2 * ln f1 l + ln f0 l) :
    2 * p0Of W (ln (keyW (ones k) N l1 l0 Nv f1 f0) l) ≤ s 1 v ∧ 2 * p1Of W (ln (keyW (ones k) N l1 l0 Nv f1 f0) l) ≤ s 2 v ∧
      (T.edge v v0 ∨ ¬Nb7 T v → 2 * wtOf W (ln (keyW (ones k) N l1 l0 Nv f1 f0) l) ≤ s 0 v) := by
  obtain ⟨u, e, t⟩ := S.key r pure hN h1 h2 h3 h4 h5 h6 hf1 hf0 ho1 ho0 hl hh
  refine price_word r lone K hv e (fun d hd => ?_) t
  obtain ⟨d', hd', rfl⟩ := List.mem_map.mp hd
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hd'
  exact ⟨le_min (r.degree _) (by decide), min_le_right _ _⟩

/-- `v` has a neighbour of degree 7, seen in the lane -/
theorem StarAt.seven {T : Atlas} {φ : Nat → Label} {v : Label} {l : Nat} {N : Nat → Nat} {l1 l0 Nv : Nat} (S : StarAt T φ v l N l1 l0 Nv) :
    Nb7 T v ↔ Nat.land (ln Nv l) (Nat.land (ln l1 l) (ln l0 l)) ≠ 0 := by
  have tb : ∀ a b i, (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := fun a b i => Nat.testBit_and a b i
  constructor
  · rintro ⟨w, e, q⟩ h
    obtain ⟨b, hb, rfl⟩ := (S.nb w).mp e
    have d := S.deg b hb
    have := congrArg (·.testBit b) h
    simp only [tb, hb, Nat.zero_testBit, Bool.true_and] at this
    unfold letr at d
    cases h1 : (ln l1 l).testBit b <;> cases h0 : (ln l0 l).testBit b <;> rw [h1, h0] at d this <;> simp at d this <;> omega
  · intro h
    obtain ⟨b, hb⟩ := Nat.exists_testBit_of_ne_zero h
    rw [tb, tb, Bool.and_eq_true, Bool.and_eq_true] at hb
    refine ⟨φ b, (S.nb _).mpr ⟨b, hb.1, rfl⟩, ?_⟩
    rw [S.deg b hb.1, letr, hb.2.1, hb.2.2]; rfl

/-- the star of the label `x` in a state with the labels `1 .. n` -/
theorem StarAt.of {T : Atlas} {φ : Nat → Label} {n x l : Nat} {N : Nat → Nat} {l1 l0 Nv : Nat} (hn : n ≤ 25) (inj : ∀ b c, 1 ≤ b → b ≤ n → 1 ≤ c → c ≤ n → φ b = φ c → b = c)
    (nv : ∀ b, (ln Nv l).testBit b = true ↔ (1 ≤ b ∧ b ≤ n) ∧ T.edge (φ x) (φ b)) (closed : ∀ w, T.edge (φ x) w → ∃ b, 1 ≤ b ∧ b ≤ n ∧ φ b = w)
    (row : ∀ b c, (ln Nv l).testBit b = true → (ln Nv l).testBit c = true → ((ln (N b) l).testBit c = true ↔ T.edge (φ b) (φ c)))
    (deg : ∀ b, (ln Nv l).testBit b = true → Gen.deg T (φ b) = 4 + letr (ln l1 l) (ln l0 l) b) : StarAt T φ (φ x) l N l1 l0 Nv where
  rng := fun b h => ⟨((nv b).mp h).1.1, ((nv b).mp h).1.2.trans hn⟩
  inj := fun b c hb hc e => inj b c ((nv b).mp hb).1.1 ((nv b).mp hb).1.2 ((nv c).mp hc).1.1 ((nv c).mp hc).1.2 e
  nb := fun w => ⟨fun e => by obtain ⟨b, h1, h2, rfl⟩ := closed w e; exact ⟨b, (nv b).mpr ⟨⟨h1, h2⟩, e⟩, rfl⟩, fun ⟨b, hb, e⟩ => e ▸ ((nv b).mp hb).2⟩
  row := row
  deg := deg
end T25.Lane
