import T25.GenWBlk
import T25.GenEightUse
import T25.GenWEightK

/-! # The search from the vertex of degree 8 with up to four tables at the same time

`X`, `Y`, `Z`, `U` are tables of prices for the class (`T25.Gen.Price8`); lane `j` of the bank is the sum for table `j`. The program is the one of
`T25/GenWKernel.lean` with an empty table for the root: the vertex of degree 8 is marked from the beginning, and its price is in the first bank. -/

noncomputable section
namespace T25.GenW
open T25.Gen CAP
open Finset T25.Hull27 T25.Hull27.Atlas CaseGeometry
open scoped Classical

variable {T : Atlas} {N : List ℕ} {X Y Z U : Gen.Cls} {C : Cls} {J : List ℕ → ℕ → Bool} {t : Tr} {c : ℕ}

/-- The prices `E` are valid for `T`; a neighbour of degree 8 has the letter 7. -/
def Val8 (T : Atlas) (E : Gen.Cls) : Prop := ∃ s : Label → ℕ, Both T s (fun h ds => E.sl h (ds.map (min · 7))) ∧ ∑ v, s v ≤ E.B

theorem tab_zero : TabOk (.row 0) 7 := fun j _ st _ ps ds _ _ => by
  have z : ∀ st h i, tabVal4 (.row 0) st h i j = 0 := fun st h i => by show 0 / _ % _ = 0; rw [Nat.zero_div]
  rw [z]; exact Nat.zero_le _

theorem tabChk8_ok (ok : tabChk8 t = true) : ∀ h, 4 ≤ h → h ≤ 7 → TabOk t h := by
  obtain ⟨c7, ok⟩ := and_iff.mp ok
  obtain ⟨c4, ok⟩ := and_iff.mp ok
  obtain ⟨c5, c6⟩ := and_iff.mp ok
  intro h h4 h7
  obtain rfl | rfl | rfl | rfl : h = 4 ∨ h = 5 ∨ h = 6 ∨ h = 7 := by omega
  exacts [tabH4_ok (by norm_num) (by norm_num) c4, tabH4_ok (by norm_num) (by norm_num) c5, tabH4_ok (by norm_num) (by norm_num) c6,
    tabH4_ok (by norm_num) (by norm_num) c7]

/-- the meaning of the check for one word -/
def Entry8 (t : Tr) (X Y Z U : Gen.Cls) (l : List ℕ) : Prop :=
  let v := fun E : Gen.Cls => tabVal E.t 3 l.length (wnum l)
  X.B < v X ∨ Y.B < v Y ∨ Z.B < v Z ∨ U.B < v U ∨ ∀ j < 4, tabVal4 t 3 l.length (wnum l) j ≤ vec (v X) (v Y) (v Z) (v U) j

theorem word8_ok {l : List ℕ} {k : ℕ} (h4 : 4 ≤ l.length) (h7 : l.length ≤ 7) (h : word8 t X Y Z U (192 + 8 * l.length) (wnum l) k = true) : Entry8 t X Y Z U l := by
  unfold word8 at h
  simp only [force_eq] at h
  rw [show Nat.mul 8 (wnum l) = 8 * wnum l from rfl, ent3_eq _ h4 h7, ent3_eq _ h4 h7, ent3_eq _ h4 h7, ent3_eq _ h4 h7, ent4_eq _ h4 h7] at h
  simp only [Bool.or_eq_true] at h
  rcases h with h | h | h | h | h
  · exact Or.inl (Nat.ble_eq.mp h)
  · exact Or.inr (Or.inl (Nat.ble_eq.mp h))
  · exact Or.inr (Or.inr (Or.inl (Nat.ble_eq.mp h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Nat.ble_eq.mp h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (leq4_ok (fun _ _ => tabVal4_lt _ _ _ _ _) (tabVal_lt _ _ _ _) (tabVal_lt _ _ _ _) (tabVal_lt _ _ _ _) (tabVal_lt _ _ _ _) h))))

theorem der8_ok (h : derOK8 c t X Y Z U = true) : (c = pk fun j => 2147483647 - vec X.B Y.B Z.B U.B j) ∧ (∀ j < 4, vec X.B Y.B Z.B U.B j ≤ 2147483647) ∧
    ∀ l : List ℕ, 4 ≤ l.length → l.length ≤ 7 → (∀ p ∈ l, 4 ≤ p ∧ p ≤ 7) → Entry8 t X Y Z U l := by
  obtain ⟨hB, h⟩ := and_iff.mp h
  obtain ⟨hX, hB⟩ := and_iff.mp hB
  obtain ⟨hY, hB⟩ := and_iff.mp hB
  obtain ⟨hZ, hU⟩ := and_iff.mp hB
  have hX := Nat.le_of_ble_eq_true hX; have hY := Nat.le_of_ble_eq_true hY; have hZ := Nat.le_of_ble_eq_true hZ; have hU := Nat.le_of_ble_eq_true hU
  obtain ⟨hc, h⟩ := and_iff.mp h
  obtain ⟨w4, h⟩ := and_iff.mp h
  obtain ⟨w5, h⟩ := and_iff.mp h
  obtain ⟨w6, w7⟩ := and_iff.mp h
  refine ⟨?_, fun j _ => by unfold vec; split_ifs <;> assumption, fun l h4 h7 hl => ?_⟩
  · rw [Nat.eq_of_beq_eq_true hc]
    refine (pk_vec (budg X.B) (budg Y.B) (budg Z.B) (budg U.B)).trans (packSum_congr _ _ fun j _ => ?_)
    unfold vec budg; split_ifs <;> rfl
  · have key : ∀ h, l.length = h → walk (word8 t X Y Z U (192 + 8 * h)) h 0 0 = true → Entry8 t X Y Z U l := by
      rintro h rfl k
      exact word8_ok h4 h7 (walk_ok l 0 0 hl k)
    obtain e | e | e | e : l.length = 4 ∨ l.length = 5 ∨ l.length = 6 ∨ l.length = 7 := by omega
    exacts [key 4 e w4, key 5 e w5, key 6 e w6, key 7 e w7]

theorem slk8 {v0 : Label} {sX sY sZ sU : Label → ℕ} (I : Ctx T z0 free0) (lone : Lone T v0) (v8 : (T.nbr v0).card = 8)
    (tab : tabChk8 t = true) (der : derOK8 c t X Y Z U = true) (hX : Both T sX fun h ds => X.sl h (ds.map (min · 7))) (hY : Both T sY fun h ds => Y.sl h (ds.map (min · 7)))
    (hZ : Both T sZ fun h ds => Z.sl h (ds.map (min · 7))) (hU : Both T sU fun h ds => U.sl h (ds.map (min · 7)))
    (sumX : ∑ v, sX v ≤ X.B) (sumY : ∑ v, sY v ≤ Y.B) (sumZ : ∑ v, sZ v ≤ Z.B) (sumU : ∑ v, sU v ≤ U.B) :
    Slk T (fun j v => vec (sX v) (sY v) (sZ v) (sU v) j) v0 ⟨c, .row 0, t, t⟩ := by
  obtain ⟨hc, hB, en⟩ := der8_ok der
  have tb := tabChk8_ok tab
  have r := I.ht.toRegular
  have one : ∀ {s : Label → ℕ} {B : ℕ}, ∑ v, s v ≤ B → ∀ v, s v ≤ B := fun h v => (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)).trans h
  have key : ∀ j < 4, ∀ v u, v ≠ v0 → T.edge v u → tabVal4 t 3 (deg T v) (wnum (letters T v (deg T v) u)) j ≤ vec (sX v) (sY v) (sZ v) (sU v) j := by
    intro j hj v u ne e
    have c7 : (T.nbr v).card ≤ 7 := by by_contra k; exact ne (lone v (by omega)).1
    have c4 := four_le I v
    have fX := hX.fw v u e; have fY := hY.fw v u e; have fZ := hZ.fw v u e; have fU := hU.fw v u e
    rw [deg_low c7, letters_low]
    have len : ((T.word v u).map (min · 7)).length = (T.nbr v).card := by simp [Atlas.word]
    have E := en ((T.word v u).map (min · 7)) (by rw [len]; exact c4) (by rw [len]; exact c7) fun p hp => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
      exact I.reg _
    unfold Entry8 at E
    rw [len] at E
    dsimp only [Gen.Cls.sl] at fX fY fZ fU E
    have := one sumX v; have := one sumY v; have := one sumZ v; have := one sumU v
    rcases E with E | E | E | E | E
    · omega
    · omega
    · omega
    · omega
    · exact vec_le (E j hj) fX fY fZ fU
  have irr : ∀ v, T.edge v v0 → v ≠ v0 := fun v e => r.ne e
  refine ⟨by unfold deg; omega, tab_zero, tb, tb, ⟨_, hc, hB, fun j hj => ?_⟩, fun j hj u e => ?_, fun j hj v u e0 e => key j hj v u (irr v e0) e, key⟩
  · obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    exacts [sumX, sumY, sumZ, sumU]
  · refine le_trans (le_of_eq ?_) (Nat.zero_le _)
    show 0 / _ % _ = 0; rw [Nat.zero_div]

/-! ## The first states -/

/-- the first state with a bank that is at most the prices of the vertex of degree 8 -/
theorem star8 {s : ℕ → Label → ℕ} {u v : Label} {M : ℕ → ℕ} {ds : List ℕ} {w b : ℕ} (X : Ctx T z0 free0) (lone : Lone T v)
    (hN : ∀ k, 4 ≤ k → k ≤ 7 → num T k = M k) (e : T.edge v u) (hd : T.word v u = ds) (hw : encB w (stV ds M) = true) (h28 : ∀ k, M k ≤ 25)
    (r8 : ds.length = 8) (hb : ∃ β, b = pk β ∧ ∀ j < 4, β j ≤ s j v) : St T s v w b [hole (List.range' 2 ds.length)] := by
  obtain ⟨V, φ, Hs, R, E, h, p1, -⟩ := star_st (s := s) X lone hN e hd hw h28
  obtain ⟨β, hb, le⟩ := hb
  have m : V.mark 1 = 1 := by
    have k := Nat.eq_of_beq_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hw 28 (List.mem_range.mpr (by norm_num))) 1 (List.mem_range.mpr (by norm_num)))
    rw [by_eq] at k
    rw [← E.mark 1 le_rfl (by norm_num), show 896 + 1 = 32 * 28 + 1 by norm_num, k]
    show (if 1 = 1 ∧ 8 ≤ ds.length then 1 else 0) = 1
    rw [if_pos ⟨rfl, by omega⟩]
  refine ⟨V, φ, Hs, R, E, h, p1, β, hb, fun j hj => (le j hj).trans ?_⟩
  have := single_le_sum (f := fun x => s j (φ x)) (s := (Icc 1 V.n).filter (V.mark · ≠ 0)) (fun _ _ => Nat.zero_le _)
    (mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, E.n1⟩, by rw [m]; exact one_ne_zero⟩)
  rwa [p1] at this

/-- No triangulation to which the test never applies has a vertex of degree 8 with the word `r` and prices that are at least the bank `b`. -/
def Closed8 (C : Cls) (J : List ℕ → ℕ → Bool) (N : List ℕ) (b : ℕ) (r : List ℕ) : Prop := ∀ (T : Atlas) (s : ℕ → Label → ℕ) (v0 : Label), Ctx T z0 free0 → Slk T s v0 C →
  Lone T v0 → (∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k) → Never J T → (∃ β, b = pk β ∧ ∀ j < 4, β j ≤ s j v0) → ¬Has T v0 r

theorem closed8_shut {r : List ℕ} {w b : ℕ} (hw : encB w (stV r (cn N)) = true) (h28 : ∀ k, cn N k ≤ 25) (r8 : Nat.beq r.length 8 = true)
    (h : Closes C J w b [hole (List.range' 2 r.length)]) : Closed8 C J N b r := fun T s v0 X K lone hN no hb ⟨_, e, hd⟩ =>
  h T s v0 X K no (star8 X lone hN e hd hw h28 (Nat.eq_of_beq_eq_true r8) hb)

/-- every root of the list is closed with a bank that its prices allow -/
def Shuts8 (C : Cls) (J : List ℕ → ℕ → Bool) (N : List ℕ) (X Y Z U : Gen.Cls) (R : List (List ℕ)) : Prop :=
  ∀ r ∈ R, ∃ b, bank8 b X Y Z U (wnum r) = true ∧ Closed8 C J N b r
theorem Shuts8.nil : Shuts8 C J N X Y Z U [] := fun _ h => absurd h (by simp)
theorem Shuts8.cons {b : ℕ} {r : List ℕ} {R : List (List ℕ)} (h : Closed8 C J N b r) (hb : bank8 b X Y Z U (wnum r) = true) (H : Shuts8 C J N X Y Z U R) :
    Shuts8 C J N X Y Z U (r :: R) := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨b, hb, h⟩
  · exact H x hx
theorem Shuts8.append {R S : List (List ℕ)} (h : Shuts8 C J N X Y Z U R) (k : Shuts8 C J N X Y Z U S) : Shuts8 C J N X Y Z U (R ++ S) := fun x hx =>
  (List.mem_append.mp hx).elim (h x) (k x)

theorem bank8_ok {b P : ℕ} (h : bank8 b X Y Z U P = true) :
    b = pk (fun j => b / 2 ^ (32 * j) % 2 ^ 32) ∧ ∀ j < 4, b / 2 ^ (32 * j) % 2 ^ 32 ≤ vec (tabVal X.t 3 8 P) (tabVal Y.t 3 8 P) (tabVal Z.t 3 8 P) (tabVal U.t 3 8 P) j := by
  obtain ⟨lt, h⟩ := and_iff.mp h
  obtain ⟨h0, h⟩ := and_iff.mp h
  obtain ⟨h1, h⟩ := and_iff.mp h
  obtain ⟨h2, h3⟩ := and_iff.mp h
  have lt : b < 2 ^ (32 * 4) := (Nat.ble_eq.mp lt).trans_eq (by rw [show Nat.shiftLeft 1 128 = 1 * 2 ^ 128 from Nat.shiftLeft_eq 1 128]; norm_num)
  have sh : ∀ k, Nat.shiftRight b k = b / 2 ^ k := fun k => Nat.shiftRight_eq_div_pow b k
  rw [sh] at h1 h2 h3
  refine ⟨?_, fun j hj => ?_⟩
  · conv_lhs => rw [← packSum_slot 32 4 b lt]
    exact packSum_congr _ _ fun j _ => slot_eq _ _ _
  · obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    · have h : b % 4294967296 ≤ tabVal X.t 3 8 P := Nat.ble_eq.mp h0
      simpa [vec] using h
    · have h : b / 2 ^ 32 % 4294967296 ≤ tabVal Y.t 3 8 P := Nat.ble_eq.mp h1
      simpa [vec] using h
    · have h : b / 2 ^ 64 % 4294967296 ≤ tabVal Z.t 3 8 P := Nat.ble_eq.mp h2
      simpa [vec] using h
    · have h : b / 2 ^ 96 % 4294967296 ≤ tabVal U.t 3 8 P := Nat.ble_eq.mp h3
      simpa [vec] using h

/-! ## All roots -/

theorem over8_ok {Xs : List Gen.Cls} {b : ℕ} (h : over8 Xs b = true) : ∃ E ∈ Xs, E.B < tabVal E.t 3 8 b := by
  induction Xs with
  | nil => exact absurd h (by simp [over8])
  | cons E Xs ih =>
    have h : or (Nat.blt E.B (entry E.t 8 b)) (over8 Xs b) = true := h
    rcases (Bool.or_eq_true _ _).mp h with h | h
    · exact ⟨E, by simp, Nat.ble_eq.mp h⟩
    · obtain ⟨F, hF, lt⟩ := ih h; exact ⟨F, by simp [hF], lt⟩

theorem cover8_ok {Xs : List Gen.Cls} {R : List (List ℕ)} (ok : cover8 Xs N R = true) {l : List ℕ} (hl : ∀ d ∈ l, 4 ≤ d ∧ d ≤ 7)
    (len : l.length = 8) : (∃ E ∈ Xs, E.B < tabVal E.t 3 8 (wnum l)) ∨ excess N l = true ∨ ∃ r ∈ R, l ∈ imgs r := by
  obtain ⟨g, m⟩ := and_iff.mp ok
  have gr (r) (hr : r ∈ R) : r.length = 7 + 1 ∧ ∀ p ∈ r, 4 ≤ p ∧ p ≤ 7 := by
    obtain ⟨g1, g2⟩ := and_iff.mp (List.all_eq_true.mp g r hr)
    refine ⟨Nat.eq_of_beq_eq_true g1, fun p hp => ?_⟩
    have := and_iff.mp (List.all_eq_true.mp g2 p hp)
    exact ⟨Nat.le_of_ble_eq_true this.1, Nat.le_of_ble_eq_true this.2⟩
  obtain ⟨M, H, hM⟩ := marks_sound (h := 7) (P := fun i => ∃ r ∈ R, ∃ x ∈ imgs r, nm4 x = i) m
    (fun r hr => ⟨(gr r hr).1, (gr r hr).2, fun x hx => ⟨r, hr, x, hx, rfl⟩⟩) (by simp)
  have k := allw_sound l [] 0 0 (by rw [len]; exact H) hl
  rw [List.append_nil, excess_reverse, Bool.or_eq_true, Bool.or_eq_true] at k
  rcases k with k | k | k
  · right; right
    have b : M.testBit (nm4 l) = true := by
      have := Nat.eq_of_beq_eq_true k
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← Nat.shiftRight_eq_div_pow, ← Nat.and_one_is_mod]; exact this
    obtain ⟨r, hr, x, hx, e⟩ := hM _ b
    obtain ⟨x1, x2⟩ := mem_imgs hx
    have xl : ∀ p ∈ x, 4 ≤ p ∧ p ≤ 7 := fun p hp => (gr r hr).2 p (x2 p hp)
    obtain ⟨-, e⟩ := nm4_inj x l 0 0 (by rw [x1, len]; exact (gr r hr).1) xl hl e
    exact ⟨r, hr, e ▸ hx⟩
  · exact Or.inl (over8_ok k)
  · exact Or.inr (Or.inl k)

/-- No triangulation of the class with valid prices `X`, `Y`, `Z`, `U` escapes the test `J`. -/
def Search8 (J : List ℕ → ℕ → Bool) (X Y Z U : Gen.Cls) (N : List ℕ) : Prop := ∀ T : Atlas, Input8 T (fun _ => 0) Z8 N → Val8 T X → Val8 T Y → Val8 T Z → Val8 T U →
  Never J T → Never J (Gen.flip T) → False

/-- **The search from the vertex of degree 8** -/
theorem roots8_ok {R : List (List ℕ)} (tab : tabChk8 t = true) (der : derOK8 c t X Y Z U = true) (cl : Shuts8 ⟨c, .row 0, t, t⟩ J (up N) X Y Z U R)
    (cm : cover8 [X, Y, Z, U] N R = true) : Search8 J X Y Z U N := by
  intro T I ⟨sX, bX, aX⟩ ⟨sY, bY, aY⟩ ⟨sZ, bZ, aZ⟩ ⟨sU, bU, aU⟩ no no2
  have I0 : Ctx T z0 free0 := ⟨I.sphere, I.pure, I.conn, I.ctx.reg, by simp [z0]⟩
  have I1 : ∀ s', Ctx T s' ⟨∑ v, s' v, .row 0⟩ := fun s' => ⟨I.sphere, I.pure, I.conn, I.ctx.reg, le_rfl⟩
  obtain ⟨v, v8, le⟩ := I.one
  have lone := lone_of v8 I.one
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (T.nbr v).card by omega)
  have e : T.edge v u := mem_nbr.mp hu
  have len : (T.word v u).length = 8 := by simp [Atlas.word, v8]
  have let7 : ∀ d ∈ T.word v u, 4 ≤ d ∧ d ≤ 7 := fun d hd => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hd
    exact ⟨four_le I0 _, lone.ring I0.ht.toRegular e i⟩
  -- the prices of the vertex of degree 8
  have low : ∀ {T : Atlas} {v u : Label}, T.Regular → Lone T v → T.edge v u → (T.nbr v).card = 8 → ∀ {E : Gen.Cls} {s : Label → ℕ},
      Both T s (fun h ds => E.sl h (ds.map (min · 7))) → tabVal E.t 3 8 (wnum (T.word v u)) ≤ s v := fun {T v u} r lone e v8 {E s} b => by
    have h := b.fw v u e
    have m : (T.word v u).map (min · 7) = T.word v u := by
      refine (List.map_congr_left fun d hd => ?_).trans (List.map_id _)
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hd
      exact min_eq_left (lone.ring r e i)
    rwa [m, v8] at h
  have key : ∀ {T : Atlas}, Input8 T (fun _ => 0) Z8 N → (T.nbr v).card = 8 → Lone T v → Both T sX (fun h ds => X.sl h (ds.map (min · 7))) →
      Both T sY (fun h ds => Y.sl h (ds.map (min · 7))) → Both T sZ (fun h ds => Z.sl h (ds.map (min · 7))) → Both T sU (fun h ds => U.sl h (ds.map (min · 7))) →
      Never J T → ∀ r ∈ R, ¬Has T v r := fun {T} I v8 lone bX bY bZ bU no r hr h => by
    have I0 : Ctx T z0 free0 := ⟨I.sphere, I.pure, I.conn, I.ctx.reg, by simp [z0]⟩
    obtain ⟨b, hb, cl⟩ := cl r hr
    obtain ⟨e1, e2⟩ := bank8_ok hb
    refine cl T _ v I0 (slk8 I0 lone v8 tab der bX bY bZ bU aX aY aZ aU) lone I.cnt no ⟨_, e1, fun j hj => ?_⟩ h
    obtain ⟨u, e, h⟩ := h
    have r' := I.sphere.toRegular
    refine vec_le (e2 j hj) ?_ ?_ ?_ ?_ <;> rw [← h]
    exacts [low r' lone e v8 bX, low r' lone e v8 bY, low r' lone e v8 bZ, low r' lone e v8 bU]
  rcases cover8_ok cm let7 len with ⟨E, hE, h⟩ | h | ⟨r, hr, h⟩
  · have r' := I.sphere.toRegular
    have one : ∀ {E : Gen.Cls} {s : Label → ℕ}, ∑ v, s v ≤ E.B → Both T s (fun h ds => E.sl h (ds.map (min · 7))) → ¬E.B < tabVal E.t 3 8 (wnum (T.word v u)) :=
      fun a b => not_lt.mpr ((low r' lone e v8 b).trans ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)).trans a))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
    rcases hE with rfl | rfl | rfl | rfl
    exacts [one aX bX h, one aY bY h, one aZ bZ h, one aU bU h]
  · rw [I.fair lone v8 e] at h; exact absurd h (by simp)
  · rcases Has.imgs I0 h ⟨u, e, rfl⟩ with h | h
    · exact key I v8 lone bX bY bZ bU no r hr h
    · exact key I.flip v8 (lone_of v8 I.flip.one) (Both.flip (I1 _) bX) (Both.flip (I1 _) bY) (Both.flip (I1 _) bZ) (Both.flip (I1 _) bU) no2 r hr h

/-- The search with a list in blocks is a search with one long list. -/
theorem Search8.blk {K : List ℕ → ℕ → Bool} {H : Tr} {n : ℕ} (h : Search8 (orJ (sumJ []) (orJ K (hullJB H n))) X Y Z U N) :
    Search8 (orJ (sumJ []) (orJ K (hullJ (listB H n) n))) X Y Z U N := by
  have s : Sub (orJ (sumJ []) (orJ K (hullJB H n))) (orJ (sumJ []) (orJ K (hullJ (listB H n) n))) := (Sub.refl _).or ((Sub.refl _).or (hullJB_sub H n))
  exact fun T I a b c d n1 n2 => h T I a b c d (s.never n1) (s.never n2)

/-- **A searched class with a root of degree 8 and four tables** -/
theorem among8 (h07 : Known) {a b n5 n6 HH nH : ℕ} (h : Search8 (orJ (sumJ []) (orJ (nineJ noH) (hullJ HH nH))) X Y Z U [a, n5, n6, b])
    (good : goodHulls HH nH 0 = true) (PX : Price8 X a b) (PY : Price8 Y a b) (PZ : Price8 Z a b) (PU : Price8 U a b)
    (e5 : n5 + 2 * a = 14 + b) (e6 : n6 + 2 * b = 10 + a) : Among8 HH nH a b := fun Y' hY A h8 e8 ea eb => by
  obtain ⟨s0, I⟩ := input8 h07 (price8_zero a b) hY A h8 e8 ea eb e5 e6
  have I : Input8 A.atlas (fun _ => 0) Z8 [a, n5, n6, b] := input8_zero I.sphere I.pure I.conn I.one I.num
  have val : ∀ {E : Gen.Cls}, Price8 E a b → Val8 A.atlas E := fun P => P Y' hY A h8 e8 ea eb
  have z : ∀ T : Atlas, Never (sumJ []) T := fun T d w φ h => by
    match d, h with
    | [k, U], h => exact absurd h (by simp [sumJ])
    | [], h => exact absurd h (by simp [sumJ])
    | [_], h => exact absurd h (by simp [sumJ])
    | _ :: _ :: _ :: _, h => exact absurd h (by simp [sumJ])
  have q : ∀ T : Atlas, Never (nineJ noH) T := fun T => nineJ_ok fun F D e g => absurd e (by simp [noH])
  exact list_ok good I.ctx fun a b => h A.atlas I (val PX) (val PY) (val PZ) (val PU) ((z _).or ((q _).or a)) ((z _).or ((q _).or b))

end T25.GenW
#print axioms T25.GenW.among8
