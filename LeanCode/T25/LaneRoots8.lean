import T25.LaneRoot8
import T25.LaneRoots
/-! Start pools with one root of degree 8 per lane, and the end theorem of a class with one vertex of degree 8: tables, start pools, units and the test of the finished hulls close the roots.
`P` = what the test uses about the triangulation (`Gen.Never J`, or a rule that every minimizer obeys). -/
namespace T25.Lane.Eight
open T25.Hull27 T25.Hull27.Atlas Finset
variable {T : Atlas} {σ : ℕ → Label → ℕ} {v0 : Label} {W : GenW.Cls} {N : List ℕ} {R : List (List ℕ)} {B : List ℕ} {S : PL} {k : ℕ} {rt : List ℕ} {b : ℕ}

theorem rootsL_ok : ∀ {R : List (List ℕ)} {B : List ℕ} {i : ℕ}, rootsL W N S R B i = true → ∀ j < R.length, rootB W N (B.getD j 0) (R.getD j []) (vw S (i + j)) = true
  | [], _, _, _, j, h => absurd h (Nat.not_lt_zero j)
  | a :: R, B, i, h, j, hj => by
    have h : (rootB W N (B.headD 0) a (vw S i) && rootsL W N S R B.tail (Nat.succ i)) = true := h
    rw [Bool.and_eq_true] at h
    cases j with
    | zero => have := h.1; cases B <;> exact this
    | succ j =>
      have := rootsL_ok h.2 j (Nat.lt_of_succ_lt_succ hj)
      rw [Nat.succ_add_eq_add_succ] at this; cases B <;> exact this
structure RootsS (W : GenW.Cls) (N : List ℕ) (R : List (List ℕ)) (B : List ℕ) (S : PL) : Prop where
  root : ∀ i < R.length, rootB W N (B.getD i 0) (R.getD i []) (vw S i) = true
  lt : ∀ i, S.get i < 2 ^ (32 * R.length)
theorem rootsB_ok (h : rootsB W N R B S = true) (hz : ∀ i, 25 < i → S.q i = 0 ∧ S.t i = 0) : RootsS W N R B S := by
  have h : (rootsL W N S R B 0 && (rowsB S (Nat.shiftLeft 1 (Nat.mul 32 R.length)) 25 && restB S (Nat.shiftLeft 1 (Nat.mul 32 R.length)))) = true := h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  have e : Nat.shiftLeft 1 (Nat.mul 32 R.length) = 2 ^ (32 * R.length) := by rw [shl_def, Nat.shiftLeft_eq, Nat.one_mul]; rfl
  rw [e] at h
  refine ⟨fun i hi => by have := rootsL_ok h.1 i hi; rwa [Nat.zero_add] at this, fun i => ?_⟩
  have p := Nat.two_pow_pos (32 * R.length)
  cases i with
  | q i =>
    by_cases c : i ≤ 25
    · exact (rowsB_ok h.2.1 i c).1
    · show S.q i < _; rw [(hz i (by omega)).1]; exact p
  | t i =>
    by_cases c : i ≤ 25
    · exact (rowsB_ok h.2.1 i c).2
    · show S.t i < _; rw [(hz i (by omega)).2]; exact p
  | _ => exact restB_ok h.2.2 _ (fun _ q => by cases q) fun _ q => by cases q
/-- the start pool is a pool -/
theorem roots_wf (h : rootsB W N R B S = true) (hz : ∀ i, 25 < i → S.q i = 0 ∧ S.t i = 0) (hk : R.length ≤ 2 ^ k) : Wf k S := by
  have G := rootsB_ok h hz
  have z : ∀ i l, R.length ≤ l → ln (S.get i) l = 0 := fun i l hl => fd_of_lt (w := 32) (G.lt i) hl
  have a : ∀ i l, l < R.length → ln (S.get i) l < 2 ^ 31 := fun i l hl => by
    have := all_iff.1 ((rootB_ok (G.root l hl)).all (vw_hz hz l)) i
    unfold vw at this; rwa [get_map] at this
  refine wf_of (fun i => ok_of_ln fun l hl => z i l (hk.trans hl)) (fun i l => ?_) fun i l e => ?_
  · rcases Nat.lt_or_ge l R.length with q | q
    · exact a i l q
    · rw [z i l q]; decide
  · rcases Nat.lt_or_ge l R.length with q | q
    · have : ln S.u l = 1022 := (rootB_ok (G.root l q)).w.u
      rw [this] at e; cases e
    · exact z i l q
/-- a triangulation with one of the roots is live in the start pool -/
theorem roots_ex (r : T.Regular) (pure : T.Pure) (lone : Gen.Lone T v0) {i : ℕ} (hi : i < R.length) (hb : ∀ j < 3, bk (B.getD i 0) j ≤ σ j v0) (hN : ∀ k, 4 ≤ k → k ≤ 7 → Gen.num T k = Gen.cn N k)
    (H : GenW.Has T v0 R[i]) (h : rootsB W N R B S = true) (hz : ∀ i, 25 < i → S.q i = 0 ∧ S.t i = 0) : Ex (Liv T σ (budOf W) v0) S := by
  have G := rootsB_ok h hz
  have b := G.root i hi
  rw [List.getD_eq_getElem _ _ hi] at b
  obtain ⟨φ, h1, F, hx⟩ := root_fit r pure lone hb hN H b (vw_hz hz i)
  rw [vw_zero ((rootB_ok b).all (vw_hz hz i))] at F hx
  exact ⟨i, by rw [show ln S.u i = (vw S i).u from rfl, F.u]; decide, .inl ⟨hx, φ, 9, h1, F, .inl hx⟩⟩

/-! ## the end theorem -/
open T25.Gen (wnum)
open T25.GenW (pk Slk bank8 cover8 tabChk8 derOK8)
variable {X Y Z U : Gen.Cls} {t : Gen.Tr} {c : ℕ}
/-- `GenW.Closed8` with a property `P` of the triangulation instead of `Never J` -/
def Closed8 (C : GenW.Cls) (P : Atlas → Prop) (N : List ℕ) (b : ℕ) (r : List ℕ) : Prop := ∀ (T : Atlas) (s : ℕ → Label → ℕ) (v0 : Label), Gen.Ctx T GenW.z0 GenW.free0 → Slk T s v0 C →
  Gen.Lone T v0 → (∀ k, 4 ≤ k → k ≤ 7 → Gen.num T k = Gen.cn N k) → P T → (∃ β, b = pk β ∧ ∀ j < 4, β j ≤ s j v0) → ¬GenW.Has T v0 r
def Shuts8 (C : GenW.Cls) (P : Atlas → Prop) (N : List ℕ) (X Y Z U : Gen.Cls) (R : List (List ℕ)) : Prop := ∀ r ∈ R, ∃ b, bank8 b X Y Z U (wnum r) = true ∧ Closed8 C P N b r
theorem Shuts8.append {P : Atlas → Prop} {R S : List (List ℕ)} (h : Shuts8 W P N X Y Z U R) (k : Shuts8 W P N X Y Z U S) : Shuts8 W P N X Y Z U (R ++ S) := fun x hx =>
  (List.mem_append.mp hx).elim (h x) (k x)
theorem Shuts8.nil {P : Atlas → Prop} : Shuts8 W P N X Y Z U [] := fun _ h => absurd h (by simp)

/-- the banks of the roots are at most their prices -/
noncomputable def banksB (X Y Z U : Gen.Cls) : List (List ℕ) → List ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun _ => true) (fun r _ ih B => and (bank8 (B.headD 0) X Y Z U (wnum r)) (ih B.tail))
theorem banksB_ok : ∀ {R : List (List ℕ)} {B : List ℕ}, banksB X Y Z U R B = true → ∀ i (hi : i < R.length), bank8 (B.getD i 0) X Y Z U (wnum R[i]) = true
  | [], _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | r :: R, B, h, i, hi => by
    have h : (bank8 (B.headD 0) X Y Z U (wnum r) && banksB X Y Z U R B.tail) = true := h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero => have := h.1; cases B <;> exact this
    | succ i => have := banksB_ok h.2 i (Nat.lt_of_succ_lt_succ hi); cases B <;> exact this

theorem bk_le {s : ℕ → Label → ℕ} (K : Slk T s v0 W) (hb : ∃ β, b = pk β ∧ ∀ j < 4, β j ≤ s j v0) : ∀ j < 3, bk b j ≤ s j v0 := by
  obtain ⟨β, rfl, le⟩ := hb
  have lt : ∀ j < 4, β j < 2 ^ 32 := fun j hj => by
    have a := (le j hj).trans ((single_le_sum (f := s j) (fun _ _ => Nat.zero_le _) (mem_univ v0)).trans (budOf_ok K hj))
    unfold budOf at a; omega
  intro j hj
  have h := CAP.slot_packSum 32 4 β lt j (by omega)
  rw [CAP.slot_eq] at h
  exact (show bk (pk β) j = β j from h).trans_le (le j (by omega))

/-- everything of a class with one vertex of degree 8 that does not depend on the root (`ClsOk` for `Lone` instead of `Cap`) -/
structure ClsOk8 (W : GenW.Cls) (P : Atlas → Prop) (N : List ℕ) (Ct : ℕ → Tab) (I : Nat → Nat → Nat → FL → FL → FL → T25.Lane.GL → Io) (E : Nat → T25.Lane.GL → Nat) (C : Pol) : Prop where
  km : C.km ≤ 16
  tab : ∀ k, C.kn ≤ k → k ≤ C.km → TabOk k (Ct k) (gOf W)
  it : ∀ k it P Z A F, C.kn ≤ k → k ≤ C.km → I k (ones k) it P Z A F = ioS Ct k (ones k) it P Z A F
  test : ∀ (T : Atlas) (v0 : Label), Gen.Ctx T GenW.z0 GenW.free0 → Gen.Lone T v0 → (∀ k, 4 ≤ k → k ≤ 7 → Gen.num T k = Gen.cn N k) → P T → TestOk (Fin T) E C.kn C.km
variable {P : Atlas → Prop} {Ct : ℕ → Tab} {I : Nat → Nat → Nat → FL → FL → FL → T25.Lane.GL → Io} {E : Nat → T25.Lane.GL → Nat} {C : Pol} {f : ℕ} {S : FL}
theorem ClsOk8.none (H : ClsOk8 W P N Ct I E C) (hk : R.length ≤ 2 ^ k) (h : rootsB W N R B S.pl = true) (hB : banksB X Y Z U R B = true)
    (go : ∀ (T : Atlas) (σ : ℕ → Label → ℕ) (v0 : Label), Wf k S.pl → StepOk (Liv T σ (budOf W) v0) (Fin T) I C.kn C.km → TestOk (Fin T) E C.kn C.km → ¬Ex (Liv T σ (budOf W) v0) S.pl) : Shuts8 W P N X Y Z U R := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  refine ⟨B.getD i 0, banksB_ok hB i hi, fun T σ v0 Q K lone hN no hb Hr => ?_⟩
  have s := io_ok (W := W) (v0 := v0) (bud := budOf W) (s := σ) Q lone H.km H.tab K (fun j hj => budOf_ok K (by omega)) H.it
  exact go T σ v0 (roots_wf h (pl_hz S) hk) s (H.test T v0 Q lone hN no) (roots_ex Q.ht.toRegular Q.pure lone hi (bk_le K hb) hN Hr h (pl_hz S))
/-- **roots that are one unit** -/
theorem ClsOk8.one (H : ClsOk8 W P N Ct I E C) (h1 : C.kn ≤ k) (h2 : k ≤ C.km) (hk : R.length ≤ 2 ^ k) (h : rootsB W N R B S.pl = true) (hB : banksB X Y Z U R B = true)
    (g : (runP I E C f k S []).good = true) : Shuts8 W P N X Y Z U R :=
  H.none hk h hB fun T σ v0 w s e => one_ok (loc_liv T σ (budOf W) v0) s e h1 h2 w g
/-- **roots with a tree of cuts** -/
theorem ClsOk8.cuts (H : ClsOk8 W P N Ct I E C) (h1 : C.kn ≤ k) (h2 : k ≤ C.km) (hk : R.length ≤ 2 ^ k) (h : rootsB W N R B S.pl = true) (hB : banksB X Y Z U R B = true) {t : Kd} {n w : ℕ}
    (hc : t.chk C.kn C.km w 0 = true) (g : AllL (fun p => (runP I E C f k S p).good = true) (t.paths n w)) : Shuts8 W P N X Y Z U R :=
  H.none hk h hB fun T σ v0 wP s e => cuts_ok (loc_liv T σ (budOf W) v0) (loc_fin T) s e hc h1 h2 wP g

/-! ## from the roots to the class -/
section
open T25.GenW T25.Gen CaseGeometry
open T25.Lane.Eight (Shuts8)
/-- No triangulation of the class with valid prices has the property `P` together with its mirror image. -/
def Search8 (P : Atlas → Prop) (X Y Z U : Gen.Cls) (N : List ℕ) : Prop := ∀ T : Atlas, Input8 T (fun _ => 0) Z8 N → Val8 T X → Val8 T Y → Val8 T Z → Val8 T U → P T → P (Gen.flip T) → False
/-- **The search from the vertex of degree 8** -/
theorem roots8_ok {R : List (List ℕ)} (tab : tabChk8 t = true) (der : derOK8 c t X Y Z U = true) (cl : Eight.Shuts8 ⟨c, .row 0, t, t⟩ P (up N) X Y Z U R)
    (cm : cover8 [X, Y, Z, U] N R = true) : Eight.Search8 P X Y Z U N := by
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
      P T → ∀ r ∈ R, ¬GenW.Has T v r := fun {T} I v8 lone bX bY bZ bU no r hr h => by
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
  · rcases GenW.Has.imgs I0 h ⟨u, e, rfl⟩ with h | h
    · exact key I v8 lone bX bY bZ bU no r hr h
    · exact key I.flip v8 (lone_of v8 I.flip.one) (Both.flip (I1 _) bX) (Both.flip (I1 _) bY) (Both.flip (I1 _) bZ) (Both.flip (I1 _) bU) no2 r hr h

/-- a property of the hulls of minimizers of the class and of their mirror images, for hulls that are not on the list -/
def Holds8 (P : Atlas → Prop) (HH nH a b : ℕ) : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, (∀ v, (A.atlas.nbr v).card ≤ 8) → C8.nd A 8 = 1 → C8.nd A 4 = a → C8.nd A 7 = b →
  ∀ T, (T = A.atlas ∨ T = Gen.flip A.atlas) → NoFit HH nH T → P T
/-- **A searched class with one vertex of degree 8**: the hull of a minimizer is on the list -/
theorem among8_of (h07 : Known) {a b n5 n6 HH nH : ℕ} (h : Eight.Search8 P X Y Z U [a, n5, n6, b]) (p : Holds8 P HH nH a b)
    (PX : Price8 X a b) (PY : Price8 Y a b) (PZ : Price8 Z a b) (PU : Price8 U a b) (e5 : n5 + 2 * a = 14 + b) (e6 : n6 + 2 * b = 10 + a) : Among8 HH nH a b := fun Y' hY A h8 e8 ea eb => by
  obtain ⟨s0, I⟩ := input8 h07 (price8_zero a b) hY A h8 e8 ea eb e5 e6
  have I : Input8 A.atlas (fun _ => 0) Z8 [a, n5, n6, b] := input8_zero I.sphere I.pure I.conn I.one I.num
  have val : ∀ {E : Gen.Cls}, Price8 E a b → Val8 A.atlas E := fun P => P Y' hY A h8 e8 ea eb
  by_contra k
  have no : NoFit HH nH A.atlas := by
    intro j hj; constructor <;> intro h <;> exact k ⟨j, hj, by tauto⟩
  exact h A.atlas I (val PX) (val PY) (val PZ) (val PU) (p Y' hY A h8 e8 ea eb _ (.inl rfl) no) (p Y' hY A h8 e8 ea eb _ (.inr rfl) fun j hj => ⟨(no j hj).2, (no j hj).1⟩)
end
end T25.Lane.Eight
