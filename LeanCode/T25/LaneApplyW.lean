import T25.LaneSettle
/-! `apply`: the face a → b → c → a is added in the lanes with one choice. First part: the words. -/
namespace T25.Lane
variable {k l a b c : ℕ} {P : PL}

def apC (O : Nat) (s : PL) : Nat := dif s.x (nz O (rst O s.x))
def apA (O : Nat) (s : PL) : Nat := Nat.land s.a (nz O (apC O s))
def apB (O : Nat) (s : PL) : Nat := Nat.land s.b (nz O (apC O s))
def apM (O : Nat) (s : PL) : Nat := nt O (nz O (Nat.land (apC O s) s.na))
def apN (O : Nat) (s : PL) : Nat := nt O (nz O (Nat.land (apC O s) s.nb))
def apE (O : Nat) (s : PL) : Nat := Nat.lor (Nat.land (apM O s) (Nat.lor (apA O s) (apC O s))) (Nat.land (apN O s) (apB O s))
def apF (O : Nat) (s : PL) : Nat := Nat.land (apN O s) (apC O s)
def apD (O : Nat) (s : PL) : Nat := Nat.lor (dif (apA O s) (apM O s)) (Nat.lor (dif (apB O s) (apN O s)) (dif (dif (apC O s) (apM O s)) (apN O s)))
def apI (O : Nat) (s : PL) : Nat := Nat.land (apC O s) (Nat.land (apM O s) (apN O s))
def apR (O : Nat) (s : PL) : Nat := Nat.land (apD O s) s.o2
def apL (O : Nat) (s : PL) : Nat := Nat.xor (apD O s) (apR O s)
theorem apply1_eq (O : Nat) (s : PL) : apply1 O s = { s with
    q := fun i => Nat.lor (s.q i) (Nat.lor (Nat.land (sp O i s.a) (apB O s)) (Nat.lor (Nat.land (sp O i s.b) (apC O s)) (Nat.land (sp O i (apC O s)) (apA O s)))),
    t := fun i => Nat.lor (s.t i) (Nat.lor (Nat.land (sp O i s.a) (apC O s)) (Nat.lor (Nat.land (sp O i s.b) (apA O s)) (Nat.land (sp O i (apC O s)) (apB O s)))),
    o1 := Nat.lor (Nat.xor s.o1 (apL O s)) (apI O s), o2 := Nat.lor (Nat.xor s.o2 (apR O s)) (Nat.land (apI O s) s.o1),
    k2 := Nat.xor (Nat.xor s.k2 (Nat.land s.k1 (Nat.land s.k0 (apE O s)))) (Nat.land (Nat.xor s.k1 (Nat.land s.k0 (apE O s))) (Nat.land (Nat.xor s.k0 (apE O s)) (apF O s))),
    k1 := Nat.xor (Nat.xor s.k1 (Nat.land s.k0 (apE O s))) (Nat.land (Nat.xor s.k0 (apE O s)) (apF O s)), k0 := Nat.xor (Nat.xor s.k0 (apE O s)) (apF O s),
    u := Nat.lor s.u (apC O s), p := Nat.lor s.p (apL O s), x := Nat.xor s.x (apC O s) } := rfl

theorem dz_dif {u X : Nat} (h : Dz u X) (Y : Nat) : Dz u (dif X Y) := dz_xor h (dz_land h _)
/-- `p` holds for all new words -/
theorem ap_all {p : Nat → Prop} (hz : ∀ X Y, p Y → p (Nat.land X Y)) (hz' : ∀ X Y, p X → p (Nat.land X Y)) (ho : ∀ X Y, p X → p Y → p (Nat.lor X Y)) (hx : ∀ X Y, p X → p Y → p (Nat.xor X Y))
    (O : Nat) (s : PL) (h : ∀ i, p (s.get i)) : ∀ i, p ((apply1 O s).get i) := by
  have hd : ∀ X Y, p X → p (dif X Y) := fun X Y a => hx _ _ a (hz' _ _ a)
  have C : p (apC O s) := hd _ _ (h .x)
  have A : p (apA O s) := hz' _ _ (h .a)
  have B : p (apB O s) := hz' _ _ (h .b)
  have E : p (apE O s) := ho _ _ (hz _ _ (ho _ _ A C)) (hz _ _ B)
  have F : p (apF O s) := hz _ _ C
  have D : p (apD O s) := ho _ _ (hd _ _ A) (ho _ _ (hd _ _ B) (hd _ _ (hd _ _ C)))
  have I : p (apI O s) := hz' _ _ C
  have R : p (apR O s) := hz' _ _ D
  have L : p (apL O s) := hx _ _ D R
  rw [apply1_eq]
  intro i
  cases i with
  | q i => exact ho _ _ (h (.q i)) (ho _ _ (hz _ _ B) (ho _ _ (hz _ _ C) (hz _ _ A)))
  | t i => exact ho _ _ (h (.t i)) (ho _ _ (hz _ _ C) (ho _ _ (hz _ _ A) (hz _ _ B)))
  | o1 => exact ho _ _ (hx _ _ (h .o1) L) I
  | o2 => exact ho _ _ (hx _ _ (h .o2) R) (hz' _ _ I)
  | k2 => exact hx _ _ (hx _ _ (h .k2) (hz' _ _ (h .k1))) (hz _ _ (hz _ _ F))
  | k1 => exact hx _ _ (hx _ _ (h .k1) (hz' _ _ (h .k0))) (hz _ _ F)
  | k0 => exact hx _ _ (hx _ _ (h .k0) E) F
  | u => exact ho _ _ (h .u) C
  | p => exact ho _ _ (h .p) L
  | x => exact hx _ _ (h .x) C
  | l2 => exact h .l2
  | l1 => exact h .l1
  | l0 => exact h .l0
  | qq => exact h .qq
  | b0 => exact h .b0
  | b1 => exact h .b1
  | a => exact h .a
  | b => exact h .b
  | na => exact h .na
  | nb => exact h .nb
theorem apply_wf (h : Wf k P) : Wf k (apply1 (ones k) P) := by
  refine wf_of (ap_all (p := Ok k) (fun X _ => ok_landr X) (fun _ Y h => ok_landl h Y) (fun _ _ => ok_lor) (fun _ _ => ok_xor) _ _ h.ok')
    (ap_all (p := Lo) (fun X _ => lo_landr X) (fun _ Y h => lo_landl h Y) (fun _ _ => lo_lor) (fun _ _ => lo_xor) _ _ h.lo') fun i l e => ?_
  refine ap_all (p := Dz P.u) (fun X _ => dz_landr X) (fun _ Y h => dz_land h Y) (fun _ _ => dz_lor) (fun _ _ => dz_xor) _ _ h.dz i l ?_
  have e : ln (Nat.lor P.u (apC (ones k) P)) l = 0 := e
  rw [ln_lor] at e; exact (or_nz e).1
/-! ## the choice -/
theorem ln_apC (h : Wf k P) (l : ℕ) : ln (apC (ones k) P) l = if Nat.land (ln P.x l) (ln P.x l - 1) = 0 then ln P.x l else 0 := by
  unfold apC dif
  rw [ln_xor, ln_land_mk (mk_nz k _), ln_nz (ok_rst _ h.okx) (lo_rst _ h.lox), ln_rst h.okx h.lox]
  split
  · exact xor_z _
  · rw [if_neg (by decide)]; exact Nat.xor_self _
theorem pow_of_and {x : ℕ} (h0 : x ≠ 0) (h : Nat.land x (x - 1) = 0) : ∃ c, x = 2 ^ c := by
  obtain ⟨c, hc⟩ : ∃ c, x.testBit c = true := Nat.exists_testBit_of_ne_zero h0
  obtain ⟨c, hc, hm⟩ : ∃ c, x.testBit c = true ∧ ∀ d, d < c → x.testBit d ≠ true := by
    have E : ∃ c, x.testBit c = true := ⟨c, hc⟩
    exact ⟨Nat.find E, Nat.find_spec E, fun d hd => Nat.find_min E hd⟩
  refine ⟨c, Nat.eq_of_testBit_eq fun d => ?_⟩
  rw [Nat.testBit_two_pow]
  by_cases e : c = d
  · subst e; simp [hc]
  · rw [decide_eq_false e, ← Bool.not_eq_true]; intro q
    rcases Nat.lt_or_gt_of_ne e with g | g
    · have := (bit_and_pred x d).2 ⟨q, c, g, hc⟩; rw [h, Nat.zero_testBit] at this; cases this
    · exact hm d g q
theorem and_pow (c : ℕ) : Nat.land (2 ^ c) (2 ^ c - 1) = 0 := by rw [land_def, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]
/-- no choice, or two and more: nothing happens -/
theorem apply_old (h : Wf k P) (hx : ∀ c, ln P.x l ≠ 2 ^ c) : vw (apply1 (ones k) P) l = vw P l := by
  have C : ln (apC (ones k) P) l = 0 := by
    rw [ln_apC h]; split
    · rename_i q; by_contra n; obtain ⟨c, e⟩ := pow_of_and n q; exact hx c e
    · rfl
  have z : ∀ X, ln (Nat.land X (nz (ones k) (apC (ones k) P))) l = 0 := fun X => by
    rw [ln_land_mk (mk_nz k _), if_pos ((ln_nz (show Ok k (apC (ones k) P) from ok_dif h.okx _) (show Lo (apC (ones k) P) from lo_dif h.lox _) l).trans (if_pos C))]
  have A : ln (apA (ones k) P) l = 0 := z _
  have B : ln (apB (ones k) P) l = 0 := z _
  have r : ∀ X {Y}, ln Y l = 0 → ln (Nat.land X Y) l = 0 := fun X Y e => by rw [ln_land, e]; exact and_z _
  have s : ∀ {X} Y, ln X l = 0 → ln (Nat.land X Y) l = 0 := fun {X} Y e => by rw [ln_land, e]; exact Nat.zero_and _
  have o : ∀ {X Y}, ln X l = 0 → ln Y l = 0 → ln (Nat.lor X Y) l = 0 := fun {X Y} e e' => by rw [ln_lor, e, e']; rfl
  have d : ∀ {X} Y, ln X l = 0 → ln (dif X Y) l = 0 := fun {X} Y e => by unfold dif; rw [ln_xor, s Y e, e]; rfl
  have E : ln (apE (ones k) P) l = 0 := o (r _ (o A C)) (r _ B)
  have F : ln (apF (ones k) P) l = 0 := r _ C
  have D : ln (apD (ones k) P) l = 0 := o (d _ A) (o (d _ B) (d _ (d _ C)))
  have I : ln (apI (ones k) P) l = 0 := s _ C
  have R : ln (apR (ones k) P) l = 0 := s _ D
  have L : ln (apL (ones k) P) l = 0 := by unfold apL; rw [ln_xor, D, R]; rfl
  have oz : ∀ X {Y}, ln Y l = 0 → ln (Nat.lor X Y) l = ln X l := fun X Y e => by rw [ln_lor, e]; exact or_z _
  have xz : ∀ X {Y}, ln Y l = 0 → ln (Nat.xor X Y) l = ln X l := fun X Y e => by rw [ln_xor, e]; exact xor_z _
  rw [apply1_eq]
  refine get_ext fun i => ?_
  rw [vw, vw, get_map, get_map]
  cases i with
  | q i => exact oz _ (o (r _ B) (o (r _ C) (r _ A)))
  | t i => exact oz _ (o (r _ C) (o (r _ A) (r _ B)))
  | o1 => exact (oz _ I).trans (xz _ L)
  | o2 => exact (oz _ (s _ I)).trans (xz _ R)
  | k2 => exact (xz _ (r _ (r _ F))).trans (xz _ (r _ (r _ E)))
  | k1 => exact (xz _ (r _ F)).trans (xz _ (r _ E))
  | k0 => exact (xz _ F).trans (xz _ E)
  | u => exact oz _ C
  | p => exact oz _ L
  | x => exact xz _ C
  | _ => rfl
/-! ## the bits of the new lane -/
/-- labels that lose an open dart, that get one -/
def dD (a b c : ℕ) (α β : Bool) (x : ℕ) : Bool := (decide (x = a) && !α) || ((decide (x = b) && !β) || ((decide (x = c) && !α) && !β))
def dI (c : ℕ) (α β : Bool) (x : ℕ) : Bool := decide (x = c) && (α && β)
/-- new neighbours -/
def dE (a b c : ℕ) (α β : Bool) (x : ℕ) : Bool := (α && (decide (x = a) || decide (x = c))) || (β && decide (x = b))
def dF (c : ℕ) (β : Bool) (x : ℕ) : Bool := β && decide (x = c)
/-- the new words `w'`; `α`: `c` is a new neighbour of `a`, `β`: of `b` -/
structure Nw (w w' : PL) (a b c : ℕ) (α β : Bool) : Prop where
  q : ∀ x y, x ≤ 25 → ((w'.q x).testBit y = true ↔ (w.q x).testBit y = true ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = a))
  t : ∀ y x, y ≤ 25 → ((w'.t y).testBit x = true ↔ (w.t y).testBit x = true ∨ (y = a ∧ x = c) ∨ (y = b ∧ x = a) ∨ (y = c ∧ x = b))
  o1 : ∀ x, w'.o1.testBit x = ((w.o1.testBit x ^^ (dD a b c α β x && !w.o2.testBit x)) || dI c α β x)
  o2 : ∀ x, w'.o2.testBit x = ((w.o2.testBit x ^^ (dD a b c α β x && w.o2.testBit x)) || (dI c α β x && w.o1.testBit x))
  kn : ∀ x, knw w x + (dE a b c α β x).toNat + (dF c β x).toNat ≤ 7 → knw w' x = knw w x + (dE a b c α β x).toNat + (dF c β x).toNat
  p : ∀ x, w'.p.testBit x = (w.p.testBit x || (dD a b c α β x && !w.o2.testBit x))
  u : w'.u = w.u ||| 2 ^ c
  x : w'.x = 0
  l2 : w'.l2 = w.l2
  l1 : w'.l1 = w.l1
  l0 : w'.l0 = w.l0
  qq : w'.qq = w.qq
  b0 : w'.b0 = w.b0
  b1 : w'.b1 = w.b1
set_option synthInstance.maxSize 100000 in
set_option synthInstance.maxHeartbeats 0 in
theorem add3 : ∀ k2 k1 k0 e f : Bool, 4 * k2.toNat + 2 * k1.toNat + k0.toNat + e.toNat + f.toNat ≤ 7 →
    4 * ((k2 ^^ (k1 && (k0 && e))) ^^ ((k1 ^^ (k0 && e)) && ((k0 ^^ e) && f))).toNat + 2 * ((k1 ^^ (k0 && e)) ^^ ((k0 ^^ e) && f)).toNat + ((k0 ^^ e) ^^ f).toNat =
      4 * k2.toNat + 2 * k1.toNat + k0.toNat + e.toNat + f.toNat := by decide +kernel
theorem ap_new (h : Wf k P) (hl : l < 2 ^ k) (ha : ln P.a l = 2 ^ a) (hb : ln P.b l = 2 ^ b) (hx : ln P.x l = 2 ^ c) :
    Nw (vw P l) (vw (apply1 (ones k) P) l) a b c (!(ln P.na l).testBit c) (!(ln P.nb l).testBit c) := by
  have C : ln (apC (ones k) P) l = 2 ^ c := by rw [ln_apC h, hx, if_pos (and_pow c)]
  have oC : Ok k (apC (ones k) P) := ok_dif h.okx _
  have lC : Lo (apC (ones k) P) := lo_dif h.lox _
  have z : ∀ X, ln (Nat.land X (nz (ones k) (apC (ones k) P))) l = ln X l := fun X => by
    rw [ln_land_mk (mk_nz k _), ln_nz oC lC, if_neg]
    rw [C, if_neg (Nat.two_pow_pos c).ne']; decide
  have A : ln (apA (ones k) P) l = 2 ^ a := (z _).trans ha
  have B : ln (apB (ones k) P) l = 2 ^ b := (z _).trans hb
  have lt : ∀ {X c}, ln X l = 2 ^ c → c < 32 := fun {X c} e => bit_lt (X := X) (l := l) (by rw [e, Nat.testBit_two_pow]; simp)
  have a32 := lt ha; have b32 := lt hb; have c32 := lt hx
  have m : ∀ {X : ℕ} (x : ℕ), Ok k X → Lo X → x < 32 → (ln (nt (ones k) (nz (ones k) (Nat.land (apC (ones k) P) X))) l).testBit x = !(ln X l).testBit c := fun {X} x oX lX x32 => by
    rw [ln_nt_mk (ok_nz k _) (mk_nz k _) hl, ln_nz (ok_landl oC _) (lo_landl lC _), ln_land, C]
    have e : Nat.land (2 ^ c) (ln X l) = 0 ↔ (ln X l).testBit c = false := by
      rw [land_def, Nat.and_comm, Nat.and_two_pow]; cases (ln X l).testBit c <;> simp
    cases q : (ln X l).testBit c
    · rw [if_pos (e.2 q), if_pos rfl, Nat.testBit_two_pow_sub_one]; simp [x32]
    · have g : ¬Nat.land (2 ^ c) (ln X l) = 0 := fun g => by rw [e.1 g] at q; cases q
      rw [if_neg g, if_neg (by decide)]; simp
  have M : ∀ x, x < 32 → (ln (apM (ones k) P) l).testBit x = !(ln P.na l).testBit c := fun x => m x (h.ok' .na) (h.lo' .na)
  have N : ∀ x, x < 32 → (ln (apN (ones k) P) l).testBit x = !(ln P.nb l).testBit c := fun x => m x (h.ok' .nb) (h.lo' .nb)
  generalize hα : (!(ln P.na l).testBit c) = α at M ⊢
  generalize hβ : (!(ln P.nb l).testBit c) = β at N ⊢
  have pw : ∀ d x : ℕ, (2 ^ d).testBit x = decide (x = d) := fun d x => by rw [Nat.testBit_two_pow]; exact decide_eq_decide.2 eq_comm
  have E : ∀ x, x < 32 → (ln (apE (ones k) P) l).testBit x = dE a b c α β x := fun x h => by
    unfold apE dE; rw [bit_lor, bit_land, bit_land, bit_lor, M x h, N x h, A, B, C, pw, pw, pw]
  have F : ∀ x, x < 32 → (ln (apF (ones k) P) l).testBit x = dF c β x := fun x h => by unfold apF dF; rw [bit_land, N x h, C, pw]
  have D : ∀ x, x < 32 → (ln (apD (ones k) P) l).testBit x = dD a b c α β x := fun x h => by
    unfold apD dD; rw [bit_lor, bit_lor, bit_dif, bit_dif, bit_dif, bit_dif, M x h, N x h, A, B, C, pw, pw, pw]
  have I : ∀ x, x < 32 → (ln (apI (ones k) P) l).testBit x = dI c α β x := fun x h => by unfold apI dI; rw [bit_land, bit_land, M x h, N x h, C, pw]
  have R : ∀ x, x < 32 → (ln (apR (ones k) P) l).testBit x = (dD a b c α β x && (ln P.o2 l).testBit x) := fun x h => by unfold apR; rw [bit_land, D x h]
  have L : ∀ x, x < 32 → (ln (apL (ones k) P) l).testBit x = (dD a b c α β x && !(ln P.o2 l).testBit x) := fun x h => by
    unfold apL; rw [bit_xor, D x h, R x h]; cases dD a b c α β x <;> cases (ln P.o2 l).testBit x <;> rfl
  have o : ∀ x, 32 ≤ x → dE a b c α β x = false ∧ dF c β x = false ∧ dD a b c α β x = false ∧ dI c α β x = false := fun x q => by
    unfold dE dF dD dI
    rw [decide_eq_false (show x ≠ a by omega), decide_eq_false (show x ≠ b by omega), decide_eq_false (show x ≠ c by omega)]
    simp
  have big : ∀ (X x : ℕ), 32 ≤ x → (ln X l).testBit x = false := fun X x q => bit_ge q
  have s : ∀ (i X Y x : ℕ), i ≤ 25 → (ln (Nat.land (sp (ones k) i X) Y) l).testBit x = ((ln X l).testBit i && (ln Y l).testBit x) := fun i X Y x hi => by
    rw [bit_land]
    rcases Nat.lt_or_ge x 32 with q | q
    · rw [show (ln (sp (ones k) i X) l).testBit x = (ln X l).testBit i from by
        rw [Bool.eq_iff_iff, bit_sp k i X l x (by omega) q]; exact and_iff_right hl]
    · rw [big Y x q, Bool.and_false, Bool.and_false]
  rw [apply1_eq]
  refine { q := fun x y hx => ?_, t := fun y x hy => ?_, o1 := fun x => ?_, o2 := fun x => ?_, kn := fun x hk => ?_, p := fun x => ?_, u := ?_, x := ?_, l2 := rfl, l1 := rfl, l0 := rfl, qq := rfl, b0 := rfl, b1 := rfl }
  · show (ln (Nat.lor (P.q x) _) l).testBit y = true ↔ (ln (P.q x) l).testBit y = true ∨ _
    rw [bit_lor, bit_lor, bit_lor, s _ _ _ _ hx, s _ _ _ _ hx, s _ _ _ _ hx, ha, hb, A, B, C]
    simp only [pw, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  · show (ln (Nat.lor (P.t y) _) l).testBit x = true ↔ (ln (P.t y) l).testBit x = true ∨ _
    rw [bit_lor, bit_lor, bit_lor, s _ _ _ _ hy, s _ _ _ _ hy, s _ _ _ _ hy, ha, hb, A, B, C]
    simp only [pw, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  · show (ln (Nat.lor (Nat.xor P.o1 _) _) l).testBit x = ((ln P.o1 l).testBit x ^^ _ || _)
    rw [bit_lor, bit_xor]
    rcases Nat.lt_or_ge x 32 with q | q
    · rw [L x q, I x q]; rfl
    · rw [big _ x q, big _ x q, big _ x q, (o x q).2.2.1, (o x q).2.2.2]; rfl
  · show (ln (Nat.lor (Nat.xor P.o2 _) _) l).testBit x = ((ln P.o2 l).testBit x ^^ _ || _)
    rw [bit_lor, bit_xor, bit_land]
    rcases Nat.lt_or_ge x 32 with q | q
    · rw [R x q, I x q]; rfl
    · rw [big _ x q, big _ x q, big _ x q, (o x q).2.2.1, (o x q).2.2.2]; rfl
  · rcases Nat.lt_or_ge x 32 with q | q
    · have t := add3 ((ln P.k2 l).testBit x) ((ln P.k1 l).testBit x) ((ln P.k0 l).testBit x) (dE a b c α β x) (dF c β x) hk
      refine Eq.trans ?_ t
      show 4 * ((ln (Nat.xor (Nat.xor P.k2 _) _) l).testBit x).toNat + 2 * ((ln (Nat.xor (Nat.xor P.k1 _) _) l).testBit x).toNat + ((ln (Nat.xor (Nat.xor P.k0 _) _) l).testBit x).toNat = _
      simp only [bit_xor, bit_land, E x q, F x q]
    · unfold knw
      have v : ∀ X, (ln X l).testBit x = false := fun X => big X x q
      rw [(o x q).1, (o x q).2.1]
      show 4 * ((ln _ l).testBit x).toNat + 2 * ((ln _ l).testBit x).toNat + ((ln _ l).testBit x).toNat = 4 * ((ln _ l).testBit x).toNat + 2 * ((ln _ l).testBit x).toNat + ((ln _ l).testBit x).toNat + _ + _
      simp only [v]; rfl
  · show (ln (Nat.lor P.p _) l).testBit x = ((ln P.p l).testBit x || _)
    rw [bit_lor]
    rcases Nat.lt_or_ge x 32 with q | q
    · rw [L x q]; rfl
    · rw [big _ x q, big _ x q, (o x q).2.2.1]; rfl
  · show ln (Nat.lor P.u _) l = _
    rw [ln_lor, C]; rfl
  · show ln (Nat.xor P.x _) l = 0
    rw [ln_xor, C, hx]; exact Nat.xor_self _
end T25.Lane
