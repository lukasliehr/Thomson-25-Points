module
public import T25.LaneMove
public import T25.LaneE1
/-! Lanes, part 5: every live state is still there after a move between lanes and pools (definitions of the moves: `T25.LaneMove`).
`J` is any property of one lane, so nothing here depends on the rule of the search. -/
@[expose] public section
namespace T25.Lane
/-! ## pools and live lanes -/
def PL.All (p : Nat → Prop) (s : PL) : Prop := (∀ i, p (s.q i)) ∧ (∀ i, p (s.t i)) ∧ p s.o1 ∧ p s.o2 ∧ p s.l2 ∧ p s.l1 ∧ p s.l0 ∧ p s.k2 ∧ p s.k1 ∧ p s.k0 ∧ p s.qq ∧ p s.u ∧ p s.p ∧ p s.b0 ∧ p s.b1 ∧ p s.a ∧ p s.b ∧ p s.na ∧ p s.nb ∧ p s.x
def vw (s : PL) (l : Nat) : PL := s.map fun X => ln X l
/-- a pool of width `2 ^ k`: words within the width, bit 31 free, free lanes are zero -/
structure Wf (k : Nat) (s : PL) : Prop where
  ok : s.All (Ok k)
  lo : s.All Lo
  fr : ∀ l, ln s.u l = 0 → (vw s l).All (· = 0)
/-- lane `l` is live: in use, and either without choices yet (then `J` holds) or one of its choices `c` is right (then `J` holds for the state with the only choice `c`) -/
def Has (J : PL → Prop) (s : PL) (l : Nat) : Prop :=
  ln s.u l ≠ 0 ∧ ((ln s.x l = 0 ∧ J (vw s l)) ∨ ∃ c, (ln s.x l).testBit c = true ∧ J { vw s l with x := 2 ^ c })
/-- some lane is live -/
def Ex (J : PL → Prop) (s : PL) : Prop := ∃ l, Has J s l
/-- `sh` and `hs` move whole lanes by `d`: the three cases that occur are no move, `d` lanes up, `d` lanes down -/
inductive Mv : (Nat → Nat) → (Nat → Nat) → Prop
  | id : Mv (fun X => X) (fun X => X)
  | up (d : Nat) : Mv (fun X => Nat.shiftLeft X (32 * d)) (fun X => Nat.shiftRight X (32 * d))
  | dn (d : Nat) : Mv (fun X => Nat.shiftRight X (32 * d)) (fun X => Nat.shiftLeft X (32 * d))

/-! ## general: free lanes, shifts of lanes -/
/-- the free lanes (`u` empty) are empty in `X` -/
def Dz (u X : Nat) : Prop := ∀ l, ln u l = 0 → ln X l = 0
theorem dz_self (u : Nat) : Dz u u := fun _ h => h
theorem dz_zero (u : Nat) : Dz u 0 := fun l _ => ln_zero l
theorem dz_land {u X : Nat} (h : Dz u X) (Y : Nat) : Dz u (Nat.land X Y) := fun l e => by rw [ln_land, h l e]; exact Nat.zero_and _
theorem dz_landr {u Y : Nat} (X : Nat) (h : Dz u Y) : Dz u (Nat.land X Y) := fun l e => by rw [ln_land, h l e]; exact Nat.and_zero _
theorem dz_lor {u X Y : Nat} (h : Dz u X) (h' : Dz u Y) : Dz u (Nat.lor X Y) := fun l e => by rw [ln_lor, h l e, h' l e]; rfl
theorem dz_xor {u X Y : Nat} (h : Dz u X) (h' : Dz u Y) : Dz u (Nat.xor X Y) := fun l e => by rw [ln_xor, h l e, h' l e]; rfl
theorem dz_ok {k u X : Nat} (h : Ok k u) (h' : Dz u X) : Ok k X := ok_of_ln fun l hl => h' l (ln_of_ok h hl)
/-- a shift of lanes `sh`, its inverse `hs`, and the lane `s l` from which `sh` takes the lane `l` (`2 ^ k` or more: from outside) -/
structure Mvs (k : Nat) (sh hs s : Nat → Nat) : Prop where
  h1 : ∀ X, Ok k X → ∀ l, l < 2 ^ k → ln (sh X) l = ln X (s l)
  h2 : ∀ X l l', l < 2 ^ k → l' < 2 ^ k → s l' = l → ln (hs X) l = ln X l'
  h3 : ∀ X, Ok k X → ∀ l, l < 2 ^ k → (∀ l', l' < 2 ^ k → s l' ≠ l) → ln (hs X) l = 0
theorem mv_up (k d : Nat) : Mvs k (fun X => Nat.shiftLeft X (32 * d)) (fun X => Nat.shiftRight X (32 * d)) (fun l => if d ≤ l then l - d else l + 2 ^ k) := by
  refine ⟨fun X hX l hl => ?_, fun X l l' hl hl' e => ?_, fun X hX l hl h => ?_⟩
  · rw [ln_up]; split
    · rfl
    · rw [ln_of_ok hX (by omega)]
  · rw [ln_down]
    split at e
    · rw [show l + d = l' by omega]
    · omega
  · rw [ln_down]
    apply ln_of_ok hX
    rcases Nat.lt_or_ge (l + d) (2 ^ k) with q | q
    · exact absurd (by rw [if_pos (Nat.le_add_left d l), Nat.add_sub_cancel]) (h (l + d) q)
    · exact q
theorem mv_down (k d : Nat) : Mvs k (fun X => Nat.shiftRight X (32 * d)) (fun X => Nat.shiftLeft X (32 * d)) (fun l => l + d) := by
  refine ⟨fun X hX l hl => ln_down X d l, fun X l l' hl hl' e => ?_, fun X hX l hl h => ?_⟩
  · rw [ln_up, if_pos (by omega), show l - d = l' by omega]
  · rw [ln_up]; split
    · exact absurd (by omega) (h (l - d) (by omega))
    · rfl
/-- the lanes that take: free, and the lane from which they take has two choices -/
def tkS (O : Nat) (sh : Nat → Nat) (u r : Nat) : Nat := Nat.land (nt O (nz O u)) (sh (nz O r))
theorem ln_tkS {k : Nat} {sh hs s : Nat → Nat} (M : Mvs k sh hs s) {u r : Nat} (hu : Ok k u) (hu' : Lo u) (hr : Ok k r) (hr' : Lo r) {l : Nat} (hl : l < 2 ^ k) :
    ln (tkS (ones k) sh u r) l = if ln u l = 0 ∧ ln r (s l) ≠ 0 then 2 ^ 32 - 1 else 0 := by
  unfold tkS
  rw [ln_land, ln_nt_mk (ok_nz k u) (mk_nz k u) hl, M.h1 _ (ok_nz k r) l hl, ln_nz hu hu', ln_nz hr hr']
  by_cases a : ln u l = 0 <;> by_cases b : ln r (s l) = 0 <;> simp [a, b]

theorem Mv.mvs {sh hs : Nat → Nat} (m : Mv sh hs) (k : Nat) : ∃ s, Mvs k sh hs s := by
  cases m with
  | id => exact ⟨fun l => l, fun _ _ _ _ => rfl, fun X _ _ _ _ e => congrArg (ln X) e.symm, fun _ _ l hl h => absurd rfl (h l hl)⟩
  | up d => exact ⟨_, mv_up k d⟩
  | dn d => exact ⟨_, mv_down k d⟩
/-! ## the words of a pool by an index -/
inductive Ix where
  | q (i : Nat)
  | t (i : Nat)
  | o1
  | o2
  | l2
  | l1
  | l0
  | k2
  | k1
  | k0
  | qq
  | u
  | p
  | b0
  | b1
  | a
  | b
  | na
  | nb
  | x

def PL.get (s : PL) : Ix → Nat
  | .q i => s.q i
  | .t i => s.t i
  | .o1 => s.o1
  | .o2 => s.o2
  | .l2 => s.l2
  | .l1 => s.l1
  | .l0 => s.l0
  | .k2 => s.k2
  | .k1 => s.k1
  | .k0 => s.k0
  | .qq => s.qq
  | .u => s.u
  | .p => s.p
  | .b0 => s.b0
  | .b1 => s.b1
  | .a => s.a
  | .b => s.b
  | .na => s.na
  | .nb => s.nb
  | .x => s.x

theorem all_iff {p : Nat → Prop} {s : PL} : s.All p ↔ ∀ i, p (s.get i) := by
  constructor
  · rintro ⟨q, t, h_o1, h_o2, h_l2, h_l1, h_l0, h_k2, h_k1, h_k0, h_qq, h_u, h_p, h_b0, h_b1, h_a, h_b, h_na, h_nb, h_x⟩ i
    cases i with
    | q i => exact q i
    | t i => exact t i
    | o1 => exact h_o1
    | o2 => exact h_o2
    | l2 => exact h_l2
    | l1 => exact h_l1
    | l0 => exact h_l0
    | k2 => exact h_k2
    | k1 => exact h_k1
    | k0 => exact h_k0
    | qq => exact h_qq
    | u => exact h_u
    | p => exact h_p
    | b0 => exact h_b0
    | b1 => exact h_b1
    | a => exact h_a
    | b => exact h_b
    | na => exact h_na
    | nb => exact h_nb
    | x => exact h_x
  · intro h
    exact ⟨fun i => h (.q i), fun i => h (.t i), h .o1, h .o2, h .l2, h .l1, h .l0, h .k2, h .k1, h .k0, h .qq, h .u, h .p, h .b0, h .b1, h .a, h .b, h .na, h .nb, h .x⟩
theorem get_ext {s r : PL} (h : ∀ i, s.get i = r.get i) : s = r := by
  cases s; cases r
  congr 1
  · funext i; exact h (.q i)
  · funext i; exact h (.t i)
  · exact h .o1
  · exact h .o2
  · exact h .l2
  · exact h .l1
  · exact h .l0
  · exact h .k2
  · exact h .k1
  · exact h .k0
  · exact h .qq
  · exact h .u
  · exact h .p
  · exact h .b0
  · exact h .b1
  · exact h .a
  · exact h .b
  · exact h .na
  · exact h .nb
  · exact h .x

theorem get_map (f : Nat → Nat) (s : PL) (i : Ix) : (s.map f).get i = f (s.get i) := by cases i <;> rfl
theorem get_map2 (f : Nat → Nat → Nat) (s r : PL) (i : Ix) : (s.map2 f r).get i = f (s.get i) (r.get i) := by cases i <;> rfl
theorem get_ne (s : PL) (v : Nat) {i : Ix} (h : i ≠ .x) : ({ s with x := v } : PL).get i = s.get i := by cases i <;> first | rfl | exact absurd rfl h
theorem x_or (i : Ix) : i = .x ∨ i ≠ .x := by cases i <;> first | exact .inl rfl | exact .inr (fun h => by cases h)
theorem Wf.ok' {k : Nat} {s : PL} (h : Wf k s) (i : Ix) : Ok k (s.get i) := all_iff.1 h.ok i
theorem Wf.lo' {k : Nat} {s : PL} (h : Wf k s) (i : Ix) : Lo (s.get i) := all_iff.1 h.lo i
theorem Wf.dz {k : Nat} {s : PL} (h : Wf k s) (i : Ix) : Dz s.u (s.get i) := fun l e => by have := all_iff.1 (h.fr l e) i; rwa [vw, get_map] at this
theorem Wf.okx {k : Nat} {s : PL} (h : Wf k s) : Ok k s.x := h.ok' .x
theorem Wf.oku {k : Nat} {s : PL} (h : Wf k s) : Ok k s.u := h.ok' .u
theorem Wf.lox {k : Nat} {s : PL} (h : Wf k s) : Lo s.x := h.lo' .x
theorem Wf.lou {k : Nat} {s : PL} (h : Wf k s) : Lo s.u := h.lo' .u
theorem Wf.dzx {k : Nat} {s : PL} (h : Wf k s) : Dz s.u s.x := h.dz .x
theorem Wf.dzu {k : Nat} {s : PL} (h : Wf k s) : Dz s.u s.u := h.dz .u
theorem wf_of {k : Nat} {s : PL} (h1 : ∀ i, Ok k (s.get i)) (h2 : ∀ i, Lo (s.get i)) (h3 : ∀ i, Dz s.u (s.get i)) : Wf k s :=
  ⟨all_iff.2 h1, all_iff.2 h2, fun l e => all_iff.2 fun i => by rw [vw, get_map]; exact h3 i l e⟩
/-- a lane with the same words -/
theorem has_mv {J : PL → Prop} {s r : PL} {l l' : Nat} (h : ∀ i, ln (r.get i) l' = ln (s.get i) l) (H : Has J s l) : Has J r l' := by
  have e : vw r l' = vw s l := get_ext fun i => by rw [vw, vw, get_map, get_map]; exact h i
  have hu : ln r.u l' = ln s.u l := h .u
  have hx : ln r.x l' = ln s.x l := h .x
  unfold Has at H ⊢
  rw [e, hu, hx]; exact H
/-- a lane with the same words and at least the choice `c` -/
theorem has_ch {J : PL → Prop} {s r : PL} {l l' c : Nat} (h : ∀ i, i ≠ .x → ln (r.get i) l' = ln (s.get i) l) (hu : ln s.u l ≠ 0) (hj : J { vw s l with x := 2 ^ c })
    (hc : (ln r.x l').testBit c = true) : Has J r l' := by
  have e : ({ vw r l' with x := 2 ^ c } : PL) = { vw s l with x := 2 ^ c } := get_ext fun i => by
    rcases x_or i with rfl | q
    · rfl
    · rw [get_ne (vw r l') _ q, get_ne (vw s l) _ q, vw, vw, get_map, get_map]; exact h i q
  refine ⟨by rw [show ln r.u l' = ln s.u l from h .u (by intro q; cases q)]; exact hu, .inr ⟨c, hc, ?_⟩⟩
  rw [e]; exact hj
theorem has_lt {J : PL → Prop} {k : Nat} {s : PL} {l : Nat} (h : Wf k s) (H : Has J s l) : l < 2 ^ k := Nat.lt_of_not_le fun h' => H.1 (ln_of_ok (h.ok' .u) h')
theorem and_f (X l : Nat) : Nat.land (ln X l) (2 ^ 32 - 1) = ln X l := and_full (ln_lt X l)
theorem and_z (x : Nat) : Nat.land x 0 = 0 := Nat.and_zero x
theorem or_z (x : Nat) : Nat.lor x 0 = x := Nat.or_zero x
theorem z_or (x : Nat) : Nat.lor 0 x = x := Nat.zero_or x
theorem xor_z (x : Nat) : Nat.xor x 0 = x := Nat.xor_zero x
theorem or_nz {x y : Nat} (h : Nat.lor x y = 0) : x = 0 ∧ y = 0 := Nat.or_eq_zero_iff.1 h
/-! ## give and take -/
variable {k : Nat} {J : PL → Prop} {sh hs : Nat → Nat} {P A Z s : PL}

/-- taken words in the lane `l` -/
theorem ln_take {s : Nat → Nat} (M : Mvs k sh hs s) {u r : Nat} (hu : Ok k u) (hu' : Lo u) (hr : Ok k r) (hr' : Lo r) {X Y : Nat} (hY : Ok k Y) (hX : Dz u X) {l : Nat} (hl : l < 2 ^ k) :
    ln (Nat.lor X (Nat.land (sh Y) (tkS (ones k) sh u r))) l = if ln u l = 0 ∧ ln r (s l) ≠ 0 then ln Y (s l) else ln X l := by
  rw [ln_lor, ln_land, ln_tkS M hu hu' hr hr' hl, M.h1 Y hY l hl]; split
  · rename_i h; rw [hX l h.1, and_f, z_or]
  · rw [and_z, or_z]
theorem ok_tkS (sh : Nat → Nat) (r : Nat) (u : Nat) : Ok k (tkS (ones k) sh u r) := ok_landl (ok_nt (ok_nz k u)) _
/-- what the giving lanes see: `ln (hs tk) l` is full, and then a free lane `l'` has taken it, or empty -/
theorem back {s : Nat → Nat} (M : Mvs k sh hs s) {u r : Nat} (hu : Ok k u) (hu' : Lo u) (hr : Ok k r) (hr' : Lo r) {l : Nat} (hl : l < 2 ^ k) :
    ln (hs (tkS (ones k) sh u r)) l = 0 ∨ ln (hs (tkS (ones k) sh u r)) l = 2 ^ 32 - 1 ∧ ln r l ≠ 0 ∧ ∃ l', l' < 2 ^ k ∧ s l' = l ∧ ln u l' = 0 := by
  by_cases q : ∃ l', l' < 2 ^ k ∧ s l' = l
  · obtain ⟨l', hl', q⟩ := q
    rw [M.h2 _ l l' hl hl' q, ln_tkS M hu hu' hr hr' hl']
    split
    · rename_i c; rw [q] at c; exact .inr ⟨rfl, c.2, l', hl', q, c.1⟩
    · exact .inl rfl
  · exact .inl (M.h3 _ (ok_tkS sh r u) l hl fun l' h1 h2 => q ⟨l', h1, h2⟩)
theorem lo_take (tk : Nat) (sh : Nat → Nat) {X Y : Nat} (hX : Lo X) (h : Lo (Nat.land (sh Y) tk)) : Lo (Nat.lor X (Nat.land (sh Y) tk)) := lo_lor hX h
/-- the taken words are free of bit 31 -/
theorem lo_tk {s : Nat → Nat} (M : Mvs k sh hs s) {Y : Nat} (hY : Ok k Y) (hY' : Lo Y) {tk : Nat} (ht : Ok k tk) : Lo (Nat.land (sh Y) tk) := fun l => by
  rcases Nat.lt_or_ge l (2 ^ k) with hl | hl
  · rw [ln_land, M.h1 Y hY l hl]; exact Nat.lt_of_le_of_lt Nat.and_le_left (hY' _)
  · rw [ln_of_ok (ok_landr _ ht) hl]; decide
theorem lwb_rst (O X : Nat) : Nat.xor X (rst O X) = lwb O X := rfl
theorem rst_zero {X : Nat} (h : Ok k X) (h' : Lo X) {l : Nat} (e : ln X l = 0) : ln (rst (ones k) X) l = 0 := by rw [ln_rst h h', e]; rfl
theorem give_wf (m : Mv sh hs) (hP : Wf k P) (hA : Wf k A) : Wf k (give (ones k) sh hs P A).1 ∧ Wf k (give (ones k) sh hs P A).2 := by
  obtain ⟨s, M⟩ := m.mvs k
  have rO := ok_rst (ones k) hP.okx
  have rL := lo_rst (ones k) hP.lox
  have rD : Dz P.u (rst (ones k) P.x) := fun l e => rst_zero hP.okx hP.lox (hP.dzx l e)
  have L := fun {X Y : Nat} (hY : Ok k Y) (hX : Dz A.u X) {l : Nat} (hl : l < 2 ^ k) => ln_take M hA.oku hA.lou rO rL hY hX hl
  have tO : Ok k (tkS (ones k) sh A.u (rst (ones k) P.x)) := ok_tkS sh _ _
  constructor
  · show Wf k { P with x := Nat.xor P.x (Nat.land (rst (ones k) P.x) (hs (tkS (ones k) sh A.u (rst (ones k) P.x)))) }
    refine wf_of (fun i => ?_) (fun i => ?_) (fun i => ?_) <;> rcases x_or i with rfl | q
    · exact ok_xor hP.okx (ok_landl rO _)
    · rw [get_ne _ _ q]; exact hP.ok' i
    · exact lo_xor hP.lox (lo_landl rL _)
    · rw [get_ne _ _ q]; exact hP.lo' i
    · exact dz_xor hP.dzx (dz_land rD _)
    · rw [get_ne _ _ q]; exact hP.dz i
  · show Wf k { A.map2 (fun X Y => Nat.lor X (Nat.land (sh Y) (tkS (ones k) sh A.u (rst (ones k) P.x)))) P with x := Nat.lor A.x (Nat.land (sh (rst (ones k) P.x)) (tkS (ones k) sh A.u (rst (ones k) P.x))) }
    refine wf_of (fun i => ?_) (fun i => ?_) (fun i l e => ?_)
    · rcases x_or i with rfl | q
      · exact ok_lor hA.okx (ok_landr _ tO)
      · rw [get_ne _ _ q, get_map2]; exact ok_lor (hA.ok' i) (ok_landr _ tO)
    · rcases x_or i with rfl | q
      · exact lo_lor hA.lox (lo_tk M rO rL tO)
      · rw [get_ne _ _ q, get_map2]; exact lo_lor (hA.lo' i) (lo_tk M (hP.ok' i) (hP.lo' i) tO)
    · rcases Nat.lt_or_ge l (2 ^ k) with hl | hl
      · have e : ln (Nat.lor A.u (Nat.land (sh P.u) (tkS (ones k) sh A.u (rst (ones k) P.x)))) l = 0 := e
        rw [L hP.oku hA.dzu hl] at e
        have key : ∀ X Y, Ok k Y → Dz A.u X → Dz P.u Y → ln (Nat.lor X (Nat.land (sh Y) (tkS (ones k) sh A.u (rst (ones k) P.x)))) l = 0 := fun X Y h1 h2 h3 => by
          rw [L h1 h2 hl]; split
          · rename_i c; rw [if_pos c] at e; exact h3 _ e
          · rename_i c; rw [if_neg c] at e; exact h2 _ e
        rcases x_or i with rfl | q
        · exact key _ _ rO hA.dzx rD
        · rw [get_ne _ _ q, get_map2]; exact key _ _ (hP.ok' i) (hA.dz i) (hP.dz i)
      · rcases x_or i with rfl | q
        · exact ln_of_ok (ok_lor hA.okx (ok_landr _ tO)) hl
        · rw [get_ne _ _ q, get_map2]; exact ln_of_ok (ok_lor (hA.ok' i) (ok_landr _ tO)) hl
theorem give_ok (m : Mv sh hs) (hP : Wf k P) (hA : Wf k A) (h : Ex J P ∨ Ex J A) : Ex J (give (ones k) sh hs P A).1 ∨ Ex J (give (ones k) sh hs P A).2 := by
  obtain ⟨s, M⟩ := m.mvs k
  have rO := ok_rst (ones k) hP.okx
  have rL := lo_rst (ones k) hP.lox
  have L := fun {X Y : Nat} (hY : Ok k Y) (hX : Dz A.u X) {l : Nat} (hl : l < 2 ^ k) => ln_take M hA.oku hA.lou rO rL hY hX hl
  have B := fun {l : Nat} (hl : l < 2 ^ k) => back M hA.oku hA.lou rO rL hl
  show Ex J { P with x := Nat.xor P.x (Nat.land (rst (ones k) P.x) (hs (tkS (ones k) sh A.u (rst (ones k) P.x)))) } ∨
    Ex J { A.map2 (fun X Y => Nat.lor X (Nat.land (sh Y) (tkS (ones k) sh A.u (rst (ones k) P.x)))) P with x := Nat.lor A.x (Nat.land (sh (rst (ones k) P.x)) (tkS (ones k) sh A.u (rst (ones k) P.x))) }
  rcases h with ⟨l, H⟩ | ⟨l, H⟩
  · have hl := has_lt hP H
    obtain ⟨hu, ⟨h0, hj⟩ | ⟨c, hc, hj⟩⟩ := H
    · refine .inl ⟨l, has_mv (s := P) (l := l) (fun i => ?_) ⟨hu, .inl ⟨h0, hj⟩⟩⟩
      rcases x_or i with rfl | q
      · show ln (Nat.xor P.x (Nat.land _ _)) l = ln P.x l
        rw [ln_xor, ln_land, rst_zero hP.okx hP.lox h0]; exact (congrArg _ (Nat.zero_and _)).trans (Nat.xor_zero _)
      · rw [get_ne _ _ q]
    · cases e : (ln (Nat.land (rst (ones k) P.x) (hs (tkS (ones k) sh A.u (rst (ones k) P.x)))) l).testBit c
      · refine .inl ⟨l, has_ch (s := P) (l := l) (c := c) (fun i q => by rw [get_ne _ _ q]) hu hj ?_⟩
        show (ln (Nat.xor P.x (Nat.land _ _)) l).testBit c = true
        rw [bit_xor, hc, e]; rfl
      · rw [bit_land, Bool.and_eq_true] at e
        rcases B hl with b | ⟨_, br, l', hl', q, bu⟩
        · rw [b, Nat.zero_testBit] at e; cases e.2
        · have c1 : ln A.u l' = 0 ∧ ln (rst (ones k) P.x) (s l') ≠ 0 := ⟨bu, by rw [q]; exact br⟩
          refine .inr ⟨l', has_ch (s := P) (l := l) (c := c) (fun i qi => ?_) hu hj ?_⟩
          · rw [get_ne _ _ qi, get_map2, L (hP.ok' i) (hA.dz i) hl', if_pos c1, q]
          · show (ln (Nat.lor A.x (Nat.land (sh _) _)) l').testBit c = true
            rw [L rO hA.dzx hl', if_pos c1, q]; exact e.1
  · have hl := has_lt hA H
    refine .inr ⟨l, has_mv (s := A) (l := l) (fun i => ?_) H⟩
    have c1 : ¬ (ln A.u l = 0 ∧ ln (rst (ones k) P.x) (s l) ≠ 0) := fun q => H.1 q.1
    rcases x_or i with rfl | q
    · show ln (Nat.lor A.x (Nat.land (sh _) _)) l = _
      rw [L rO hA.dzx hl, if_neg c1]; rfl
    · rw [get_ne _ _ q, get_map2, L (hP.ok' i) (hA.dz i) hl, if_neg c1]
/-- the lanes of `Z` that stay in use: not taken, or with a second choice -/
theorem take_ng {r T : Nat} (rO : Ok k r) (rL : Lo r) {l : Nat} {p : Prop} (h : ln T l = 0 ∨ ln T l = 2 ^ 32 - 1 ∧ p) (hl : l < 2 ^ k) :
    ln (nt (ones k) (dif T (nz (ones k) r))) l = 2 ^ 32 - 1 ∨ ln (nt (ones k) (dif T (nz (ones k) r))) l = 0 ∧ ln r l = 0 ∧ ln T l = 2 ^ 32 - 1 := by
  have e : ln (nt (ones k) (dif T (nz (ones k) r))) l = Nat.xor (2 ^ 32 - 1) (Nat.xor (ln T l) (Nat.land (ln T l) (if ln r l = 0 then 0 else 2 ^ 32 - 1))) := by
    unfold nt dif; rw [ln_xor, ln_const (by decide), if_pos hl, ln_xor, ln_land, ln_nz rO rL]; rfl
  rw [e]
  rcases h with h | ⟨h, _⟩
  · rw [h]; exact .inl ((congrArg _ ((congrArg _ (Nat.zero_and _)).trans (Nat.xor_self _))).trans (Nat.xor_zero _))
  · rw [h]
    by_cases q : ln r l = 0
    · rw [if_pos q]; exact .inr ⟨by decide, q, rfl⟩
    · rw [if_neg q]; exact .inl (by decide)

theorem take_wf (m : Mv sh hs) (hP : Wf k P) (hZ : Wf k Z) : Wf k (take (ones k) sh hs P Z).1 ∧ Wf k (take (ones k) sh hs P Z).2 := by
  obtain ⟨s, M⟩ := m.mvs k
  have L := fun {X Y : Nat} (hY : Ok k Y) (hX : Dz P.u X) {l : Nat} (hl : l < 2 ^ k) => ln_take M hP.oku hP.lou hZ.oku hZ.lou hY hX hl
  have B := fun {l : Nat} (hl : l < 2 ^ k) => back M hP.oku hP.lou hZ.oku hZ.lou hl
  have tO : Ok k (tkS (ones k) sh P.u Z.u) := ok_tkS sh _ _
  have rO := ok_rst (ones k) hZ.okx
  have rL := lo_rst (ones k) hZ.lox
  have oO : Ok k (Nat.xor Z.x (rst (ones k) Z.x)) := ok_xor hZ.okx rO
  have oL : Lo (Nat.xor Z.x (rst (ones k) Z.x)) := lo_xor hZ.lox rL
  have oD : Dz Z.u (Nat.xor Z.x (rst (ones k) Z.x)) := dz_xor hZ.dzx fun l e => rst_zero hZ.okx hZ.lox (hZ.dzx l e)
  constructor
  · show Wf k { P.map2 (fun X Y => Nat.lor X (Nat.land (sh Y) (tkS (ones k) sh P.u Z.u))) Z with x := Nat.lor P.x (Nat.land (sh (Nat.xor Z.x (rst (ones k) Z.x))) (tkS (ones k) sh P.u Z.u)) }
    refine wf_of (fun i => ?_) (fun i => ?_) (fun i l e => ?_)
    · rcases x_or i with rfl | q
      · exact ok_lor hP.okx (ok_landr _ tO)
      · rw [get_ne _ _ q, get_map2]; exact ok_lor (hP.ok' i) (ok_landr _ tO)
    · rcases x_or i with rfl | q
      · exact lo_lor hP.lox (lo_tk M oO oL tO)
      · rw [get_ne _ _ q, get_map2]; exact lo_lor (hP.lo' i) (lo_tk M (hZ.ok' i) (hZ.lo' i) tO)
    · rcases Nat.lt_or_ge l (2 ^ k) with hl | hl
      · have e : ln (Nat.lor P.u (Nat.land (sh Z.u) (tkS (ones k) sh P.u Z.u))) l = 0 := e
        rw [L hZ.oku hP.dzu hl] at e
        have key : ∀ X Y, Ok k Y → Dz P.u X → Dz Z.u Y → ln (Nat.lor X (Nat.land (sh Y) (tkS (ones k) sh P.u Z.u))) l = 0 := fun X Y h1 h2 h3 => by
          rw [L h1 h2 hl]; split
          · rename_i c; rw [if_pos c] at e; exact h3 _ e
          · rename_i c; rw [if_neg c] at e; exact h2 _ e
        rcases x_or i with rfl | q
        · exact key _ _ oO hP.dzx oD
        · rw [get_ne _ _ q, get_map2]; exact key _ _ (hZ.ok' i) (hP.dz i) (hZ.dz i)
      · rcases x_or i with rfl | q
        · exact ln_of_ok (ok_lor hP.okx (ok_landr _ tO)) hl
        · rw [get_ne _ _ q, get_map2]; exact ln_of_ok (ok_lor (hP.ok' i) (ok_landr _ tO)) hl
  · show Wf k { Z.map (fun X => Nat.land X (nt (ones k) (dif (hs (tkS (ones k) sh P.u Z.u)) (nz (ones k) (rst (ones k) Z.x))))) with
      x := Nat.xor Z.x (Nat.land (Nat.xor Z.x (rst (ones k) Z.x)) (hs (tkS (ones k) sh P.u Z.u))) }
    refine wf_of (fun i => ?_) (fun i => ?_) (fun i l e => ?_)
    · rcases x_or i with rfl | q
      · exact ok_xor hZ.okx (ok_landl oO _)
      · rw [get_ne _ _ q, get_map]; exact ok_landl (hZ.ok' i) _
    · rcases x_or i with rfl | q
      · exact lo_xor hZ.lox (lo_landl oL _)
      · rw [get_ne _ _ q, get_map]; exact lo_landl (hZ.lo' i) _
    · have e : ln (Nat.land Z.u (nt (ones k) (dif (hs (tkS (ones k) sh P.u Z.u)) (nz (ones k) (rst (ones k) Z.x))))) l = 0 := e
      by_cases hu : ln Z.u l = 0
      · rcases x_or i with rfl | q
        · exact dz_xor hZ.dzx (dz_land oD _) l hu
        · rw [get_ne _ _ q, get_map]; exact dz_land (hZ.dz i) _ l hu
      · -- the last choice went away: the lane is free
        have hl : l < 2 ^ k := Nat.lt_of_not_le fun h' => hu (ln_of_ok hZ.oku h')
        have hr := take_ng rO rL (B hl) hl
        rcases hr with hr | ⟨hr, h1, h2⟩
        · rw [ln_land, hr, and_f] at e; exact absurd e hu
        · rcases x_or i with rfl | q
          · show ln (Nat.xor Z.x (Nat.land (Nat.xor Z.x (rst (ones k) Z.x)) _)) l = 0
            rw [ln_xor, ln_land, h2, and_f, ln_xor, h1, xor_z]; exact Nat.xor_self _
          · rw [get_ne _ _ q, get_map, ln_land, hr]; exact and_z _
theorem take_ok (m : Mv sh hs) (hP : Wf k P) (hZ : Wf k Z) (h : Ex J P ∨ Ex J Z) : Ex J (take (ones k) sh hs P Z).1 ∨ Ex J (take (ones k) sh hs P Z).2 := by
  obtain ⟨s, M⟩ := m.mvs k
  have L := fun {X Y : Nat} (hY : Ok k Y) (hX : Dz P.u X) {l : Nat} (hl : l < 2 ^ k) => ln_take M hP.oku hP.lou hZ.oku hZ.lou hY hX hl
  have B := fun {l : Nat} (hl : l < 2 ^ k) => back M hP.oku hP.lou hZ.oku hZ.lou hl
  have rO := ok_rst (ones k) hZ.okx
  have rL := lo_rst (ones k) hZ.lox
  have oO : Ok k (Nat.xor Z.x (rst (ones k) Z.x)) := ok_xor hZ.okx rO
  show Ex J { P.map2 (fun X Y => Nat.lor X (Nat.land (sh Y) (tkS (ones k) sh P.u Z.u))) Z with x := Nat.lor P.x (Nat.land (sh (Nat.xor Z.x (rst (ones k) Z.x))) (tkS (ones k) sh P.u Z.u)) } ∨
    Ex J { Z.map (fun X => Nat.land X (nt (ones k) (dif (hs (tkS (ones k) sh P.u Z.u)) (nz (ones k) (rst (ones k) Z.x))))) with
      x := Nat.xor Z.x (Nat.land (Nat.xor Z.x (rst (ones k) Z.x)) (hs (tkS (ones k) sh P.u Z.u))) }
  rcases h with ⟨l, H⟩ | ⟨l, H⟩
  · have hl := has_lt hP H
    refine .inl ⟨l, has_mv (s := P) (l := l) (fun i => ?_) H⟩
    have c1 : ¬ (ln P.u l = 0 ∧ ln Z.u (s l) ≠ 0) := fun q => H.1 q.1
    rcases x_or i with rfl | q
    · show ln (Nat.lor P.x (Nat.land (sh _) _)) l = ln P.x l
      rw [L oO hP.dzx hl, if_neg c1]
    · rw [get_ne _ _ q, get_map2, L (hZ.ok' i) (hP.dz i) hl, if_neg c1]
  · have hl := has_lt hZ H
    have ng := take_ng rO rL (B hl) hl
    rcases B hl with b | ⟨b, _, l', hl', q, bu⟩
    · -- nobody took the lane
      have ng : ln (nt (ones k) (dif (hs (tkS (ones k) sh P.u Z.u)) (nz (ones k) (rst (ones k) Z.x)))) l = 2 ^ 32 - 1 := by
        rcases ng with e | ⟨_, _, e⟩
        · exact e
        · rw [b] at e; exact absurd e (by decide)
      refine .inr ⟨l, has_mv (s := Z) (l := l) (fun i => ?_) H⟩
      rcases x_or i with rfl | q
      · show ln (Nat.xor Z.x (Nat.land _ _)) l = ln Z.x l
        rw [ln_xor, ln_land, b, and_z, xor_z]
      · rw [get_ne _ _ q, get_map, ln_land, ng, and_f]
    · have c1 : ln P.u l' = 0 ∧ ln Z.u (s l') ≠ 0 := ⟨bu, by rw [q]; exact H.1⟩
      obtain ⟨hu, ⟨h0, hj⟩ | ⟨c, hc, hj⟩⟩ := H
      · refine .inl ⟨l', has_mv (s := Z) (l := l) (fun i => ?_) ⟨hu, .inl ⟨h0, hj⟩⟩⟩
        rcases x_or i with rfl | qi
        · show ln (Nat.lor P.x (Nat.land (sh _) _)) l' = ln Z.x l
          rw [L oO hP.dzx hl', if_pos c1, q, ln_xor, rst_zero hZ.okx hZ.lox h0, h0]; rfl
        · rw [get_ne _ _ qi, get_map2, L (hZ.ok' i) (hP.dz i) hl', if_pos c1, q]
      · cases e : (ln (rst (ones k) Z.x) l).testBit c
        · -- the lowest choice went to `P`
          refine .inl ⟨l', has_ch (s := Z) (l := l) (c := c) (fun i qi => ?_) hu hj ?_⟩
          · rw [get_ne _ _ qi, get_map2, L (hZ.ok' i) (hP.dz i) hl', if_pos c1, q]
          · show (ln (Nat.lor P.x (Nat.land (sh _) _)) l').testBit c = true
            rw [L oO hP.dzx hl', if_pos c1, q, bit_xor, hc, e]; rfl
        · have ng : ln (nt (ones k) (dif (hs (tkS (ones k) sh P.u Z.u)) (nz (ones k) (rst (ones k) Z.x)))) l = 2 ^ 32 - 1 := by
            rcases ng with e' | ⟨_, e', _⟩
            · exact e'
            · rw [e', Nat.zero_testBit] at e; cases e
          refine .inr ⟨l, has_ch (s := Z) (l := l) (c := c) (fun i qi => ?_) hu hj ?_⟩
          · rw [get_ne _ _ qi, get_map, ln_land, ng, and_f]
          · show (ln (Nat.xor Z.x (Nat.land (Nat.xor Z.x (rst (ones k) Z.x)) _)) l).testBit c = true
            rw [ln_xor, ln_land, b, and_f, ← ln_xor, bit_xor, bit_xor, hc, e]; rfl
/-! ## merge -/
theorem mvs_id (k : Nat) : Mvs k (fun X => X) (fun X => X) (fun l => l) := ⟨fun _ _ _ _ => rfl, fun X _ _ _ _ e => congrArg (ln X) e.symm, fun _ _ l hl h => absurd rfl (h l hl)⟩
/-- `Z` without the lanes that went to `A` -/
theorem ln_ng {T : Nat} (hT : Ok k T) (X : Nat) {l : Nat} (hl : l < 2 ^ k) (h : ln T l = 0 ∨ ln T l = 2 ^ 32 - 1) : ln (Nat.land X (nt (ones k) T)) l = if ln T l = 0 then ln X l else 0 := by
  rw [ln_land, ln_nt hT, if_pos hl]
  rcases h with h | h <;> rw [h]
  · exact and_f X l
  · exact and_z _
theorem merge_wf (hZ : Wf k Z) (hA : Wf k A) : Wf k (merge (ones k) Z A).1 ∧ Wf k (merge (ones k) Z A).2 := by
  have M := mvs_id k
  have L := fun {X Y : Nat} (hY : Ok k Y) (hX : Dz A.u X) {l : Nat} (hl : l < 2 ^ k) => ln_take M hA.oku hA.lou hZ.oku hZ.lou hY hX hl
  have tO : Ok k (tkS (ones k) (fun X => X) A.u Z.u) := ok_tkS _ _ _
  constructor
  · show Wf k (Z.map (fun X => Nat.land X (nt (ones k) (tkS (ones k) (fun X => X) A.u Z.u))))
    refine wf_of (fun i => by rw [get_map]; exact ok_landl (hZ.ok' i) _) (fun i => by rw [get_map]; exact lo_landl (hZ.lo' i) _) (fun i l e => ?_)
    have e : ln (Nat.land Z.u (nt (ones k) (tkS (ones k) (fun X => X) A.u Z.u))) l = 0 := e
    rw [get_map]
    by_cases hu : ln Z.u l = 0
    · exact dz_land (hZ.dz i) _ l hu
    · have hl : l < 2 ^ k := Nat.lt_of_not_le fun h' => hu (ln_of_ok hZ.oku h')
      have h : ln (tkS (ones k) (fun X => X) A.u Z.u) l = 0 ∨ ln (tkS (ones k) (fun X => X) A.u Z.u) l = 2 ^ 32 - 1 := by
        rw [ln_tkS M hA.oku hA.lou hZ.oku hZ.lou hl]; split; exact .inr rfl; exact .inl rfl
      rw [ln_ng tO _ hl h] at e ⊢
      split at e
      · exact absurd e hu
      · rename_i c; exact if_neg c
  · show Wf k (A.map2 (fun X Y => Nat.lor X (Nat.land Y (tkS (ones k) (fun X => X) A.u Z.u))) Z)
    refine wf_of (fun i => by rw [get_map2]; exact ok_lor (hA.ok' i) (ok_landr _ tO)) (fun i => by rw [get_map2]; exact lo_lor (hA.lo' i) (lo_landl (hZ.lo' i) _)) (fun i l e => ?_)
    have e : ln (Nat.lor A.u (Nat.land Z.u (tkS (ones k) (fun X => X) A.u Z.u))) l = 0 := e
    rw [get_map2]
    rcases Nat.lt_or_ge l (2 ^ k) with hl | hl
    · rw [L hZ.oku hA.dzu hl] at e
      rw [L (hZ.ok' i) (hA.dz i) hl]; split
      · rename_i c; rw [if_pos c] at e; exact hZ.dz i _ e
      · rename_i c; rw [if_neg c] at e; exact hA.dz i _ e
    · exact ln_of_ok (ok_lor (hA.ok' i) (ok_landr _ tO)) hl
theorem merge_ok (hZ : Wf k Z) (hA : Wf k A) (h : Ex J Z ∨ Ex J A) : Ex J (merge (ones k) Z A).1 ∨ Ex J (merge (ones k) Z A).2 := by
  have M := mvs_id k
  have L := fun {X Y : Nat} (hY : Ok k Y) (hX : Dz A.u X) {l : Nat} (hl : l < 2 ^ k) => ln_take M hA.oku hA.lou hZ.oku hZ.lou hY hX hl
  have tO : Ok k (tkS (ones k) (fun X => X) A.u Z.u) := ok_tkS _ _ _
  show Ex J (Z.map (fun X => Nat.land X (nt (ones k) (tkS (ones k) (fun X => X) A.u Z.u)))) ∨ Ex J (A.map2 (fun X Y => Nat.lor X (Nat.land Y (tkS (ones k) (fun X => X) A.u Z.u))) Z)
  rcases h with ⟨l, H⟩ | ⟨l, H⟩
  · have hl := has_lt hZ H
    have T := ln_tkS M hA.oku hA.lou hZ.oku hZ.lou hl
    by_cases c : ln A.u l = 0 ∧ ln Z.u l ≠ 0
    · refine .inr ⟨l, has_mv (s := Z) (l := l) (fun i => ?_) H⟩
      rw [get_map2, L (hZ.ok' i) (hA.dz i) hl, if_pos c]
    · refine .inl ⟨l, has_mv (s := Z) (l := l) (fun i => ?_) H⟩
      rw [if_neg c] at T
      rw [get_map, ln_ng tO _ hl (.inl T), if_pos T]
  · have hl := has_lt hA H
    refine .inr ⟨l, has_mv (s := A) (l := l) (fun i => ?_) H⟩
    rw [get_map2, L (hZ.ok' i) (hA.dz i) hl, if_neg fun q => H.1 q.1]
/-! ## fold -/
def tkF (O LO d u : Nat) : Nat := Nat.land (Nat.land (nt O (nz O u)) LO) (Nat.shiftRight (nz O u) d)
theorem ln_tkF {j d u : Nat} (hj : j < k) (hu : Ok k u) (hu' : Lo u) (l : Nat) :
    ln (tkF (ones k) (Nat.mul 4294967295 (ones j)) (32 * d) u) l = if l < 2 ^ j ∧ ln u l = 0 ∧ ln u (l + d) ≠ 0 then 2 ^ 32 - 1 else 0 := by
  have hp : 2 ^ j ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hj)
  unfold tkF
  rw [ln_land, ln_land, ln_down, ln_const (by decide), ln_nz hu hu']
  by_cases a : l < 2 ^ j
  · rw [ln_nt_mk (ok_nz k u) (mk_nz k u) (by omega), ln_nz hu hu', if_pos a]
    by_cases c : ln u l = 0 <;> by_cases c' : ln u (l + d) = 0 <;> simp [c, c', a]
  · rw [if_neg a, if_neg (c := l < 2 ^ j ∧ ln u l = 0 ∧ ln u (l + d) ≠ 0) fun h => a h.1]
    exact (congrArg (Nat.land · _) (Nat.and_zero _)).trans (Nat.zero_and _)
/-- a field after the fold -/
theorem ln_fold {j d u : Nat} (hj : j < k) (hu : Ok k u) (hu' : Lo u) {X : Nat} (hX : Dz u X) (l : Nat) :
    ln (Nat.lor (Nat.land X (nt (ones k) (Nat.shiftLeft (tkF (ones k) (Nat.mul 4294967295 (ones j)) (32 * d) u) (32 * d))))
      (Nat.land (Nat.shiftRight X (32 * d)) (tkF (ones k) (Nat.mul 4294967295 (ones j)) (32 * d) u))) l =
    if d ≤ l ∧ l - d < 2 ^ j ∧ ln u (l - d) = 0 ∧ ln u l ≠ 0 then 0 else if l < 2 ^ j ∧ ln u l = 0 ∧ ln u (l + d) ≠ 0 then ln X (l + d) else ln X l := by
  have T := ln_tkF (d := d) hj hu hu'
  generalize tkF (ones k) (Nat.mul 4294967295 (ones j)) (32 * d) u = tk at *
  have G : ∀ l, ln (Nat.shiftLeft tk (32 * d)) l = if d ≤ l ∧ l - d < 2 ^ j ∧ ln u (l - d) = 0 ∧ ln u l ≠ 0 then 2 ^ 32 - 1 else 0 := by
    intro l
    rw [ln_up]
    by_cases h : d ≤ l
    · rw [if_pos h, T, Nat.sub_add_cancel h]; congr 1; apply propext; exact ⟨fun q => ⟨h, q⟩, fun q => q.2⟩
    · rw [if_neg h, if_neg fun q => h q.1]
  have Go : Ok k (Nat.shiftLeft tk (32 * d)) := ok_of_ln fun l hl => by rw [G, if_neg fun q => q.2.2.2 (ln_of_ok hu hl)]
  rcases Nat.lt_or_ge l (2 ^ k) with hl | hl
  · rw [ln_lor, ln_ng Go X hl (by rw [G]; split; exact .inr rfl; exact .inl rfl), G, ln_land, ln_down, T]
    by_cases g : d ≤ l ∧ l - d < 2 ^ j ∧ ln u (l - d) = 0 ∧ ln u l ≠ 0
    · rw [if_pos g, if_neg (by decide), if_neg fun q => g.2.2.2 q.2.1, and_z, or_z, if_pos g]
    · rw [if_neg g, if_pos rfl, if_neg g]
      by_cases c : l < 2 ^ j ∧ ln u l = 0 ∧ ln u (l + d) ≠ 0
      · rw [if_pos c, if_pos c, and_f, hX l c.2.1, z_or]
      · rw [if_neg c, if_neg c, and_z, or_z]
  · have h0 : ln u l = 0 := ln_of_ok hu hl
    have h1 : ln u (l + d) = 0 := ln_of_ok hu (Nat.le_trans hl (Nat.le_add_right _ _))
    rw [if_neg fun q => q.2.2.2 h0, if_neg fun q => q.2.2 h1, ln_lor, ln_land, ln_land, ln_down, hX l h0, hX _ h1]
    exact (congrArg (Nat.lor · _) (Nat.zero_and _)).trans ((Nat.zero_or _).trans (Nat.zero_and _))
theorem fold_wf {j d : Nat} (hj : j < k) (_hd : 2 ^ j ≤ d) (hs : Wf k s) : Wf k (fold (ones k) (Nat.mul 4294967295 (ones j)) (32 * d) s) := by
  have L := fun {X : Nat} (hX : Dz s.u X) (l : Nat) => ln_fold (d := d) hj hs.oku hs.lou hX l
  have T := ln_tkF (d := d) hj hs.oku hs.lou
  show Wf k (s.map fun X => Nat.lor (Nat.land X (nt (ones k) (Nat.shiftLeft (tkF (ones k) (Nat.mul 4294967295 (ones j)) (32 * d) s.u) (32 * d))))
      (Nat.land (Nat.shiftRight X (32 * d)) (tkF (ones k) (Nat.mul 4294967295 (ones j)) (32 * d) s.u)))
  refine wf_of (fun i => ?_) (fun i l => ?_) (fun i l e => ?_)
  · rw [get_map]; exact ok_lor (ok_landl (hs.ok' i) _) (ok_landl (ok_shr (hs.ok' i) _) _)
  · rw [get_map, L (hs.dz i)]; split
    · decide
    · split
      · exact hs.lo' i _
      · exact hs.lo' i _
  · have e := (L hs.dzu l).symm.trans e
    rw [get_map, L (hs.dz i)]
    split
    · rfl
    · rename_i g; rw [if_neg g] at e; split
      · rename_i c; rw [if_pos c] at e; exact hs.dz i _ e
      · rename_i c; rw [if_neg c] at e; exact hs.dz i _ e
theorem fold_ok {j d : Nat} (hj : j < k) (_hd : 2 ^ j ≤ d) (hs : Wf k s) (h : Ex J s) : Ex J (fold (ones k) (Nat.mul 4294967295 (ones j)) (32 * d) s) := by
  have L := fun {X : Nat} (hX : Dz s.u X) (l : Nat) => ln_fold (d := d) hj hs.oku hs.lou hX l
  have hp := Nat.two_pow_pos j
  show Ex J (s.map fun X => Nat.lor (Nat.land X (nt (ones k) (Nat.shiftLeft (tkF (ones k) (Nat.mul 4294967295 (ones j)) (32 * d) s.u) (32 * d))))
      (Nat.land (Nat.shiftRight X (32 * d)) (tkF (ones k) (Nat.mul 4294967295 (ones j)) (32 * d) s.u)))
  obtain ⟨l, H⟩ := h
  by_cases g : d ≤ l ∧ l - d < 2 ^ j ∧ ln s.u (l - d) = 0 ∧ ln s.u l ≠ 0
  · refine ⟨l - d, has_mv (s := s) (l := l) (fun i => ?_) H⟩
    rw [get_map, L (hs.dz i), if_neg fun q => q.2.2.2 g.2.2.1, if_pos (by rw [Nat.sub_add_cancel g.1]; exact g.2), Nat.sub_add_cancel g.1]
  · refine ⟨l, has_mv (s := s) (l := l) (fun i => ?_) H⟩
    rw [get_map, L (hs.dz i), if_neg g, if_neg fun q => H.1 q.2.1]
/-! ## width, the empty pool, units -/
theorem ok_mono {k k' X : Nat} (h : Ok k X) (hk : k ≤ k') : Ok k' X :=
  Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)))
theorem Wf.wide {j : Nat} (h : Wf k s) (hj : k ≤ j) : Wf j s := wf_of (fun i => ok_mono (h.ok' i) hj) h.lo' h.dz
theorem Wf.half (h : Wf (k + 1) s) (h0 : Nat.shiftRight s.u (Nat.shiftLeft 32 k) = 0) : Wf k s := by
  have e : Nat.shiftLeft 32 k = 32 * 2 ^ k := Nat.shiftLeft_eq 32 k
  rw [e, shr_def, Nat.shiftRight_eq_div_pow] at h0
  have hu : Ok k s.u := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).1 h0
  exact wf_of (fun i => dz_ok hu (h.dz i)) h.lo' h.dz
theorem no_ex (h0 : s.u = 0) : ¬ Ex J s := fun ⟨l, H⟩ => H.1 (by rw [h0]; exact ln_zero l)
theorem keep_wf {M : Nat} (hM : Mk M) (h : Wf k s) : Wf k (keep M s) := by
  refine wf_of (fun i => by unfold keep; rw [get_map]; exact ok_landl (h.ok' i) _) (fun i => by unfold keep; rw [get_map]; exact lo_landl (h.lo' i) _) (fun i l e => ?_)
  have e : ln (Nat.land s.u M) l = 0 := e
  unfold keep
  rw [get_map, ln_land_mk hM]
  rw [ln_land_mk hM] at e
  split
  · rfl
  · rename_i c; rw [if_neg c] at e; exact h.dz i l e
theorem keep_ok {ι : Type} {M : ι → Nat} (hM : ∀ i, Mk (M i)) (all : ∀ l, l < 2 ^ k → ∃ i, ln (M i) l ≠ 0) (hs : Wf k s) (h : Ex J s) : ∃ i, Ex J (keep (M i) s) := by
  obtain ⟨l, H⟩ := h
  obtain ⟨n, hn⟩ := all l (has_lt hs H)
  exact ⟨n, l, has_mv (s := s) (l := l) (fun i => by unfold keep; rw [get_map, ln_land_mk (hM n), if_neg hn]) H⟩
/-! ## finished lanes -/
def FF.All (p : Nat → Prop) (F : FF) : Prop := (∀ i, p (F.q i)) ∧ p F.l1 ∧ p F.l0 ∧ p F.p ∧ p F.b0 ∧ p F.b1 ∧ p F.u
def vf (F : FF) (l : Nat) : FF := ⟨fun i => ln (F.q i) l, ln F.l1 l, ln F.l0 l, ln F.p l, ln F.b0 l, ln F.b1 l, ln F.u l⟩
def toF (s : PL) : FF := ⟨s.q, s.l1, s.l0, s.p, s.b0, s.b1, s.u⟩
structure WfF (k : Nat) (F : FF) : Prop where
  ok : F.All (Ok k)
  lo : F.All Lo
  fr : ∀ l, ln F.u l = 0 → (vf F l).All (· = 0)
def ExF (K : FF → Prop) (F : FF) : Prop := ∃ l, ln F.u l ≠ 0 ∧ K (vf F l)

inductive IxF where
  | q (i : Nat)
  | l1
  | l0
  | p
  | b0
  | b1
  | u

def FF.get (s : FF) : IxF → Nat
  | .q i => s.q i
  | .l1 => s.l1
  | .l0 => s.l0
  | .p => s.p
  | .b0 => s.b0
  | .b1 => s.b1
  | .u => s.u

theorem allF_iff {p : Nat → Prop} {s : FF} : s.All p ↔ ∀ i, p (s.get i) := by
  constructor
  · rintro ⟨q, h_l1, h_l0, h_p, h_b0, h_b1, h_u⟩ i
    cases i with
    | q i => exact q i
    | l1 => exact h_l1
    | l0 => exact h_l0
    | p => exact h_p
    | b0 => exact h_b0
    | b1 => exact h_b1
    | u => exact h_u
  · intro h
    exact ⟨fun i => h (.q i), h .l1, h .l0, h .p, h .b0, h .b1, h .u⟩
theorem getF_ext {s r : FF} (h : ∀ i, s.get i = r.get i) : s = r := by
  cases s; cases r
  congr 1
  · funext i; exact h (.q i)
  · exact h .l1
  · exact h .l0
  · exact h .p
  · exact h .b0
  · exact h .b1
  · exact h .u

theorem get_vf (F : FF) (l : Nat) (i : IxF) : (vf F l).get i = ln (F.get i) l := by cases i <;> rfl
theorem vf_toF (s : PL) (l : Nat) : vf (toF s) l = toF (vw s l) := rfl
theorem WfF.ok' {F : FF} (h : WfF k F) (i : IxF) : Ok k (F.get i) := allF_iff.1 h.ok i
theorem WfF.lo' {F : FF} (h : WfF k F) (i : IxF) : Lo (F.get i) := allF_iff.1 h.lo i
theorem WfF.dz {F : FF} (h : WfF k F) (i : IxF) : Dz F.u (F.get i) := fun l e => by have := allF_iff.1 (h.fr l e) i; rwa [get_vf] at this
theorem wfF_of {F : FF} (h1 : ∀ i, Ok k (F.get i)) (h2 : ∀ i, Lo (F.get i)) (h3 : ∀ i, Dz F.u (F.get i)) : WfF k F :=
  ⟨allF_iff.2 h1, allF_iff.2 h2, fun l e => allF_iff.2 fun i => by rw [get_vf]; exact h3 i l e⟩
theorem all_toF {p : Nat → Prop} (h : s.All p) (i : IxF) : p ((toF s).get i) := by
  have h := all_iff.1 h
  cases i with
  | q i => exact h (.q i)
  | l1 => exact h .l1
  | l0 => exact h .l0
  | p => exact h .p
  | b0 => exact h .b0
  | b1 => exact h .b1
  | u => exact h .u

theorem get_out (P : PL) (F : FF) (tk lv : Nat) (O : Nat) (i : IxF) : (out O P F tk lv).2.get i = Nat.lor (F.get i) (Nat.land ((toF P).get i) tk) := by cases i <;> rfl
/-- a free finished lane -/
theorem wfF_zero (k : Nat) : WfF k ⟨fun _ => 0, 0, 0, 0, 0, 0, 0⟩ := by
  refine wfF_of (fun i => ?_) (fun i => ?_) (fun i => ?_) <;> cases i <;> first | exact ok_zero k | exact lo_zero | exact dz_zero _
theorem no_exF {K : FF → Prop} {F : FF} (h0 : F.u = 0) : ¬ ExF K F := fun ⟨l, H, _⟩ => H (by rw [h0]; exact ln_zero l)
/-- `P` need not be `Wf` before (dead lanes still hold words), but it is afterwards -/
theorem out_wf {F : FF} {tk lv : Nat} (ho : P.All (Ok k)) (hl : P.All Lo) (hF : WfF k F) (h1 : Mk tk) (h2 : Mk lv) (ht : ∀ l, ln tk l ≠ 0 → ln P.u l ≠ 0 ∧ ln F.u l = 0)
    (hv : ∀ l, ln lv l ≠ 0 → ln P.u l ≠ 0) : Wf k (out (ones k) P F tk lv).1 ∧ WfF k (out (ones k) P F tk lv).2 := by
  constructor
  · show Wf k (P.map fun X => Nat.land X lv)
    refine wf_of (fun i => by rw [get_map]; exact ok_landl (all_iff.1 ho i) _) (fun i => by rw [get_map]; exact lo_landl (all_iff.1 hl i) _) (fun i l e => ?_)
    have e : ln (Nat.land P.u lv) l = 0 := e
    rw [get_map, ln_land_mk h2]
    rw [ln_land_mk h2] at e
    split
    · rfl
    · rename_i c; rw [if_neg c] at e; exact absurd e (hv l c)
  · refine wfF_of (fun i => by rw [get_out]; exact ok_lor (hF.ok' i) (ok_landl (all_toF ho i) _)) (fun i => by rw [get_out]; exact lo_lor (hF.lo' i) (lo_landl (all_toF hl i) _)) (fun i l e => ?_)
    have e : ln (Nat.lor F.u (Nat.land P.u tk)) l = 0 := e
    rw [ln_lor, ln_land_mk h1] at e
    have e := or_nz e
    rw [get_out, ln_lor, ln_land_mk h1, hF.dz i l e.1, z_or]
    split
    · rfl
    · rename_i c; rw [if_neg c] at e; exact absurd e.2 (ht l c).1
theorem out_ok {K : FF → Prop} {F : FF} {tk lv : Nat} (h1 : Mk tk) (h2 : Mk lv) (hF : WfF k F) (ht : ∀ l, ln tk l ≠ 0 → ln P.u l ≠ 0 ∧ ln F.u l = 0)
    (h : (∃ l, ln lv l ≠ 0 ∧ Has J P l) ∨ (∃ l, ln tk l ≠ 0 ∧ K (toF (vw P l))) ∨ ExF K F) : Ex J (out (ones k) P F tk lv).1 ∨ ExF K (out (ones k) P F tk lv).2 := by
  rcases h with ⟨l, hl, H⟩ | ⟨l, hl, H⟩ | ⟨l, hu, H⟩
  · refine .inl ⟨l, has_mv (s := P) (l := l) (fun i => ?_) H⟩
    show ln ((P.map fun X => Nat.land X lv).get i) l = _
    rw [get_map, ln_land_mk h2, if_neg hl]
  · have t := ht l hl
    have e : vf (out (ones k) P F tk lv).2 l = toF (vw P l) := getF_ext fun i => by
      rw [get_vf, get_out, ln_lor, hF.dz i l t.2, z_or, ln_land_mk h1, if_neg hl, ← get_vf, vf_toF]
    refine .inr ⟨l, ?_, by rw [e]; exact H⟩
    have := congrArg FF.u e
    rw [show ln (out (ones k) P F tk lv).2.u l = ln P.u l from this]; exact t.1
  · have t : ln tk l = 0 := Classical.byContradiction fun q => hu (ht l q).2
    have e : vf (out (ones k) P F tk lv).2 l = vf F l := getF_ext fun i => by
      rw [get_vf, get_out, ln_lor, ln_land_mk h1, if_pos t, or_z, get_vf]
    refine .inr ⟨l, ?_, by rw [e]; exact H⟩
    have := congrArg FF.u e
    rw [show ln (out (ones k) P F tk lv).2.u l = ln F.u l from this]; exact hu
/-! ## number of live lanes -/
/-- the sum of `n` lanes -/
def sm (n : Nat) : Nat → Nat := Nat.rec (fun _ => 0) (fun _ ih X => X % 2 ^ 32 + ih (X / 2 ^ 32)) n
theorem sm_mod (n : Nat) : ∀ X, X < 2 ^ (32 * n) → ∃ q, X = sm n X + 4294967295 * q := by
  induction n with
  | zero => intro X h; exact ⟨0, by show X = 0 + 0; rw [Nat.mul_zero, Nat.pow_zero] at h; omega⟩
  | succ n ih =>
    intro X h
    obtain ⟨q, hq⟩ := ih (X / 2 ^ 32) (by rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_add]; exact h)
    refine ⟨q + X / 2 ^ 32, ?_⟩
    show X = X % 2 ^ 32 + sm n (X / 2 ^ 32) + _
    omega
theorem sm_le (n : Nat) : ∀ X, (∀ l, ln X l ≤ 1) → sm n X ≤ n := by
  induction n with
  | zero => intro X _; exact Nat.le_refl 0
  | succ n ih =>
    intro X h
    have h0 : X % 2 ^ 32 ≤ 1 := by have := h 0; rwa [ln_fd, fd_at_zero] at this
    have := ih (X / 2 ^ 32) fun l => by have := h (l + 1); rwa [ln_fd, fd_succ] at this
    show X % 2 ^ 32 + sm n (X / 2 ^ 32) ≤ n + 1
    omega
/-- lanes with 0 or 1, the sum is 0: the number is 0 -/
theorem sum_zero {k X : Nat} (hk : k ≤ 31) (hX : Ok k X) (h1 : ∀ l, ln X l ≤ 1) (h : Nat.mod X 4294967295 = 0) : X = 0 := by
  have hp : 2 ^ k ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hk
  obtain ⟨q, hq⟩ := sm_mod (2 ^ k) X hX
  have hs := sm_le (2 ^ k) X h1
  have h : X % 4294967295 = 0 := h
  have h0 : sm (2 ^ k) X = 0 := by omega
  -- the sum is 0, so every lane is 0
  have Z : ∀ n Y, Y < 2 ^ (32 * n) → sm n Y = 0 → Y = 0 := by
    intro n
    induction n with
    | zero => intro Y h _; rw [Nat.mul_zero, Nat.pow_zero] at h; omega
    | succ n ih =>
      intro Y h e
      have e : Y % 2 ^ 32 + sm n (Y / 2 ^ 32) = 0 := e
      have := ih (Y / 2 ^ 32) (by rw [Nat.div_lt_iff_lt_mul (by decide), ← Nat.pow_add]; exact h) (by omega)
      omega
  exact Z _ X hX h0
/-- the number of live lanes is 0: the pool is empty -/
theorem empty_ok {k u : Nat} (hk : k ≤ 31) (hu : Ok k u) (hu' : Lo u) (h : Nat.mod (Nat.land (nz (ones k) u) (ones k)) 4294967295 = 0) : u = 0 := by
  have L : ∀ l, ln (Nat.land (nz (ones k) u) (ones k)) l = if ln u l = 0 then 0 else 1 := fun l => by
    rw [ln_land, ln_nz hu hu', ln_ones]
    split
    · exact Nat.zero_and _
    · rename_i q; rw [if_pos (Nat.lt_of_not_le fun h' => q (ln_of_ok hu h'))]; decide
  have := sum_zero hk (ok_landr _ (ok_ones k)) (fun l => by rw [L]; split <;> decide) h
  apply ln_ext
  intro l
  have q := L l
  rw [this, ln_zero] at q
  rw [ln_zero]
  by_cases e : ln u l = 0
  · exact e
  · rw [if_neg e] at q; cases q
end T25.Lane
