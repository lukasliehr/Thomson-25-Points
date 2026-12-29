import T25.OneGK
import T25.OnePiece

/-! # Soundness of `pieceG`

A piece whose bound of the Gram distance is a number of the piece. The proofs are those of `T25/OnePieceD.lean`, `OnePieceE.lean`, `OnePieceF.lean` and
`OnePiece.lean`, without the value test. -/
noncomputable section
namespace T25.One.G
open Finset T25.Face T25.Face.K T25.One T25.One.K CaseGeometry

structure PcG (R : RW) (t : List ℕ) (P : PC) (w X : ℕ) : Prop where
  lam : P.m ≤ P.p.lam
  wf : ∀ k < 69, Wf (sta P.st k)
  fS : fvOK (fvS P.p) r0 rowS = true
  fL : fvOK (fvL P.p) rl0 rowL = true
  con : conOK P.n P.h t P.trs P.e = true
  len : P.Rs.length = 7
  deg : degs P.n P.h t 1 P.Rs P.trs = true
  far : ∀ i < 25, ∀ j < i, ad R i j = false → farOK ot (la (P.h.getD i 0) j) (lb (P.h.getD i 0) j) = true
  op : ∀ k < 69, OpX P.p P.h P.st (R.es.getD k e00) k
  ed : ∀ k < 69, EdX P.p P.h w X P.st (R.es.getD k e00) k k
  faS : ∀ i < 46, uS P.st (R.fs.getD i f00) = true → GoodS P.p P.m (fa w X P.d (R.fs.getD i f00) (P.kS.getD i 0) (P.kS.getD i 0))
  fa0 : ∀ i < 46, uL P.st (R.fs.getD i f00) = true → GoodL P.p P.m (fa w X P.d (R.fs.getD i f00) (P.kM.getD i 0) ((kx P 0).getD i 0))
  fa1 : ∀ i < 46, uL P.st (rt1 (R.fs.getD i f00)) = true → GoodL P.p P.m (fa w X P.d (rt1 (R.fs.getD i f00)) ((kx P 1).getD i 0) ((kx P 2).getD i 0))
  fa2 : ∀ i < 46, uL P.st (rt2 (R.fs.getD i f00)) = true → GoodL P.p P.m (fa w X P.d (rt2 (R.fs.getD i f00)) ((kx P 3).getD i 0) ((kx P 4).getD i 0))


theorem pieceG_eq (g : ℕ) (R : RW) (t : List ℕ) (P : PC) : pieceG g R t P = pieceGK mX bX g R t P := by unfold pieceG; rw [mX0_eq, bX0_eq]

theorem pieceGK_split {mX bX g : ℕ} {R : RW} {t : List ℕ} {P : PC} (H : pieceGK mX bX g R t P = true) : ∃ o w, o = on1 61 ∧ w = 2 ^ 3904 ∧
    (((P.m ≤ P.p.lam ∧ ∀ k < 69, Wf (sta P.st k)) ∧ fvOK (fvS P.p) r00 rowS = true ∧ fvOK (fvL P.p) rl00 rowL = true) ∧
      valG g P.m P.n P.e P.d (sumN (kk R P) 46) = true ∧
      (conOK P.n P.h t P.trs P.e = true ∧ P.Rs.length = 7 ∧ degs P.n P.h t 1 P.Rs P.trs = true) ∧
      (prs R P.h = true ∧ opps P.p P.h P.st R.es 0 = true)) ∧
    edsK mX bX o w (svOf (fvS P.p) rowS) (svOf (fvL P.p) rowL) P.h P.st P.x R.es 0 (fun X =>
      fcs (uS P.st) w X P.d R.fs P.kS P.kS (fun l => allS P.p P.m rawS cfS c40 mX bX top40 l) &&
      fcs (uL P.st) w X P.d R.fs P.kM (kx P 0) fun l0 => fcs (uL P.st) w X P.d (List.map rt1 R.fs) (kx P 1) (kx P 2) fun l1 =>
        fcs (uL P.st) w X P.d (List.map rt2 R.fs) (kx P 3) (kx P 4) fun l2 =>
          allL' P.p P.m rawL cfL c40 c21 mX bX W0 rp61 top61 (l0 ++ (l1 ++ l2))) = true := by
  have eP : Nat.pow 2 3904 = 2 ^ 3904 := Nat.pow_eq
  unfold pieceGK at H
  generalize Nat.pow 2 3904 = w at H eP
  generalize on1 61 = o at H ⊢
  have ⟨a, H⟩ := band2 H
  have ⟨c, H⟩ := band2 H
  have ⟨d, H⟩ := band2 H
  have ⟨e, f⟩ := band2 H
  rw [svK_eq, svK_eq, T25.Face.force_eq, T25.Face.force_eq] at f
  simp only [Bool.and_eq_true] at a d e
  exact ⟨o, w, rfl, eP, ⟨⟨⟨Nat.le_of_ble_eq_true a.1.1, fun k hk => stK_sound (allN_sound a.1.2 k hk)⟩, a.2⟩, c,
    ⟨d.1, Nat.eq_of_beq_eq_true d.2.1, d.2.2⟩, e⟩, f⟩

theorem pieceG_sound {g : ℕ} {R : RW} {t : List ℕ} {P : PC} (l1 : R.es.length = 69) (l2 : R.fs.length = 46) (H : pieceG g R t P = true) :
    ∃ w X, w = 2 ^ 3904 ∧ PcG R t P w X ∧ valG g P.m P.n P.e P.d (∑ i ∈ range 46, kk R P i) = true := by
  rw [pieceG_eq] at H
  obtain ⟨o, w, eo, eP, ⟨⟨⟨h1, hw⟩, h2, h3⟩, h7, ⟨h8, h9, h10⟩, h11, h12⟩, H⟩ := pieceGK_split H
  rw [on1_61] at eo
  have h2 : fvOK (fvS P.p) r0 rowS = true := h2
  have h3 : fvOK (fvL P.p) rl0 rowL = true := h3
  obtain ⟨X, H, ed⟩ := edsK_sound eo eP h2 h3 (by rw [l1]; simpa using hw) H
  rw [Bool.and_eq_true] at H
  obtain ⟨l, g1, m1⟩ := fcs_sound H.1
  obtain ⟨l0, H2, n0⟩ := fcs_sound H.2
  obtain ⟨l1', H2, n1⟩ := fcs_sound H2
  obtain ⟨l2', g2, n2⟩ := fcs_sound H2
  rw [List.length_map, l2] at n1 n2
  rw [l2] at m1 n0
  simp only [getD_rt (show rt1 f00 = f00 from rfl)] at n1
  simp only [getD_rt (show rt2 f00 = f00 from rfl)] at n2
  rw [l1] at ed
  have op := opps_sound h12
  rw [l1] at op
  rw [sumN_eq] at h7
  exact ⟨w, X, eP, ⟨h1, hw, h2, h3, h8, h9, h10, fun i hi j hj n => prs_sound h11 hi hj n,
    fun k hk => by simpa using op k hk, fun k hk => by simpa using ed k hk, fun i hi n => ⟨l, g1, m1 i hi n⟩,
    fun i hi n => ⟨_, g2, List.mem_append_left _ (n0 i hi n)⟩, fun i hi n => ⟨_, g2, List.mem_append_right _ (List.mem_append_left _ (n1 i hi n))⟩,
    fun i hi n => ⟨_, g2, List.mem_append_right _ (List.mem_append_right _ (n2 i hi n))⟩⟩, h7⟩


structure Ctx (R : RW) (t : List ℕ) (P : PC) (w X : ℕ) {Y : Config} (A : Faceted Y) (τ : Equiv.Perm Label) : Prop where
  hw : w = 2 ^ 3904
  rf : RowF R
  pf : PcG R t P w X
  adj : ∀ x y, adjacent A.mask x y = ad R (τ x) (τ y)
  cell : ∀ y z, A.Edge y z → Cell (sta P.st (ixx R (τ y) (τ z))) Y y z

section
variable {R : RW} {t : List ℕ} {P : PC} {w X : ℕ} {Y : Config} {A : Faceted Y} {τ : Equiv.Perm Label}
theorem Ctx.sy (c : Ctx R t P w X A τ) (i j : Label) : ad R i j = ad R j i := by
  have h := A.mask_sym (τ.symm i) (τ.symm j)
  rwa [c.adj, c.adj, τ.apply_symm_apply, τ.apply_symm_apply] at h
theorem Ctx.info (c : Ctx R t P w X A τ) {y z : Label} (e : A.Edge y z) :
    ixx R (τ y) (τ z) < 69 ∧ (eg R (τ y) (τ z)).y = (min (τ y) (τ z)).val ∧ (eg R (τ y) (τ z)).z = (max (τ y) (τ z)).val ∧
      ∀ x : Label, A.Edge x y → A.Edge x z → (τ x).val = (eg R (τ y) (τ z)).x ∨ (τ x).val = (eg R (τ y) (τ z)).x' := by
  obtain ⟨a, b, d, f⟩ := edge_info c.rf c.sy (fun h => edge_ne e (τ.injective h)) ((c.adj y z).symm.trans e)
  exact ⟨a, b, d, fun x h1 h2 => f (τ x) ((c.adj x y).symm.trans h1) ((c.adj x z).symm.trans h2)⟩
theorem Ctx.wf (c : Ctx R t P w X A τ) {y z : Label} (e : A.Edge y z) : Wf (sta P.st (ixx R (τ y) (τ z))) := c.pf.wf _ (c.info e).1
theorem Ctx.ed (c : Ctx R t P w X A τ) {y z : Label} (e : A.Edge y z) :
    EdF P.p (la (P.h.getD (max (τ y) (τ z)).val 0) (min (τ y) (τ z)).val) (lb (P.h.getD (max (τ y) (τ z)).val 0) (min (τ y) (τ z)).val)
      (sta P.st (ixx R (τ y) (τ z))) (blk w X (2 * ixx R (τ y) (τ z))) (blk w X (2 * ixx R (τ y) (τ z) + 1)) := by
  obtain ⟨a, b, d, -⟩ := c.info e
  have := c.pf.ed _ a
  unfold EdX at this
  change EdF P.p (la (P.h.getD (eg R (τ y) (τ z)).z 0) (eg R (τ y) (τ z)).y) (lb (P.h.getD (eg R (τ y) (τ z)).z 0) (eg R (τ y) (τ z)).y) _ _ _ at this
  rwa [b, d] at this
theorem Ctx.two (c : Ctx R t P w X A τ) {x x' y z : Label} (xx : x ≠ x') (t1 : {y, z, x} ∈ A.tiles) (t2 : {y, z, x'} ∈ A.tiles) :
    A.Edge y z ∧ (((τ x).val = (eg R (τ y) (τ z)).x ∧ (τ x').val = (eg R (τ y) (τ z)).x') ∨
      ((τ x).val = (eg R (τ y) (τ z)).x' ∧ (τ x').val = (eg R (τ y) (τ z)).x)) := by
  have E : ∀ {x : Label}, {y, z, x} ∈ A.tiles → A.Edge y z ∧ A.Edge x y ∧ A.Edge x z := fun {x} t => by
    obtain ⟨a, b, d⟩ := tile_ne A t
    have tr := A.tile_triangle a b d t
    exact ⟨tr.2.2.2.1, tr.2.2.2.2.2, (A.mask_sym ..).trans tr.2.2.2.2.1⟩
  obtain ⟨e, a, b⟩ := E t1
  obtain ⟨-, a', b'⟩ := E t2
  have I := (c.info e).2.2.2
  have ne : (τ x).val ≠ (τ x').val := fun h => xx (τ.injective (Fin.ext h))
  refine ⟨e, ?_⟩
  rcases I x a b with h | h <;> rcases I x' a' b' with h' | h'
  · exact absurd (h.trans h'.symm) ne
  · exact .inl ⟨h, h'⟩
  · exact .inr ⟨h, h'⟩
  · exact absurd (h.trans h'.symm) ne
section
variable (h07 : S07) (h11 : S11) (h15 : S15) (h19 : S19) (hY : minimizes Y) (c : Ctx R t P w X A τ)
include h07 h15 h19 hY c
theorem Ctx.locS {y z : Label} (e : A.Edge y z) (h : chord Y y z ≤ con%) : ∃ i, i + 1 < 40 ∧ live (sta P.st (ixx R (τ y) (τ z))) (21 + i) ∧
    live (sta P.st (ixx R (τ y) (τ z))) (21 + (i + 1)) ∧ product Y y z ∈ Set.Icc (pt axS i) (pt axS (i + 1)) := by
  have b := (in_box h07 h15 h19 hY A e).2 h
  have W := c.wf e
  rcases c.cell y z e with ⟨-, g, l, r⟩ | ⟨g, -⟩
  · generalize sta P.st (ixx R (τ y) (τ z)) = s at *
    obtain ⟨w1, w2⟩ := W
    have lo : pt axS (loS s - 21) ≤ product Y y z := by
      by_cases q : 21 < loS s
      · rw [← nod_S q.le]; exact l q
      · rw [show loS s - 21 = 0 by omega]; exact b.1
    have hi : product Y y z ≤ pt axS (hiS s - 21) := by
      by_cases q : hiS s < 60
      · rw [← nod_S g.le]; exact r q
      · rw [show hiS s - 21 = 39 by omega]; exact b.2
    obtain ⟨i, hi, l0, l1, m⟩ := cell_range (L := axS) (by omega) (by rw [lenS]; omega) lo hi
    exact ⟨i, by rwa [lenS] at hi, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, m⟩
  · exact absurd h (not_le.mpr g)
theorem Ctx.locL {y z : Label} (e : A.Edge y z) (h : con% < chord Y y z) : ∃ i, i + 1 < 21 ∧ live (sta P.st (ixx R (τ y) (τ z))) i ∧
    live (sta P.st (ixx R (τ y) (τ z))) (i + 1) ∧ product Y y z ∈ Set.Icc (pt axL i) (pt axL (i + 1)) := by
  have b := (in_box h07 h15 h19 hY A e).1 h
  have W := c.wf e
  rcases c.cell y z e with ⟨g, -⟩ | ⟨-, g, l, r⟩
  · exact absurd h (not_lt.mpr g)
  · generalize sta P.st (ixx R (τ y) (τ z)) = s at *
    obtain ⟨w1, w2⟩ := W
    have lo : pt axL (loS s) ≤ product Y y z := by
      by_cases q : 0 < loS s
      · rw [← nod_L (by omega)]; exact l q
      · rw [show loS s = 0 by omega]; exact b.1
    have hi : product Y y z ≤ pt axL (min (hiS s) 20) := by
      by_cases q : hiS s < 20
      · rw [min_eq_left q.le, ← nod_L (by omega)]; exact r q
      · rw [min_eq_right (by omega)]; exact b.2
    obtain ⟨i, hi, l0, l1, m⟩ := cell_range (L := axL) (by omega) (by rw [lenL]; omega) lo hi
    exact ⟨i, by rwa [lenL] at hi, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, m⟩
end
theorem mkCtx {σ : Equiv.Perm Label} (hw : w = 2 ^ 3904) (rf : RowF R) (pf : PcG R t P w X) (fit : Fits R A σ) (cl : Cells R P.st Y σ) :
    Ctx R t P w X A σ.symm := by
  have adj : ∀ x y, adjacent A.mask x y = ad R (σ.symm x) (σ.symm y) := fun x y => by
    have := fit (σ.symm x) (σ.symm y)
    rwa [σ.apply_symm_apply, σ.apply_symm_apply] at this
  have sy : ∀ i j : Label, ad R i j = ad R j i := fun i j => by rw [← fit i j, ← fit j i, A.mask_sym]
  refine ⟨hw, rf, pf, adj, fun y z e => ?_⟩
  have ne : σ.symm y ≠ σ.symm z := fun h => (((A.edge y z).mp e).1) (σ.symm.injective h)
  obtain ⟨k, a, b, -⟩ := edge_info rf sy ne ((adj y z).symm.trans e)
  have C := cl _ k
  change Cell _ Y (σ (lb27 (eg R (σ.symm y) (σ.symm z)).y)) (σ (lb27 (eg R (σ.symm y) (σ.symm z)).z)) at C
  rw [a, b, lb27_val, lb27_val] at C
  rcases le_total (σ.symm y) (σ.symm z) with l | l
  · rw [min_eq_left l, max_eq_right l, σ.apply_symm_apply, σ.apply_symm_apply] at C; exact C
  · rw [min_eq_right l, max_eq_left l, σ.apply_symm_apply, σ.apply_symm_apply] at C; exact C.symm
theorem Ctx.vals (c : Ctx R t P w X A τ) {i : ℕ} (hi : i < 46) :
    (fx R i).val = (R.fs.getD i f00).x ∧ (fy R i).val = (R.fs.getD i f00).y ∧ (fz R i).val = (R.fs.getD i f00).z := by
  obtain ⟨⟨a, b, d⟩, -⟩ := c.rf.ff i hi
  exact ⟨val_lb27 a, val_lb27 b, val_lb27 d⟩
theorem Ctx.eds (c : Ctx R t P w X A τ) {i : ℕ} (hi : i < 46) :
    (τ.symm (fx R i) ≠ τ.symm (fy R i) ∧ τ.symm (fx R i) ≠ τ.symm (fz R i) ∧ τ.symm (fy R i) ≠ τ.symm (fz R i)) ∧
      A.Edge (τ.symm (fy R i)) (τ.symm (fz R i)) ∧ A.Edge (τ.symm (fx R i)) (τ.symm (fz R i)) ∧ A.Edge (τ.symm (fx R i)) (τ.symm (fy R i)) := by
  obtain ⟨v1, v2, v3⟩ := c.vals hi
  obtain ⟨-, ⟨n1, n2, n3⟩, ⟨g1, g2, g3⟩, -⟩ := c.rf.ff i hi
  have E : ∀ {a b : Label}, ad R a b = true → A.Edge (τ.symm a) (τ.symm b) := fun {a b} h => by
    show adjacent A.mask _ _ = true
    rw [c.adj, τ.apply_symm_apply, τ.apply_symm_apply]; exact h
  have N : ∀ {a b : Label}, a.val ≠ b.val → τ.symm a ≠ τ.symm b := fun {a b} h e => h (congrArg Fin.val (τ.symm.injective e))
  exact ⟨⟨N (by rw [v1, v2]; exact n1), N (by rw [v1, v3]; exact n2), N (by rw [v2, v3]; exact n3)⟩,
    E (by rw [v2, v3]; exact g3), E (by rw [v1, v3]; exact g2), E (by rw [v1, v2]; exact g1)⟩
theorem Ctx.tile (c : Ctx R t P w X A τ) (h15 : S15) (hY : minimizes Y) {i : ℕ} (hi : i < 46) : Tt R τ i ∈ A.tiles := by
  obtain ⟨⟨n1, n2, n3⟩, e1, e2, e3⟩ := c.eds hi
  exact h15 Y hY A (triangle_in_faces A.mask_sym ⟨n1, n3, n2.symm, e3, e1, (A.mask_sym ..).trans e2⟩)
theorem Ctx.cd_Tt (c : Ctx R t P w X A τ) {i : ℕ} (hi : i < 46) : cd τ (Tt R τ i) = cod (R.fs.getD i f00) := by
  obtain ⟨v1, v2, v3⟩ := c.vals hi
  unfold Tt
  rw [cd_three τ (c.eds hi).1, τ.apply_symm_apply, τ.apply_symm_apply, τ.apply_symm_apply, v1, v2, v3]
  rfl
theorem Ctx.Tt_inj (c : Ctx R t P w X A τ) {i j : ℕ} (hi : i < 46) (hj : j < 46) (h : Tt R τ i = Tt R τ j) : i = j :=
  c.rf.dd i hi j hj (by rw [← c.cd_Tt hi, ← c.cd_Tt hj, h])
theorem Ctx.cover (c : Ctx R t P w X A τ) {s : Finset Label} (hs : s ∈ A.tiles) : ∃ i < 46, Tt R τ i = s := by
  obtain ⟨a, b, d, -, -, -, rfl⟩ := card_eq_three.mp (A.tile_card hs)
  obtain ⟨n1, n2, n3⟩ := tile_ne A hs
  have tr := A.tile_triangle n1 n2 n3 hs
  have e : A.Edge b d := tr.2.2.2.2.1
  obtain ⟨k, y, z, I⟩ := c.info e
  have ia := I a tr.2.2.2.1 ((A.mask_sym ..).trans tr.2.2.2.2.2)
  obtain ⟨-, f, f'⟩ := c.rf.ee _ k
  have key : ∀ x0, (τ a).val = x0 → (∃ i < 46, cod (R.fs.getD i f00) = cod ⟨x0, (eg R (τ b) (τ d)).y, (eg R (τ b) (τ d)).z, 0, 0, 0⟩) →
      ∃ i < 46, Tt R τ i = {a, b, d} := by
    rintro _ rfl ⟨i, hi, h⟩
    refine ⟨i, hi, cd_inj τ ?_⟩
    rw [c.cd_Tt hi, cd_three τ ⟨n1, n2, n3⟩, h]
    change 2 ^ (τ a).val + (2 ^ (eg R (τ b) (τ d)).y + 2 ^ (eg R (τ b) (τ d)).z) = _
    rw [y, z]
    rcases le_total (τ b) (τ d) with l | l
    · rw [min_eq_left l, max_eq_right l]
    · rw [min_eq_right l, max_eq_left l, Nat.add_comm (2 ^ (τ d).val)]
  exact ia.elim (fun h => key _ h f) (fun h => key _ h f')
theorem Ctx.short (c : Ctx R t P w X A τ) {y z : Label} (e : A.Edge y z) (h : noL (sta P.st (ixx R (τ y) (τ z))) = true) : chord Y y z ≤ con% := by
  rcases c.cell y z e with ⟨g, -⟩ | ⟨-, g, -⟩
  · exact g
  · exact absurd g (not_lt.mpr (noL_t h))
theorem Ctx.isS (c : Ctx R t P w X A τ) {y z : Label} (e : A.Edge y z) (h : chord Y y z ≤ con%) : noS (sta P.st (ixx R (τ y) (τ z))) = false := by
  rcases c.cell y z e with ⟨-, g, -⟩ | ⟨g, -⟩
  · exact noS_f g
  · exact absurd h (not_le.mpr g)
theorem Ctx.isL (c : Ctx R t P w X A τ) {y z : Label} (e : A.Edge y z) (h : con% < chord Y y z) : noL (sta P.st (ixx R (τ y) (τ z))) = false := by
  rcases c.cell y z e with ⟨g, -⟩ | ⟨-, g, -⟩
  · exact absurd h (not_lt.mpr g)
  · exact noL_f g
theorem Ctx.place (c : Ctx R t P w X A τ) {x y z : Label} (e : A.Edge y z) {m : ℕ} (h : Plc R.es (τ x).val (τ y).val (τ z).val m) :
    blk w X (2 * ixx R (τ y) (τ z) + if (τ x).val = (eg R (τ y) (τ z)).x then 0 else 1) = blk w X m := by
  have k := plc_ix h
  have ne : (eg R (τ y) (τ z)).x ≠ (eg R (τ y) (τ z)).x' := (c.rf.ee _ (c.info e).1).1
  have h2 := h.2
  have E : R.es.getD (m / 2) e00 = eg R (τ y) (τ z) := by unfold eg; rw [k]
  rw [E] at h2
  congr 1
  rcases Nat.mod_two_eq_zero_or_one m with q | q
  · rw [q, if_pos rfl] at h2
    rw [if_pos h2, k]; omega
  · rw [q, if_neg (by norm_num)] at h2
    rw [if_neg (by rw [h2]; exact ne.symm), k]; omega
theorem Ctx.turn (c : Ctx R t P w X A τ) {F : Fr} (h : FrOK R F) : FrOK R (rt1 F) := by
  obtain ⟨⟨a1, a2, a3⟩, ⟨n1, n2, n3⟩, ⟨g1, g2, g3⟩, p1, p2, p3⟩ := h
  have sy : ∀ {a b : ℕ}, a < 25 → b < 25 → ad R a b = true → ad R b a = true := fun {a b} ha hb h => by
    have := c.sy (⟨a, ha⟩ : Label) (⟨b, hb⟩ : Label); exact this.symm.trans h
  exact ⟨⟨a2, a3, a1⟩, ⟨n3, n1.symm, n2.symm⟩, ⟨g3, sy a1 a2 g1, sy a1 a3 g2⟩, p2.symm, p3.symm, p1⟩
theorem Ctx.look (c : Ctx R t P w X A τ) {F : Fr} (h : FrOK R F) (f : Finset Label → ℝ) :
    (∀ k k', (mkC R P w X τ f).Fits (fa w X P.d F k k') (cx τ F) (cy τ F) (cz τ F)) ∧
    ((chord Y (cy τ F) (cz τ F) ≤ con% → cS P.st F.ex = true) ∧ (con% < chord Y (cy τ F) (cz τ F) → cL P.st F.ex = true)) ∧
    ((chord Y (cx τ F) (cz τ F) ≤ con% → cS P.st F.ey = true) ∧ (con% < chord Y (cx τ F) (cz τ F) → cL P.st F.ey = true)) ∧
    ((chord Y (cx τ F) (cy τ F) ≤ con% → cS P.st F.ez = true) ∧ (con% < chord Y (cx τ F) (cy τ F) → cL P.st F.ez = true)) := by
  obtain ⟨⟨a1, a2, a3⟩, -, ⟨g1, g2, g3⟩, p1, p2, p3⟩ := h
  have v1 := val_lb27 a1
  have v2 := val_lb27 a2
  have v3 := val_lb27 a3
  have T := fun a : Label => τ.apply_symm_apply a
  have E : ∀ {a b : Label}, ad R a b = true → A.Edge (τ.symm a) (τ.symm b) := fun {a b} h => by
    show adjacent A.mask _ _ = true
    rw [c.adj, τ.apply_symm_apply, τ.apply_symm_apply]; exact h
  have e1 : A.Edge (cy τ F) (cz τ F) := E (by rw [v2, v3]; exact g3)
  have e2 : A.Edge (cx τ F) (cz τ F) := E (by rw [v1, v3]; exact g2)
  have e3 : A.Edge (cx τ F) (cy τ F) := E (by rw [v1, v2]; exact g1)
  have q1 : Plc R.es (τ (cx τ F)).val (τ (cy τ F)).val (τ (cz τ F)).val F.ex := by
    unfold cx cy cz; rw [T, T, T, v1, v2, v3]; exact p1
  have q2 : Plc R.es (τ (cy τ F)).val (τ (cx τ F)).val (τ (cz τ F)).val F.ey := by
    unfold cx cy cz; rw [T, T, T, v1, v2, v3]; exact p2
  have q3 : Plc R.es (τ (cz τ F)).val (τ (cx τ F)).val (τ (cy τ F)).val F.ez := by
    unfold cx cy cz; rw [T, T, T, v1, v2, v3]; exact p3
  have key : ∀ {x y z : Label} {m : ℕ}, A.Edge y z → Plc R.es x.val (τ y).val (τ z).val m →
      (chord Y y z ≤ con% → cS P.st m = true) ∧ (con% < chord Y y z → cL P.st m = true) := fun {x y z m} e q => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have n := c.isS e h
      rw [plc_ix q] at n
      show (!noS (sta P.st (m / 2))) = true
      rw [n]; rfl
    · have n := c.isL e h
      rw [plc_ix q] at n
      show (!noL (sta P.st (m / 2))) = true
      rw [n]; rfl
  exact ⟨fun k k' => ⟨by show fld P.d F.x = fld P.d (τ (cx τ F)).val; unfold cx; rw [T, v1],
      by show fld P.d F.y = fld P.d (τ (cy τ F)).val; unfold cy; rw [T, v2],
      by show fld P.d F.z = fld P.d (τ (cz τ F)).val; unfold cz; rw [T, v3],
      (c.place e1 q1).symm, (c.place e2 q2).symm, (c.place e3 q3).symm⟩, key e1 q1, key e2 q2, key e3 q3⟩
theorem Ctx.long (c : Ctx R t P w X A τ) {F : Fr} (h : FrOK R F) {f : Finset Label → ℝ} {k k' : ℕ} (g : uL P.st F = true → GoodL P.p P.m (fa w X P.d F k k'))
    (hM : uM P.st F = true → f {cx τ F, cy τ F, cz τ F} ≤ bd k) (hD : uD P.st F = true → f {cx τ F, cy τ F, cz τ F} ≤ bd k')
    (s1 : con% < chord Y (cy τ F) (cz τ F)) (s3 : chord Y (cx τ F) (cy τ F) ≤ con%) : (mkC R P w X τ f).Checked Y (cx τ F) (cy τ F) (cz τ F) := by
  obtain ⟨fit, a, b, d⟩ := c.look h f
  have a := a.2 s1
  have d := d.1 s3
  have G := g (by unfold uL; rw [a, d]; rfl)
  rcases le_or_gt (chord Y (cx τ F) (cz τ F)) con% with s | s
  · exact .M _ G (fit _ _) (hM (by unfold uM; rw [a, b.1 s, d]; rfl)) s1 s s3
  · exact .D _ G (fit _ _) (hD (by unfold uD; rw [a, b.2 s, d]; rfl)) s1 s s3
theorem Ctx.checked (c : Ctx R t P w X A τ) (h15 : S15) (h16 : S16) (h19 : S19) (hY : minimizes Y) {f : Finset Label → ℝ} {i : ℕ} (hi : i < 46)
    (hf : f (Tt R τ i) = bd (kk R P i)) : ∃ x y z, Tt R τ i = {x, y, z} ∧ (mkC R P w X τ f).Checked Y x y z := by
  have r0 : FrOK R (R.fs.getD i f00) := c.rf.ff i hi
  have r1 := c.turn r0
  have r2 : FrOK R (rt2 (R.fs.getD i f00)) := c.turn r1
  have t1 : Tt R τ i = {cx τ (rt1 (R.fs.getD i f00)), cy τ (rt1 (R.fs.getD i f00)), cz τ (rt1 (R.fs.getD i f00))} := by
    show ({τ.symm (fx R i), τ.symm (fy R i), τ.symm (fz R i)} : Finset Label) = {τ.symm (fy R i), τ.symm (fz R i), τ.symm (fx R i)}
    ext a; simp only [mem_insert, mem_singleton]; tauto
  have t2 : Tt R τ i = {cx τ (rt2 (R.fs.getD i f00)), cy τ (rt2 (R.fs.getD i f00)), cz τ (rt2 (R.fs.getD i f00))} := by
    show ({τ.symm (fx R i), τ.symm (fy R i), τ.symm (fz R i)} : Finset Label) = {τ.symm (fz R i), τ.symm (fx R i), τ.symm (fy R i)}
    ext a; simp only [mem_insert, mem_singleton]; tauto
  have nl := not_all_long h16 h19 hY (c.tile h15 hY hi) (c.eds hi).1.1 (c.eds hi).1.2.2 (c.eds hi).1.2.1.symm
  have cm : ∀ a b, chord Y a b = chord Y b a := fun a b => norm_sub_rev ..
  have le : ∀ {k}, k ≤ kk R P i → f (Tt R τ i) ≤ bd k := fun h => hf ▸ bd_anti h
  rcases le_or_gt (chord Y (τ.symm (fy R i)) (τ.symm (fz R i))) con% with a | a
  · rcases le_or_gt (chord Y (τ.symm (fz R i)) (τ.symm (fx R i))) con% with b | b
    · rcases le_or_gt (chord Y (τ.symm (fx R i)) (τ.symm (fy R i))) con% with d | d
      · obtain ⟨fit, a', b', d'⟩ := c.look r0 f
        have b0 := (cm _ _).trans_le b
        have u : uS P.st (R.fs.getD i f00) = true := by unfold uS; rw [a'.1 a, b'.1 b0, d'.1 d]; rfl
        exact ⟨_, _, _, rfl, .S _ (c.pf.faS i hi u) (fit _ _) (le (kmx_S u)) a b0 d⟩
      · exact ⟨_, _, _, t2, c.long r2 (c.pf.fa2 i hi) (fun h => t2 ▸ le (kmx_M2 h)) (fun h => t2 ▸ le (kmx_D2 h)) d b⟩
    · exact ⟨_, _, _, t1, c.long r1 (c.pf.fa1 i hi) (fun h => t1 ▸ le (kmx_M1 h)) (fun h => t1 ▸ le (kmx_D1 h)) b a⟩
  · rcases le_or_gt (chord Y (τ.symm (fx R i)) (τ.symm (fy R i))) con% with d | d
    · exact ⟨_, _, _, rfl, c.long r0 (c.pf.fa0 i hi) (fun h => le (kmx_M0 h)) (fun h => le (kmx_D0 h)) a d⟩
    · rcases le_or_gt (chord Y (τ.symm (fz R i)) (τ.symm (fx R i))) con% with b | b
      · exact ⟨_, _, _, t2, c.long r2 (c.pf.fa2 i hi) (fun h => t2 ▸ le (kmx_M2 h)) (fun h => t2 ▸ le (kmx_D2 h)) d b⟩
      · exact absurd ⟨a, b, d⟩ nl
theorem Ctx.ok (c : Ctx R t P w X A τ) (h07 : S07) (h15 : S15) (h16 : S16) (h19 : S19) (hY : minimizes Y) {f : Finset Label → ℝ}
    (hf : ∀ i < 46, f (Tt R τ i) = bd (kk R P i)) :
    (mkC R P w X τ f).OKM leg2 Y A (fun y z i => live (sta P.st (ixx R (τ y) (τ z))) (21 + i)) (fun y z i => live (sta P.st (ixx R (τ y) (τ z))) i) where
  lam := c.pf.lam
  Xs x y z := by
    show blk w X (2 * ixx R (τ y) (τ z) + if (τ x).val = (eg R (τ y) (τ z)).x then 0 else 1) =
      blk w X (2 * ixx R (τ z) (τ y) + if (τ x).val = (eg R (τ z) (τ y)).x then 0 else 1)
    rw [ixx_comm R (τ z), eg_comm R (τ z)]
  Hs y z := Hs_symm ..
  Bs y z := by
    constructor
    · show lsB 40 (bS P.p (la (P.h.getD (max (τ y) (τ z)).val 0) (min (τ y) (τ z)).val) (lb (P.h.getD (max (τ y) (τ z)).val 0) (min (τ y) (τ z)).val)) =
        lsB 40 (bS P.p (la (P.h.getD (max (τ z) (τ y)).val 0) (min (τ z) (τ y)).val) (lb (P.h.getD (max (τ z) (τ y)).val 0) (min (τ z) (τ y)).val))
      rw [max_comm (τ z), min_comm (τ z)]
    · show lsB 21 (bL P.p (la (P.h.getD (max (τ y) (τ z)).val 0) (min (τ y) (τ z)).val) (lb (P.h.getD (max (τ y) (τ z)).val 0) (min (τ y) (τ z)).val)) =
        lsB 21 (bL P.p (la (P.h.getD (max (τ z) (τ y)).val 0) (min (τ z) (τ y)).val) (lb (P.h.getD (max (τ z) (τ y)).val 0) (min (τ z) (τ y)).val))
      rw [max_comm (τ z), min_comm (τ z)]
  loc y z e := ⟨Ctx.locS h07 h15 h19 hY c e, Ctx.locL h07 h15 h19 hY c e⟩
  side y z e := by
    refine ⟨fun i hi _ l1 => ?_, fun i hi l0 _ => ?_⟩
    · obtain ⟨g, G⟩ := ((c.ed e).S (noS_f (by have := l1.2; omega))).1
      exact sdS_sound (la_len ..) (lb_len ..) c.pf.fS G hi
    · obtain ⟨g, G⟩ := ((c.ed e).L (noL_f (by have := l0.1; omega))).1
      exact sdL_sound (la_len ..) (lb_len ..) c.pf.fL G hi
  oppS y z x x' xx t1 t2 h := by
    obtain ⟨e, q⟩ := c.two xx t1 t2
    have O := opp_sound (la_len ..) (lb_len ..) ((c.pf.op _ (c.info e).1).1 (c.isS e h))
    have m := mm_pair q
    show Outer leg2 (pS P.p) (hl (la (P.h.getD (max (τ x) (τ x')).val 0) (min (τ x) (τ x')).val) (lb (P.h.getD (max (τ x) (τ x')).val 0) (min (τ x) (τ x')).val))
    rw [m.1, m.2]; exact O
  oppL y z x x' xx t1 t2 h := by
    obtain ⟨e, q⟩ := c.two xx t1 t2
    have O := opp_sound (la_len ..) (lb_len ..) ((c.pf.op _ (c.info e).1).2 (c.isL e h))
    have m := mm_pair q
    show Outer leg2 (pL P.p) (hl (la (P.h.getD (max (τ x) (τ x')).val 0) (min (τ x) (τ x')).val) (lb (P.h.getD (max (τ x) (τ x')).val 0) (min (τ x) (τ x')).val))
    rw [m.1, m.2]; exact O
  far x x' xx ne h := by
    have nad : ad R (τ x) (τ x') = false := by rw [← c.adj]; exact Bool.eq_false_iff.mpr ne
    have u := hY.1.2
    have b2 : chord Y x x' ≤ 2 := (norm_sub_le _ _).trans (by rw [u, u]; norm_num)
    have pr : product Y x x' = 1 - chord Y x x' ^ 2 / 2 := by
      have := chord_sq u x x'
      change chord Y x x' ^ 2 = 2 - 2 * product Y x x' at this
      linarith
    have F : farOK ot (la (P.h.getD (max (τ x) (τ x')).val 0) (min (τ x) (τ x')).val) (lb (P.h.getD (max (τ x) (τ x')).val 0) (min (τ x) (τ x')).val) = true := by
      rcases lt_or_gt_of_ne (fun h => xx (τ.injective h) : τ x ≠ τ x') with l | l
      · rw [max_eq_right l.le, min_eq_left l.le]; exact c.pf.far _ (τ x').isLt _ l (by rw [c.sy]; exact nad)
      · rw [max_eq_left l.le, min_eq_right l.le]; exact c.pf.far _ (τ x).isLt _ l nad
    show ser leg2 (hl _ _) (product Y x x') ≤ _
    rw [pr]; exact far_sound (la_len ..) (lb_len ..) F ⟨h, b2⟩
  edge y z x x' xx t1 t2 := by
    obtain ⟨e, q⟩ := c.two xx t1 t2
    have D := c.ed e
    have ne : (eg R (τ y) (τ z)).x ≠ (eg R (τ y) (τ z)).x' := (c.rf.ee _ (c.info e).1).1
    have XX : ∀ a, lane ((mkC R P w X τ f).X x y z) a + lane ((mkC R P w X τ f).X x' y z) a =
        lane (blk w X (2 * ixx R (τ y) (τ z))) a + lane (blk w X (2 * ixx R (τ y) (τ z) + 1)) a := by
      intro a
      show lane (blk w X (2 * ixx R (τ y) (τ z) + if (τ x).val = (eg R (τ y) (τ z)).x then 0 else 1)) a +
        lane (blk w X (2 * ixx R (τ y) (τ z) + if (τ x').val = (eg R (τ y) (τ z)).x then 0 else 1)) a = _
      rcases q with ⟨h, h'⟩ | ⟨h, h'⟩
      · rw [if_pos h, if_neg (by rw [h']; exact ne.symm)]; rfl
      · rw [if_neg (by rw [h]; exact ne.symm), if_pos h', Nat.add_comm]; rfl
    refine ⟨fun h a ha l => ?_, fun h a ha l => ?_⟩
    · rw [XX]
      show _ ≤ 2 * (lsB 40 _).getD a 0
      rw [lsB_get ha]; exact (D.S (c.isS e h)).2 a ha l
    · rw [XX]
      show _ ≤ 2 * (lsB 21 _).getD a 0
      rw [lsB_get ha]; exact (D.L (c.isL e h)).2 a ha l
  face s hs := by
    obtain ⟨i, hi, rfl⟩ := c.cover hs
    exact c.checked h15 h16 h19 hY hi (hf i hi)
end

theorem valG_real {g m n e D K : ℕ} {d : ℕ} (hD : (∑ i ∈ range 25, fld d i) = D) (h : valG g m n e d K = true) :
    (10000000000 : ℝ) * (83200 * 2 ^ 54 + 16 * K) + (62831853072 * 2 ^ 34 * (25 * m + D) + 4876255206000 * 2 ^ 54) ≤
      10000000000 * (e + 16 * (46 * 2 ^ 63) + 6 * (n * g)) := by
  have h := Nat.le_of_ble_eq_true h
  rw [sumN_eq, hD] at h
  simp only [Nat.add_eq, Nat.mul_eq] at h
  have h : ((10000000000 * (83200 * 18014398509481984 + 16 * K) + (62831853072 * 17179869184 * (25 * m + D) + 4876255206000 * 18014398509481984) : ℕ) : ℝ) ≤
      ((10000000000 * (e + 16 * (46 * 9223372036854775808) + 6 * (n * g)) : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h
  norm_num at h ⊢
  linarith

theorem finalG_real {g n e W K Q F E p : ℝ} (hW : 0 ≤ W) (hp : p < 3.1415926536)
    (hv : (10000000000 : ℝ) * (83200 * 2 ^ 54 + 16 * K) + (62831853072 * 2 ^ 34 * W + 4876255206000 * 2 ^ 54) ≤
      10000000000 * (e + 16 * (46 * 2 ^ 63) + 6 * (n * g)))
    (hF : F = (46 * 2 ^ 63 - K) / 2 ^ 50 - 17664)
    (hB : e / 2 ^ 54 - 2 ^ 16 + 3 * n / 2 ^ 26 * (2 * Q) + F - 2 * p * (W / 2 ^ 20) ≤ 2 * E) (hE : E < 243.8127603) :
    3 * n * (Q - g / 2 ^ 28) < 0 := by
  have hpw : 2 * p * (W / 2 ^ 20) ≤ 6.2831853072 * (W / 2 ^ 20) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  subst hF
  have e1 : 3 * n / 2 ^ 26 * (2 * Q) = 6 * (n * Q) / 2 ^ 26 := by ring
  rw [e1] at hB
  have e2 : 3 * n * (Q - g / 2 ^ 28) = 3 * (n * Q) - 3 * (n * g) / 2 ^ 28 := by ring
  rw [e2]
  generalize n * Q = q at *
  generalize n * g = v at *
  norm_num at *
  linarith

theorem pieceG_near (kn : Known) {g : ℕ} {R : RW} {t : List ℕ} {P : PC} (hR : rowK R = true) (hP : pieceG g R t P = true) {Y : Config} (hY : minimizes Y)
    (A : Faceted Y) {σ : Equiv.Perm Label} (fit : Fits R A σ) (cl : Cells R P.st Y σ) :
    3 * (P.n : ℝ) * (T25.pairs (fun i j => (product Y (σ i) (σ j) - tau t i j) ^ 2) - (g : ℝ) / 2 ^ 28) < 0 := by
  obtain ⟨h07, h11, h15, h16, h19, h23, h24a, h24c⟩ := kn
  have rf := rowK_sound hR
  obtain ⟨w, X, hw, pf, hval⟩ := pieceG_sound rf.l1 rf.l2 hP
  have c := mkCtx hw rf pf fit cl
  have inj : Set.InjOn (Tt R σ.symm) (range 46 : Set ℕ) := fun i hi j hj h => c.Tt_inj (by simpa using hi) (by simpa using hj) h
  obtain ⟨f, hf⟩ : ∃ f : Finset Label → ℝ, ∀ i < 46, f (Tt R σ.symm i) = bd (kk R P i) :=
    ⟨fun s => bd (kk R P (Function.invFunOn (Tt R σ.symm) (range 46 : Set ℕ) s)), fun i hi => congrArg (fun k => bd (kk R P k)) (inj.leftInvOn_invFunOn (by simpa using hi))⟩
  have ok := c.ok h07 h15 h16 h19 hY hf
  have un := hY.1.2
  have E := e0_sound (Y := fun i => Y (σ i)) (fun i => un _) pf.deg pf.len pf.con
  have re : (∑ i, ∑ j, if i ≠ j then ser leg2 (Hs P.h i j) (product (fun i => Y (σ i)) i j) else 0) =
      ∑ i, ∑ j, if i ≠ j then ser leg2 ((mkC R P w X σ.symm f).H i j) (product Y i j) else 0 := by
    symm
    refine (Equiv.sum_comp σ _).symm.trans (sum_congr rfl fun i _ => (Equiv.sum_comp σ _).symm.trans (sum_congr rfl fun j _ => ?_))
    show (if σ i ≠ σ j then ser leg2 (Hs P.h (σ.symm (σ i)) (σ.symm (σ j))) (product Y (σ i) (σ j)) else 0) =
      if i ≠ j then ser leg2 (Hs P.h i j) (product Y (σ i) (σ j)) else 0
    rw [σ.symm_apply_apply, σ.symm_apply_apply]
    by_cases h : i = j
    · rw [if_neg (not_not.mpr h), if_neg (not_not.mpr (congrArg σ h))]
    · rw [if_pos h, if_pos fun g => h (σ.injective g)]
  rw [re] at E
  have HB := hull_bound_opp tabs h07 h15 h19 hY A ok h11 h23 h24a h24c E
  -- faces
  have Fs : ∑ s ∈ A.tiles, (mkC R P w X σ.symm f).f s = (46 * 2 ^ 63 - (∑ i ∈ range 46, kk R P i : ℕ)) / 2 ^ 50 - 17664 := by
    have : ∑ i ∈ range 46, bd (kk R P i) = ∑ s ∈ A.tiles, (mkC R P w X σ.symm f).f s :=
      sum_bij (fun i _ => Tt R σ.symm i) (fun i hi => c.tile h15 hY (mem_range.mp hi)) (fun i hi j hj h => c.Tt_inj (mem_range.mp hi) (mem_range.mp hj) h)
        (fun s hs => by obtain ⟨i, hi, h⟩ := c.cover hs; exact ⟨i, mem_range.mpr hi, h⟩) (fun i hi => (hf i (mem_range.mp hi)).symm)
    rw [← this]
    unfold bd
    rw [sum_sub_distrib, ← sum_div, sum_sub_distrib]
    simp only [sum_const, card_range, nsmul_eq_mul]
    push_cast
    norm_num
  -- angles
  have An : ∑ v, (mkC R P w X σ.symm f).w v = (25 * P.m + (∑ i ∈ range 25, fld P.d i : ℕ)) / 2 ^ 20 := by
    have s : ∑ v : Label, (fld P.d v.val : ℝ) = ∑ i ∈ range 25, (fld P.d i : ℝ) := Fin.sum_univ_eq_sum_range (fun i => (fld P.d i : ℝ)) 25
    show ∑ v : Label, ((P.m : ℝ) / 2 ^ 20 + (fld P.d (σ.symm v).val : ℝ) / 2 ^ 20) = _
    rw [sum_add_distrib, Equiv.sum_comp σ.symm fun v : Label => (fld P.d v.val : ℝ) / 2 ^ 20, ← sum_div, ← sum_div, s]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [Fs, An] at HB
  clear hw
  have W0 : (0 : ℝ) ≤ 25 * P.m + (∑ i ∈ range 25, fld P.d i : ℕ) := add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  exact finalG_real W0 (lt_trans Real.pi_lt_d20 (by norm_num)) (valG_real rfl hval) rfl HB (h07 Y hY).1
end T25.One.G
#print axioms T25.One.G.pieceG_near
