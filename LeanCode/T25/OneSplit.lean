import T25.OneTabCov

/-! # The kernel test of a piece in three theorems

`pieceG` and `pieceB` test the conditions of a piece, its pairs, its edges and its faces in one calculation; the kernel keeps every number of a calculation
until the theorem is finished (1.4 GB). Here the test is the conjunction of smaller ones: the conditions of the numbers, the pairs that are not edges, the
faces. The faces with three short sides and those with a long side can be tested apart as well; then the edges are calculated twice, because the faces use
their numbers. -/
namespace T25.One.K
open T25.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight

theorem force_app (e : Nat) (f : Nat → Bool) : force e f = f e := rfl

theorem sideK_and (A : AX) (V : SV) (a b : List Nat) : ∃ c x, ∀ f : Nat → Bool, sideK A V a b f = (c && f x) :=
  ⟨Nat.ble (sum a +' sum b) 2147483648 && Nat.beq (Nat.land A.h ((sideL' A V a b +' A.h) -' sideR A V a b (sideM A V a b))) A.h,
    sideL' A V a b -' sideR A V a b (sideM A V a b), fun f => by unfold sideK; simp only [force_app, Bool.and_assoc]⟩

/-- The six forced values of an edge, with general functions. -/
theorem chain_and (e1 : Nat) (e2 : Nat → Nat) (e3 : Nat) (e4 : Nat → Nat → Nat) (e5 : Nat → Nat) (e6 : Nat → Nat → Nat) (A : Nat → Bool)
    (C : Nat → Nat → Nat → Nat → Bool) : ∃ c x x', ∀ f : Nat → Nat → Bool,
    (force e1 fun q => force (e2 q) fun r => force e3 fun h => force (e4 q r) fun w => force (e5 r) fun x => force (e6 w x) fun x' =>
      (A x && A x') && (C h w x x' && f x x')) = (c && f x x') :=
  ⟨_, _, _, fun _ => (Bool.and_assoc _ _ _).symm⟩

/-- An edge hands two numbers on, and a condition that does not depend on what follows. -/
theorem edK_and (mX bX o : Nat) (VS VL : SV) (a b : List Nat) (s u : Nat) :
    ∃ c x x', ∀ f : Nat → Nat → Bool, edK mX bX o VS VL a b s u f = (c && f x x') := by
  have hs : ∃ c x, ∀ g : Nat → Bool, (Bool.rec (motive := fun _ => (Nat → Bool) → Bool) (sideK axS1 VS a b) (fun g => g 0) (noS s)) g = (c && g x) := by
    cases noS s
    · exact sideK_and _ _ _ _
    · exact ⟨true, 0, fun g => rfl⟩
  have hl : ∃ c x, ∀ g : Nat → Bool, (Bool.rec (motive := fun _ => (Nat → Bool) → Bool) (fun g => sideK axL1 VL a b g) (fun g => g 0) (noL s)) g = (c && g x) := by
    cases noL s
    · exact sideK_and _ _ _ _
    · exact ⟨true, 0, fun g => rfl⟩
  obtain ⟨c1, bs, h1⟩ := hs
  obtain ⟨c2, bl, h2⟩ := hl
  obtain ⟨c, x, x', h⟩ := chain_and (onS s) (fun q => o -' q) (9223372036854775808 *' o)
    (fun q r => Nat.land (2 *' (bl +' Nat.pow 2 1344 *' bs)) (18446744073709551615 *' q) +' 558446353793941504 *' r)
    (fun r => u *' 4194304 +' (135107988821114880 *' o +' 144115188075855872 *' r)) (fun w x => w -' x) (fun x => xOK mX bX x) (fun h w x x' => twoOK h w x x')
  exact ⟨c1 && (c2 && c), x, x', fun f => (h1 _).trans ((congrArg (c1 && ·) ((h2 _).trans (congrArg (c2 && ·) (h f)))).trans
    (((Bool.and_assoc c1 (c2 && c) (f x x')).trans (congrArg (c1 && ·) (Bool.and_assoc c2 c (f x x')))).symm))⟩

/-- All edges together: a condition and one number, the same for everything that follows. -/
theorem edsK_and (mX bX o w61 : Nat) (VS VL : SV) (h : List Nat) (st : Nat) (xd : List Nat) :
    ∀ (E : List Ed) (i : Nat), ∃ c x, ∀ f : Nat → Bool, edsK mX bX o w61 VS VL h st xd E i f = (c && f x)
  | [], _ => ⟨true, 0, fun _ => rfl⟩
  | e :: E, i => by
    obtain ⟨c, x, x', h1⟩ := edK_and mX bX o VS VL (la (List.getD h e.z 0) e.y) (lb (List.getD h e.z 0) e.y) (sta st i) (xdt o xd i)
    obtain ⟨c2, t, h2⟩ := edsK_and mX bX o w61 VS VL h st xd E (Nat.succ i)
    refine ⟨c && c2, x +' w61 *' (x' +' w61 *' t), fun f => ?_⟩
    rw [edsK, force_app, h1, h2, force_app, Bool.and_assoc]

/-- The calculation of the edges; `f` gets the base of the vectors and the vectors. -/
noncomputable def edgesK (mX bX : Nat) (R : RW) (P : PC) (f : Nat → Nat → Bool) : Bool :=
  svK (fvS P.p) rowS fun VS => svK (fvL P.p) rowL fun VL => force (on1 61) fun o => force (Nat.pow 2 3904) fun w61 =>
    edsK mX bX o w61 VS VL P.h P.st P.x R.es 0 fun X => f w61 X

theorem frame_app {α β : Type} (F : FV α) (A : List α) (G : FV β) (B : List β) (o w : Nat) (k : SV → SV → Nat → Nat → Bool) :
    (svK F A fun VS => svK G B fun VL => force o fun o => force w fun w => k VS VL o w) = k (svOf F A) (svOf G B) o w := rfl

theorem edgesK_ex (mX bX : Nat) (R : RW) (P : PC) : ∃ c w x, ∀ f : Nat → Nat → Bool, edgesK mX bX R P f = (c && f w x) := by
  obtain ⟨c, x, h⟩ := edsK_and mX bX (on1 61) (Nat.pow 2 3904) (svOf (fvS P.p) rowS) (svOf (fvL P.p) rowL) P.h P.st P.x R.es 0
  refine ⟨c, Nat.pow 2 3904, x, fun f => ?_⟩
  unfold edgesK
  exact (frame_app (fvS P.p) rowS (fvL P.p) rowL (on1 61) (Nat.pow 2 3904)
    (fun VS VL o w61 => edsK mX bX o w61 VS VL P.h P.st P.x R.es 0 fun X => f w61 X)).trans (h (fun X => f (Nat.pow 2 3904) X))

theorem edgesK_and {mX bX : Nat} {R : RW} {P : PC} {f g : Nat → Nat → Bool} (h1 : edgesK mX bX R P f = true) (h2 : edgesK mX bX R P g = true) :
    edgesK mX bX R P (fun w X => f w X && g w X) = true := by
  obtain ⟨c, w, x, h⟩ := edgesK_ex mX bX R P
  rw [h] at h1 h2 ⊢
  rw [Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨h1.1, by rw [Bool.and_eq_true]; exact ⟨h1.2, h2.2⟩⟩

theorem bandE {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by rwa [Bool.and_eq_true] at h
theorem bandI {a b : Bool} (h : a = true) (h' : b = true) : (a && b) = true := by rw [h, h']; rfl

/-- The faces with three short sides. -/
noncomputable def facesSK (mX bX : Nat) (R : RW) (P : PC) : Bool :=
  edgesK mX bX R P fun w61 X => fcs (uS P.st) w61 X P.d R.fs P.kS P.kS (fun l => allS P.p P.m rawS cfS c40 mX bX top40 l)
/-- The faces with a long side, in the three cyclic orders. -/
noncomputable def facesLK (mX bX : Nat) (R : RW) (P : PC) : Bool :=
  edgesK mX bX R P fun w61 X => fcs (uL P.st) w61 X P.d R.fs P.kM (kx P 0) fun l0 => fcs (uL P.st) w61 X P.d (List.map rt1 R.fs) (kx P 1) (kx P 2) fun l1 =>
    fcs (uL P.st) w61 X P.d (List.map rt2 R.fs) (kx P 3) (kx P 4) fun l2 =>
      allL' P.p P.m rawL cfL c40 c21 mX bX W0 rp61 top61 (l0 ++ (l1 ++ l2))
/-- All faces. -/
noncomputable def facesAK (mX bX : Nat) (R : RW) (P : PC) : Bool :=
  edgesK mX bX R P fun w61 X => fcs (uS P.st) w61 X P.d R.fs P.kS P.kS (fun l => allS P.p P.m rawS cfS c40 mX bX top40 l) &&
    fcs (uL P.st) w61 X P.d R.fs P.kM (kx P 0) fun l0 => fcs (uL P.st) w61 X P.d (List.map rt1 R.fs) (kx P 1) (kx P 2) fun l1 =>
      fcs (uL P.st) w61 X P.d (List.map rt2 R.fs) (kx P 3) (kx P 4) fun l2 =>
        allL' P.p P.m rawL cfL c40 c21 mX bX W0 rp61 top61 (l0 ++ (l1 ++ l2))
/-- The conditions before the pairs and the edges, with the value test `v`. -/
noncomputable def condsK (v : Bool) (t : List Nat) (P : PC) : Bool :=
  ((Nat.ble P.m P.p.lam && allN (fun i => stK (sta P.st i)) 69) && (fvOK (fvS P.p) r00 rowS && fvOK (fvL P.p) rl00 rowL)) &&
  (v && (conOK P.n P.h t P.trs P.e && (Nat.beq (List.length P.Rs) 7 && degs P.n P.h t 1 P.Rs P.trs)))

end T25.One.K

namespace T25.One
open K
/-- The pairs that are not edges, and the opposite angles. -/
noncomputable def pairsP (R : RW) (P : PC) : Bool := prs R P.h && opps P.p P.h P.st R.es 0
noncomputable def facesS (R : RW) (P : PC) : Bool := facesSK mX0 bX0 R P
noncomputable def facesL (R : RW) (P : PC) : Bool := facesLK mX0 bX0 R P
noncomputable def facesA (R : RW) (P : PC) : Bool := facesAK mX0 bX0 R P
noncomputable def condsG (g : Nat) (R : RW) (t : List Nat) (P : PC) : Bool := condsK (valG g P.m P.n P.e P.d (sumN (kk R P) 46)) t P
/-- The same for a piece without tables. -/
noncomputable def condsB (R : RW) (t : List Nat) (P : PC) : Bool := condsK (valOK (gR P.st) P.m P.n P.e P.d (sumN (kk R P) 46)) t P

theorem facesA_of {R : RW} {P : PC} (h2 : facesS R P = true) (h3 : facesL R P = true) : facesA R P = true := by
  unfold facesS facesSK at h2
  unfold facesL facesLK at h3
  unfold facesA facesAK
  exact edgesK_and h2 h3

theorem pieceG_of {g : Nat} {R : RW} {t : List Nat} {P : PC} (h1 : condsG g R t P = true) (h2 : pairsP R P = true) (e : facesA R P = true) :
    pieceG g R t P = true := by
  unfold facesA facesAK edgesK at e
  unfold condsG condsK at h1
  unfold pieceG pieceGK
  have a := bandE h1
  have b := bandE a.2
  exact bandI a.1 (bandI b.1 (bandI b.2 (bandI h2 e)))

theorem pieceB_of {R : RW} {t : List Nat} {P : PC} (h1 : condsB R t P = true) (h2 : pairsP R P = true) (e : facesA R P = true) :
    pieceB R t P = true := by
  unfold facesA facesAK edgesK at e
  unfold condsB condsK at h1
  unfold pieceB pieceK
  have a := bandE h1
  have b := bandE a.2
  exact bandI a.1 (bandI b.1 (bandI b.2 (bandI h2 e)))
end T25.One
