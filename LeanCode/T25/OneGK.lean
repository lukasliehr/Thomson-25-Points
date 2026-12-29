import T25.OnePieceB

/-! # Kernel test of a piece near a list of tables

`pieceG g` is the test `pieceB` with a free bound `g` (unit `2^-28`) of the Gram distance to the table of the piece: a minimizer in the box of the piece has a
smaller distance. The table of the piece is a weighted mean of labelled tables of a library `TT`. `tabK` checks this, and that a distance below `g` from the
mean puts one of these tables below its own bound. Meaning: `T25/OneG.lean`, `T25/OneTab.lean`. -/
namespace T25.One.K
open T25.Face.K
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight

/-- As `valOK`, with the bound `g / 2^28`. -/
def valG (g m n e d K : Nat) : Bool :=
  Nat.ble (10000000000 *' (83200 *' 18014398509481984 +' 16 *' K) +' (62831853072 *' 17179869184 *' (25 *' m +' sumN (fun i => fld d i) 25) +'
    4876255206000 *' 18014398509481984)) (10000000000 *' ((e +' 16 *' (46 *' 9223372036854775808)) +' 6 *' (n *' g)))

/-- As `pieceK`, with the bound `g / 2^28`. -/
noncomputable def pieceGK (mX bX g : Nat) (R : RW) (t : List Nat) (P : PC) : Bool :=
  ((Nat.ble P.m P.p.lam && allN (fun i => stK (sta P.st i)) 69) && (fvOK (fvS P.p) r00 rowS && fvOK (fvL P.p) rl00 rowL)) &&
  (valG g P.m P.n P.e P.d (sumN (kk R P) 46) &&
  ((conOK P.n P.h t P.trs P.e && (Nat.beq (List.length P.Rs) 7 && degs P.n P.h t 1 P.Rs P.trs)) &&
  ((prs R P.h && opps P.p P.h P.st R.es 0) &&
  svK (fvS P.p) rowS fun VS => svK (fvL P.p) rowL fun VL => force (on1 61) fun o => force (Nat.pow 2 3904) fun w61 =>
    edsK mX bX o w61 VS VL P.h P.st P.x R.es 0 fun X =>
      fcs (uS P.st) w61 X P.d R.fs P.kS P.kS (fun l => allS P.p P.m rawS cfS c40 mX bX top40 l) &&
      fcs (uL P.st) w61 X P.d R.fs P.kM (kx P 0) fun l0 => fcs (uL P.st) w61 X P.d (List.map rt1 R.fs) (kx P 1) (kx P 2) fun l1 =>
        fcs (uL P.st) w61 X P.d (List.map rt2 R.fs) (kx P 3) (kx P 4) fun l2 =>
          allL' P.p P.m rawL cfL c40 c21 mX bX W0 rp61 top61 (l0 ++ (l1 ++ l2)))))

end T25.One.K

namespace T25.One
open K
noncomputable def pieceG (g : Nat) (R : RW) (t : List Nat) (P : PC) : Bool := pieceGK mX0 bX0 g R t P
end T25.One

namespace T25.Tab.K
open T25.Face.K T25.One.K
local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul

/-- A table: for every label the row of the products with all labels, fields of 32 bits, `2^14 (1 + t)`; `b` is the bound of the Gram distance, unit `2^-28`. -/
structure Tb where
  (r : List Nat)
  (b : Nat)
def t00 : Tb := ⟨[], 0⟩
/-- An active table of a piece: number, label map (label `i` of the hull is the label `field i` of the table, 5 bits), weight. -/
structure Tw where
  (k p n : Nat)

def lbl (p i : Nat) : Nat := Nat.mod (Nat.shiftRight p (5 *' i)) 32
/-- the label map is injective on 25 labels -/
def bits (p : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.lor (bits p n) (Nat.pow 2 (lbl p n))
def prmK (p : Nat) : Bool := Nat.beq (bits p 25) 33554431
/-- the entry `i j` of the table in the labels of the hull -/
def ent (TT : List Tb) (w : Tw) (i j : Nat) : Nat := fld (List.getD (List.getD TT w.k t00).r (lbl w.p i) 0) (lbl w.p j)
/-- `∑ n_w`, `∑ n_w b_w` -/
def sn : List Tw → Nat
  | [] => 0
  | w :: L => w.n +' sn L
def sb (TT : List Tb) : List Tw → Nat
  | [] => 0
  | w :: L => w.n *' (List.getD TT w.k t00).b +' sb TT L
def dfN (x y : Nat) : Nat := (x -' y) +' (y -' x)
def sqN (x : Nat) : Nat := x *' x
/-- one pair: `∑ n_w u_w` and `∑ n_w (u_w - m)^2` -/
def aE (TT : List Tb) (i j : Nat) : List Tw → Nat
  | [] => 0
  | w :: L => w.n *' ent TT w i j +' aE TT i j L
def vE (TT : List Tb) (m i j : Nat) : List Tw → Nat
  | [] => 0
  | w :: L => w.n *' sqN (dfN (ent TT w i j) m) +' vE TT m i j L
/-- the table `t` with the weight `N` against the list: `∑ (∑ n_w u_w - N t)^2` and `∑ ∑ n_w (u_w - t)^2` over the pairs -/
def rrK (TT : List Tb) (L : List Tw) (N : Nat) (t : List Nat) : Nat :=
  sumN (fun i => sumN (fun j => sqN (dfN (aE TT i j L) (N *' fld (List.getD t i 0) j))) i) 25
def vvK (TT : List Tb) (L : List Tw) (t : List Nat) : Nat := sumN (fun i => sumN (fun j => vE TT (fld (List.getD t i 0) j) i j L) i) 25
/-- A distance below `g` from `t` puts one of the tables of the list below its bound; `s` is a number at least the root of `g rrK`. -/
def tabK (TT : List Tb) (L : List Tw) (N : Nat) (t : List Nat) (g s : Nat) : Bool :=
  (Nat.beq (sn L) N && Nat.ble 1 N) && (List.all L (fun w => prmK w.p && Nat.blt w.k (List.length TT)) &&
    (Nat.ble (g *' rrK TT L N t) (s *' s) && Nat.ble ((N *' g +' 2 *' s) +' vvK TT L t) (sb TT L)))
/-- the rows of a table are symmetric (tested once for the list) -/
def symK (T : Tb) : Bool := allN (fun i => allN (fun j => Nat.beq (fld (List.getD T.r i 0) j) (fld (List.getD T.r j 0) i)) i) 25
end T25.Tab.K
