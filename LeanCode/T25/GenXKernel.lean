module
public import T25.GenWKernel

/-! # A faster form of the search checker with four lanes

States, agendas and tables are those of `T25/GenWKernel.lean`; the third vertex, the general choice of a degree and the end of a branch are the
steps of `T25/GenKernel.lean`. New are the bank and the choice of a degree with one possibility: what they test in the state is written in two
dictionaries of the unit, `D` and `F`, and is compared with one mask. All values that depend on the dictionaries only are computed once per unit
(the kernel keeps them, the keys are small numbers). The loop runs through consecutive steps without storing the state.
A token has 13 bits, the lowest 3 bits are the operation: 0 third vertex, 1 all degrees of a vertex, 2 the degree of the entry `t / 8` of `F`,
3 end of a branch, 4 and 5 bank without comparison with the budgets, 6 and 7 bank with it; the star is the entry `t / 8 + 1024 (t mod 2)` of `D`.
Soundness: `T25/GenXRun.lean`. -/

@[expose] public noncomputable section
namespace T25.GenX
open T25.Gen T25.GenW
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight
local infixl:75 " <<' " => Nat.shiftLeft
local notation "sel(" b ", " t ", " e ")" => Bool.rec (motive := fun _ => Ag) e t b
local notation "seln(" b ", " t ", " e ")" => Bool.rec (motive := fun _ => Nat) e t b

/-! ## The dictionary of the stars

80 bits for a star, bytes: `v + st` (`st`: bit 0, 1: vertices of degree 4, 7 may be left), `8 h - 32`, `x₁ … x_h`, and `x₁` if the star
is closed, else 0. -/

def code (D t : Nat) : Nat := Nat.land (D >>' (80 *' ((t >>' 3) +' 1024 *' Nat.land t 1))) 0xffffffffffffffffffff
/-- code of the degree -/
def LR (D t : Nat) : Nat := 224 +' Nat.land (code D t >>' 8) 24
/-- One letter `x`, the next byte is `y`: 1 at bit `x`, `y` at bit `x + 8`, and `2 ^ (512 j + 256 - x)`, where `j` is the number of the letter
from the last one on, which has the number 1. -/
def rows4 (c d e f : Nat) : Nat := ((Nat.land c 0xf800 +' 1) <<' Nat.land c 248 +' 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>' Nat.land c 248) +' (((Nat.land d 0xf800 +' 1) <<' Nat.land d 248 +' 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>' Nat.land d 248) +' (((Nat.land e 0xf800 +' 1) <<' Nat.land e 248 +' 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>' Nat.land e 248) +' ((Nat.land f 0xf800 +' 1) <<' Nat.land f 248 +' 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>' Nat.land f 248)))
def rows5 (c d : Nat) : Nat := ((Nat.land c 0xf800 +' 1) <<' Nat.land c 248 +' 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>' Nat.land c 248) +' rows4 d (d >>' 8) (d >>' 16) (d >>' 24)
def rows6 (c d : Nat) : Nat := ((Nat.land c 0xf800 +' 1) <<' Nat.land c 248 +' 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>' Nat.land c 248) +' rows5 d (d >>' 8)
def rows7 (c d : Nat) : Nat := ((Nat.land c 0xf800 +' 1) <<' Nat.land c 248 +' 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>' Nat.land c 248) +' rows6 d (d >>' 8)
def rowsH (l c : Nat) : Nat := seln(Nat.ble 240 l, seln(Nat.beq l 240, rows6 c (c >>' 8), rows7 c (c >>' 8)), seln(Nat.beq l 232, rows5 c (c >>' 8), rows4 c (c >>' 8) (c >>' 16) (c >>' 24)))
def ROW (D t : Nat) : Nat := rowsH (LR D t) (code D t >>' 16)
def VR (D t : Nat) : Nat := Nat.land (code D t) 248
/-- the letters are different and not 0 if these bits of `ROW` are 0 -/
def SIX : Nat := 0x606060606060606060606060606060606060606060606060606060606060607
def Y31 : Nat := 0xf8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8f8
/-- the counters that must be 0 -/
def STs (q : Nat) : Nat := 255 *' ((1 -' Nat.land q 1) +' (1 -' q >>' 1) <<' 248)
/-- `f e`, where `e` is computed first -/
def forceN (e : Nat) (f : Nat → Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun n _ => f n) (e +' 1)
def ST (D t : Nat) : Nat := forceN (Nat.land (code D t) 3) STs
/-- mask and value for the row, the label and the mark of `v`, and the counters -/
def MR (D t : Nat) : Nat := (255 +' 255 <<' 7168) <<' VR D t +' (low <<' (32 *' VR D t) +' ST D t)
def NR (D t : Nat) : Nat := LR D t <<' VR D t +' (Nat.land (ROW D t >>' 8) Y31 <<' (32 *' VR D t) +' (ST D t +' Nat.land (ROW D t) SIX <<' 8192))
def CR (D t : Nat) : Nat := ROW D t >>' 512
def KR (D t : Nat) : Nat := 1 <<' (7168 +' VR D t)

/-! ## The number of a word

`digs`: the digits of the letters, times 8, in lanes of 512 bits; 0 for an unknown degree. Modulo `M5 = 2 ^ 512 - 5` a lane is a factor 5. -/

def M5 : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffb
def F24 : Nat := 0x180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000000000000000000000
def F32 : Nat := 0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000
def digs (a : Nat) : Nat := Nat.land a F24 +' Nat.land a F32 >>' 2
/-- 1, 513, 1025 for the root, a neighbour of the root, another vertex, and the place of degree and status in the table -/
def KQ (D t : Nat) : Nat :=
  seln(Nat.beq (VR D t) 8, 1, 1025 -' 512 *' Nat.land (ROW D t >>' 8) 1) +' (Nat.land (code D t >>' 11) 3 +' 4 *' Nat.land (code D t) 3)
def getQ (C : GenW.Cls) (q : Nat) : Nat :=
  (Bool.rec (motive := fun _ => Tr) (Bool.rec (motive := fun _ => Tr) C.t2 C.t1 (Nat.ble q 1023)) C.t0 (Nat.ble q 511)).get (Nat.land q 511)
/-- entry of the table; `i`: 8 times the number of the word -/
def entX (C : GenW.Cls) (D t i : Nat) : Nat :=
  Nat.land (Nat.rec (motive := fun _ => Nat) 0 (fun q _ => getQ C q) (KQ D t +' 16 *' Nat.div i 25000) >>' (16 *' Nat.mod i 25000)) M4

def popX (K : Nat → Nat → List Nat → Ag → Ag) (A : Ag) : Ag := Ag.rec (motive := fun _ => Ag) Ag.nil (fun w b hs r _ => K w b hs r) A
def bankB (K : Nat → Nat → List Nat → Ag → Ag) (c s w : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.beq (Nat.land (s +' c) H4) 0, K w s hs r, popX K r)
def bankX (C : GenW.Cls) (D : Nat) (K : Nat → Nat → List Nat → Ag → Ag) (t w b : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.beq (Nat.land w (MR D t)) (NR D t),
    (fun i => (fun s => sel(Nat.ble 6 (Nat.land t 7), bankB K C.c s (w +' KR D t) hs r, K (w +' KR D t) s hs r)) (b +' entX C D t i))
      (Nat.mod (digs (Nat.land w low *' CR D t)) M5 >>' 256),
    K w b hs r)

/-! ## A degree with one possibility

32 bits for an entry, bytes: `x`, the number of known neighbours and of free places as in the state, the new degree. The other degrees must be used up. -/

def cdF (F t : Nat) : Nat := Nat.land (F >>' (32 *' (t >>' 3))) 0xffffffff
def XF (F t : Nat) : Nat := Nat.land (cdF F t) 248
def DF (F t : Nat) : Nat := 192 +' Nat.land (cdF F t >>' 8) 63
def RF (F t : Nat) : Nat := Nat.land (cdF F t >>' 16) 255
def HF (F t : Nat) : Nat := 224 +' Nat.land (cdF F t >>' 24) 24
/-- the counter of the degree `l` if this degree is possible and not the new one -/
def oth (d h l p : Nat) : Nat := seln(Nat.ble d l, seln(Nat.beq h l, 0, 255 <<' p), 0)
def OF (F t : Nat) : Nat := oth (DF F t) (HF F t) 224 0 +' (oth (DF F t) (HF F t) 232 232 +' (oth (DF F t) (HF F t) 240 240 +' oth (DF F t) (HF F t) 248 248))
def MF (F t : Nat) : Nat := (255 +' (255 <<' 6656 +' 255 <<' 6912)) <<' XF F t +' OF F t
def NF (F t : Nat) : Nat := (DF F t <<' 6656 +' RF F t <<' 6912) <<' XF F t +' OF F t
def KF (F t : Nat) : Nat := HF F t <<' XF F t +' (1 <<' seln(Nat.beq (HF F t) 224, 0, HF F t) +' (255 +' DF F t -' (HF F t +' RF F t)) <<' (6912 +' XF F t))
def fixX (F : Nat) (K : Nat → Nat → List Nat → Ag → Ag) (t w b : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.beq (Nat.land w (MF F t)) (NF F t), K (w +' KF F t) b hs r, K w b hs r)

/-! ## The loop -/

def stepO (ok : Nat → Nat → Nat → List Nat → Bool) (t w b : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.ble (Nat.land t 7) 1, step1 t w b hs r, fin ok (Nat.land (t >>' 3) 1023) w b hs r)
def stepX (C : GenW.Cls) (D F : Nat) (ok : Nat → Nat → Nat → List Nat → Bool) (K : Nat → Nat → List Nat → Ag → Ag) (t w b : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.ble 4 (Nat.land t 7), bankX C D K t w b hs r, sel(Nat.beq (Nat.land t 7) 2, fixX F K t w b hs r, popX K (stepO ok t w b hs r)))
def goX (C : GenW.Cls) (D F : Nat) (ok : Nat → Nat → Nat → List Nat → Bool) (f : Nat) : Nat → Nat → Nat → List Nat → Ag → Ag :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List Nat → Ag → Ag) (fun _ w b hs r => Ag.cons w b hs r) (fun _ ih S w b hs r =>
    Nat.rec (motive := fun _ => Ag) Ag.nil (fun t _ => stepX C D F ok (ih (S >>' 13)) t w b hs r) (Nat.land S 8191 +' 1)) f
/-- `L`: the tokens, 200 in one number -/
def runsX (C : GenW.Cls) (D F : Nat) (ok : Nat → Nat → Nat → List Nat → Bool) (L : List Nat) : Ag → Ag :=
  List.rec (motive := fun _ => Ag → Ag) (fun A => A) (fun S _ ih A =>
    Ag.rec (motive := fun _ => Ag) Ag.nil (fun w b hs r _ => ih (goX C D F ok 200 S w b hs r)) A) L

end T25.GenX
