import T25.LaneStep
import T25.LaneE5
import T25.LaneF1
import T25.GenStep
/-! What the words of one lane mean: `Fit` says that a state is a part of the triangulation `T` under the names `φ` of its labels `1 .. n`;
`Cho` says that `a → b` is an open dart and that the only choice in `x` is its third vertex. `w` = the words of ONE lane (`vw s l`). -/
namespace T25.Lane
open T25.Hull27 T25.Hull27.Atlas Finset

/-- the dart x → y is closed: the face on its left is there -/
def cov (w : PL) (x y : Nat) : Prop := (1 ≤ x ∧ x ≤ 25) ∧ (w.q x).testBit y = true
instance (w : PL) (x y : Nat) : Decidable (cov w x y) := by unfold cov; infer_instance
/-- the dart x → y is open: only the face on its right is there -/
def opn (w : PL) (x y : Nat) : Prop := cov w y x ∧ ¬cov w x y
instance (w : PL) (x y : Nat) : Decidable (opn w x y) := by unfold opn; infer_instance
def Lb (n x : Nat) : Prop := 1 ≤ x ∧ x ≤ n
instance (n x : Nat) : Decidable (Lb n x) := by unfold Lb; infer_instance
/-- known neighbours -/
def nbd (w : PL) (n x : Nat) : Finset Nat := (Icc 1 n).filter fun y => cov w x y ∨ cov w y x
/-- number of known neighbours, as stored -/
def knw (w : PL) (x : Nat) : Nat := 4 * (w.k2.testBit x).toNat + 2 * (w.k1.testBit x).toNat + (w.k0.testBit x).toNat

/-- `s j` = slack of the vertices for the table `j` (0 weighted, 1, 2 plain), `bud j` = budget. -/
structure Fit (T : Atlas) (s : ℕ → Label → ℕ) (bud : ℕ → ℕ) (φ : ℕ → Label) (n : ℕ) (w : PL) : Prop where
  n8 : 8 ≤ n
  n25 : n ≤ 25
  /-- labels in use: bits 1 .. n -/
  u : w.u = 2 ^ (n + 1) - 2
  inj : ∀ x y, Lb n x → Lb n y → φ x = φ y → x = y
  dom : ∀ x y, cov w x y → Lb n x ∧ Lb n y
  /-- columns -/
  tr : ∀ x y, Lb 25 y → ((w.t y).testBit x = true ↔ cov w x y)
  edge : ∀ x y, cov w x y → T.edge (φ x) (φ y)
  /-- the face on the left of a closed dart: x → y → z → x -/
  face : ∀ x y, cov w x y → ∃ z, cov w y z ∧ cov w z x ∧ T.turn (φ x) (φ y) = φ z
  touch : ∀ x, Lb n x → ∃ y, cov w y x
  o1 : ∀ x, w.o1.testBit x = true ↔ ∃ y, opn w x y
  o2 : ∀ x, w.o2.testBit x = true ↔ ∃ y z, y ≠ z ∧ opn w x y ∧ opn w x z
  /-- never three open darts at a vertex -/
  o3 : ∀ x y z t, opn w x y → opn w x z → opn w x t → y = z ∨ y = t ∨ z = t
  /-- known degrees, 7 also for the one vertex of degree 8 -/
  l2 : ∀ x, w.l2.testBit x = true → Lb n x ∧ Gen.deg T (φ x) = 4 + letr w.l1 w.l0 x
  l1 : ∀ x, w.l1.testBit x = true → w.l2.testBit x = true
  l0 : ∀ x, w.l0.testBit x = true → w.l2.testBit x = true
  /-- number of the known neighbours (3 bits); not used for the root, that may have degree 8 -/
  kn : ∀ x, Lb n x → x ≠ 1 → knw w x = (nbd w n x).card
  kz : ∀ x, ¬Lb n x → knw w x = 0
  qq : ∀ h, h < 4 → w.qq / 2 ^ (8 * h) % 256 + ((Icc 1 n).filter fun x => w.l2.testBit x = true ∧ letr w.l1 w.l0 x = h).card = Gen.num T (4 + h)
  qt : w.qq < 2 ^ 32
  /-- stars without price are closed -/
  p : ∀ x, w.p.testBit x = true → Lb n x ∧ w.o1.testBit x = false
  /-- budgets, in units of two, 15 bits -/
  bf : w.b0 % 2 ^ 16 < 2 ^ 15 ∧ w.b0 / 2 ^ 16 < 2 ^ 15 ∧ w.b1 < 2 ^ 15
  bs : ∀ j, j < 3 → bud j ≤ 2 * (if j = 0 then w.b0 % 2 ^ 16 else if j = 1 then w.b0 / 2 ^ 16 else w.b1) + 1 +
    ∑ x ∈ (Icc 1 n).filter (fun x => w.o1.testBit x = false ∧ w.p.testBit x = false), s j (φ x)
  /-- the root: label 1, closed and never priced again; the labels 2 .. 8 are its neighbours -/
  r1 : w.p.testBit 1 = false
  ro : w.o1.testBit 1 = false
  r8 : ∀ x, 2 ≤ x → x ≤ 8 → T.edge (φ x) (φ 1)
  l21 : w.l2.testBit 1 = true

/-- the open dart `a → b`, the neighbours of its ends, and the one choice `c`: the third vertex, an old label or the new label `n + 1` -/
structure Cho (T : Atlas) (φ : ℕ → Label) (n : ℕ) (w : PL) (a b c : ℕ) : Prop where
  wa : w.a = 2 ^ a
  wb : w.b = 2 ^ b
  wx : w.x = 2 ^ c
  op : opn w a b
  na : ∀ y, w.na.testBit y = true ↔ y ∈ nbd w n a
  nb : ∀ y, w.nb.testBit y = true ↔ y ∈ nbd w n b
  c25 : c ≤ 25
  third : (Lb n c ∧ φ c = T.turn (φ a) (φ b)) ∨ (c = n + 1 ∧ ∀ x, Lb n x → φ x ≠ T.turn (φ a) (φ b))
  /-- the new edges give no third open dart -/
  o3 : w.o2.testBit c = true → c ∈ nbd w n a ∨ c ∈ nbd w n b

/-- the property of a lane for `Has`; `v0` = the root -/
def Liv (T : Atlas) (s : ℕ → Label → ℕ) (bud : ℕ → ℕ) (v0 : Label) (w : PL) : Prop := ∃ φ n, φ 1 = v0 ∧ Fit T s bud φ n w ∧ (w.x = 0 ∨ ∃ a b c, Cho T φ n w a b c)

/-- between `settle` and `out`: a dead lane still holds words, but no label, no open dart, no choice -/
structure Wk (k : Nat) (s : PL) : Prop where
  ok : s.All (Ok k)
  lo : s.All Lo
  de : ∀ l, ln s.u l = 0 → ln s.o1 l = 0 ∧ ln s.x l = 0
end T25.Lane
