module
public import T25.LaneDef
/-! Lanes for the pruned search over triangulations, part 2: the words of a pool and the moves between lanes and pools. Definitions only.
Pools: `P` works, `Z` supplies free lanes, `A` takes the open rest of a choice, `F` collects finished lanes. A free lane is zero in every word; a lane is in use iff its word `u` is not 0. -/
@[expose] public noncomputable section
namespace T25.Lane
set_option linter.unusedVariables false
/-- the words of a pool: rows (dart x to y closed), columns; vertices with an open dart, with two; degree known, its low bits; number of known neighbours; how many vertices of each degree are still to come; labels in use; closed stars without price; budgets; the open dart and its neighbour sets; the open choices for the third vertex -/
structure PL where
  q : Nat → Nat
  t : Nat → Nat
  o1 : Nat
  o2 : Nat
  l2 : Nat
  l1 : Nat
  l0 : Nat
  k2 : Nat
  k1 : Nat
  k0 : Nat
  qq : Nat
  u : Nat
  p : Nat
  b0 : Nat
  b1 : Nat
  a : Nat
  b : Nat
  na : Nat
  nb : Nat
  x : Nat
def PL.map (f : Nat → Nat) (s : PL) : PL := ⟨fun i => f (s.q i), fun i => f (s.t i), f s.o1, f s.o2, f s.l2, f s.l1, f s.l0, f s.k2, f s.k1, f s.k0, f s.qq, f s.u, f s.p, f s.b0, f s.b1, f s.a, f s.b, f s.na, f s.nb, f s.x⟩
def PL.map2 (f : Nat → Nat → Nat) (s r : PL) : PL := ⟨fun i => f (s.q i) (r.q i), fun i => f (s.t i) (r.t i), f s.o1 r.o1, f s.o2 r.o2, f s.l2 r.l2, f s.l1 r.l1, f s.l0 r.l0, f s.k2 r.k2, f s.k1 r.k1, f s.k0 r.k0, f s.qq r.qq, f s.u r.u, f s.p r.p, f s.b0 r.b0, f s.b1 r.b1, f s.a r.a, f s.b r.b, f s.na r.na, f s.nb r.nb, f s.x r.x⟩
/-- finished lanes: rows, degrees, unpriced stars, budgets, flag -/
structure FF where
  q : Nat → Nat
  l1 : Nat
  l0 : Nat
  p : Nat
  b0 : Nat
  b1 : Nat
  u : Nat

/-! ## moves; `sh` brings a word to its new lane, `hs` back -/
/-- a free lane of `A` takes a lane of `P` with two or more choices, without the lowest choice, which stays in `P` -/
def give (O : Nat) (sh hs : Nat → Nat) (P A : PL) : PL × PL :=
  (fun r => (fun tk => ({ P with x := Nat.xor P.x (Nat.land r (hs tk)) }, { A.map2 (fun X Y => Nat.lor X (Nat.land (sh Y) tk)) P with x := Nat.lor A.x (Nat.land (sh r) tk) }))
    (Nat.land (nt O (nz O A.u)) (sh (nz O r)))) (rst O P.x)
/-- a free lane of `P` takes a lane of `Z` with its lowest choice; the other choices stay in `Z`; without a second choice the lane of `Z` becomes free -/
def take (O : Nat) (sh hs : Nat → Nat) (P Z : PL) : PL × PL :=
  (fun r => (fun lo tk => (fun bk => (fun ng => ({ P.map2 (fun X Y => Nat.lor X (Nat.land (sh Y) tk)) Z with x := Nat.lor P.x (Nat.land (sh lo) tk) },
        { Z.map (fun X => Nat.land X ng) with x := Nat.xor Z.x (Nat.land lo bk) }))
      (nt O (dif bk (nz O r)))) (hs tk))
    (Nat.xor Z.x r) (Nat.land (nt O (nz O P.u)) (sh (nz O Z.u)))) (rst O Z.x)
/-- the lanes of `Z` go to the free lanes of `A` with the same number -/
def merge (O : Nat) (Z A : PL) : PL × PL :=
  (fun tk => (fun ng => (Z.map (fun X => Nat.land X ng), A.map2 (fun X Y => Nat.lor X (Nat.land Y tk)) Z)) (nt O tk)) (Nat.land (nt O (nz O A.u)) (nz O Z.u))
/-- the lanes `d` bits above go down to the free lanes among `LO` -/
def fold (O LO d : Nat) (s : PL) : PL :=
  (fun oc => (fun tk => (fun ng => s.map fun X => Nat.lor (Nat.land X ng) (Nat.land (Nat.shiftRight X d) tk)) (nt O (Nat.shiftLeft tk d)))
    (Nat.land (Nat.land (nt O oc) LO) (Nat.shiftRight oc d))) (nz O s.u)
/-- the lanes `lv` stay in `P` (the others are dead or gone), the lanes `tk` go to `F` -/
def out (O : Nat) (P : PL) (F : FF) (tk lv : Nat) : PL × FF :=
  (P.map (fun X => Nat.land X lv), ⟨fun i => Nat.lor (F.q i) (Nat.land (P.q i) tk), Nat.lor F.l1 (Nat.land P.l1 tk), Nat.lor F.l0 (Nat.land P.l0 tk), Nat.lor F.p (Nat.land P.p tk), Nat.lor F.b0 (Nat.land P.b0 tk), Nat.lor F.b1 (Nat.land P.b1 tk), Nat.lor F.u (Nat.land P.u tk)⟩)
/-- unit `j` of a division of the work: only the lanes `M` -/
def keep (M : Nat) (s : PL) : PL := s.map fun X => Nat.land X M
end T25.Lane
