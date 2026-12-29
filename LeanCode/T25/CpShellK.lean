module

public import T25.CpLinK

/-! The end of a comparison on a shell (`Init` only): the force and the energy of the table, the constants of the pairs, the final inequality of the numbers. -/

@[expose] public section
namespace T25.Start
open CAP T25.Ref.Cert

/-- The numbers of a shell: `m` the lengths of the table (slots of 36 bits), `c`, `q` its rounded points and the number of its power, `dn` the rounding of the points,
`F` the bound of the force and `e` that of its error (unit `2 ^ (-75)`), `E` the bound of twice the energy (unit `2 ^ (-40)`), `C` that of the sum of the constants. -/
structure Sh where
  m : Nat
  c : Nat
  q : Nat
  dn : Nat
  F : Nat
  e : Nat
  E : Nat
  C : Nat

/-- The number `q'` of a copy `C` of a table at distance at most `1 / 2`, for configurations at distance at most `1 / √2`: `rt`, `rs` are the radii of the two tables
(unit `10 ^ (-5)`), `c`, `q`, `d` the rounded table, the number of its power and the error of `c`, `e` the error of `C`. -/
noncomputable def nearS (rt rs c C q d e q' : Nat) : Bool :=
  and (and (and (Nat.ble d 67108864) (Nat.ble e 67108864)) (Nat.ble (cpW c C) 274877906944))
    (Nat.ble (Nat.add (Nat.mul (Nat.mul rt rt) 1099511627776) (Nat.add (Nat.mul 1600000000000 (Nat.add d e)) (Nat.mul q' 10000000000)))
      (Nat.add (Nat.mul q 10000000000) (Nat.mul (Nat.mul rs rs) 1099511627776)))

/-- The sum of the constants of all pairs. -/
noncomputable def conS (D : Dat) (K : Nat) : Nat := sm (fun i => sm (fun j => cond (Nat.blt i j) (slot 34 K (cls D i j)) 0) 25) 25

/-- The final inequality, over `2 ^ 95 * 10 ^ 9`. -/
noncomputable def finS (s : Sh) (l : Lin) (g la : Nat) : Bool :=
  Nat.blt (Nat.add (Nat.add (Nat.mul (wiH l.W) 36028797018963968000000000) (Nat.mul s.C 2305843009213693952000000000))
      (Nat.add (Nat.mul (Nat.mul (Nat.mul (Nat.add 100 g) (Nat.add s.F (Nat.mul 5 s.e))) l.R) 10000000)
        (Nat.mul (Nat.add 100 (Nat.mul 2 g)) 96584184980498881362665049953931362304)))
    (Nat.add (Nat.add (Nat.mul (Nat.mul la l.a) 36028797018963968000000000) (Nat.mul (Nat.mul (Nat.mul l.T l.a) l.b) 34359738368000000000))
      (Nat.mul (Nat.mul (Nat.add 100 (Nat.mul 2 g)) s.E) 180143985094819840000000))

/-- **The test of a shell.** -/
noncomputable def shellK (D : Dat) (X : Xt) (K g la : Nat) (s : Sh) (l : Lin) : Bool :=
  and (and (and (al (fun i => al (pairOk D.x s.m i) 25) 25) (al (fun i => Nat.ble (er s.m i) s.e) 25))
      (and (Nat.ble s.E (en s.m)) (Nat.ble (ssq (fun r => hr D.x s.m (Nat.div r 3) (Nat.mod r 3)) 75) (Nat.mul s.F s.F))))
    (and (and (Nat.ble (ssq (dl D.x s.c) 75) (Nat.mul s.dn s.dn)) (Nat.ble s.dn 262139))
      (and (and (decide (D.la = Int.ofNat (Nat.add la 1100))) (decide (D.W.kap = 0)))
        (and (Nat.ble (conS D K) s.C) (and (linX X s.c s.q l) (finS s l g la)))))
end T25.Start
