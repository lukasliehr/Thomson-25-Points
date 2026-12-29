module

public import T25.CpShellK

/-! The test of a shell or a whole ball whose comparison has a negative constant `-ln / 2 ^ 20` (`Init` only): the energy of the table pays for it. -/

@[expose] public section
namespace T25.Start
open CAP T25.Ref.Cert

/-- The final inequality, over `2 ^ 95 * 10 ^ 9`: the negative constant is paid at the outer radius. -/
noncomputable def finN (s : Sh) (l : Lin) (g ln : Nat) : Bool :=
  Nat.blt (Nat.add (Nat.add (Nat.mul (Nat.add (wiH l.W) (Nat.mul ln l.b)) 36028797018963968000000000) (Nat.mul s.C 2305843009213693952000000000))
      (Nat.add (Nat.mul (Nat.mul (Nat.mul (Nat.add 100 g) (Nat.add s.F (Nat.mul 5 s.e))) l.R) 10000000)
        (Nat.mul (Nat.add 100 (Nat.mul 2 g)) 96584184980498881362665049953931362304)))
    (Nat.add (Nat.mul (Nat.mul (Nat.mul l.T l.a) l.b) 34359738368000000000)
      (Nat.mul (Nat.mul (Nat.add 100 (Nat.mul 2 g)) s.E) 180143985094819840000000))

/-- **The test of a shell with a negative constant.** -/
noncomputable def shellN (D : Dat) (X : Xt) (K g ln : Nat) (s : Sh) (l : Lin) : Bool :=
  and (and (and (al (fun i => al (pairOk D.x s.m i) 25) 25) (al (fun i => Nat.ble (er s.m i) s.e) 25))
      (and (Nat.ble s.E (en s.m)) (Nat.ble (ssq (fun r => hr D.x s.m (Nat.div r 3) (Nat.mod r 3)) 75) (Nat.mul s.F s.F))))
    (and (and (Nat.ble (ssq (dl D.x s.c) 75) (Nat.mul s.dn s.dn)) (Nat.ble s.dn 262139))
      (and (and (decide (D.la = Int.sub 1100 (Int.ofNat ln))) (decide (D.W.kap = 0)))
        (and (Nat.ble (conS D K) s.C) (and (linX X s.c s.q l) (finN s l g ln)))))
end T25.Start
