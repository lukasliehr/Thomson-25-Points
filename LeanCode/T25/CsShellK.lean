module

public import T25.CpShellK
public import T25.CsLinK

/-! The test of a shell or a whole ball whose comparison has a constant `-ln / 2 ^ 20` (`Init` only), with pairs and products of copies: the energy of the table pays for it. -/

@[expose] public section
namespace T25.Start
open CAP T25.Ref.Cert

/-- The final inequality, over `2 ^ 95 * 10 ^ 9`: the negative constant is paid at the outer radius. -/
noncomputable def finNS (s : Sh) (l : Lin) (P : List Pa) (x : Sx) (g ln : Nat) : Bool :=
  Nat.blt (Nat.add (Nat.add (Nat.mul (Nat.add (Nat.add (wiH l.W) (Nat.add (paH P) x.H)) (Nat.mul ln l.b)) 36028797018963968000000000) (Nat.mul s.C 2305843009213693952000000000))
      (Nat.add (Nat.mul (Nat.mul (Nat.mul (Nat.add 100 g) (Nat.add s.F (Nat.mul 5 s.e))) l.R) 10000000)
        (Nat.mul (Nat.add 100 (Nat.mul 2 g)) 96584184980498881362665049953931362304)))
    (Nat.add (Nat.mul (Nat.mul (Nat.mul l.T l.a) l.b) 34359738368000000000)
      (Nat.mul (Nat.mul (Nat.add 100 (Nat.mul 2 g)) s.E) 180143985094819840000000))

/-- **The test of a shell with pairs of copies.** -/
noncomputable def shellNS (D : Dat) (X : Xs) (K g ln : Nat) (s : Sh) (l : Lin) (P : List Pa) (Q : List Pq) (x : Sx) : Bool :=
  and (and (and (al (fun i => al (pairOk D.x s.m i) 25) 25) (al (fun i => Nat.ble (er s.m i) s.e) 25))
      (and (Nat.ble s.E (en s.m)) (Nat.ble (ssq (fun r => hr D.x s.m (Nat.div r 3) (Nat.mod r 3)) 75) (Nat.mul s.F s.F))))
    (and (and (Nat.ble (ssq (dl D.x s.c) 75) (Nat.mul s.dn s.dn)) (Nat.ble s.dn 262139))
      (and (and (decide (D.la = Int.sub 1100 (Int.ofNat ln))) (decide (D.W.kap = 0)))
        (and (Nat.ble (conS D K) s.C) (and (linXS X s.c s.q l P Q x) (finNS s l P x g ln)))))
/-- The rounded points `s.c`, the constants of the pairs, the additional polynomial; `rn` is the radius of the start region (unit `10 ^ (-5)`). -/
noncomputable def shellPS (D : Dat) (X : Xs) (K rn : Nat) (s : Sh) (l : Lin) (P : List Pa) (Q : List Pq) (x : Sx) : Bool :=
  and (and (Nat.ble (ssq (dl D.x s.c) 75) (Nat.mul s.dn s.dn)) (Nat.ble s.dn 262139))
    (and (Nat.ble (conS D K) s.C) (and (linXS X s.c s.q l P Q x)
      (and (Nat.ble (Nat.add (Nat.mul (Nat.add (wiH l.W) (Nat.add (paH P) x.H)) 1048576) (Nat.mul s.C 67108864)) (Nat.mul (Nat.mul l.T l.a) l.b))
        (Nat.ble (Nat.mul l.b 10000000000) (Nat.mul (Nat.mul rn rn) 1048576)))))
end T25.Start

