module

public import T25.CpShellK
public import T25.CpLinPK

/-! The test of the additional polynomial of a shell whose comparison is used with leaves, with pairs of copies (`Init` only). -/

@[expose] public section
namespace T25.Start
open CAP T25.Ref.Cert

/-- The rounded points `s.c`, the constants of the pairs, the additional polynomial; `rn` is the radius of the start region (unit `10 ^ (-5)`). -/
noncomputable def shellPP (D : Dat) (X : Xt) (K rn : Nat) (s : Sh) (l : Lin) (P : List Pa) : Bool :=
  and (and (Nat.ble (ssq (dl D.x s.c) 75) (Nat.mul s.dn s.dn)) (Nat.ble s.dn 262139))
    (and (Nat.ble (conS D K) s.C) (and (linXP X s.c s.q l P)
      (and (Nat.ble (Nat.add (Nat.mul (Nat.add (wiH l.W) (paH P)) 1048576) (Nat.mul s.C 67108864)) (Nat.mul (Nat.mul l.T l.a) l.b))
        (Nat.ble (Nat.mul l.b 10000000000) (Nat.mul (Nat.mul rn rn) 1048576)))))
end T25.Start
