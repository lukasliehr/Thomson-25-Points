module

public import T25.CpShellK

/-! The number of a copy at distance at most `3 / 4` (`nearS`: at most `1 / 2`). `Init` only. -/

@[expose] public section
namespace T25.Start
open CAP T25.Ref.Cert

/-- As `nearS`, for a copy at distance at most `3 / 4`: the rounding error has the factor `25 / 8` instead of `5 / 2`. -/
noncomputable def nearL (rt rs c C q d e q' : Nat) : Bool :=
  and (and (and (Nat.ble d 67108864) (Nat.ble e 67108864)) (Nat.ble (cpW c C) 618475290624))
    (Nat.ble (Nat.add (Nat.mul (Nat.mul rt rt) 1099511627776) (Nat.add (Nat.mul 2000000000000 (Nat.add d e)) (Nat.mul q' 10000000000)))
      (Nat.add (Nat.mul q 10000000000) (Nat.mul (Nat.mul rs rs) 1099511627776)))
end T25.Start
