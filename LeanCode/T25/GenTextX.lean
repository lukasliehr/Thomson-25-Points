module

public meta import Lean.Elab.Command
public meta import T25.GenText

/-! # Compressed units of the faster search checker

`packedX "…"` in a file with units: records `X`, name, 2 bytes `per` (tokens in one number), 2 bytes `e`, `e` states of other units (2 + 2 bytes),
4 bytes `f`, 4 bytes `n`, `n` bytes: the number `D`, 4 bytes `m`, `m` bytes: the number `F`, 4 bytes `t`, `t` tokens of 2 bytes, `f` finished
states as in `packed` (`T25/GenText.lean`, only the kinds 1 and 2). It writes `s<name>`, `E<name>`, `D<name>`, `F<name>`. Not trusted. -/

public meta section
open Lean Elab Command
namespace T25.TextX
open T25.Text

partial def chunk (b : ByteArray) (p lo hi : Nat) : Nat :=
  if hi ≤ lo + 1 then (b.get! (p + 2 * lo)).toNat + 256 * (b.get! (p + 2 * lo + 1)).toNat else
    let m := (lo + hi) / 2
    chunk b p lo m ||| chunk b p m hi <<< (13 * (m - lo))

partial def records (b : ByteArray) (p : Nat) : CommandElabM Unit := do
  if p ≥ b.size then return
  unless (b.get! p).toNat == 88 do throwError "packedX: unknown record at byte {p}"
  let l := (b.get! (p + 1)).toNat
  let nm := String.fromUTF8! (b.extract (p + 2) (p + 2 + l))
  let q := p + 2 + l
  let ns ← getCurrNamespace
  let per := num b q (q + 2)
  let e := num b (q + 2) (q + 4)
  let mut E := #[]
  let mut r := q + 4
  for _ in [0:e] do
    let m := s!"{num b r (r + 2)}_{num b (r + 2) (r + 4)}"
    let c (x : String) := mkConst (ns ++ Name.mkSimple (x ++ m))
    E := E.push (mkApp3 (mkConst (endN ++ `st)) (c "w") (c "b") (c "h"))
    r := r + 4
  let f := num b r (r + 4)
  let n := num b (r + 4) (r + 8)
  declare natE ("D" ++ nm) (mkRawNatLit (num b (r + 8) (r + 8 + n)))
  r := r + 8 + n
  let m := num b r (r + 4)
  declare natE ("F" ++ nm) (mkRawNatLit (num b (r + 4) (r + 4 + m)))
  r := r + 4 + m
  let t := num b r (r + 4)
  r := r + 4
  let mut S := #[]
  for i in [0:(t + per - 1) / per] do S := S.push (chunk b r (per * i) (min t (per * i + per)))
  r := r + 2 * t
  for j in [0:f] do
    let (r', x) := finished b r j
    E := E.push x
    r := r'
  declare (mkApp (mkConst ``List [0]) natE) ("s" ++ nm) (natsE S)
  declare (mkApp (mkConst ``List [0]) (mkConst endN)) ("E" ++ nm) (listE (mkConst endN) E)
  records b r

syntax (name := packedXCmd) "packedX " str : command

@[command_elab packedXCmd] def elabPackedX : CommandElab := fun stx => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  records (inflate s.toUTF8 {} ByteArray.empty) 0

end T25.TextX
