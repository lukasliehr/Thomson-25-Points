module
public meta import T25.LaneChainM
/-! The command `lane_chain` of `T25/LaneChainM.lean` with shorter parts: a module that imports this file gets the elaborator below, which cuts the search into parts of at most `short` (instead of `most`) iterations. The kernel keeps the numbers of one theorem in its memory, so the largest part decides how much memory a module needs: 1.15 GB instead of 1.75 GB, for about 5 percent more time. A test of the finished lanes counts 20 iterations and stays a part of its own.
Nothing here is trusted: every part is a theorem that the kernel checks. -/
@[expose] public meta section
namespace T25.Lane.Chain
open Lean Elab Command Meta
/-- most iterations of one part, counted with `St.cost` -/
def short : Nat := 18
/-- as `elabLaneChain`, with `short` in the place of `most` -/
@[command_elab laneChain] def elabLaneChainP : CommandElab := fun stx => do
  let ns ← getCurrNamespace; let nm := ns ++ stx[1].getId
  let want : Array Nat := stx[2][1].getSepArgs.map fun x => x.isNatLit?.getD 0
  let tm (t : Term) (ty : Option Expr) : CommandElabM Expr := liftTermElabM do let e ← Term.elabTermEnsuringType t ty; Term.synthesizeSyntheticMVarsNoPostponing; instantiateMVars e
  let I ← tm ⟨stx[3]⟩ none; let E ← tm ⟨stx[4]⟩ none; let C ← tm ⟨stx[5]⟩ (mkConst (L "Pol")); let S0 ← tm ⟨stx[6]⟩ (mkConst (L "Ck"))
  let t0 ← IO.monoMsNow
  let tk ← IO.mkRef 0; let te ← IO.mkRef 0; let mx ← IO.mkRef 0; let tc ← IO.mkRef 0
  let lks ← IO.mkRef (#[] : Array Lk); let cur ← IO.mkRef S0; let i ← IO.mkRef 0
  let tt := mkConst ``Bool.true; let bo := mkConst ``Bool; let refl := mkApp2 (mkConst ``Eq.refl [Level.one]) bo tt
  -- the statement of a test is taken from the constructor `Dd.tst`: with another form of it the kernel would compute the test a second time when the chain is put together
  let tstT := (← getConstInfo (L "Dd" |>.str "tst")).type
  let tstS (S : Expr) : Expr := (#[I, E, C, S].foldl (fun t a => t.bindingBody!.instantiate1 a) tstT).bindingDomain!
  let chk (r : IO.Ref Nat) (n : Name) (e : Expr) : CommandElabM Unit := do
    let t ← IO.monoMsNow; thm n (mkApp3 (mkConst ``Eq [Level.one]) bo e tt) refl; let d := (← IO.monoMsNow) - t; r.modify (· + d); mx.modify (max d)
  /- one entry: the theorem and the stored state -/
  let entry (r : Rec) : CommandElabM Unit := do
    let S ← cur.get; let j ← i.get
    match r with
    | .tst =>
      let g := nm.str s!"e{j}"
      let t ← IO.monoMsNow; thm g (tstS S) refl; let d := (← IO.monoMsNow) - t; te.modify (· + d); mx.modify (max d)
      lks.modify (·.push (.tst S g)); cur.set (mkApp (mkConst (L "Ck" |>.str "noF")) S)
    | .fin n =>
      let g := nm.str s!"r{j}"
      chk tk g (mkApp (mkConst (L "Rt" |>.str "good")) (mkApp6 (mkConst (L "Ck" |>.str "run")) I E C (mkConst (L "stop")) (nl n) S))
      lks.modify (·.push (.fin n S g))
    | .run n nw P Z A F ids w =>
      for (j, p) in nw do defn (nm.str s!"p{j}") (mkConst (L "FL")) p.get
      let Lp := ids.foldr (init := mkConst (L "Lp" |>.str "nil")) fun j r => mkApp2 (mkConst (L "Lp" |>.str "cons")) (mkConst (nm.str s!"p{j}")) r
      let s := nm.str s!"s{j+1}"
      defn s (mkConst (L "Ck")) (mkAppN (mkConst (L "Ck" |>.str "mk")) #[nl w[0]!, P.get, Z.get, A.get, F.get, Lp, nl w[1]!, nl w[2]!, nl w[3]!, nl w[4]!, nl w[5]!])
      let g := nm.str s!"r{j}"
      chk tk g (mkApp6 (mkConst (L "Ck" |>.str "link")) I E C (nl n) S (mkConst s))
      lks.modify (·.push (.run n S (mkConst s) g)); cur.set (mkConst s); i.set (j + 1)
  -- consecutive numbers are one stretch
  let want := want.foldl (init := (#[] : Array Nat)) fun a n => if n == 0 || a.isEmpty || a.back! == 0 then a.push n else a.set! (a.size - 1) (a.back! + n)
  if want.isEmpty then throwError "lane_chain: the list is empty"
  let env ← getEnv; let dg (n : Name) (m : Std.HashMap Name Fn) := match env.find? n with | some (.defnInfo v) => m.insert n (.dag v.value.getNumHeadLambdas v.value.getLambdaBody) | _ => m
  let c : Cx := { env, fns := dg (L "iu") fns0 }
  let .con _ _ xs := ev c [] S0 | throwError "lane_chain: the start state cannot be evaluated"
  let k := natV xs[0]!.get
  unless lpLen xs[5]!.get == 0 do throwError "lane_chain: a start state without waiting pools is expected"
  let mut s : St := { k, P := fields xs[1]!.get, Z := fields xs[2]!.get, A := fields xs[3]!.get, F := fields xs[4]!.get, L := [], w := (xs.extract 6 11).map fun t => natV t.get }
  let p ← match trace c I k ((2 ^ (32 * 2 ^ k) - 1) / 4294967295) with | .ok p => pure p | .error m => throwError "lane_chain: {m}"
  let c := { c with pg := p }; let lp := ev c [] (mkConst (L "loop")); let Cv := ev c [] C
  let pol := fields Cv; let mut known := 0; let mut left := 0; let mut done := false; let mut mg : Nat := 0
  for h : j in [0:want.size] do
    let n := want[j]; let last := j + 1 == want.size
    if n == 0 && !last then entry .tst; s := { s with F := Array.replicate nF 0, w := s.w.set! 3 0 }; continue
    let mut r := n
    while r > 0 do
      let t ← IO.monoMsNow; let mut s1 := s; let mut m := 0; let mut w := 0
      while m < r do
        let some s' := s1.tick c lp Cv | done := true; break
        let d := s1.cost pol; let e := if s'.nd == 0 then d + 200 else d
        if m > 0 && w + e > 10 * short then break
        s1 := s'; m := m + 1; w := w + e; if d > 10 then mg := mg + 1
      if done then
        unless last do throwError "lane_chain: the search is complete before the end of the list"
        left := m + 1
        -- the last step contains a test, too
        if m == 0 || w + 200 ≤ 10 * short then break
        left := 1
      if last && m == r && !done then throwError "lane_chain: the search is not complete at the end of the list"
      s := s1; r := if done then 0 else r - m
      let nw := (s.L.filter fun z => known ≤ z.1).reverse.toArray.map fun z => (z.1, Thunk.pure (packP k z.2))
      known := s.nid
      let e := Rec.run m nw (.pure (packP k s.P)) (.pure (packP k s.Z)) (.pure (packP k s.A)) (.pure (packG k s.F)) (s.L.map (·.1)).toArray (#[s.k] ++ s.w)
      tc.modify (· + ((← IO.monoMsNow) - t)); entry e
  unless done do throwError "lane_chain: the list ends with a test"
  entry (.fin left)
  logInfo m!"{nm}: states computed in {← tc.get} ms; one iteration = {p.code.size} operations in {p.r0.size} registers; {mg} iterations with a merge"
  let lks ← lks.get
  let mut h : Expr := default; let mut j := lks.size
  for l in lks.reverse do
    j := j - 1; let nj := if j == 0 then nm else nm.str s!"d{j}"
    let (S, v) := match l with
      | .fin n S g => (S, mkAppN (mkConst (L "Dd" |>.str "fin")) #[I, E, C, S, nl n, mkConst g])
      | .run n S S' g => (S, mkAppN (mkConst (L "Dd" |>.str "run")) #[I, E, C, S, S', nl n, mkConst g, h])
      | .tst S g => (S, mkAppN (mkConst (L "Dd" |>.str "tst")) #[I, E, C, S, mkConst g, h])
    thm nj (mkApp4 (mkConst (L "Dd")) I E C S) v; h := mkConst nj
  logInfo m!"{nm}: {lks.size} theorems, kernel: search {← tk.get} ms, test of finished hulls {← te.get} ms, longest {← mx.get} ms; all {(← IO.monoMsNow) - t0} ms"
end T25.Lane.Chain
