module
public meta import Lean
/-! The command `lane_chain`: cuts a long search (the loop of `T25/LaneChainK.lean`) into short parts. It computes the states of the search between the parts, writes them into definitions, and adds one theorem per part, checked by the kernel: the loop leads from one stored state to the next. The last theorem puts the parts together.
Nothing here is trusted: a wrong state would only be a theorem that the kernel refuses. The list of numbers = iterations of the loop between the tests of the finished lanes, 0 = such a test, the last number = most iterations up to the end. A long stretch is cut into parts of at most `most` iterations, because the kernel keeps all numbers of a theorem in its memory until the theorem is checked (about 45 MB for one iteration). -/
@[expose] public meta section
namespace T25.Lane.Chain
open Lean Elab Command Meta
def nl (n : Nat) : Expr := mkRawNatLit n
def L (s : String) : Name := (`T25.Lane).str s
/-- a stored pool; its numbers are made when they are needed -/
abbrev Pool := Thunk Expr
/-- one entry of the file -/
inductive Rec where
  | run (n : Nat) (new : Array (Nat × Pool)) (P Z A F : Pool) (ids : Array Nat) (w : Array Nat)
  | tst
  | fin (n : Nat)
def decl (d : Declaration) : CommandElabM Unit := liftCoreM (Lean.addDecl d)
def defn (n : Name) (t v : Expr) : CommandElabM Unit := decl (.defnDecl { name := n, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe })
def thm (n : Name) (t v : Expr) : CommandElabM Unit := decl (.thmDecl { name := n, levelParams := [], type := t, value := v })
inductive Lk where
  | run (n : Nat) (S S' : Expr) (g : Name)
  | tst (S : Expr) (g : Name)
  | fin (n : Nat) (S : Expr) (g : Name)

/-! ## the stored states computed here: the definitions of the loop themselves are evaluated.
One iteration is a fixed sequence of operations with numbers; it is written down once (`trace`) from the term `I k O it P Z A F` and then carried out for every iteration.
Nothing is trusted: a wrong state would only be a theorem that the kernel refuses. -/
inductive Op where
  | add | sub | mul | div | mod | land | lor | xor | shl | shr
  deriving Inhabited, BEq
def Op.ap (o : Op) (x y : Nat) : Nat := match o with
  | .add => x + y | .sub => x - y | .mul => x * y | .div => x / y | .mod => x % y | .land => x &&& y | .lor => x ||| y | .xor => x ^^^ y | .shl => x <<< y | .shr => x >>> y
def Op.no : Op → UInt64
  | .add => 1 | .sub => 2 | .mul => 3 | .div => 4 | .mod => 5 | .land => 6 | .lor => 7 | .xor => 8 | .shl => 9 | .shr => 10
/-- functions that are not unfolded; `it` = one iteration, `cap` = the state is returned, `ze` = the number 0, `dag` = a function of `n` arguments whose body `b` has many equal parts: each part is evaluated once; `pl` = `FL.pl`, `row a` = its functions `q`, `t`: number `a + i` of a pool, 0 for `i = 0` and `i > 25` -/
inductive Fn where
  | op (o : Op) | beq | ble | pred | succ | frc | ctor (i np ar : Nat) | recr (r : RecursorVal) | it | cap | ze | dag (n : Nat) (b : Expr) | pl | row (a : Nat)
  deriving Inhabited
def Fn.ar : Fn → Nat
  | .op _ | .beq | .ble | .ze => 2 | .pred | .succ => 1 | .frc => 3 | .ctor _ _ a => a | .recr r => r.numParams + r.numMotives + r.numMinors + r.numIndices + 1 | .it => 7 | .cap => 14 | .dag n _ => n | .pl => 1 | .row _ => 2
inductive Val where
  | nat (n : Nat)
  /-- unknown number: number `i` of the state -/
  | inp (i : Nat)
  | sym (h : UInt64) (o : Op) (a b : Val)
  | lam (b : Expr) (g : List (Thunk Val))
  | con (i np : Nat) (xs : Array (Thunk Val))
  | pap (f : Fn) (xs : Array (Thunk Val))
  | irr
instance : Inhabited Val := ⟨.irr⟩
def Val.hs : Val → UInt64
  | .nat n => mixHash 77 (UInt64.ofNat (n % 18446744073709551557)) | .inp i => mixHash 78 (UInt64.ofNat i) | .sym h .. => h | _ => 0
structure Ins where
  o : Op
  a : Nat
  b : Nat
  d : Nat
  deriving Inhabited
/-- one iteration as a program: `r0` = registers with the constants, the state goes into the first `ni` registers -/
structure Prog where
  k : Nat := 0
  code : Array Ins := #[]
  r0 : Array Nat := #[]
  outs : Array Nat := #[]
  deriving Inhabited
structure Cx where
  env : Environment
  fns : Std.HashMap Name Fn
  pg : Prog := {}
def bin (o : Op) (x y : Val) : Val := match x, y with
  | .nat a, .nat b => .nat (o.ap a b)
  | .irr, _ | _, .irr => .irr
  | a, b => .sym (mixHash (mixHash o.no a.hs) b.hs) o a b
def bo (b : Bool) : Val := .con (if b then 1 else 0) 0 #[]
def natV (v : Val) : Nat := match v with | .nat n => n | _ => 0
partial def execI (cd : Array Ins) (i : Nat) (r : Array Nat) : Array Nat :=
  if i < cd.size then let c := cd[i]!; let v := c.o.ap r[c.a]! r[c.b]!; execI cd (i + 1) (r.set! c.d v) else r
def conN (xs : Array Nat) : Thunk Val := .pure (.con 0 0 (xs.map fun n => .pure (.nat n)))
def fields (v : Val) : Array Nat := match v with | .con _ _ xs => xs.map fun t => natV t.get | _ => #[]
/-- numbers in `FL`, `GL` -/
def nP : Nat := 68
def nF : Nat := 31
def isAr (c : Cx) (e : Expr) : Bool := match e.getAppFn with | .const n _ => (match c.fns[n]? with | some (.op _) => true | _ => false) | _ => false
mutual
partial def ev (c : Cx) (g : List (Thunk Val)) (e : Expr) : Val := match e with
  | .bvar i => (g.getD i (.pure .irr)).get
  | .lit (.natVal n) => .nat n
  | .lam _ _ b _ => .lam b g
  | .letE _ _ v b _ => ev c (th c g v :: g) b
  | .mdata _ e => ev c g e
  | .proj _ i x => match ev c g x with | .con _ np xs => (xs.getD (np + i) (.pure .irr)).get | _ => .irr
  | .const n _ => cst c n
  | .app f a => match f with
    | .lam _ _ b _ => ev c (th c g a :: g) b
    | _ => ap c (ev c g e.getAppFn) (e.getAppArgs.map (th c g))
  | _ => .irr
partial def th (c : Cx) (g : List (Thunk Val)) (e : Expr) : Thunk Val := match e with
  | .bvar i => g.getD i (.pure .irr)
  | .lit (.natVal n) => .pure (.nat n)
  | .lam _ _ b _ => .pure (.lam b g)
  | .app .. => if isAr c e then .pure (ev c g e) else .mk fun _ => ev c g e
  | _ => .mk fun _ => ev c g e
partial def ap (c : Cx) (f : Val) (xs : Array (Thunk Val)) : Val :=
  if xs.isEmpty then f else match f with
  | .lam b g => apL c b g xs 0
  | .pap f ys => let zs := ys ++ xs; let n := f.ar; if zs.size < n then .pap f zs else ap c (call c f (zs.extract 0 n)) (zs.extract n zs.size)
  | _ => .irr
partial def apL (c : Cx) (b : Expr) (g : List (Thunk Val)) (xs : Array (Thunk Val)) (i : Nat) : Val :=
  let g := xs[i]! :: g
  if i + 1 == xs.size then ev c g b else match b with
  | .lam _ _ b _ => apL c b g xs (i + 1)
  | _ => ap c (ev c g b) (xs.extract (i + 1) xs.size)
partial def cst (c : Cx) (n : Name) : Val := match c.fns[n]? with
  | some f => .pap f #[]
  | none => if n == ``Nat.zero then .nat 0 else match c.env.find? n with
    | some (.defnInfo v) => ev c [] v.value
    | some (.ctorInfo v) => if v.numParams + v.numFields == 0 then .con v.cidx 0 #[] else .pap (.ctor v.cidx v.numParams (v.numParams + v.numFields)) #[]
    | some (.recInfo v) => .pap (.recr v) #[]
    | _ => .irr
partial def dagE (c : Cx) (g : List (Thunk Val)) (b : Expr) : Val := Id.run do
  let mut m : Std.HashMap ExprStructEq Val := {}; let mut st := #[b]
  let get := fun (m : Std.HashMap ExprStructEq Val) (e : Expr) => if e.isApp then m[ExprStructEq.mk e]? else some (ev c g e)
  while !st.isEmpty do
    let e := st.back!
    if (get m e).isSome then st := st.pop; continue
    let as := e.getAppArgs; let no := as.filter fun a => (get m a).isNone
    if no.isEmpty then m := m.insert ⟨e⟩ (ap c (ev c g e.getAppFn) (as.map fun a => .pure ((get m a).getD .irr))); st := st.pop else st := st ++ no
  return (get m b).getD .irr
partial def call (c : Cx) (f : Fn) (xs : Array (Thunk Val)) : Val := match f with
  | .op o => bin o xs[0]!.get xs[1]!.get
  | .beq => match xs[0]!.get, xs[1]!.get with | .nat a, .nat b => bo (a == b) | _, _ => .irr
  | .ble => match xs[0]!.get, xs[1]!.get with | .nat a, .nat b => bo (a ≤ b) | _, _ => .irr
  | .pred => bin .sub xs[0]!.get (.nat 1)
  | .succ => bin .add xs[0]!.get (.nat 1)
  | .frc => let n := xs[1]!.get; ap c xs[2]!.get #[.pure n]
  | .ctor i np _ => .con i np xs
  | .recr r => match xs[xs.size - 1]!.get with
    | .nat 0 => xs[1]!.get
    | .nat n => let m : Thunk Val := .pure (.nat (n - 1)); ap c xs[2]!.get #[m, .mk fun _ => call c f (xs.set! 3 m)]
    | .con i np ys => match r.rules[i]? with
      | some u => ap c (ev c [] u.rhs) (xs.extract 0 (r.numParams + r.numMotives + r.numMinors) ++ ys.extract np ys.size)
      | none => .irr
    | _ => .irr
  | .ze => .nat 0
  | .pl => let ys := match xs[0]!.get with | .con _ _ ys => ys | _ => #[]; .con 0 0 (#[.pure (.pap (.row 0) xs), .pure (.pap (.row 25) xs)] ++ ys.extract 50 nP)
  | .row a => match xs[1]!.get with | .nat i => if i == 0 || i > 25 then .nat 0 else (match xs[0]!.get with | .con _ _ ys => (ys.getD (a + i - 1) (.pure .irr)).get | _ => .irr) | _ => .irr
  | .dag _ b => dagE c (xs.foldl (fun g x => x :: g) []) b
  | .cap => .con 99 0 xs
  | .it => Id.run do
    let p := c.pg; if natV xs[0]!.get != p.k then return .irr
    let s := #[natV xs[2]!.get] ++ fields xs[3]!.get ++ fields xs[4]!.get ++ fields xs[5]!.get ++ fields xs[6]!.get
    let mut r := p.r0; let mut i := 0
    for x in s do r := r.set! i x; i := i + 1
    r := execI p.code 0 r
    let o := p.outs.map fun j => r[j]!
    let a := 3 * nP + nF
    return .con 0 0 (#[conN (o.extract 0 nP), conN (o.extract nP (2 * nP)), conN (o.extract (2 * nP) (3 * nP)), conN (o.extract (3 * nP) a)] ++ (o.extract a o.size).map fun n => .pure (.nat n))
end
def fns0 : Std.HashMap Name Fn := .ofList [(``Nat.add, .op .add), (``Nat.sub, .op .sub), (``Nat.mul, .op .mul), (``Nat.div, .op .div), (``Nat.mod, .op .mod), (``Nat.land, .op .land), (``Nat.lor, .op .lor), (``Nat.xor, .op .xor), (``Nat.shiftLeft, .op .shl), (``Nat.shiftRight, .op .shr), (``Nat.beq, .beq), (``Nat.ble, .ble), (``Nat.pred, .pred), (``Nat.succ, .succ), (L "frc", .frc), (L "FL" |>.str "pl", .pl)]
def th0 (v : Val) : Thunk Val := .pure v
/-- the program of one iteration of width `2 ^ k` -/
def trace (c : Cx) (I : Expr) (k O : Nat) : Except String Prog := do
  let inp (a n : Nat) : Thunk Val := .pure (.con 0 0 ((Array.range n).map fun i => .pure (.inp (a + i))))
  let v := ap c (ev c [] I) #[th0 (.nat k), th0 (.nat O), th0 (.inp 0), inp 1 nP, inp (1 + nP) nP, inp (1 + 2 * nP) nP, inp (1 + 3 * nP) nF]
  let .con _ _ xs := v | throw "one iteration cannot be evaluated"
  let mut os : Array Val := #[]
  for i in [0:4] do
    let .con _ _ ys := xs[i]!.get | throw "one iteration: a pool is missing"
    os := os ++ ys.map (·.get)
  for i in [4:xs.size] do os := os.push xs[i]!.get
  unless os.size == 3 * nP + nF + 6 do throw "one iteration: wrong number of results"
  let ni := 1 + 3 * nP + nF
  -- the values in the order of the computation: inputs, constants, operations
  let mut ids : Std.HashMap UInt64 Nat := {}; let mut cs : Array (Nat × Nat) := #[]; let mut cd : Array (Op × Nat × Nat × Nat) := #[]; let mut n := ni
  let look := fun (ids : Std.HashMap UInt64 Nat) (v : Val) => match v with | .inp i => some i | v => ids[v.hs]?
  for o in os do
    let mut st := #[o]
    while !st.isEmpty do
      let v := st.back!
      if (look ids v).isSome then st := st.pop; continue
      match v with
      | .nat x => ids := ids.insert v.hs n; cs := cs.push (n, x); n := n + 1; st := st.pop
      | .sym h op a b => match look ids a, look ids b with
        | some i, some j => ids := ids.insert h n; cd := cd.push (op, i, j, n); n := n + 1; st := st.pop
        | none, some _ => st := st.push a
        | some _, none => st := st.push b
        | none, none => st := (st.push a).push b
      | _ => throw "one iteration: an operation is not known"
  -- registers: a register is free again after the last use of its value
  let mut last := Array.replicate n 0; let mut t := 0
  for (_, i, j, _) in cd do last := (last.set! i t).set! j t; t := t + 1
  for o in os do last := last.set! ((look ids o).getD 0) (cd.size + 1)
  for (i, _) in cs do last := last.set! i (cd.size + 1)
  let mut rg := Array.range n; let mut m := ni; let mut fr : Array Nat := #[]
  for (i, _) in cs do rg := rg.set! i m; m := m + 1
  let mut code : Array Ins := #[]; t := 0
  for (op, i, j, d) in cd do
    let a := rg[i]!; let b := rg[j]!
    if last[i]! == t then fr := fr.push a
    if i != j && last[j]! == t then fr := fr.push b
    let mut r := m
    if fr.isEmpty then m := m + 1 else r := fr.back!; fr := fr.pop
    rg := rg.set! d r; code := code.push ⟨op, a, b, r⟩; t := t + 1
  let mut r0 := Array.replicate m 0
  for (i, x) in cs do r0 := r0.set! rg[i]! x
  return { k, code, r0, outs := os.map fun o => rg[(look ids o).getD 0]! }
/-- a state: pools as lists of their numbers; the waiting pools with their numbers in the names, the last one first -/
structure St where
  k : Nat
  P : Array Nat
  Z : Array Nat
  A : Array Nat
  F : Array Nat
  L : List (Nat × Array Nat)
  w : Array Nat
  nid : Nat := 0
  /-- new nodes of the last iteration -/
  nd : Nat := 1
def lpV (L : List (Nat × Array Nat)) : Val := L.foldr (fun z r => .con 1 0 #[conN z.2, .pure r]) (.con 0 0 #[])
partial def lpLen (v : Val) : Nat := match v with | .con 1 _ xs => lpLen xs[1]!.get + 1 | _ => 0
/-- one step of the loop; `none`: the search is complete (or something could not be evaluated) -/
def St.tick (c : Cx) (lp C : Val) (s : St) : Option St :=
  let nt (i : Nat) : Thunk Val := th0 (.nat s.w[i]!)
  match ap c lp #[th0 (.pap .it #[]), th0 (.pap .ze #[]), th0 C, th0 (.pap .cap #[]), th0 (.nat 1), th0 (.nat s.k), conN s.P, conN s.Z, conN s.A, conN s.F, th0 (lpV s.L), nt 0, nt 1, nt 2, nt 3, nt 4, th0 (.nat 0), th0 (.nat 0), th0 (.nat 0)] with
  | .con 99 _ xs =>
    let l := xs[5]!.get; let n := lpLen l; let b := s.L.length
    let (L, nid) := if n < b then (s.L.tail, s.nid) else if n > b then (match l with | .con 1 _ ys => ((s.nid, fields ys[0]!.get) :: s.L, s.nid + 1) | _ => (s.L, s.nid)) else (s.L, s.nid)
    some { k := natV xs[0]!.get, P := fields xs[1]!.get, Z := fields xs[2]!.get, A := fields xs[3]!.get, F := fields xs[4]!.get, L, w := (xs.extract 6 11).map fun t => natV t.get, nid, nd := natV xs[11]!.get }
  | _ => none
/-- the numbers `r i .. r (j - 1)` of `B` bits as one number -/
partial def joinW (B : Nat) (r : Array Nat) (i j : Nat) : Nat :=
  if j ≤ i then 0 else if j == i + 1 then r[i]! else let m := (i + j) / 2; joinW B r i m ||| (joinW B r m j <<< (B * (m - i)))
/-- the rows `rows` of a pool, only the lanes in use (`u` = row with the used vertices), as one number; `unP`, `unG` of the library take it apart again -/
def pack (un ze : Name) (k u : Nat) (rows : Array Nat) (X : Array Nat) : Expr := Id.run do
  let O := (2 ^ (32 * 2 ^ k) - 1) / 4294967295
  let U := ((X[u]! + 2147483647 * O) >>> 31) &&& O
  if U == 0 then return mkConst ze
  let m := U % 4294967295; let mut D := ((U ^^^ O) * O) &&& (U * 4294967295); let mut ms : Array (Nat × Nat) := #[]
  for j in [0:k] do
    let s := 32 <<< j; let M := ((D >>> j) &&& O) * 4294967295
    if M != 0 then let Y := D &&& M; D := (D ^^^ Y) ||| (Y >>> s); ms := ms.push (s, M)
  let r := rows.map fun i => ms.foldl (fun x (s, M) => let Y := x &&& M; (x ^^^ Y) ||| (Y >>> s)) X[i]!
  return mkApp4 (mkConst un) (nl k) (nl m) (nl U) (nl (joinW (32 * m) r 0 r.size))
def packP (k : Nat) (X : Array Nat) : Expr := pack (L "unP") (L "FL" |>.str "zero") k 59 (Array.range 25 ++ (Array.range 18).map (· + 50)) X
def packG (k : Nat) (X : Array Nat) : Expr := pack (L "unG") (L "GL" |>.str "zero") k 30 (Array.range 27 ++ #[28, 29]) X
syntax laneSteps := " [" num,* "]"
/-- most iterations of one part, counted with `St.cost` -/
def most : Nat := 35
/-- the cost of the next step in tenths of an iteration: an iteration in which two pools are merged (if a pool is waiting and both are small, see `loop`) costs 1.3 times as much memory. `C` = the numbers of the policy: 4 = `ha`, 5 = `ls`; `w` = lanes in use of the pools `P`, `Z`, `A`, .. An iteration without a new node contains a test of the finished lanes (see `loop`) and counts 20 more, so a part has at most one such test. -/
def St.cost (C : Array Nat) (s : St) : Nat :=
  if !s.L.isEmpty && 16 * s.w[2]! ≤ C[4]! * 2 ^ s.k && 16 * s.w[1]! < C[5]! * 2 ^ s.k then 13 else 10
/-- `lane_chain b [119, 0, 3] (I) (E) (C) (S0)`: the theorem `b : Dd I E C S0` -/
syntax (name := laneChain) "lane_chain " ident laneSteps term:max term:max term:max term:max : command
@[command_elab laneChain] def elabLaneChain : CommandElab := fun stx => do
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
        if m > 0 && w + e > 10 * most then break
        s1 := s'; m := m + 1; w := w + e; if d > 10 then mg := mg + 1
      if done then
        unless last do throwError "lane_chain: the search is complete before the end of the list"
        left := m + 1
        -- the last step contains a test, too
        if m == 0 || w + 200 ≤ 10 * most then break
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
