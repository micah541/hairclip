import Lean

/-!
# REDUX T3: print a premise structure from the COMPILED statement

`#export_premise t` : `t` is `fun (S : …) (D : …) => P`, `P` a structure proposition.  For every field one line `@@field name expr`,
and for every project definition that occurs (directly or inside another one) one line `@@def name expr`.  Prefix syntax, fully
elaborated; nothing is computed except: projections of explicit records, definitions by pattern matching at literals,
`∀ k : Fin n` = the finite conjunction.  Definitions chosen by `Exists.choose` are `@@opaque`.  Primitives (Mathlib constants) and
the heads of all dropped instance arguments are listed (`@@prim`, `@@inst`), so that the reader can check them against a fixed list.
-/

open Lean Meta Elab Command

namespace CWFlow.Hairclip.Redux.Export

structure St where
  todo : Array Name := #[]
  seen : NameSet := {}
  inst : NameSet := {}
  prim : NameSet := {}
  opq : NameSet := {}
  n : Nat := 0

abbrev M := StateRefT St MetaM

def isMine (n : Name) : Bool := n.getRoot == `CWFlow

def usesChoice (v : Expr) : Bool :=
  (v.find? fun e => e.isConstOf ``Classical.choose || e.isConstOf ``Exists.choose || e.isConstOf ``Classical.choice).isSome

/-- compiled pattern matching or recursion: not printed as a definition, but unfolded at the literal arguments -/
def usesMatch (env : Environment) (n : Name) (v : Expr) : Bool :=
  env.contains (n ++ `_sunfold) || env.contains (Name.str n "_sunfold") ||
  (v.find? fun e => match e with
    | .const c _ => isMatcherCore env c || isCasesOnRecursor env c || isRecCore env c || isBRecOnRecursor env c
    | _ => false).isSome

def natLit? : Expr → Option Nat
  | .lit (.natVal k) => some k
  | e => if e.isAppOfArity ``OfNat.ofNat 3 then
      match e.appFn!.appArg! with
      | .lit (.natVal k) => some k
      | _ => none
    else none

/-- expose the constructor of an explicit record: definitions of the project are unfolded, nothing else is evaluated -/
partial def openRec (b : Expr) : MetaM Expr := do
  let b ← whnfCore b
  if (← projectCore? b 0).isSome then return b
  let .const c _ := b.getAppFn | return b
  unless isMine c do return b
  match ← unfoldDefinition? b with
  | some r => openRec r
  | none => return b

mutual

partial def args (f : Expr) (as : Array Expr) : M String := do
  let mut s := ""
  let mut ty ← inferType f
  for a in as do
    ty ← whnf ty
    let .forallE _ _ b bi := ty | throwError "args: {f}"
    if bi.isInstImplicit then
      for c in a.getUsedConstants do modify fun st => { st with inst := st.inst.insert c }
    else if ← isProof a then s := s ++ " _"
    else s := s ++ " " ++ (← ex a)
    ty := b.instantiate1 a
  return s

partial def bind (k : String) (nm : Name) (d b : Expr) (bi : BinderInfo) : M String := do
  let i := (← get).n
  modify fun st => { st with n := i + 1 }
  let v := s!"v{i}"
  let ds ← ex d
  withLocalDecl nm bi d fun x => do
    let x' := x.fvarId!
    withReader (fun c => { c with lctx := c.lctx.setUserName x' (Name.mkSimple v) }) do
      return s!"({k} {v} {ds} {← ex (b.instantiate1 x)})"

partial def ex (e0 : Expr) : M String := do
  let e := (← instantiateMVars e0).headBeta
  match e with
  | .mdata _ b => ex b
  | .lit (.natVal k) => return s!"(nat {k})"
  | .lit (.strVal _) => throwError "string"
  | .sort _ => return "Sort"
  | .bvar _ => throwError "bvar"
  | .mvar _ => throwError "mvar"
  | .fvar x => return toString (← x.getUserName)
  | .letE n t v b _ => do
    let i := (← get).n
    modify fun st => { st with n := i + 1 }
    let vs ← ex v
    let nm := s!"v{i}"
    withLocalDecl n .default t fun x => do
      let x' := x.fvarId!
      withReader (fun c => { c with lctx := c.lctx.setUserName x' (Name.mkSimple nm) }) do
        return s!"(let {nm} {vs} {← ex (b.instantiate1 x)})"
  | .lam n d b bi => bind "fun" n d b bi
  | .forallE n d b bi =>
    if d.isAppOfArity ``Fin 1 then
      if let some k := natLit? d.appArg! then
        let mut s := "(and"
        for i in [0:k] do
          let l ← mkNumeral d i
          s := s ++ " " ++ (← ex (b.instantiate1 l))
        return s ++ ")"
    -- `∀ m : ℕ, m ≤ K → B` : the finite conjunction
    if d.isConstOf ``Nat then
      if let .forallE _ h c _ := b then
        if h.isAppOfArity ``LE.le 4 && h.getAppArgs[2]! == .bvar 0 then
          if let some k := natLit? h.getAppArgs[3]! then
            let mut s := "(and"
            for i in [0:k+1] do
              s := s ++ " " ++ (← ex ((c.instantiate1 (mkConst ``True.intro)).instantiate1 (mkNatLit i)))
            return s ++ ")"
    if !b.hasLooseBVars && (← isProp d) then return s!"(imp {← ex d} {← ex b})"
    bind "all" n d b bi
  | .proj s i b =>
    match ← projectCore? (← openRec b) i with
    | some r => ex r
    | none => return s!"(proj {s} {i} {← ex b})"
  | .const .. | .app .. =>
    let f := e.getAppFn
    let as := e.getAppArgs
    let .const n _ := f | return s!"(@ {← ex f}{String.join (← as.toList.mapM fun a => return " " ++ (← ex a))})"
    let env ← getEnv
    -- numerals
    if n == ``OfNat.ofNat && as.size == 3 then
      if let some k := natLit? as[1]! then
        for c in as[2]!.getUsedConstants do modify fun st => { st with inst := st.inst.insert c }
        return s!"(num {← ex as[0]!} {k})"
    if n == ``OfScientific.ofScientific && as.size == 5 then
      if let (some m, some x) := (natLit? as[2]!, natLit? as[4]!) then
        for c in as[1]!.getUsedConstants do modify fun st => { st with inst := st.inst.insert c }
        return s!"(sci {← ex as[0]!} {m} {as[3]!.isConstOf ``Bool.true} {x})"
    -- projections of explicit records
    if let some pi ← getProjectionFnInfo? n then
      if !pi.fromClass && as.size > pi.numParams then
        let b := as[pi.numParams]!
        let h := b.getAppFn
        let blocked := match h with
          | .const c _ => match env.find? c with
            | some (.defnInfo d) => usesChoice d.value
            | _ => false
          | _ => false
        if !blocked && !h.isFVar then
          if let some r ← projectCore? (← openRec b) pi.i then
            return ← ex (mkAppN r (as.extract (pi.numParams + 1) as.size))
    if isMatcherCore env n || isCasesOnRecursor env n || isRecCore env n then
      let r ← withTransparency .instances (whnfCore e)
      let r ← if r == e then withTransparency .instances (whnf e) else pure r
      if r == e then throwError "stuck match: {e}"
      return ← ex r
    if isMine n then
      match env.find? n with
      | some (.defnInfo d) =>
        if usesChoice d.value then modify fun st => { st with opq := st.opq.insert n }
        else if usesMatch env n d.value then
          match ← unfoldDefinition? e with
          | some r => return ← ex r
          | none => throwError "stuck definition: {e}"
        else if !(← get).seen.contains n then
          modify fun st => { st with seen := st.seen.insert n, todo := st.todo.push n }
      | _ => modify fun st => { st with prim := st.prim.insert n }
    else modify fun st => { st with prim := st.prim.insert n }
    if as.isEmpty then return toString n
    return s!"({n}{← args f as})"

end

/-- fields of the proposition `P`; a field that is itself a project structure is opened; a field that cannot be printed gives `@@fail` -/
partial def fieldsP (pre : String) (P : Expr) : M (Array String) := do
  let env ← getEnv
  let leaf : M (Array String) := do
    let st ← get
    try return #[s!"@@field {pre} {← ex P}"]
    catch e =>
      set { st with n := (← get).n }
      return #[s!"@@fail {pre} {((← e.toMessageData.toString).replace "\n" " ").take 300}"]
  let .const s _ := P.getAppFn | return ← leaf
  unless isMine s && isStructure env s do
    return ← leaf
  let mut out := #[]
  for fl in getStructureFields env s do
    let some pj := getProjFnForField? env s fl | throwError "no projection"
    let ty ← withLocalDeclD `h P fun h => do instantiateMVars (← inferType (mkAppN (← mkConstWithLevelParams pj) (P.getAppArgs.push h)))
    out := out ++ (← fieldsP s!"{pre}.{fl}" ty)
  return out

def fields (t : Expr) : M (Array String) := do
  lambdaTelescope t fun xs P => do
    let P ← instantiateMVars P
    let .const s _ := P.getAppFn | throwError "not a structure"
    let mut hd := ""
    for x in xs do hd := hd ++ s!" ({← x.fvarId!.getUserName} {← ex (← inferType x)})"
    let pp ← ppExpr P
    let h := s!"@@premise {s}{hd} := {pp.pretty.replace "\n" " "}"
    let P' ← if isStructure (← getEnv) s then pure P else match ← unfoldDefinition? P with
      | some r => pure r
      | none => throwError "neither a structure nor a definition: {s}"
    return #[h] ++ (← fieldsP (toString s) P')

elab "#export_premise " t:term : command => do
  let t0 ← IO.monoMsNow
  let out ← liftTermElabM do
    let e ← Term.elabTerm t none
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let act : M (Array String) := do
      let mut out ← fields e
      let mut i := 0
      while i < (← get).todo.size do
        let n := (← get).todo[i]!
        let .defnInfo d ← getConstInfo n | throwError "{n}"
        let st ← get
        try out := out.push s!"@@def {n} {← ex d.value}"
        catch e =>
          set { st with n := (← get).n }
          out := out.push s!"@@fail {n} {((← e.toMessageData.toString).replace "\n" " ").take 300}"
        i := i + 1
      let st ← get
      for n in st.opq do out := out.push s!"@@opaque {n}"
      for n in st.prim do out := out.push s!"@@prim {n}"
      for n in st.inst do out := out.push s!"@@inst {n}"
      return out
    act.run' {}
  logInfo (String.intercalate "\n" (out.push s!"@@ms {(← IO.monoMsNow) - t0}").toList)

end CWFlow.Hairclip.Redux.Export
