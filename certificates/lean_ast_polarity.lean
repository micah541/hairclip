import Lean
import CWFlow.Hairclip.Main.Statement

/-!
# Lean 4 AST Polarity & Literal Extractor for `CWFlow.Hairclip`

Standalone metaprogram runnable via:
  `lake env lean C:\agy\hairclip-main\certificates\lean_ast_polarity.lean`
from `C:\agy\hairclip-main\lean`.

Inspects the elaborated `Lean.Expr` ASTs in the `CWFlow.Hairclip` namespace:
1. Extracts exact rational literals and indexed/struct data definitions
   (`E02C`, `EIC`, `EICs`, `EICt`, `ModC`, `ModC0`, `ModC1`, `SAConsts`,
    `Cells.Cell`, `Cells.Tail`, `Cells.AlphaEq`, and scalar/vector `def`s).
2. Walks every `Prop`-valued `theorem`, `def : Prop`, and `structure ... : Prop`
   field in `CWFlow.Hairclip`, tracking AST polarity (`+1` covariant/weakening,
   `-1` contravariant/strengthening, `0` exact/non-monotone/unknown-sign) across:
   - `LE.le`, `LT.lt`, `GE.ge`, `GT.gt`, `Eq`, `Iff`, `Not`, `And`, `Or`, `Exists`
   - `Expr.forallE` (`A → B` vs `∀ x, P x`)
   - `Set.Icc`, `Set.Ioo`, `Set.Ico`, `Set.Ioc`, `Membership.mem`, `ModM.Mem`
   - `HAdd.hAdd`, `HSub.hSub`, `Neg.neg`, `HMul.hMul`, `HDiv.hDiv`, `Inv.inv`,
     `HPow.hPow`, `Real.sqrt`, `Real.exp`, `Real.log`, `Real.rpow`, `Abs.abs`
   - Local `let` bindings and helper definitions in `CWFlow.Hairclip`.

Set env var `CWFLOW_AST_OUT` to write JSON to a file; otherwise prints JSON to stdout.
-/

open Lean Meta

namespace CWFlow.Audit

inductive Pol where
  | pos   -- +1: increasing term weakens enclosing Prop
  | neg   -- -1: increasing term strengthens enclosing Prop
  | exact --  0: equality / non-monotone / unknown sign factor
  deriving BEq, Repr

def Pol.flip : Pol → Pol
  | .pos   => .neg
  | .neg   => .pos
  | .exact => .exact

def Pol.toInt : Pol → Int
  | .pos   => 1
  | .neg   => -1
  | .exact => 0

inductive Sign where
  | pos
  | nonneg
  | neg
  | nonpos
  | zero
  | unknown
  deriving BEq, Repr

def Sign.isNonneg : Sign → Bool
  | .pos | .nonneg | .zero => true
  | _ => false

def Sign.isNonpos : Sign → Bool
  | .neg | .nonpos | .zero => true
  | _ => false

def Sign.negate : Sign → Sign
  | .pos     => .neg
  | .nonneg  => .nonpos
  | .neg     => .pos
  | .nonpos  => .nonneg
  | .zero    => .zero
  | .unknown => .unknown

structure RatVal where
  num : Int
  den : Nat
  deriving BEq, Repr

def RatVal.norm (n : Int) (d : Int) : Option RatVal :=
  if d == 0 then none
  else
    let (n', d') := if d < 0 then (-n, (-d).toNat) else (n, d.toNat)
    let g := Nat.gcd n'.natAbs d'
    some { num := n' / Int.ofNat g, den := d' / g }

def RatVal.neg (r : RatVal) : RatVal :=
  { num := -r.num, den := r.den }

def RatVal.inv (r : RatVal) : Option RatVal :=
  RatVal.norm (Int.ofNat r.den) r.num

def RatVal.div (a b : RatVal) : Option RatVal :=
  RatVal.norm (a.num * Int.ofNat b.den) (Int.ofNat a.den * b.num)

def RatVal.sign (r : RatVal) : Sign :=
  if r.num > 0 then .pos
  else if r.num < 0 then .neg
  else .zero

def pow10 (e : Nat) : Nat := Nat.pow 10 e

partial def decodeNatLit? (e : Expr) : Option Nat :=
  let e := e.consumeMData
  match e with
  | .lit (.natVal n) => some n
  | _ =>
    e.withApp fun fn args =>
      match fn with
      | .const ``Nat.zero _ => some 0
      | .const ``Nat.succ _ =>
        if h : 0 < args.size then (decodeNatLit? args[0]).map (· + 1) else none
      | .const ``OfNat.ofNat _ =>
        if h : 1 < args.size then decodeNatLit? args[1] else none
      | _ => none

partial def decodeIntLit? (e : Expr) : Option Int :=
  let e := e.consumeMData
  if let some n := decodeNatLit? e then
    some (Int.ofNat n)
  else
    e.withApp fun fn args =>
      match fn with
      | .const ``Int.ofNat _ =>
        if h : 0 < args.size then (decodeNatLit? args[0]).map Int.ofNat else none
      | .const ``Int.negSucc _ =>
        if h : 0 < args.size then (decodeNatLit? args[0]).map (fun k => -Int.ofNat (k + 1)) else none
      | .const ``Neg.neg _ =>
        if h : 2 < args.size then (decodeIntLit? args[2]).map (-·) else none
      | _ => none

partial def decodeRatLit? (e : Expr) : Option RatVal :=
  let e := e.consumeMData
  if let some n := decodeNatLit? e then
    some { num := Int.ofNat n, den := 1 }
  else
    e.withApp fun fn args =>
      match fn with
      | .const ``OfScientific.ofScientific _ =>
        if h : 4 < args.size then
          match decodeNatLit? args[2], args[3].consumeMData, decodeNatLit? args[4] with
          | some m, .const bName _, some exp =>
            if bName == ``Bool.true then
              RatVal.norm (Int.ofNat m) (Int.ofNat (pow10 exp))
            else if bName == ``Bool.false then
              some { num := Int.ofNat (m * pow10 exp), den := 1 }
            else none
          | _, _, _ => none
        else none
      | .const ``Neg.neg _ =>
        if h : 2 < args.size then (decodeRatLit? args[2]).map RatVal.neg else none
      | .const ``Nat.cast _ =>
        if h : 2 < args.size then (decodeNatLit? args[2]).map fun n => { num := Int.ofNat n, den := 1 } else none
      | .const ``Int.cast _ =>
        if h : 2 < args.size then (decodeIntLit? args[2]).map fun z => { num := z, den := 1 } else none
      | .const ``Rat.cast _ =>
        if h : 2 < args.size then decodeRatLit? args[2] else none
      | .const ``Rat.divInt _ =>
        if h : 1 < args.size then
          match decodeIntLit? args[0], decodeIntLit? args[1] with
          | some n, some d => RatVal.norm n d
          | _, _ => none
        else none
      | .const ``mkRat _ =>
        if h : 1 < args.size then
          match decodeIntLit? args[0], decodeNatLit? args[1] with
          | some n, some d => RatVal.norm n (Int.ofNat d)
          | _, _ => none
        else none
      | .const ``Inv.inv _ =>
        if h : 2 < args.size then
          match decodeRatLit? args[2] with
          | some r => r.inv
          | none => none
        else none
      | .const ``HDiv.hDiv _ =>
        if h : 5 < args.size then
          match decodeRatLit? args[4], decodeRatLit? args[5] with
          | some a, some b => RatVal.div a b
          | _, _ => none
        else none
      | _ => none

/-- Known leaf data structures (matched by short name under `CWFlow.Hairclip.*`) whose field projections are tracked directly instead of unfolding. -/
def trackedDataStructSuffixes : List String :=
  [ "E02C", "EIC", "EICs", "EICt"
  , "ModC", "ModC0", "ModC1"
  , "SAConsts"
  , "Cell", "Tail", "AlphaEq"
  ]

def lastComponent (s : String) : String :=
  match s.splitOn "." |>.reverse with
  | h :: _ => h
  | [] => s

def isTrackedDataStruct (s : String) : Bool :=
  s.startsWith "CWFlow.Hairclip." && trackedDataStructSuffixes.contains (lastComponent s)

def trackedScalarOrTableSuffixes : List String :=
  [ "b2_lo_q", "b2_hi_q", "AGL"
  , "dRamp", "dCore", "dWram", "chiRamp", "XRamp", "N2sup", "Jm", "sm", "SAlit"
  , "alpha1", "DL", "betabar", "abar", "kappaJ", "peak", "c1W", "cU"
  , "chiC0", "chiC1", "eC", "yShift", "ws19", "sI1", "M1ver", "Ehdisp", "N2ref"
  , "ttLo", "ttHi", "tipLoS1", "tipHiS1"
  , "ac", "lamtRes", "an_Us", "tail"
  , "cell0", "cell1", "cell2", "cell3", "cell4"
  , "cell5", "cell6", "cell7", "cell8", "cell9"
  , "e02C", "eiC", "modC"
  ]

def isTrackedDef (n : Name) : Bool :=
  let s := n.toString
  s.startsWith "CWFlow.Hairclip." && trackedScalarOrTableSuffixes.contains (lastComponent s)

/-- Unwrap subobject coercions like `ModC.toModC0`, `EIC.toEICs` to get base object expression. -/
partial def unwrapSubobj (env : Environment) (e : Expr) : Expr :=
  let e := e.consumeMData
  e.withApp fun fn args =>
    match fn with
    | .const fnName _ =>
      if let some pInfo := env.getProjectionFnInfo? fnName then
        if h : pInfo.numParams < args.size then
          let sInfo? := getStructureInfo? env (fnName.getPrefix)
          match sInfo? with
          | some _ =>
            let fieldName := fnName.updatePrefix Name.anonymous
            if (isSubobjectField? env (fnName.getPrefix) fieldName).isSome then
              unwrapSubobj env args[pInfo.numParams]
            else e
          | none => e
        else e
      else e
    | _ => e

/-- Detect if `e` is a projection of a tracked data structure, returning `(structName, fieldName, baseObj, extraArgs)`. -/
def matchTrackedProj? (env : Environment) (e : Expr) :
    Option (String × String × Expr × Array Expr) :=
  let e := e.consumeMData
  match e with
  | .proj sName idx sExpr =>
    if isTrackedDataStruct sName.toString then
      match getStructureInfo? env sName with
      | some sInfo =>
        if h : idx < sInfo.fieldNames.size then
          let field := sInfo.fieldNames[idx]
          if (isSubobjectField? env sName field).isSome then none
          else some (sName.toString, field.toString, unwrapSubobj env sExpr, #[])
        else none
      | none => none
    else none
  | _ =>
    e.withApp fun fn args =>
      match fn with
      | .const fnName _ =>
        match env.getProjectionFnInfo? fnName with
        | some pInfo =>
          let sName := fnName.getPrefix
          if isTrackedDataStruct sName.toString then
            if h : pInfo.numParams < args.size then
              let field := fnName.updatePrefix Name.anonymous
              if (isSubobjectField? env sName field).isSome then none
              else
                let obj := unwrapSubobj env args[pInfo.numParams]
                let extra := args.extract (pInfo.numParams + 1) args.size
                some (sName.toString, field.toString, obj, extra)
            else none
          else none
        | none => none
      | _ => none

def describeObj (e : Expr) : MetaM String := do
  let e := e.consumeMData
  match e with
  | .const n _ => return n.toString
  | .fvar fv =>
    let decl ← fv.getDecl
    return s!"fvar:{decl.userName}"
  | _ =>
    return (← ppExpr e).pretty

def describeIdx (args : Array Expr) : MetaM (Option String) := do
  if h : 0 < args.size then
    if let some n := decodeNatLit? args[0] then
      return some (toString n)
    else
      return some (← describeObj args[0])
  else
    return none

/-- Non-negative analytic primitives that appear inside `Hairclip` formulas. -/
def nonnegHeadNames : List String :=
  [ "CWFlow.Hairclip.Step3.SA.EA"
  , "CWFlow.Hairclip.Step3.SA.XA"
  , "CWFlow.Hairclip.Step3.SA.VSq"
  , "CWFlow.Hairclip.Step3.SA.shellE"
  , "CWFlow.Hairclip.Step3.SA.outerL2"
  , "CWFlow.Hairclip.Step3.SA.coupOf"
  , "CWFlow.Hairclip.Step3.SA.ohOf"
  , "CWFlow.Hairclip.Step3.SA.S0core"
  , "CWFlow.Hairclip.Step3.SA.S1core"
  , "CWFlow.Hairclip.Step3.SA.rsup"
  , "CWFlow.Hairclip.Step3.SA.HOdat"
  , "Real.exp"
  , "Real.sqrt"
  , "Abs.abs"
  , "abs"
  ]

def posHeadNames : List String :=
  [ "CWFlow.Hairclip.Step3.SA.pExp"
  , "CWFlow.Hairclip.Step3.SA.alpha1"
  , "CWFlow.Hairclip.Step3.SA.cU"
  , "CWFlow.Hairclip.Step3.SA.ws19"
  , "CWFlow.Hairclip.Step3.SA.D1.TR.ws19"
  ]

partial def inferSign (e : Expr) (depth : Nat := 0) : MetaM Sign := do
  if depth > 12 then return .unknown
  let e := e.consumeMData
  if let some r := decodeRatLit? e then
    return r.sign
  -- Check local context assumptions like `0 < e` or `0 ≤ e`
  let lctx ← getLCtx
  let mut hypSign : Sign := .unknown
  for ldecl in lctx do
    if !ldecl.isImplementationDetail then
      let t := ldecl.type.consumeMData
      let fn := t.getAppFn
      let args := t.getAppArgs
      if fn.isConstOf ``LT.lt && args.size >= 4 then
        if args[2]!.consumeMData == e then
          if let some r := decodeRatLit? args[3]! then
            if r.num <= 0 then hypSign := .neg
        else if args[3]!.consumeMData == e then
          if let some r := decodeRatLit? args[2]! then
            if r.num >= 0 then hypSign := .pos
      else if fn.isConstOf ``LE.le && args.size >= 4 then
        if args[3]!.consumeMData == e then
          if let some r := decodeRatLit? args[2]! then
            if r.num > 0 then hypSign := .pos
            else if r.num == 0 && hypSign == .unknown then hypSign := .nonneg
        else if args[2]!.consumeMData == e then
          if let some r := decodeRatLit? args[3]! then
            if r.num < 0 then hypSign := .neg
            else if r.num == 0 && hypSign == .unknown then hypSign := .nonpos
  if hypSign != .unknown then return hypSign

  e.withApp fun fn args => do
    match fn with
    | .const fnName _ =>
      let sName := fnName.toString
      let short := lastComponent sName
      if sName == "Real.exp" then return .pos
      if nonnegHeadNames.contains sName ||
         ["EA", "XA", "VSq", "shellE", "outerL2", "coupOf", "ohOf", "S0core", "S1core", "rsup", "HOdat"].contains short then
        return .nonneg
      if posHeadNames.contains sName ||
         ["pExp", "alpha1", "cU", "ws19"].contains short then
        return .pos
      if fnName == ``Neg.neg && args.size >= 3 then
        return (← inferSign args[2]! (depth + 1)).negate
      if fnName == ``Inv.inv && args.size >= 3 then
        return ← inferSign args[2]! (depth + 1)
      if fnName == ``HAdd.hAdd && args.size >= 6 then
        let s1 ← inferSign args[4]! (depth + 1)
        let s2 ← inferSign args[5]! (depth + 1)
        if s1 == .pos && s2.isNonneg then return .pos
        if s2 == .pos && s1.isNonneg then return .pos
        if s1.isNonneg && s2.isNonneg then return .nonneg
        if s1.isNonpos && s2.isNonpos then return .nonpos
        return .unknown
      if fnName == ``HSub.hSub && args.size >= 6 then
        let s1 ← inferSign args[4]! (depth + 1)
        let s2 ← inferSign args[5]! (depth + 1)
        if s1.isNonneg && s2.isNonpos then
          return if s1 == .pos || s2 == .neg then .pos else .nonneg
        if s1.isNonpos && s2.isNonneg then
          return if s1 == .neg || s2 == .pos then .neg else .nonpos
        return .unknown
      if fnName == ``HMul.hMul && args.size >= 6 then
        let s1 ← inferSign args[4]! (depth + 1)
        let s2 ← inferSign args[5]! (depth + 1)
        if s1 == .zero || s2 == .zero then return .zero
        if s1 == .pos && s2 == .pos then return .pos
        if s1 == .neg && s2 == .neg then return .pos
        if (s1 == .pos && s2 == .neg) || (s1 == .neg && s2 == .pos) then return .neg
        if (s1.isNonneg && s2.isNonneg) || (s1.isNonpos && s2.isNonpos) then return .nonneg
        if (s1.isNonneg && s2.isNonpos) || (s1.isNonpos && s2.isNonneg) then return .nonpos
        return .unknown
      if fnName == ``HDiv.hDiv && args.size >= 6 then
        let s1 ← inferSign args[4]! (depth + 1)
        let s2 ← inferSign args[5]! (depth + 1)
        if s1 == .zero then return .zero
        if s1 == .pos && s2 == .pos then return .pos
        if s1 == .neg && s2 == .neg then return .pos
        if s1.isNonneg && s2.isNonneg then return .nonneg
        if s1.isNonpos && s2.isNonneg then return .nonpos
        return .unknown
      if fnName == ``HPow.hPow && args.size >= 6 then
        if let some k := decodeNatLit? args[5]! then
          if k == 0 then return .pos
          if k % 2 == 0 then
            let s1 ← inferSign args[4]! (depth + 1)
            return if s1 == .pos || s1 == .neg then .pos else .nonneg
          else
            return ← inferSign args[4]! (depth + 1)
        return .unknown
      if fnName == ``Finset.sum && args.size >= 5 then
        -- Check summand body polarity/sign safely with `lambdaTelescope`
        let sb ← lambdaTelescope args[4]! fun _ b => inferSign b (depth + 1)
        if sb.isNonneg then return .nonneg
        if sb.isNonpos then return .nonpos
        return .unknown
      -- Try unfolding concrete `CWFlow.Hairclip` scalars or projections on concrete defs (`e02C`, `eiC`, `modC`, `SAlit`)
      let env ← getEnv
      if let some (_, _, obj, _) := matchTrackedProj? env e then
        if obj.consumeMData.isConst then
          if let some unfolded ← Meta.unfoldDefinition? e then
            return ← inferSign unfolded (depth + 1)
      if sName.startsWith "CWFlow.Hairclip." then
        if let some unfolded ← Meta.unfoldDefinition? e then
          return ← inferSign unfolded (depth + 1)
      return .unknown
    | _ => return .unknown

def hasSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

/-- Decide whether to unfold a `CWFlow.Hairclip.*` or set-membership helper during Prop walking. -/
def shouldUnfoldDuringWalk (n : Name) : Bool :=
  let s := n.toString
  if isTrackedDef n then false
  else if s.startsWith "CWFlow.Hairclip." then
    !(nonnegHeadNames.contains s ||
      s.endsWith "gamma0Modes" || hasSubstr s "gamma0Modes_" ||
      s == "CWFlow.Hairclip.Step3.SA.damped" ||
      s == "CWFlow.Hairclip.Step3.SA.Window")
  else
    n == ``Set.Icc || n == ``Set.Ioo || n == ``Set.Ico || n == ``Set.Ioc ||
    n == ``Membership.mem || n == ``Set.Mem ||
    n == ``GE.ge || n == ``GT.gt || n == ``Ne || n == ``Iff

structure LitOcc where
  num : String
  den : String
  pol : Int
  ctx : String

structure RefOcc where
  kind       : String
  name       : String
  structName : String := ""
  fieldName  : String := ""
  obj        : String := ""
  idx        : Option String := none
  pol        : Int
  ctx        : String

structure WalkState where
  lits  : Array LitOcc := #[]
  refs  : Array RefOcc := #[]
  steps : Nat := 0

abbrev WalkM := StateRefT WalkState MetaM

def pushCtx (ctx : String) (seg : String) : String :=
  if ctx.isEmpty then seg else s!"{ctx}/{seg}"

partial def walkExpr (e : Expr) (pol : Pol) (ctx : String) (depth : Nat := 0) : WalkM Unit := do
  let st ← get
  if st.steps > 20000 || depth > 28 then return
  modify fun s => { s with steps := s.steps + 1 }
  let e := e.consumeMData
  let env ← getEnv

  -- 1. Check tracked struct field projection first (before literal/unfolding)
  if let some (sName, fName, obj, extra) := matchTrackedProj? env e then
    let objDesc ← describeObj obj
    let idxOpt ← describeIdx extra
    modify fun s => { s with
      refs := s.refs.push {
        kind := "struct_field"
        name := s!"{sName}.{fName}"
        structName := sName
        fieldName := fName
        obj := objDesc
        idx := idxOpt
        pol := pol.toInt
        ctx := ctx
      } }
    return

  -- 2. Check numeric literal
  if let some r := decodeRatLit? e then
    modify fun s => { s with
      lits := s.lits.push {
        num := toString r.num
        den := toString r.den
        pol := pol.toInt
        ctx := ctx
      } }
    return

  match e with
  | .letE _ _ val body _ =>
    walkExpr (body.instantiate1 val) pol ctx (depth + 1)

  | .forallE n dom body bi =>
    let domIsProp ← Meta.isProp dom
    if domIsProp then
      walkExpr dom pol.flip (pushCtx ctx "imp_dom") (depth + 1)
    else
      walkExpr dom .exact (pushCtx ctx s!"forall_type:{n}") (depth + 1)
    withLocalDecl n bi dom fun fvar =>
      walkExpr (body.instantiate1 fvar) pol (pushCtx ctx (if domIsProp then "imp_cod" else s!"∀{n}")) (depth + 1)

  | .lam n dom body bi =>
    withLocalDecl n bi dom fun fvar =>
      walkExpr (body.instantiate1 fvar) pol (pushCtx ctx s!"λ{n}") (depth + 1)

  | _ =>
    e.withApp fun fn args => do
      match fn with
      | .const fnName _ =>
        -- 3. Check tracked leaf/vector constant
        if isTrackedDef fnName then
          let idxOpt ← describeIdx args
          modify fun s => { s with
            refs := s.refs.push {
              kind := "const_ref"
              name := fnName.toString
              idx := idxOpt
              pol := pol.toInt
              ctx := ctx
            } }
          return

        -- 4. Logical connectives & relations
        if fnName == ``And && args.size >= 2 then
          walkExpr args[0]! pol (pushCtx ctx "andL") (depth + 1)
          walkExpr args[1]! pol (pushCtx ctx "andR") (depth + 1)
        else if fnName == ``Or && args.size >= 2 then
          walkExpr args[0]! pol (pushCtx ctx "orL") (depth + 1)
          walkExpr args[1]! pol (pushCtx ctx "orR") (depth + 1)
        else if fnName == ``Not && args.size >= 1 then
          walkExpr args[0]! pol.flip (pushCtx ctx "not") (depth + 1)
        else if fnName == ``Iff && args.size >= 2 then
          walkExpr args[0]! .exact (pushCtx ctx "iffL") (depth + 1)
          walkExpr args[1]! .exact (pushCtx ctx "iffR") (depth + 1)
        else if fnName == ``Exists && args.size >= 2 then
          walkExpr args[1]! pol (pushCtx ctx "exists") (depth + 1)
        else if fnName == ``Eq && args.size >= 3 then
          walkExpr args[1]! .exact (pushCtx ctx "eqL") (depth + 1)
          walkExpr args[2]! .exact (pushCtx ctx "eqR") (depth + 1)
        else if (fnName == ``LE.le || fnName == ``LT.lt) && args.size >= 4 then
          walkExpr args[2]! pol.flip (pushCtx ctx "leL") (depth + 1)
          walkExpr args[3]! pol (pushCtx ctx "leR") (depth + 1)
        else if (fnName == ``GE.ge || fnName == ``GT.gt) && args.size >= 4 then
          walkExpr args[2]! pol (pushCtx ctx "geL") (depth + 1)
          walkExpr args[3]! pol.flip (pushCtx ctx "geR") (depth + 1)

        -- 5. Algebraic / analytic operators
        else if fnName == ``Neg.neg && args.size >= 3 then
          walkExpr args[2]! pol.flip (pushCtx ctx "neg") (depth + 1)
        else if fnName == ``HAdd.hAdd && args.size >= 6 then
          walkExpr args[4]! pol (pushCtx ctx "addL") (depth + 1)
          walkExpr args[5]! pol (pushCtx ctx "addR") (depth + 1)
        else if fnName == ``HSub.hSub && args.size >= 6 then
          walkExpr args[4]! pol (pushCtx ctx "subL") (depth + 1)
          walkExpr args[5]! pol.flip (pushCtx ctx "subR") (depth + 1)
        else if fnName == ``HMul.hMul && args.size >= 6 then
          let sa ← inferSign args[4]!
          let sb ← inferSign args[5]!
          let pA := if sb.isNonneg then pol else if sb.isNonpos then pol.flip else .exact
          let pB := if sa.isNonneg then pol else if sa.isNonpos then pol.flip else .exact
          walkExpr args[4]! pA (pushCtx ctx s!"mulL({reprStr sb})") (depth + 1)
          walkExpr args[5]! pB (pushCtx ctx s!"mulR({reprStr sa})") (depth + 1)
        else if fnName == ``Inv.inv && args.size >= 3 then
          let sa ← inferSign args[2]!
          let pA := if sa == .pos || sa == .neg then pol.flip else .exact
          walkExpr args[2]! pA (pushCtx ctx s!"inv({reprStr sa})") (depth + 1)
        else if fnName == ``HDiv.hDiv && args.size >= 6 then
          let sa ← inferSign args[4]!
          let sb ← inferSign args[5]!
          let pA := if sb.isNonneg then pol else if sb.isNonpos then pol.flip else .exact
          let pB :=
            if sb == .pos then
              if sa.isNonneg then pol.flip else if sa.isNonpos then pol else .exact
            else if sb == .neg then
              if sa.isNonneg then pol else if sa.isNonpos then pol.flip else .exact
            else .exact
          walkExpr args[4]! pA (pushCtx ctx s!"divL({reprStr sb})") (depth + 1)
          walkExpr args[5]! pB (pushCtx ctx s!"divR({reprStr sa}/{reprStr sb})") (depth + 1)
        else if fnName == ``HPow.hPow && args.size >= 6 then
          let pA ←
            match decodeNatLit? args[5]! with
            | some k =>
              if k == 0 then pure .exact
              else if k % 2 == 1 then pure pol
              else
                let sa ← inferSign args[4]!
                if sa.isNonneg then pure pol
                else if sa.isNonpos then pure pol.flip
                else pure .exact
            | none => pure .exact
          walkExpr args[4]! pA (pushCtx ctx "powBase") (depth + 1)
          walkExpr args[5]! .exact (pushCtx ctx "powExp") (depth + 1)
        else if fnName.toString == "Real.rpow" && args.size >= 2 then
          let sa ← inferSign args[0]!
          let sb ← inferSign args[1]!
          let pA := if sa.isNonneg && sb.isNonneg then pol else .exact
          walkExpr args[0]! pA (pushCtx ctx "rpowBase") (depth + 1)
          walkExpr args[1]! .exact (pushCtx ctx "rpowExp") (depth + 1)
        else if fnName.toString == "Real.sqrt" && args.size >= 1 then
          walkExpr args[0]! pol (pushCtx ctx "sqrt") (depth + 1)
        else if fnName.toString == "Real.exp" && args.size >= 1 then
          walkExpr args[0]! pol (pushCtx ctx "exp") (depth + 1)
        else if fnName.toString == "Real.log" && args.size >= 1 then
          let sa ← inferSign args[0]!
          let pA := if sa == .pos then pol else .exact
          walkExpr args[0]! pA (pushCtx ctx s!"log({reprStr sa})") (depth + 1)
        else if (fnName.toString == "Abs.abs" || fnName.toString == "abs") && args.size >= 1 then
          let arg := args[args.size - 1]!
          let sa ← inferSign arg
          let pA := if sa.isNonneg then pol else if sa.isNonpos then pol.flip else .exact
          walkExpr arg pA (pushCtx ctx s!"abs({reprStr sa})") (depth + 1)
        else if (fnName.toString == "Min.min" || fnName.toString == "Max.max" ||
                 fnName.toString == "min" || fnName.toString == "max") && args.size >= 2 then
          walkExpr args[args.size - 2]! pol (pushCtx ctx "minmaxL") (depth + 1)
          walkExpr args[args.size - 1]! pol (pushCtx ctx "minmaxR") (depth + 1)
        else if fnName == ``ite && args.size >= 5 then
          walkExpr args[1]! .exact (pushCtx ctx "iteC") (depth + 1)
          walkExpr args[3]! pol (pushCtx ctx "iteT") (depth + 1)
          walkExpr args[4]! pol (pushCtx ctx "iteE") (depth + 1)
        else if fnName.toString == "CWFlow.Hairclip.Step3.SA.damped" && args.size >= 4 then
          -- `damped γ 𝔰 τ₁ τ = ∫ e^{-γ(τ-σ)} 𝔰`: decreasing in γ when 𝔰 ≥ 0
          walkExpr args[0]! pol.flip (pushCtx ctx "damped_gamma") (depth + 1)
          walkExpr args[1]! pol (pushCtx ctx "damped_s") (depth + 1)
        else if fnName == ``Finset.sum && args.size >= 5 then
          walkExpr args[4]! pol (pushCtx ctx "sum") (depth + 1)

        -- 6. Unfold local `CWFlow.Hairclip.*` predicates / combinators / `Set.Icc` / `Mem`
        else if shouldUnfoldDuringWalk fnName then
          match ← Meta.unfoldDefinition? e with
          | some unfolded =>
            if unfolded != e then
              walkExpr unfolded pol (pushCtx ctx s!"unfold:{fnName}") (depth + 1)
            else
              for i in [:args.size] do
                walkExpr args[i]! .exact (pushCtx ctx s!"arg{i}") (depth + 1)
          | none =>
            for i in [:args.size] do
              walkExpr args[i]! .exact (pushCtx ctx s!"arg{i}") (depth + 1)
        else
          -- Opaque / non-unfolded function (e.g. `EA`, `XA`, `VSq`, `Window`, `Real.*`): walk non-sort, non-proof args conservatively.
          for i in [:args.size] do
            let arg := args[i]!
            let argTy ← Meta.inferType arg
            if !argTy.isSort then
              let isPrf ← Meta.isProof arg
              if !isPrf then
                walkExpr arg .exact (pushCtx ctx s!"arg{i}") (depth + 1)
      | _ =>
        walkExpr fn .exact (pushCtx ctx "fn") (depth + 1)
        for i in [:args.size] do
          walkExpr args[i]! .exact (pushCtx ctx s!"app{i}") (depth + 1)

/-- Collect outer `∀` parameter type head names so Python distinguishes closed vs conditional theorems. -/
partial def outerParamHeads (e : Expr) : MetaM (List String) := do
  let e := e.consumeMData
  match e with
  | .forallE n dom body bi =>
    let domHead := dom.consumeMData.getAppFn
    let headStr := match domHead with | .const c _ => c.toString | _ => ""
    withLocalDecl n bi dom fun fvar => do
      let rest ← outerParamHeads (body.instantiate1 fvar)
      if headStr.isEmpty then return rest else return headStr :: rest
  | _ => return []

def returnsProp (e : Expr) : MetaM Bool :=
  forallTelescope e fun _ ret => return ret.consumeMData.isProp

def isRelevantDecl (n : Name) : Bool :=
  let s := n.toString
  let inHairclip := s.startsWith "CWFlow.Hairclip." || hasSubstr s ".CWFlow.Hairclip."
  inHairclip && !(hasSubstr s "._") && !(hasSubstr s ".match_") && !(hasSubstr s ".proof_") && !(hasSubstr s ".eq_")

structure DefExtract where
  entries : List (String × String × String) := []
  aliases : List (String × String) := []

def DefExtract.append (a b : DefExtract) : DefExtract :=
  { entries := a.entries ++ b.entries, aliases := a.aliases ++ b.aliases }

/-- Extract indexed numeric literals AND scalar/subdef alias edges from `![a, b, ...]`, structs, or `Fin n → ℝ`. -/
partial def extractIndexedOrScalar (e : Expr) (prefixPath : String) (depth : Nat := 0) :
    MetaM DefExtract := do
  if depth > 14 then return {}
  let e := e.consumeMData
  if let some r := decodeRatLit? e then
    return { entries := [(prefixPath, toString r.num, toString r.den)] }
  let env ← getEnv
  -- Check struct constructor (`{ field := val, ... }`)
  if let some ctorInfo := e.withApp fun fn _ =>
      match fn with
      | .const fnName _ =>
        match env.find? fnName with
        | some (.ctorInfo ci) => some ci
        | _ => none
      | _ => none then
    let sName := ctorInfo.induct
    if let some sInfo := getStructureInfo? env sName then
      let args := e.getAppArgs
      let mut out : DefExtract := {}
      for i in [:sInfo.fieldNames.size] do
        let argIdx := ctorInfo.numParams + i
        if h : argIdx < args.size then
          let fName := sInfo.fieldNames[i]!
          let subPath := if prefixPath.isEmpty then fName.toString else s!"{prefixPath}.{fName}"
          let sub ← extractIndexedOrScalar args[argIdx] subPath (depth + 1)
          out := out.append sub
      return out

  -- Check `Matrix.vecCons` / `List.cons`
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn with
  | .const fnName _ =>
    if fnName.toString == "Matrix.vecCons" && args.size >= 4 then
      let mut cur := e
      let mut idx := 0
      let mut out : DefExtract := {}
      while cur.getAppFn.isConst && cur.getAppFn.constName!.toString == "Matrix.vecCons" && cur.getAppArgs.size >= 4 do
        let cargs := cur.getAppArgs
        let hd := cargs[2]!
        let tl := cargs[3]!
        let sub ← extractIndexedOrScalar hd s!"{prefixPath}[{idx}]" (depth + 1)
        out := out.append sub
        cur := tl
        idx := idx + 1
      return out
    else if fnName == ``List.cons && args.size >= 3 then
      let mut cur := e
      let mut idx := 0
      let mut out : DefExtract := {}
      while cur.getAppFn.isConstOf ``List.cons && cur.getAppArgs.size >= 3 do
        let cargs := cur.getAppArgs
        let hd := cargs[1]!
        let tl := cargs[2]!
        let sub ← extractIndexedOrScalar hd s!"{prefixPath}[{idx}]" (depth + 1)
        out := out.append sub
        cur := tl
        idx := idx + 1
      return out
    else if isRelevantDecl fnName then
      let mut aliasHere : List (String × String) := []
      if args.isEmpty then
        aliasHere := [(prefixPath, fnName.toString)]
      if let some unfolded ← Meta.unfoldDefinition? e then
        if unfolded != e then
          let sub ← extractIndexedOrScalar unfolded prefixPath (depth + 1)
          return { entries := sub.entries, aliases := aliasHere ++ sub.aliases }
      return { aliases := aliasHere }
    return {}
  | _ =>
    match e with
    | .lam _ dom _ _ =>
      -- Try evaluating at `0, 1, 2` if domain is `Fin 2` or `Fin 3` or `Fin 4`
      let domFn := dom.consumeMData.getAppFn
      let domArgs := dom.consumeMData.getAppArgs
      if domFn == .const ``Fin [] && domArgs.size == 1 then
        if let some n := decodeNatLit? domArgs[0]! then
          if n > 0 && n <= 16 then
            let mut out : DefExtract := {}
            for k in [:n] do
              try
                let finK ← mkAppOptM ``OfNat.ofNat #[some dom, some (mkNatLit k), none]
                let appExpr := mkApp e finK
                let red ← Meta.whnfCore appExpr
                let sub ← extractIndexedOrScalar red s!"{prefixPath}[{k}]" (depth + 1)
                out := out.append sub
              catch _ => pure ()
            return out
      return {}
    | _ => return {}

def litToJson (l : LitOcc) : Json :=
  Json.mkObj
    [ ("num", toJson l.num)
    , ("den", toJson l.den)
    , ("pol", toJson l.pol)
    , ("ctx", toJson l.ctx)
    ]

def refToJson (r : RefOcc) : Json :=
  Json.mkObj
    [ ("kind", toJson r.kind)
    , ("name", toJson r.name)
    , ("struct", toJson r.structName)
    , ("field", toJson r.fieldName)
    , ("obj", toJson r.obj)
    , ("idx", match r.idx with | some i => toJson i | none => Json.null)
    , ("pol", toJson r.pol)
    , ("ctx", toJson r.ctx)
    ]

def runAudit : MetaM String := do
  let env ← getEnv
  let mut propsJson : Array Json := #[]
  let mut defsJson  : Array Json := #[]

  -- Sort constant names deterministically for reproducible JSON
  let namesUnsorted := env.constants.fold (init := #[]) fun acc n _ =>
    if isRelevantDecl n then
      acc.push n
    else acc
  let names := namesUnsorted.qsort fun a b => a.toString < b.toString

  for n in names do
    let some cinfo := env.find? n | continue
    let s := n.toString
    let (newProps, newDefs) ←
      try
        withCurrHeartbeats do
          let mut pAcc : Array Json := #[]
          let mut dAcc : Array Json := #[]
          -- A. `structure ... : Prop`
          if isStructure env n then
            if ← returnsProp cinfo.type then
              if let some sInfo := getStructureInfo? env n then
                let numParams :=
                  match cinfo with
                  | .inductInfo ii => ii.numParams
                  | _ => 0
                for fName in sInfo.fieldNames do
                  if (isSubobjectField? env n fName).isNone then
                    if let some projName := getProjFnForField? env n fName then
                      if let some projInfo := env.find? projName then
                        let st ← forallBoundedTelescope projInfo.type (some (numParams + 1)) fun _ fieldProp => do
                          let (_, st) ← (walkExpr fieldProp .pos "").run {}
                          return st
                        pAcc := pAcc.push <| Json.mkObj
                          [ ("kind", toJson "struct_prop_field")
                          , ("decl", toJson s!"{s}.{fName}")
                          , ("struct", toJson s)
                          , ("field", toJson fName.toString)
                          , ("params", Json.arr #[])
                          , ("lits", Json.arr (st.lits.map litToJson))
                          , ("refs", Json.arr (st.refs.map refToJson))
                          ]
          else if !(env.getProjectionFnInfo? n).isSome then
            match cinfo with
            | .thmInfo t =>
              let params ← outerParamHeads t.type
              let (_, st) ← (walkExpr t.type .pos "").run {}
              if !st.lits.isEmpty || !st.refs.isEmpty then
                pAcc := pAcc.push <| Json.mkObj
                  [ ("kind", toJson "theorem")
                  , ("decl", toJson s)
                  , ("params", Json.arr (params.toArray.map toJson))
                  , ("lits", Json.arr (st.lits.map litToJson))
                  , ("refs", Json.arr (st.refs.map refToJson))
                  ]

            | .defnInfo d =>
              if !(hasSubstr s "gamma0Modes") then
                if ← returnsProp d.type then
                  let params ← outerParamHeads d.type
                  let st ← lambdaTelescope d.value fun _ body => do
                    let (_, st) ← (walkExpr body .pos "").run {}
                    return st
                  if !st.lits.isEmpty || !st.refs.isEmpty then
                    pAcc := pAcc.push <| Json.mkObj
                      [ ("kind", toJson "prop_def")
                      , ("decl", toJson s)
                      , ("params", Json.arr (params.toArray.map toJson))
                      , ("lits", Json.arr (st.lits.map litToJson))
                      , ("refs", Json.arr (st.refs.map refToJson))
                      ]
                else
                  let ext ← extractIndexedOrScalar d.value ""
                  if !ext.entries.isEmpty || !ext.aliases.isEmpty then
                    let entJson := ext.entries.toArray.map fun (p, num, den) =>
                      Json.mkObj [("path", toJson p), ("num", toJson num), ("den", toJson den)]
                    let alJson := ext.aliases.toArray.map fun (p, tgt) =>
                      Json.mkObj [("path", toJson p), ("target", toJson tgt)]
                    dAcc := dAcc.push <| Json.mkObj
                      [ ("decl", toJson s)
                      , ("entries", Json.arr entJson)
                      , ("aliases", Json.arr alJson)
                      ]
            | _ => pure ()
          return (pAcc, dAcc)
      catch _ => pure (#[], #[])
    propsJson := propsJson ++ newProps
    defsJson := defsJson ++ newDefs

  let root := Json.mkObj
    [ ("lean_version", toJson Lean.versionString)
    , ("props_count", toJson propsJson.size)
    , ("defs_count", toJson defsJson.size)
    , ("props", Json.arr propsJson)
    , ("defs", Json.arr defsJson)
    ]
  return root.compress

#eval show MetaM Unit from do
  let out ← runAudit
  match (← IO.getEnv "CWFLOW_AST_OUT") with
  | some path =>
    IO.FS.writeFile path out
    IO.println s!"CWFLOW_AST_WROTE {path}"
  | none =>
    IO.println "CWFLOW_AST_JSON_BEGIN"
    IO.println out
    IO.println "CWFLOW_AST_JSON_END"

end CWFlow.Audit
