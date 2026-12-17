/-
Environment audit of a compiled Lean library (part of lean-proof-guard).

Run it from the project root after `lake build`:

    lake env lean --run EnvAudit.lean --root MODULE [--root MODULE]... [--module-prefix P]...
        [--exclude-module-prefix P]... [--allow-axiom NAME]... [--json FILE] [--names FILE]...

It imports the root modules (at the private level, so that proof bodies are visible) and checks the
compiled environment directly, without the axiom lists that each `.olean` records for its own
declarations (which is what `#print axioms` reads for imported theorems since Lean 4.35).

The audited modules are those named by a `--module-prefix` (a module `P` or `P.*`; default: the
roots), minus those named by an `--exclude-module-prefix`. Scope is by module, not by namespace:
a file can declare names in any namespace, but it cannot choose the module they land in.

1. Every declaration of every audited module (auxiliary declarations included, `_proof_i`,
   `match_i`, private ones) is walked. It is a violation if the declaration
   * is an `axiom`;
   * mentions `sorryAx`, any axiom outside the allowed set (default `propext`, `Classical.choice`,
     `Quot.sound`), or one of `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`,
     `Lean.reduceBool`, `Lean.reduceNat` (the compiler trust behind `native_decide`) in its type
     or its value;
   * is `unsafe`, `partial` or `opaque`, or carries `@[implemented_by]` or `@[extern]`. (A
     `partial def f` is an `opaque f` plus the compiler's `f._unsafe_rec`; Lean also adds a
     `partial` `f._unsafe_rec` to compile an ordinary recursive `def f`. The kernel keeps safe
     declarations from mentioning it, so that auxiliary alone is counted, not reported. Likewise
     the constructor index `I.ctorIdx` that Lean 4.36+ generates for an inductive type `I`, with
     `@[implemented_by I.ctorIdx._impl]` and an unsafe `I.ctorIdx._impl := getObjTagNat`: when
     both have exactly that shape they are counted, not reported.)
2. The dependency closure of those declarations (types and values, constructors of inductive
   types, down through every dependency and core) is computed, and it is a violation if an axiom
   outside the allowed set is reachable from it. This is reachability in the graph of constants,
   not a cached per-module summary.
3. For every name in the `--names` files (one per line, `#` comments allowed) it reports whether the
   name exists and the axioms it depends on, computed on the same graph. A missing name is
   reported, not a violation.

The exit status is 0 when there is no violation, 1 when there is one, 2 when the audit could not
run (bad arguments, no audited module, a detector that fails its self-test on a known declaration
of core Lean).

What this does not do: re-check proofs with the kernel (that is `lake check`), or see a
declaration added with `debug.skipKernelTC` (it looks like any other in the `.olean`; the kernel
replay rejects it).
-/
module

public import Lean

public section

open Lean

namespace EnvAudit

/-- The axioms a clean proof may use. -/
def standardAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- Constants whose mention means an unfinished proof or trust in the compiler. The names are
written with single backticks: some of them no longer exist in recent toolchains. -/
def trustNames : Array Name :=
  #[`sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat, `Lean.trustCompiler, `Lean.reduceBool,
    `Lean.reduceNat]

structure Options where
  json : Option System.FilePath := none
  names : Array System.FilePath := #[]
  roots : Array Name := #[]
  prefixes : Array Name := #[]
  excluded : Array Name := #[]
  allowed : Array Name := #[]

def parseArgs : List String → Options → Except String Options
  | [], o => .ok o
  | "--" :: rest, o => parseArgs rest o
  | "--json" :: f :: rest, o => parseArgs rest { o with json := some f }
  | "--names" :: f :: rest, o => parseArgs rest { o with names := o.names.push f }
  | "--root" :: r :: rest, o => parseArgs rest { o with roots := o.roots.push r.toName }
  | "--module-prefix" :: r :: rest, o => parseArgs rest { o with prefixes := o.prefixes.push r.toName }
  | "--exclude-module-prefix" :: r :: rest, o =>
      parseArgs rest { o with excluded := o.excluded.push r.toName }
  | "--allow-axiom" :: r :: rest, o => parseArgs rest { o with allowed := o.allowed.push r.toName }
  | a :: _, _ => .error s!"unknown argument {a}"

/-- The constants a constant mentions, as `Lean.collectAxioms` follows them. -/
def deps : ConstantInfo → Array Name
  | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .axiomInfo v => v.type.getUsedConstants
  | .quotInfo _ => #[]
  | .ctorInfo v => v.type.getUsedConstants
  | .recInfo v => v.type.getUsedConstants
  | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray

def kindOf : ConstantInfo → String
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quot"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .inductInfo _ => "inductive"

def moduleOf (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  env.header.moduleNames[idx.toNat]?

def isAxiom (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.axiomInfo _) => true
  | _ => false

/-- The compiler's copy `f._unsafe_rec` of a recursive definition `f`. -/
def isUnsafeRecAux (n : Name) (ci : ConstantInfo) : Bool :=
  ci.isPartial && match n with
    | .str _ "_unsafe_rec" => true
    | _ => false

/-- The body of a function, under all its leading `fun` binders. -/
def lambdaBody : Expr → Expr
  | .lam _ _ b _ => lambdaBody b
  | e => e

/-- Whether `impl` is the unsafe definition `fun .. x => getObjTagNat x` that Lean (since 4.36)
generates as the compiled form of `I.ctorIdx`. -/
def isCtorIdxImplValue (ci : ConstantInfo) : Bool :=
  match ci with
  | .defnInfo v =>
    let body := lambdaBody v.value
    v.safety == .unsafe && body.isAppOfArity `getObjTagNat 2 && body.appArg! == .bvar 0
  | _ => false

/-- Whether `n` is `I.ctorIdx`, the constructor index that Lean (since 4.36) generates for an
inductive type `I` with several constructors, compiled through `@[implemented_by I.ctorIdx._impl]`.
It is recognised by its shape, not its name alone: `I` is an inductive type of the same module,
the `implemented_by` target is exactly `I.ctorIdx._impl`, and that target is the unsafe
`fun .. x => getObjTagNat x` that Lean writes. `implemented_by` affects compiled code only; the
kernel never sees it, and a safe declaration cannot mention an unsafe one. -/
def isGeneratedCtorIdx (env : Environment) (n : Name) : Bool :=
  match n with
  | .str ind "ctorIdx" =>
    (env.find? ind matches some (.inductInfo _)) && moduleOf env ind == moduleOf env n &&
      match Compiler.getImplementedBy? env n with
      | some impl =>
        impl == .str n "_impl" && moduleOf env impl == moduleOf env n &&
          (env.find? impl).any isCtorIdxImplValue
      | none => false
  | _ => false

/-- `I.ctorIdx._impl` of a generated `I.ctorIdx`. -/
def isGeneratedCtorIdxImpl (env : Environment) (n : Name) : Bool :=
  match n with
  | .str idx "_impl" => isGeneratedCtorIdx env idx
  | _ => false

/-- What is wrong with one declaration of the audited modules, if anything. -/
def problems (allowed : Array Name) (env : Environment) (n : Name) (ci : ConstantInfo) :
    Array String := Id.run do
  let mut out := #[]
  if ci matches .axiomInfo _ then out := out.push "is an axiom"
  if ci.isUnsafe && !isGeneratedCtorIdxImpl env n then out := out.push "is unsafe"
  if ci.isPartial && !isUnsafeRecAux n ci then out := out.push "is partial"
  if ci matches .opaqueInfo _ then out := out.push "is opaque"
  if let some impl := Compiler.getImplementedBy? env n then
    unless isGeneratedCtorIdx env n do
      out := out.push s!"is implemented_by {impl}"
  if isExtern env n then out := out.push "is extern"
  let mut seen : NameSet := {}
  for d in deps ci do
    if seen.contains d then continue
    seen := seen.insert d
    if trustNames.contains d then
      out := out.push s!"uses {d}"
    else if isAxiom env d && !allowed.contains d then
      out := out.push s!"uses the axiom {d}"
  return out

/-- Every node from which `start` is reachable, as a membership array over node ids. -/
def reachedFrom (pred : Array (Array Nat)) (start : Nat) : Array Bool := Id.run do
  let mut seen := Array.replicate pred.size false
  seen := seen.set! start true
  let mut stack := #[start]
  while !stack.isEmpty do
    let x := stack.back!
    stack := stack.pop
    for y in pred[x]! do
      unless seen[y]! do
        seen := seen.set! y true
        stack := stack.push y
  return seen

def readNames (path : System.FilePath) : IO (Array Name) := do
  let lines := (← IO.FS.readFile path).splitOn "\n"
  return lines.toArray.filterMap fun line =>
    let line := line.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then none else some line.toName

/-- The detectors must recognise known declarations of core Lean before their silence counts. -/
def selfTest (env : Environment) : Array String := Id.run do
  let mut out := #[]
  unless isExtern env ``Nat.add do out := out.push "extern: Nat.add not recognised"
  unless (Compiler.getImplementedBy? env ``Array.foldlM).isSome do
    out := out.push "implemented_by: Array.foldlM not recognised"
  unless isAxiom env ``sorryAx do out := out.push "axiom: sorryAx not recognised"
  unless (env.find? ``Array.foldlMUnsafe).any (·.isUnsafe) do
    out := out.push "unsafe: Array.foldlMUnsafe not recognised"
  unless (deps <$> env.find? ``Classical.indefiniteDescription).any (·.contains ``Classical.choice) do
    out := out.push "dependencies: Classical.indefiniteDescription does not mention Classical.choice"
  return out

def run (args : List String) : IO UInt32 := do
  let opts ← match parseArgs args {} with
    | .ok o => pure o
    | .error e => IO.eprintln s!"EnvAudit: {e}"; return 2
  if opts.roots.isEmpty then
    IO.eprintln "EnvAudit: give at least one --root MODULE"; return 2
  let allowed := if opts.allowed.isEmpty then standardAxioms else opts.allowed
  let prefixes := if opts.prefixes.isEmpty then opts.roots else opts.prefixes
  initSearchPath (← findSysroot)
  let env ← importModules (opts.roots.map fun r => { module := r }) {} (loadExts := false)
  let broken := selfTest env
  unless broken.isEmpty do
    for b in broken do IO.eprintln s!"EnvAudit: self-test failed: {b}"
    return 2
  let inRoot (m : Name) : Bool :=
    prefixes.any (·.isPrefixOf m) && !opts.excluded.any (·.isPrefixOf m)
  let auditedModules := env.header.moduleNames.filter inRoot
  if auditedModules.isEmpty then
    IO.eprintln s!"EnvAudit: no module matches {prefixes} (minus {opts.excluded})"; return 2
  -- 1. Every declaration of the audited modules.
  let decls : Array (Name × ConstantInfo) := env.constants.fold (init := #[]) fun acc n ci =>
    match moduleOf env n with
    | some m => if inRoot m then acc.push (n, ci) else acc
    | none => acc
  let decls := decls.qsort (fun a b => a.1.quickLt b.1)
  let mut violations : Array Json := #[]
  let mut kinds : Std.HashMap String Nat := {}
  let mut unsafeRecAux : Array Name := #[]
  let mut ctorIdxAux : Array Name := #[]
  for (n, ci) in decls do
    kinds := kinds.insert (kindOf ci) (kinds.getD (kindOf ci) 0 + 1)
    if isUnsafeRecAux n ci then unsafeRecAux := unsafeRecAux.push n
    if isGeneratedCtorIdx env n || isGeneratedCtorIdxImpl env n then ctorIdxAux := ctorIdxAux.push n
    for p in problems allowed env n ci do
      violations := violations.push <| Json.mkObj
        [("declaration", toString n), ("module", toString ((moduleOf env n).getD .anonymous)),
         ("kind", kindOf ci), ("problem", p)]
  -- 2. The dependency closure, as a graph over integer ids.
  let mut requested : Array Name := #[]
  for f in opts.names do requested := requested ++ (← readNames f)
  let mut ids : Std.HashMap Name Nat := {}
  let mut names : Array Name := #[]
  for n in decls.map (·.1) ++ requested do
    unless ids.contains n do
      ids := ids.insert n names.size
      names := names.push n
  let mut succ : Array (Array Nat) := #[]
  let mut axiomIds : Array Nat := #[]
  let mut unresolved : Array Name := #[]
  let mut i := 0
  while i < names.size do
    let n := names[i]!
    let mut s : Array Nat := #[]
    match env.find? n with
    | none => unresolved := unresolved.push n
    | some ci =>
      if ci matches .axiomInfo _ then axiomIds := axiomIds.push i
      for d in deps ci do
        match ids[d]? with
        | some j => s := s.push j
        | none =>
          ids := ids.insert d names.size
          s := s.push names.size
          names := names.push d
    succ := succ.push s
    i := i + 1
  let mut pred : Array (Array Nat) := Array.replicate names.size #[]
  for x in [0:names.size] do
    for y in succ[x]! do
      pred := pred.modify y (·.push x)
  let axiomNames := axiomIds.map (names[·]!)
  let reach := axiomIds.map (reachedFrom pred ·)
  let nonstandard := axiomIds.filter (!allowed.contains names[·]!)
  for a in nonstandard do
    let users := (pred[a]!.map (names[·]!)).qsort Name.quickLt
    violations := violations.push <| Json.mkObj
      [("declaration", toString names[a]!), ("module", toString ((moduleOf env names[a]!).getD .anonymous)),
       ("kind", "axiom"), ("problem", "non-standard axiom reachable from the audited modules"),
       ("used_directly_by", toJson ((users.extract 0 50).map toString))]
  -- Names that the closure mentions but the environment lacks: a broken environment.
  let requestedSet : NameSet := requested.foldl (·.insert ·) {}
  let brokenRefs := unresolved.filter (!requestedSet.contains ·)
  for n in brokenRefs do
    violations := violations.push <| Json.mkObj
      [("declaration", toString n), ("module", ""), ("kind", "unknown"),
       ("problem", "mentioned in the closure but not in the environment")]
  -- 3. The requested names.
  let mut report : Array (String × Json) := #[]
  for n in requested do
    match ids[n]?, env.find? n with
    | some j, some ci =>
      let axs := (Array.range axiomIds.size).filterMap fun k =>
        if reach[k]![j]! then some (toString axiomNames[k]!) else none
      report := report.push (toString n, Json.mkObj
        [("exists", true), ("kind", kindOf ci),
         ("module", toString ((moduleOf env n).getD .anonymous)),
         ("axioms", toJson (axs.qsort (· < ·)))])
    | _, _ => report := report.push (toString n, Json.mkObj [("exists", false)])
  let ok := violations.isEmpty
  let kindList := (kinds.toArray.qsort (fun a b => a.1 < b.1)).map fun (k, c) => (k, toJson c)
  let summary := Json.mkObj
    [("tool", "lean-proof-guard EnvAudit.lean"),
     ("lean_version", Lean.versionString), ("lean_githash", Lean.githash),
     ("roots", toJson (opts.roots.map toString)),
     ("module_prefixes", toJson (prefixes.map toString)),
     ("excluded_module_prefixes", toJson (opts.excluded.map toString)),
     ("audited_modules", toJson (auditedModules.map toString)),
     ("modules_audited", auditedModules.size),
     ("declarations_audited", decls.size),
     ("declarations_by_kind", Json.mkObj kindList.toList),
     ("compiler_unsafe_rec_auxiliaries", toJson (unsafeRecAux.map toString)),
     ("compiler_ctor_idx_auxiliaries", toJson (ctorIdxAux.map toString)),
     ("closure_size", names.size),
     ("axioms_in_closure", toJson ((axiomNames.map toString).qsort (· < ·))),
     ("allowed_axioms", toJson (allowed.map toString)),
     ("violations", Json.arr violations),
     ("names", Json.mkObj report.toList),
     ("ok", ok)]
  if let some path := opts.json then
    IO.FS.writeFile path (summary.pretty ++ "\n")
  for v in violations do
    IO.println s!"::error::EnvAudit: {v.compress}"
  let missingNames := report.filter fun (_, j) => j.getObjValD "exists" == false
  IO.println s!"EnvAudit: {auditedModules.size} modules, {decls.size} declarations under {prefixes}, \
    closure of {names.size} constants, axioms reachable: \
    {(axiomNames.map toString).qsort (· < ·)}; {violations.size} violations; \
    {requested.size} requested names, {missingNames.size} not found"
  return if ok then 0 else 1

end EnvAudit

def main (args : List String) : IO UInt32 := EnvAudit.run args
