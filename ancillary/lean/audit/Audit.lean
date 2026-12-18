import Lean.CoreM
import Lean.Replay

/-!
# Audit of the compiled local modules

lean/check.py runs this program after compiling the six modules, as

    lean --run audit/Audit.lean DIR MODULES NAME...

where DIR holds the compiled files, MODULES lists the modules in order, separated by commas,
and the NAMEs are the declarations to report on. LEAN_PATH lists Li's build and the locked
libraries only.

* Each compiled module is read as data. It is never imported, so none of its code runs here.
* The program imports the external modules that the six modules import. It checks that the kernel
  refuses a deliberately mistyped theorem. It then resubmits every constant of the six modules
  to the kernel, module by module, and confirms that each one was added unchanged. Axioms,
  unsafe or partial constants and constants already present in the imports are refused.
  It prints the name of every constant it resubmits, and lean/check.py compares these names
  with a recorded list.
* Axioms are collected by following the constants in types, values, constructors and recursor
  rules, through the imported libraries as well. The lists of axioms that Lean records in
  compiled files are not used.
* For each NAME it prints the axioms and the statement in a fixed text form without binder
  names: the type of a theorem, the type and value of a definition, and the type and
  constructor types of a structure. lean/check.py compares these texts with recorded digests.

Every failure throws an error, so a complete run ends with the line END.
-/

open Lean

def fail {α : Type} (msg : String) : IO α :=
  throw <| IO.userError msg

def binder : BinderInfo → String
  | .default => "()"
  | .implicit => "{}"
  | .strictImplicit => "{{}}"
  | .instImplicit => "[]"

/-- The text form of an expression used for statement digests. -/
partial def canon : Expr → String
  | .bvar i => s!"#{i}"
  | .fvar _ => "(free variable)"
  | .mvar _ => "(metavariable)"
  | .sort u => s!"(Sort {u})"
  | .const n us => s!"(const {n} {us})"
  | .app f a => s!"(app {canon f} {canon a})"
  | .lam _ t b bi => s!"(lam {binder bi} {canon t} {canon b})"
  | .forallE _ t b bi => s!"(pi {binder bi} {canon t} {canon b})"
  | .letE _ t v b _ => s!"(let {canon t} {canon v} {canon b})"
  | .lit (.natVal n) => s!"(nat {n})"
  | .lit (.strVal s) => s!"(str {s.quote})"
  | .mdata _ e => canon e
  | .proj s i e => s!"(proj {s} {i} {canon e})"

abbrev Walk := StateT (NameSet × Array Name) IO

/-- Visit `c` and everything it refers to, recording the axioms met on the way. -/
partial def walk (env : Kernel.Environment) (c : Name) : Walk Unit := do
  if (← get).1.contains c then return
  modify fun (seen, axs) => (seen.insert c, axs)
  let some info := env.find? c | fail s!"unknown constant {c}"
  let sub (e : Expr) : Walk Unit := e.getUsedConstants.forM (walk env)
  match info with
  | .axiomInfo v => modify (fun (seen, axs) => (seen, axs.push c)); sub v.type
  | .defnInfo v => sub v.type; sub v.value
  | .thmInfo v => sub v.type; sub v.value
  | .opaqueInfo v => sub v.type; sub v.value
  | .quotInfo v => sub v.type
  | .inductInfo v => sub v.type; v.ctors.forM (walk env)
  | .ctorInfo v => sub v.type; walk env v.induct
  | .recInfo v => sub v.type; v.rules.forM (sub ·.rhs); v.all.forM (walk env)

/-- The axioms reached from the given constants, in the order used by `#print axioms`. -/
def axiomsOf (env : Kernel.Environment) (cs : Array Name) : IO (List Name) := do
  let (_, (_, axs)) ← (cs.forM (walk env)).run ({}, #[])
  return (axs.qsort Name.lt).toList

def report (n : Name) (axs : List Name) : String :=
  s!"'{n}' depends on axioms: {axs}"

def main (args : List String) : IO UInt32 := do
  let dir :: mods :: names := args
    | fail "usage: lean --run audit/Audit.lean DIR MODULES NAME..."
  let modules := (mods.splitOn ",").toArray.map String.toName
  initSearchPath (← findSysroot)
  let mut datas : Array (Name × ModuleData) := #[]
  for m in modules do
    let (data, _) ← readModuleData (System.FilePath.mk dir / s!"{m}.olean")
    if data.isModule || data.constNames.size != data.constants.size then
      fail s!"unsupported or incomplete module {m}"
    datas := datas.push (m, data)
  let mut ext : Array Import := #[]
  for (m, data) in datas do
    let deps := data.imports.toList.map (·.module.toString)
    IO.println s!"IMPORTS\t{m}\t{String.intercalate "," deps}"
    for i in data.imports do
      unless modules.contains i.module || ext.any (·.module == i.module) do
        ext := ext.push i
  let mut env ← importModules ext {} (trustLevel := 0)
  let wrong : TheoremVal :=
    { name := `AuditControl.invalid, type := mkConst ``False, value := mkConst ``True.intro,
      levelParams := [] }
  match env.toKernelEnv.addDeclCore 0 0 (.thmDecl wrong) (cancelTk? := none) with
  | .error (.declTypeMismatch ..) => IO.println "CONTROL\tdeclTypeMismatch"
  | .error _ => fail "unexpected kernel error for the control"
  | .ok _ => fail "the kernel accepted a mistyped theorem"
  let mut locals : Array Name := #[]
  for (m, data) in datas do
    let mut fresh : Std.HashMap Name ConstantInfo := {}
    for n in data.constNames, c in data.constants do
      if n != c.name || fresh.contains n then fail s!"repeated or mismatched name in {m}: {n}"
      if (env.toKernelEnv.find? n).isSome then fail s!"{m} declares {n} again"
      if c.isUnsafe || c.isPartial then fail s!"unsafe or partial constant in {m}: {n}"
      if c.isAxiom then fail s!"axiom in {m}: {n}"
      fresh := fresh.insert n c
    env ← env.replay fresh
    for c in data.constants do
      let some d := env.toKernelEnv.find? c.name | fail s!"not replayed in {m}: {c.name}"
      unless d.type == c.type && d.levelParams == c.levelParams && d.isTheorem == c.isTheorem &&
          d.isAxiom == c.isAxiom do
        fail s!"changed by replay in {m}: {c.name}"
      locals := locals.push c.name
      IO.println s!"CONST\t{m}\t{c.name}"
    IO.println s!"REPLAY\t{m}\t{data.constants.size}"
  let kenv := env.toKernelEnv
  IO.println s!"LOCAL\t{locals.size}\t{← axiomsOf kenv locals}"
  for s in names do
    let n := s.toName
    IO.println (report n (← axiomsOf kenv #[n]))
    match kenv.find? n with
    | some (.thmInfo v) => IO.println s!"TYPE\t{n}\t{canon v.type}"
    | some (.defnInfo v) =>
      IO.println s!"TYPE\t{n}\t{canon v.type}"
      IO.println s!"VALUE\t{n}\t{canon v.value}"
    | some (.inductInfo v) =>
      IO.println s!"TYPE\t{n}\t{canon v.type}"
      for c in v.ctors do
        let some ci := kenv.find? c | fail s!"missing constructor {c}"
        IO.println s!"CTOR\t{c}\t{canon ci.type}"
    | some _ => fail s!"unexpected kind of declaration {n}"
    | none => fail s!"unknown declaration {n}"
  IO.println "END"
  return 0
