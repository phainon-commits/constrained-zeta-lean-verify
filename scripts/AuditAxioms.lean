import Lean.CoreM
import Lean.Data.Json
import Lean.Elab.Deriving.FromToJson
import Lean.Util.CollectAxioms

open Lean

private structure AuditedDeclaration where
  name : String
  kind : String
  axioms : Array String
  deriving ToJson

private structure AuditedModule where
  name : String
  count : Nat
  declarations : Array AuditedDeclaration
  deriving ToJson

private structure AuditReport where
  importedModules : Array String
  modules : Array AuditedModule
  deriving ToJson

private def declarationKind : ConstantInfo → Option String
  | .thmInfo _ => some "theorem"
  | .axiomInfo _ => some "axiom"
  | .opaqueInfo _ => some "opaque"
  | _ => none

private def auditModule (env : Environment) (name : Name) : CoreM AuditedModule := do
  let some idx := env.getModuleIdx? name
    | throwError "required module {name} is absent from the root import closure"
  let some info := env.header.modules[idx.toNat]?
    | throwError "missing import metadata for {name}"
  unless info.hasData && info.importAll do
    throwError "audit requires the complete private environment for {name}"
  let some data := env.header.moduleData[idx.toNat]?
    | throwError "missing declaration data for {name}"
  let targets := data.constants.filterMap fun decl =>
    (declarationKind decl).map fun kind => (decl.name, kind)
  let declarations ← targets.mapM fun (decl, kind) => do
    let some info := env.toKernelEnv.find? decl
      | throwError "missing declaration {decl} in {name}"
    unless env.getModuleIdxFor? decl == some idx && declarationKind info == some kind do
      throwError "inconsistent owner or kind for declaration {decl} in {name}"
    let axioms ← collectAxioms decl
    return { name := decl.toString, kind, axioms := axioms.map Name.toString }
  return { name := name.toString, count := targets.size, declarations }

private def allowedAxioms : List String := ["propext", "Classical.choice", "Quot.sound"]

def main (args : List String) : IO UInt32 := do
  let (rootArgs, rest) := args.span (· != "--")
  let expectedArgs := rest.drop 1
  if rootArgs.isEmpty || expectedArgs.isEmpty || rootArgs.any (· == "") ||
      expectedArgs.any (fun arg => arg == "" || arg == "--") ||
      rootArgs.eraseDups != rootArgs || expectedArgs.eraseDups != expectedArgs ||
      !(rootArgs.all expectedArgs.contains) then
    throw <| IO.userError "usage: lean --run AuditAxioms.lean ROOT... -- EXPECTED_MODULE..."
  let parseModule := fun (arg : String) => arg.splitOn "." |>.foldl Name.str .anonymous
  let roots : Array Import := rootArgs.toArray.map fun arg => { module := parseModule arg }
  -- Keep full private bodies available. Do not execute imported initializers.
  let env ← importModules roots {} (trustLevel := 0) (loadExts := false) (level := .private)
  let modules ← (expectedArgs.toArray.mapM (auditModule env ∘ parseModule)).toIO'
    { fileName := "AuditAxioms.lean", fileMap := default } { env }
  if modules.all (fun item => item.count == 0) then
    throw <| IO.userError "axiom audit discovered zero declarations"
  let report : AuditReport := { importedModules := env.allImportedModuleNames.map Name.toString, modules }
  IO.println (toJson report).compress
  let mut failed := false
  for mod in modules do
    for decl in mod.declarations do
      let disallowed := decl.axioms.filter (!allowedAxioms.contains ·)
      if decl.kind == "axiom" || !disallowed.isEmpty then
        IO.eprintln s!"[audit] {mod.name}: {decl.kind} {decl.name} has disallowed axioms {disallowed.toList}"
        failed := true
  return if failed then 1 else 0
