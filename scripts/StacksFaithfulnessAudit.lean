module

public meta import Lean
public meta import Mathlib.Tactic.CrossRefAttribute
public meta import StacksCore.Tactic.StacksAttribute
public meta import StacksCore.Tactic.EgaSgaAttribute

/-!
# Stacks faithfulness audit

Issue #712. Starts from the constants declared in this repository and follows every constant they
use, transitively. The report counts the constants reached in each dependency, lists the axioms
other than the three usual ones and the declarations reached that carry a Stacks tag, and says for
each finding of the HumanLean audit of AxiomMath/Stacks whether the declarations it concerns are
used here.

A finding is matched by declaration, not by tag: one tag can sit on many declarations (07E8 is also
on Mathlib's `IsTopologicalRing`), and most of them are not what the finding is about.

Run after `lake build`; the last arguments are the module prefixes of this repository's own code:

    lake env lean --run scripts/StacksFaithfulnessAudit.lean GrothendieckArchivesProofs \
      docs/review/stacks-faithfulness-audit.tsv dependency-faithfulness-audit.md \
      lake-manifest.json Grothendieck Buffalo OpenProblems Literature
-/

public meta section

open Lean Mathlib.CrossRef

def moduleOf (env : Environment) (name : Name) : Option Name :=
  (env.getModuleIdxFor? name).map fun index =>
    env.header.moduleNames[index.toNat]!

/-- The library a module belongs to. -/
def dependencyName (module : Name) : String :=
  match module.getRoot with
  | `Mathlib => "Mathlib"
  | `StacksCore | `StacksFrontier | `Stacks => "AxiomMath/Stacks"
  | `LeanPool => "LeanPool/lean-pool"
  | `Mordell => "AxiomMath/Mordell (vendor-pool)"
  | `StableAdams => "AxiomMath/StableAdams (vendor-pool)"
  | `EnumerativeCombinatorics => "AxiomMath/EnumerativeCombinatorics (vendor-pool)"
  | `LowDimensionalTopology => "lean-low-dimensional-topology (vendor-pool)"
  | `TauCeti => "TauCeti"
  | `Init => "Lean/Mathlib infrastructure"
  | `Lean => "Lean/Mathlib infrastructure"
  | `Lake => "Lean/Mathlib infrastructure"
  | `Std => "Lean/Mathlib infrastructure"
  | `Batteries => "Lean/Mathlib infrastructure"
  | `Aesop => "Lean/Mathlib infrastructure"
  | `Qq => "Lean/Mathlib infrastructure"
  | `Plausible => "Lean/Mathlib infrastructure"
  | `ProofWidgets => "Lean/Mathlib infrastructure"
  | `ImportGraph => "Lean/Mathlib infrastructure"
  | `LeanSearchClient => "Lean/Mathlib infrastructure"
  | `GrothendieckArchivesProofs | `Grothendieck | `Buffalo | `OpenProblems | `Literature =>
    "this repository"
  | root => root.toString

/-- The number of constants reached in each library, the largest first. -/
unsafe def dependencyCounts (env : Environment) (reached : NameSet) :
    Array (String × Nat) := Id.run do
  let mut counts : Std.HashMap String Nat := {}
  for name in reached.toArray do
    if let some module := moduleOf env name then
      let library := dependencyName module
      counts := counts.insert library ((counts.getD library 0) + 1)
  return counts.toArray.qsort fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 < b.1)

def dependencies (info : ConstantInfo) : Array Name :=
  let expressionConstants (e : Expr) : Array Name := e.getUsedConstants
  match info with
  | .axiomInfo value => expressionConstants value.type
  | .defnInfo value => expressionConstants value.type ++ expressionConstants value.value
  | .thmInfo value => expressionConstants value.type ++ expressionConstants value.value
  | .opaqueInfo value => expressionConstants value.type ++ expressionConstants value.value
  | .quotInfo value => expressionConstants value.type
  | .ctorInfo value => expressionConstants value.type
  | .recInfo value => expressionConstants value.type
  | .inductInfo value => expressionConstants value.type ++ value.ctors.toArray

/-- Every reachable constant, starting from the declarations owned by this repository. -/
unsafe def reachable (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut visited : NameSet := {}
  let mut stack := roots
  while !stack.isEmpty do
    let name := stack.back!
    stack := stack.pop
    if visited.contains name then continue
    visited := visited.insert name
    if let some info := env.find? name then
      for dependency in dependencies info do
        unless visited.contains dependency do stack := stack.push dependency
  return visited

/-- A finding of the HumanLean audit, with the declarations of Stacks it concerns. -/
structure AuditRow where
  tag : String
  category : String
  status : String
  declarations : Array Name
  title : String

def parseAudit (contents : String) : Except String (Array AuditRow) := do
  let mut rows := #[]
  for line in contents.splitOn "\n" do
    if line.isEmpty || line.startsWith "tag\t" then continue
    let [tag, category, status, declarations, title] := line.splitOn "\t"
      | throw s!"expected 5 columns separated by tabs: {line}"
    let declarations := (declarations.splitOn " ").toArray.map String.toName
    rows := rows.push { tag, category, status, declarations, title }
  return rows

/-- The revision of a package in `lake-manifest.json`. -/
def packageRevision (manifest : String) (package : String) : Except String String := do
  let json ← Json.parse manifest
  for entry in ← (← json.getObjVal? "packages").getArr? do
    if (← entry.getObjValAs? String "name") == package then
      return ← entry.getObjValAs? String "rev"
  throw s!"no package {package} in the manifest"

/-- A text on one line, with the separators of a Markdown table escaped. -/
def tableCell (text : String) : String :=
  " ".intercalate ((text.split Char.isWhitespace).toStringList.filter (!·.isEmpty))
    |>.replace "|" "\\|"

unsafe def main (arguments : List String) : IO UInt32 := do
  let (root, audit, output, manifest, prefixStrings) ← match arguments with
    | root :: audit :: output :: manifest :: prefixStrings =>
      pure (root, audit, output, manifest, prefixStrings)
    | _ =>
      throw <| IO.userError
        "usage: StacksFaithfulnessAudit <root module> <audit.tsv> <output.md> \
          <lake-manifest.json> <module prefix>..."
  let auditRows ← IO.ofExcept (parseAudit (← IO.FS.readFile audit))
  let revision ← IO.ofExcept (packageRevision (← IO.FS.readFile manifest) "Stacks")
  let prefixes := prefixStrings.map String.toName
  Lean.initSearchPath (← Lean.findSysroot)
  -- Without `loadExts` the table of tags is empty and no tag is ever found.
  enableInitializersExecution
  let env ← importModules #[{ module := root.toName }] {} (trustLevel := 1024) (loadExts := true)
  let owned (module : Name) : Bool := prefixes.any (·.isPrefixOf module)
  let roots := env.constants.map₁.fold (init := #[]) fun names name _ =>
    match env.getModuleIdxFor? name with
    | some index =>
      if owned env.header.moduleNames[index.toNat]! then names.push name else names
    | none => names
  let reached := reachable env roots
  let counts := dependencyCounts env reached

  let allowedAxioms : NameSet :=
    NameSet.empty |>.insert ``propext |>.insert ``Classical.choice |>.insert ``Quot.sound
  let unexpectedAxioms := reached.toList.filter fun name =>
    !allowedAxioms.contains name && (env.find? name matches some (.axiomInfo _))

  let state := PersistentEnvExtension.getState tagExt env
  let tags : Array Tag := state.2.flatten.appendList state.1
  let stacksTags := tags.filter fun tag => tag.database == .stacks

  if stacksTags.isEmpty then
    throw <| IO.userError "no Stacks tag in the environment: the tag extension was not loaded"
  let usedTags := (stacksTags.filter (reached.contains ·.declName)).qsort fun a b =>
    a.tag < b.tag || (a.tag == b.tag && a.declName.toString < b.declName.toString)

  let usage (name : Name) : String :=
    if reached.contains name then "used"
    else if env.contains name then "imported, not used"
    else "not imported"
  let usedRows := auditRows.filter (·.declarations.any reached.contains)

  let mut md := "# Stacks faithfulness audit\n\n"
  md := md ++ s!"Pinned Stacks revision: `{revision}`.\n\n"
  md := md ++ s!"Checked {roots.size} declarations from " ++
    s!"{", ".intercalate (prefixStrings.map (s!"`{·}`"))}.\n\n"
  md := md ++ s!"- Reachable constants: {reached.size}\n"
  md := md ++ s!"- Stacks-tagged declarations reached: {usedTags.size}\n"
  md := md ++ s!"- HumanLean findings whose declarations are used: {usedRows.size} of " ++
    s!"{auditRows.size}\n\n"

  md := md ++ "## Transitive external dependencies\n\n"
  md := md ++ "| Dependency | Reachable constants |\n|---|---:|\n"
  for (library, count) in counts do
    unless library == "this repository" do
      md := md ++ s!"| {library} | {count} |\n"
  md := md ++ "\n"

  md := md ++ "## Unexpected axioms\n\n"
  if unexpectedAxioms.isEmpty then
    md := md ++ "None beyond `propext`, `Classical.choice`, and `Quot.sound`.\n\n"
  else
    md := md ++ "| Axiom |\n|---|\n"
    for reachedAxiom in unexpectedAxioms do md := md ++ s!"| `{reachedAxiom}` |\n"
    md := md ++ "\n"

  md := md ++ "## Reached Stacks tags\n\n"
  if usedTags.isEmpty then
    md := md ++ "No declaration with a Stacks tag is reached.\n\n"
  else
    md := md ++ "| Tag | Declaration | Comment | HumanLean finding |\n|---|---|---|---|\n"
    for tag in usedTags do
      let finding := match auditRows.find? (·.declarations.contains tag.declName) with
        | some row => s!"{row.status}: {tableCell row.title}"
        | none => ""
      md := md ++ s!"| {tag.tag} | `{tag.declName}` | {tableCell tag.comment} | {finding} |\n"
    md := md ++ "\n"

  md := md ++ "## HumanLean findings\n\n"
  md := md ++ "| Tag | Status | Finding | Declarations |\n|---|---|---|---|\n"
  for row in auditRows do
    let declarations := row.declarations.toList.map fun name => s!"`{name}` ({usage name})"
    md := md ++ s!"| {row.tag} | {row.status} | {tableCell row.title} | " ++
      s!"{", ".intercalate declarations} |\n"
  md := md ++ "\nA used declaration is a place to review. It does not show that a statement of this "
  md := md ++ "repository differs from its source. A declaration renamed in Stacks reads "
  md := md ++ "`not imported`: check the names again when the pinned revision changes.\n"

  IO.FS.writeFile output md
  IO.println <| s!"Stacks tags reached: {usedTags.size}; HumanLean findings whose declarations " ++
    s!"are used: {usedRows.size} of {auditRows.size}. Report: {output}"
  return 0
