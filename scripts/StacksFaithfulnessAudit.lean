module

public meta import Lean
public meta import Mathlib.Tactic.CrossRefAttribute
public meta import StacksCore.Tactic.StacksAttribute
public meta import StacksCore.Tactic.EgaSgaAttribute

/-!
# Stacks faithfulness audit

Issue #712. inventories external dependencies reached transitively from this repository's owned constants,
lists reached Stacks tags and unexpected axioms, and cross-references Stacks tags with the
HumanLean Stacks semantic-mismatch crosswalk.

Run after `lake build`:

    lake env lean --run scripts/StacksFaithfulnessAudit.lean \
      GrothendieckArchivesProofs docs/review/stacks-faithfulness-audit.tsv \
      dependency-faithfulness-audit.md \
      ea58435651f8d008abd1b5ec5e534e75a56957bb \
      Grothendieck Buffalo OpenProblems Literature Mordell LeanPool
-/

public meta section

open Lean Mathlib.CrossRef

def moduleOf (env : Environment) (name : Name) : Option Name :=
  (env.getModuleIdxFor? name).map fun index =>
    env.header.moduleNames[index.toNat]!

/-- The direct dependency which owns a module. -/
def dependencyName (module : Name) : String :=
  match module.getRoot with
  | `Mathlib => "Mathlib"
  | `StacksCore | `StacksFrontier | `Stacks => "AxiomMath/Stacks"
  | `LeanPool => "LeanPool/lean-pool"
  | `Mordell => "AxiomMath/Mordell (vendored)"
  | `low_dimensional_topology => "lean-low-dimensional-topology"
  | `TauCeti => "TauCeti"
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
  | root =>
    let name := root.toString
    if name == "Grothendieck" || name == "Buffalo" || name == "OpenProblems" ||
        name == "Literature" || name == "Solution" || name == "Challenge" then
      "this repository"
    else name

/-- Count reached constants by direct dependency. -/
unsafe def dependencyCounts (env : Environment) (reached : NameSet) :
    Array (String × Nat) := Id.run do
  let mut counts : Std.HashMap String Nat := {}
  for name in reached.toArray do
    if let some module := moduleOf env name then
      let library := dependencyName module
      counts := counts.insert library ((counts.getD library 0) + 1)
  return counts.toArray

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

structure AuditRow where
  tag : String
  category : String
  status : String
  title : String

def parseAudit (contents : String) : Array AuditRow :=
  (contents.splitOn "\n").toArray.foldl (init := #[]) fun rows line =>
    match line.splitOn "\t" with
    | "tag" :: _ => rows
    | tag :: category :: status :: title :: _ =>
      rows.push { tag, category, status, title }
    | _ => rows

unsafe def main (arguments : List String) : IO UInt32 := do
  let (root, audit, output, revision, prefixStrings) ← match arguments with
    | root :: audit :: output :: revision :: prefixStrings =>
      pure (root, audit, output, revision, prefixStrings)
    | _ =>
      throw <| IO.userError
        "usage: StacksFaithfulnessAudit <root module> <audit.tsv> <output.md> <revision> <module prefixes>"
  let prefixes := prefixStrings.map String.toName
  Lean.initSearchPath (← Lean.findSysroot)
  let env ← importModules #[{ module := root.toName }] {} (trustLevel := 1024)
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
  let mut reachedAxioms : NameSet := {}
  let mut stack := roots
  let mut visited : NameSet := {}
  while !stack.isEmpty do
    let name := stack.back!
    stack := stack.pop
    if visited.contains name then continue
    visited := visited.insert name
    if let some info := env.find? name then
      if info matches .axiomInfo _ then reachedAxioms := reachedAxioms.insert name
      for dependency in dependencies info do
        unless visited.contains dependency do stack := stack.push dependency
  let unexpectedAxioms := reachedAxioms.toList.filter (!allowedAxioms.contains ·)

  let state := PersistentEnvExtension.getState tagExt env
  let tags : Array Tag := state.2.flatten.appendList state.1
  let stacksTags := tags.filter fun tag => tag.database == .stacks

  let mut usedTags : Array Tag := #[]
  for tag in stacksTags do
    if reached.contains tag.declName then usedTags := usedTags.push tag
  usedTags := usedTags.qsort fun a b => a.tag < b.tag

  let auditRows := parseAudit (← IO.FS.readFile audit)
  let mut md := "# Stacks faithfulness audit\n\n"
  md := md ++ s!"Pinned Stacks revision: `{revision}`.\n\n"
  md := md ++ s!"Checked {roots.size} declarations from " ++
    s!"{", ".intercalate (prefixStrings.map (s!"`{·}`"))}.\n\n"
  md := md ++ s!"- Reachable constants: {reached.size}\n"
  md := md ++ s!"- Stacks-tagged declarations reached: {usedTags.size}\n"
  md := md ++ s!"- Semantic-mismatch crosswalk rows: {auditRows.size}\n\n"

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
    md := md ++ "No Stacks-tagged declarations were reached by transitive dependencies.\n\n"
  else
    md := md ++ "| Tag | Declaration | Comment | HumanLean row |\n|---|---|---|---|\n"
    for tag in usedTags do
      let row := auditRows.find? (·.tag == tag.tag)
      let humanLean := match row with
        | some r => s!"{r.category}; {r.status}; {r.title}"
        | none => "not in semantic-mismatch crosswalk"
      md := md ++ s!"| {tag.tag} | `{tag.declName}` | {tag.comment} | {humanLean} |\n"
    md := md ++ "\n"

  md := md ++ "## Semantic-mismatch crosswalk\n\n"
  md := md ++ "| Tag | Category | Status | Finding |\n|---|---|---|---|\n"
  for row in auditRows do
    let reachedHere := usedTags.any (·.tag == row.tag)
    let status := if reachedHere then s!"reached; {row.status}" else s!"not reached; {row.status}"
    md := md ++ s!"| {row.tag} | {row.category} | {status} | {row.title} |\n"
  md := md ++ "\n"
  md := md ++ "A `reached` tag is only a dependency-match result. It does not by itself prove "
  md := md ++ "a mismatch; the tagged declaration and the Stacks prose still require human review.\n"

  IO.FS.writeFile output md
  IO.println s!"Reachable Stacks tags: {usedTags.size}. Report: {output}"
  return 0
