# Lean proofs of Grothendieck's archives

Lean 4 proofs of statements from two of Alexandre Grothendieck's archives, built on
[Mathlib](https://github.com/leanprover-community/mathlib4) and on
[the Stacks Project in Lean](https://github.com/AxiomMath/Stacks) (AxiomMath):

- `Grothendieck/`: the working notes kept at the University of Montpellier, in topic directories
  as in Mathlib (`AlgebraicGeometry/`, `RingTheory/`, `CategoryTheory/`, …), with the general
  lemmas they use from lean-pool (see [Licence](#licence)). The files keep the name of their folder (cote),
  `Grothendieck/AlgebraicGeometry/Folder126Glue.lean` for instance, and each statement carries its
  source as an attribute (see [Conventions](#conventions)). The statements are the modernised
  readings of the edition [grothendieck-project](https://github.com/Commutator-IO/grothendieck-project),
  where each file is linked to its folder, its pages and its findings.
- `Buffalo/`: the lectures given at Buffalo in 1973, one file per part of their index, in the same
  topic directories (`AlgebraicGeometry/`, `CategoryTheory/`), the lecture series (`AG`, `Groupes`,
  `Topos`) prefixing the file name: `Buffalo/CategoryTheory/ToposPart03a.lean` for instance.

The Montpellier statements and their proofs, written out in French, are in the preprint
M. Hua, *Grothendieck Montpellier. Énoncés des lectures modernisées démontrés*, Hexagon
[2611.00125v4](https://hexagonmath.org/pdf/2611.00125v4).

The registers of the long texts, *Vers une géométrie des formes* (folders 156-1 to 156-9, #203,
#234) and *Théorie des motifs* (folders 10 to 18, #235), say for each labelled statement which
declarations of this repository prove, correct or refute it. They live in the edition, under
[`docs/registers/`](https://github.com/Commutator-IO/grothendieck-project/tree/main/docs/registers),
with the script that checks them against this repository (`scripts/check_register.py --gap`).

A map of this code, every file placed by folder and topic, as a city or a treemap:
[grothendieck.commutator.io/built/map](https://grothendieck.commutator.io/built/map/).

`import GrothendieckArchivesProofs` brings in both, except some thirty files that are imported by
`GrothendieckArchivesProofs.TauCetiRoot` and `.BuffaloRoot`: two of the libraries used declare some names in
common and cannot always be imported together. Lean's kernel checks every proof; the build
treats warnings as errors, so a `sorry` fails it.

## Open problems

`OpenProblems/` states the open questions of the Montpellier notes and of the Buffalo lectures,
one file per section of the edition's two notes on open problems. Each is a `def … : Prop`, not a
theorem: nothing there is proved, and the build would reject a `sorry`. The docstrings give the
question in our words, its source (folder and pages, or video and time), its status (open,
settled, or false with the counterexample) and the choices made in writing it down; questions
that the libraries cannot yet express are listed in each file's header with what is missing.
`OpenProblems/TopoiStacksNoncoh.lean` is the exception: it proves, by Łoś's theorem, a
first-order part of problem p:noncoh (the rings with prime nilradical, and the rings of
dimension `≤ 0`, are not the models of a first-order theory), and
`Literature/CategoryTheory/Alderliefste2612_04461NilpotenceIndex.lean` proves the ring computation behind its non-coherence
(the rings `Rₙ = (ℤ/2ⁿ)[X, Y]/(X² + 1, Y² + 1)` of hexagon:2612.04461, AI-produced, checked by
no person). `OpenProblems/HomotopyHypothesis.lean` also proves something: Henry's
elementary-expansion statement for coherators, by lean-pool's `elementary_expansion` (from
`openai/math`); the homotopy hypothesis itself stays an open `def … : Prop`.
`Literature/CategoryTheory/Alderliefste2612_06611StrictTest.lean` proves that these coherators are
strict test categories (Maltsiniotis's conjecture A), for every basic localizer, after
hexagon:2612.06611 (AI-produced, checked by no person); of conjecture B,
`Alderliefste2612_06611WeakEquivalences.lean` proves one direction (a weak equivalence of models
induces a weak equivalence of categories of elements); the other is not proved.

## Literature of 2026

`Literature/` checks statements of recent texts that bear on these archives, one file per paper and
subject. Our thanks to the authors whose 2026 texts are checked, answered or used here, in
alphabetical order, under the names they sign with:

- **Floris Alderliefste**: thirty-seven Hexagon papers on questions of the Montpellier folders,
  *Pursuing Stacks* and the Buffalo lectures (AI-produced, checked by no person, as they say);
- **Zixuan He**: the first announcements, on 12 December 2026, that the opposite of the category of
  sets is not algebraic for finite limits and small colimits
  ([10.5281/zenodo.25123908](https://doi.org/10.5281/zenodo.25123908)) and that quasi-coherent
  descent can fail in ZFC ([10.5281/zenodo.25131296](https://doi.org/10.5281/zenodo.25131296)); the
  two Zenodo records have since been deleted, and only their abstracts were read;
- **John Hessler**: *Reading Grothendieck's Buffalo Lectures on Topoi*,
  [hexagon:2612.07760](https://hexagonmath.org/2612.07760), and *The Workshop behind the Sketch*,
  on folder 154;
- **Michel Planat**: Picard groups of configurations on the projective line,
  [arXiv:2612.15142](https://arxiv.org/abs/2612.15142).

Being listed here does not mean that an author has read or approved these files. What each file
confirms, corrects or leaves out is said in its header.

## Versions

Everything the build depends on is pinned in two files:

- `lean-toolchain`: Lean `v4.37.0` (elan installs it on the first `lake` command);
- `lake-manifest.json`: the exact commits of every dependency — Mathlib `v4.37.0`, the
  [Stacks project](https://github.com/AxiomMath/Stacks) `d759079`,
  [lean-pool](https://github.com/LeanPool/lean-pool) `f8d1d76` and
  [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `v4.37.0`, all three on that Mathlib, and
  their own dependencies. `lakefile.toml` names the direct
  ones.

Files of three other projects of AxiomMath, which are on other versions of Lean, come from
[vendor-pool](https://github.com/Commutator-IO/vendor-pool), ported to Lean v4.37.0.

## Building

From a clean clone, with [elan](https://github.com/leanprover/elan) installed:

```
lake exe cache get      # Mathlib's compiled files, from its cache
lake build              # everything else: the Stacks modules imported, and this repository
lake env lean --run scripts/CheckAxioms.lean GrothendieckArchivesProofs \
  GrothendieckArchivesProofs Grothendieck Buffalo OpenProblems Literature LeanPool \
  EnumerativeCombinatorics LowDimensionalTopology Mordell StableAdams
```

`lake build` fails on any warning (`warningAsError = true`), so on any `sorry`. The last command
walks the dependencies of every constant of this repository, through Mathlib, Stacks and the
other dependencies, and fails on any axiom other than `propext`, `Classical.choice` and
`Quot.sound`. Run it also on `GrothendieckArchivesProofs.TauCetiRoot` and `GrothendieckArchivesProofs.BuffaloRoot`.

**Cost.** The Stacks modules the proofs import have no cache and are compiled by the build:
several thousand modules. A cold build took 3 h 50 on GitHub's hosted runner (4 cores, 16 GB of
RAM plus 12 GB of swap, without which it ran out of memory) and 34 minutes on 32 cores with 128 GB
(expect about four times that, a little over 2 hours, on the 8 cores the runner has since
2026-11-23). The compilation peaks at
26 GB of RAM. Count about 40 GB of disk for `.lake`. The axiom check takes about 6 minutes.

**Statements against proofs.** `Challenge.lean` holds trusted statements, in one file that imports
Mathlib alone, left unproved; `Solution/` proves the same statements through the libraries above.
`lake comparator` (configured in `comparator.json`, sandboxed with
[bubblewrap](https://github.com/containers/bubblewrap)) checks that each theorem of `Solution`
has exactly the statement of `Challenge`, is accepted by the kernel and uses only the three
axioms, so that no import of the proof can change what the statement means. There are 41 such
statements, from 31 folders and from problem 3 of the Buffalo lectures. `comparator.json` and
`formalization.yaml` follow the rules of the [Palomar Registry](https://palomar-registry.org/)
(a Challenge of at most 1,000 lines importing Mathlib alone, a `module` header in every Lean file).

The continuous integration (`.github/workflows/build.yml`) runs these commands on every push
to `main`, on a self-hosted runner that keeps `main`'s `.lake` between runs, and on a pull request
when the label `ci` is added; `build-hosted.yml` is the same build on GitHub's runner, by hand.
The runner is an Azure VM with 8 cores and 32 GB (Commutator-IO/ai-infra, `stacks/lean-ci`),
started by the workflow and deallocated by itself after 10 idle minutes. After the build, the
six checks (axioms, statement definitions, duplicates, source index, dependencies, comparator) each
use one core, so they run side by side in a single step: about 8 minutes instead of 25. When the build
only replays modules, a run takes 11 to 17 minutes, the longer when the VM has just changed host
and its disk cache is cold.

## Conventions

The repository follows the layout of AxiomMath's projects built on Stacks
([Weil](https://github.com/AxiomMath/Weil), [Mordell](https://github.com/AxiomMath/Mordell)) and of
Mathlib (#39):

- **Style.** The libraries build with Mathlib's options (`autoImplicit = false`,
  `relaxedAutoImplicit = false`, `maxSynthPendingDepth = 3`) and its linter set
  (`weak.linter.mathlibStandardSet`), warnings being errors. Module docstrings have Mathlib's
  shape: a summary, then Main results, Implementation notes and References.
- **Sources.** `@[montpellier "cote, page"]` and `@[buffalo "entry"]` (`Grothendieck/Attr.lean`)
  record the folder and page, or the Buffalo index entry, of a statement; Stacks' `@[ega …]` and
  `@[sga …]` mark a declaration that proves that EGA or SGA item. `scripts/SourceIndex.lean` lists
  the declarations by source, and the CI keeps the list as an artifact.
- **Dependency faithfulness audit.** `scripts/StacksFaithfulnessAudit.lean` follows every constant
  that our proofs use and counts them by dependency. It lists the Stacks tags reached, and says
  which findings of the [HumanLean audit of AxiomMath/Stacks](https://humanlean.ai/assets/reports/stacks-contextual-audit/stacks-audit.pdf)
  concern a declaration used here; `docs/review/stacks-faithfulness-audit.tsv` gives the
  declarations of each finding. A declaration that is used is a place to review, not a proof that
  one of our statements is wrong. The CI keeps the report as an artifact.
- **Topic tree.** `scripts/restructure.py` moved the folder files into topic directories;
  `docs/review/restructure-map.md` maps each old path to the new one.
- **What is already in the libraries.** `scripts/FindDuplicates.lean` compares every statement of
  this repository with those of Mathlib and Stacks (same statement, or a library theorem applied
  to some of the hypotheses); the CI keeps its report, `duplicates.md`. A proof that redoes a
  library theorem is replaced by it, and the name stays, since the edition cites it.
- **Kernel replay.** `.github/workflows/kernel-check.yml` replays every constant of the
  repository's own libraries through Lean's kernel, and runs `lake comparator --paranoid` (the
  independent kernels) on the statements of `Challenge.lean`; it runs weekly and by hand.

The proofs were golfed in #69: unneeded `show` and `change` removed, one-call `simp`, `grind` and
`omega` where they do not slow the build, and near-duplicate lemmas merged; open work is tracked in
the issues.

## Licence

[Apache 2.0](LICENSE). The same proofs are under CC0 in grothendieck-project. Short quotations of
the manuscripts in comments, in « », are not covered: the rights in Grothendieck's manuscripts are
held by his heirs.

Files of AxiomMath's EnumerativeCombinatorics, StableAdams and Mordell (Apache-2.0) are used
through the dependency [vendor-pool](https://github.com/Commutator-IO/vendor-pool), which has their
licences and the changes made (see `NOTICE`).
[lean-pool](https://github.com/LeanPool/lean-pool) (Apache-2.0) is a dependency, imported module
by module: from Michel Hua's pull requests there, classifying topoi of geometric theories
(`LeanPool.ToposTheoreticBridges`) and the general lemmas of the Montpellier proofs
(`CategoryTheoryToolkit`, `CommutativeAlgebraToolkit`, `LinearAlgebraCombinatoricsAndAnalysis`).
`SingularValuesSigmaTwo` is inlined, in this repository's version, in
`Grothendieck/LinearAlgebra/Folder1.lean`, its only user: lean-pool's version imports DavisKahan
modules that do not build against the pinned Mathlib (its new numeric-projection linter, under
lean-pool's warnings-as-errors). See [`NOTICE`](NOTICE).
