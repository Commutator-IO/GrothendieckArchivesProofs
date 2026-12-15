# Vendored: AxiomMath/StableAdams

These files are copies from [AxiomMath/StableAdams](https://github.com/AxiomMath/StableAdams), commit `7c47f82`, the Lean formalisation of Theorem 5.12 of N. Kitchloo, *The p-local stable Adams conjecture* (2026), under the Apache License 2.0 (see `LICENSE` here, and `NOTICE` at the root). Upstream builds them on Lean v4.37.0-rc1 with Mathlib `31ce06e`, one commit after this repository's `6c9a0a0`.

Only 16 of its files are here (about 3,800 lines, no Tau Ceti), for two modules:
- `AlgebraicGeometry/Analytification/Connected/IrreducibleAffine` (`affineDomainJoined`, `AffineCore.analyticPathComponents_lft`): for `X` locally of finite type over `ℂ`, every Zariski connected component contains a complex point, and two complex points are joined by a path iff they lie in the same component. Used for Buffalo entry 26013 (`Buffalo.AG.Part02.prop_26013`).
- `CategoryTheory/Sites/Hypercover/CechNerveRefinementHomotopy` (`cechNerveHomotopy`): two maps of arrows with the same base induce simplicially homotopic maps of Čech nerves. Used for Buffalo entry 37068 (`Buffalo.AG.Part03.prop_37068`).

The module names are kept (`StableAdams.*`).

**Status:** the first commit of this directory is the verbatim copy; the next one ports it to Lean v4.36.0 and this repository's Mathlib, warnings being errors. The changes against upstream:
- `backward.privateInPublic` and `backward.privateInPublic.warn`, set in upstream's lakefile, do not exist on Lean v4.36.0 and are dropped; nothing needed them.
- Deprecated names: `continuous_subtype_val`, `IsOpen.isOpenMap_subtype_val`, `nnnormHom`, `nnnorm_one`, `coe_nnnorm`, `AlgHom.coe_ringHom_injective`, `ContDiffAt.hasStrictFDerivAt'`, `Sigma.ι_desc` become their replacements. One `Polynomial.ext` (`Connected/RootSpace`) is kept under `set_option linter.deprecated false`.
- Pruning: `EtaleHomotopy/ComplexPoints/SingularCech/SimplexComponent` keeps only `ptEval`, `continuous_ptEval`, `ptEval_map` and `connectedComponents_mk_eq`, which `Connected/PathComponents` uses; its singular-simplex part (`simplexAt`, `simplexComp`) is dropped, and with it the six files it alone needed (`SimplicialScheme/SingularBisimplicialSet`, `EtaleHomotopy/RigidCech/Basic`, `EtaleHomotopy/RigidCover/{Basic,Pullback,Simplicial}`, `Morphisms/Etale/Rigidity`). Their public Mathlib imports are carried over to `SimplexComponent`, since the files after it relied on them. `Tactic/Extensions` (Mathlib imports only, no declarations) is kept.
- Linter fixes: unused variables become `_`, `letI`/`haveI` become `let`/`have` in proofs (`ComplexPoints/Atlas`, `Connected/PathComponents`), and `omit [TopologicalSpace B]` before two lemmas of `Polynomial/SimpleRootLocalHomeomorph`.

When this repository moves to Lean v4.37, these copies can be replaced by a pinned `require` of StableAdams.
