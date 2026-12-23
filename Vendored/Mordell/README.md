# Vendored: AxiomMath/Mordell

These files are copies from [AxiomMath/Mordell](https://github.com/AxiomMath/Mordell), commit `d4598524f64807adfb258cf1b739e7178c7f9b1d` (`d459852`), the Lean formalisation of Faltings' theorem following Bombieri, *The Mordell conjecture revisited*, under the Apache License 2.0 (see `LICENSE` here, and `NOTICE` at the root). That commit is the head of the `bump-v4.36.0` branch of its pull request 4, not merged: it builds on Lean v4.36.0 with Mathlib `6c9a0a0` and Stacks `ea58435`, the pins of this repository.

Only 11 of its files are here (1,068 lines), the import closure of `Mordell.AlgebraicGeometry.VeryAmple.Twist`:
- `Attr` (the `faltings` tag attribute);
- `AlgebraicGeometry/Ample` (`Faltings.IsVeryAmple`: an embedding `φ : X ⟶ ℙⁿ_k` with `L ≅ φ^* 𝒪(1)`);
- `AlgebraicGeometry/ProjectiveSpace/{Embedding, MorphismOfSections}` and `AlgebraicGeometry/ProjectiveSpace/Segre/{Basic, ClosedImmersion, Product, ProductEmbedding, ProductPullback, Pullback}` (the Segre embedding `ℙʳ_S × ℙᵐ_S → ℙ^{rm+r+m}_S` and the pullback of `𝒪(1)` along it);
- `AlgebraicGeometry/VeryAmple/Twist` (`Faltings.eventually_isVeryAmple_tensorModules_tensorPowModule`: `M ⊗ L^{⊗ a}` is very ample for `a` large).

They import Mathlib and `StacksFrontier` only. Used for Buffalo entry 27219 (`Buffalo.AG.Part07.prop_27219_veryAmple`, in `Buffalo/AlgebraicGeometry/AGPart07AmpleMordell.lean`). The module names are kept (`Mordell.*`).

**Status:** verbatim copies, no file changed. They are built with Mordell's own options (`lakefile.toml`, library `Mordell`): `pp.unicode.fun`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `maxSynthPendingDepth = 3`, `weak.linter.mathlibStandardSet`, without `warningAsError`, since upstream builds them with warnings (the header linter on files without a copyright header, four uses of the deprecated `Projectivization.rep_nonzero` in `Segre/Basic`, one `haveI` in `Segre/Pullback`). The axiom check of the CI still covers them (prefix `Mordell`).

The rest of Mordell (abelian varieties, the Mordell conjecture itself) is not here. When its pull request 4 is merged, these copies can be replaced by a pinned `require` of Mordell, importing only these modules.
