# Vendored: AxiomMath/EnumerativeCombinatorics

These files are verbatim copies from [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics), commit `21382f1`, which formalises Stanley's *Enumerative Combinatorics* under the Apache License 2.0 (see `LICENSE` here, and `NOTICE` at the root). Upstream builds them on Lean v4.33.0 with Mathlib `db584cd`.

They are the chain of `Tree/Dissection/Bijection`, dissections of polygons and their dual trees, wanted for folder 152 (issue #133). The module names are kept (`EnumerativeCombinatorics.*`).

**Status:** ported to Lean v4.36.0 and this repository's Mathlib (`6c9a0a0`), built with this repository's options (warnings are errors, Mathlib's standard linters). The changes against upstream:
- `Definitions.lean` is cut down from 7 348 to 2 122 lines. Only the declarations used by this chain are kept: 142 constants of 1 627, found from the compiled environment, with what their proofs use. The sections and variables that served only removed declarations are dropped too.
- API changes in Mathlib:
  - `Finsupp.mapDomain_apply` with an injectivity proof is now `Finsupp.mapDomain_apply_of_injective` (`Tree/Dissection/Glue`);
  - `FreeMonoid.length`, `FreeMonoid.length_mul` and `FreeMonoid.toList` as an equivalence are gone (`Definitions`);
  - `InformationTheory.UniquelyDecodable` is now `InformationTheory.IsUniquelyDecodable` (`Definitions`, `Digraph/FreeMonoidGF`);
  - an annotation in `Tree/Catalan` (`ncard_lowerDiagPaths`).
- Linter fixes:
  - `if_pos` and `if_neg` become `ite_eq_left` and `ite_eq_right`;
  - numeric projections become `.val` and `.property` (`PowerSeries/CompositionalInverse`, `Tree/PlantedForest`);
  - an unused `all_goals` (`Tree/Dissection/Basic`);
  - an unused simp argument (`NoncommutativeSeries/Basic`);
  - a line over 100 characters (`Tree/Dissection/Glue`).
- The upstream certificate (comparator against its `Challenge`) does not carry over to this copy. The main results (`exists_bijOn_sDissections_sTrees`, `ncard_polygonTriangulations`) depend only on `propext`, `Classical.choice` and `Quot.sound`.
