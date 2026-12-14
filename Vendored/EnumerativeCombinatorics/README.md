# Vendored: AxiomMath/EnumerativeCombinatorics

These files are verbatim copies from [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics), commit `21382f1`, which formalises Stanley's *Enumerative Combinatorics* under the Apache License 2.0 (see `LICENSE` here, and `NOTICE` at the root). Upstream builds them on Lean v4.33.0 with Mathlib `db584cd`.

They are the chain of `Tree/Dissection/Bijection`, dissections of polygons and their dual trees, wanted for folder 152 (issue #133). The module names are kept (`EnumerativeCombinatorics.*`).

**Status:**
- This commit only copies the files.
- They are not yet part of any Lake library, so they are not built.
- The port to Lean v4.36.0 and this repository's Mathlib (`6c9a0a0`) comes in a separate pull request. That PR adds the library to `lakefile.toml` and records every change to these files, so that the diff against upstream stays readable.
- The upstream certificate (comparator against its `Challenge`) does not carry over to this copy.
