/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart02c

/-!
# Buffalo, algebraic geometry, part 02: 5 – 11 June 1973

The entries of `docs/buffalo-ag/index.tex` lines 218–355 (video `51wmmpHand0`, 4:56:31–8:34:57),
split by session into `Part02a` (5 June: closed subspaces, flatness and dual numbers, sums and
connectedness, points with values in fields, the Zariski topology, irreducible spaces), `Part02b`
(6 June: irreducible components, closed points, noetherian spaces, very dense subsets) and
`Part02c` (11 June, up to 8:34:57: group objects and Hopf algebras, complements on the spectrum),
all in the namespace `Buffalo.AG.Part02`. The status of each entry is in
`docs/buffalo-ag/lean/Part02.json`.

## Not formalised

No carrier in mathlib: the smoothness and rationality of reduced affine algebraic groups (entry
29738). The comparison between the Zariski connectedness of `X` and the connectedness of `X(ℂ)` in
the complex topology (entry 26013) is `prop_26013` in `Part02b`, through code vendored from
AxiomMath/StableAdams (`Vendored/StableAdams`).

## References

* the Buffalo lectures on algebraic geometry (1973), 5 – 11 June 1973, video `51wmmpHand0`,
  4:56:31–8:34:57 (`docs/buffalo-ag/index.tex`, lines 218–355)
-/

@[expose] public section

