/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart03c

/-!
# Buffalo, algebraic geometry, part 03: 11 June 1973 (from 8:43:41) – 12 June 1973 (to 1:36:31)

The entries of `docs/buffalo-ag/index.tex` lines 356–491, split by video into `Part03a`
(`51wmmpHand0`, 8:43:41–10:30:48), `Part03b` (`_lTf_L0yvrU`, 3:45:53–4:59:18) and `Part03c`
(`thSz9ZHDK9o`, 0:01:06–1:36:31), all in the namespace `Buffalo.AG.Part03`, on top of the
framework of `Buffalo.AG.Part01`. The status of each entry is in
`docs/buffalo-ag/lean/Part03.json`.

## Main results

* `descent_exact`, `thm_35250`: faithfully flat descent in degrees 0 and 1 for every module, by
  base change to `A'` and a contracting homotopy.
* `prop_37263`: the faithful flatness of `A → ∏ A_{f_i}` for a covering.
* `prop_1836`: the injectivity of `Spec` on epimorphisms of rings.
* `prop_33240`: the surjectivity and non-injectivity of `Spec(A ⊗_K B) → Spec A × Spec B`.
* `ex_34080`, `ex_34212`, `ex_34277`, `ex_33562`: the points and closed sets of the affine line
  and the fibres of the plane over it.

## Not formalised

No carrier in mathlib: complex analytic spaces and `X^an` (`37782`, `37848`). The homotopies
between Čech complexes of two coverings (`37068`) are `prop_37068` in `Part03a`, through code
vendored from AxiomMath/StableAdams (`Vendored/StableAdams`); the equal Čech cohomology, on the
cochain complexes of entry 36021, is `cechComplex_homotopyEquiv`.

## References

* the Buffalo lectures on algebraic geometry (1973), 11 June 1973 (from 8:43:41) – 12 June 1973
  (to 1:36:31), videos `51wmmpHand0`, `_lTf_L0yvrU` and `thSz9ZHDK9o`
  (`docs/buffalo-ag/index.tex`, lines 356–491)
-/

@[expose] public section

