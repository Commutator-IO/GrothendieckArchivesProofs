/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

/-!
# *La Longue Marche à travers la théorie de Galois*: the statements on the étale `π₁`, not stated

Step 4 of issue 413. The statements of folders 140-1 to 140-4 and 141 that need the étale
fundamental group of curves (or of the moduli stacks `M_{g,ν}`) with its outer Galois action,
class **Ét** of `docs/review/folder-140-inventory.md`. None can be stated faithfully with Mathlib
and the Stacks library alone: Mathlib has Galois categories, fibre functors and profinite groups,
but not the étale fundamental group of a scheme with its functoriality, not the outer action of
`Gal(K̄/K)` on the geometric fundamental group of a curve over `K`, and not the moduli stacks. (Free
profinite groups are available: Mathlib has the profinite completion of a group with its universal
property, and `Grothendieck/GroupTheory/Folder140_2Profinite.lean` proves the statements of pp. 117,
492, 495 and 497 of folder 140-2 on them.) For each statement: our page (the archivists'
numbering, « G. » for Grothendieck's own), the statement in our words, its status, and what is
missing beyond that common core. A page « located via Kokuno » was found through
KokunoYumeto/grothendieck-longue-marche (edition 18, AI-produced, checked by no person) and has not
been read on the facsimile; its statement is recorded as Kokuno's transcription reads it, pending
that check.

Elementary consequences that Mathlib can state are in `Grothendieck/GroupTheory/Folder140_*.lean`
and `Grothendieck/LinearAlgebra/Folder140_3.lean`; the conjecture of folder 143 on `Out°_lac`,
which the « conjecture fondamentale » below repeats, is in `OpenProblems/ModuliGalois.lean`.

## Not formalised

### Folder 140-2 (Grothendieck's pp. 1–292)

* p. 19 (G. 8), Lemme 5.2 (located via Kokuno): for a curve `U = X − S` over an algebraically
  closed field `Ω`, `X` proper smooth of genus `g` and `card S = n`, `π₁(U)` is non-abelian iff
  `2g − 2 + n > 0`. Status: true in characteristic 0 (the profinite completion of the topological
  fundamental group, by Riemann's existence theorem, SGA 1 XIII). In characteristic `p > 0` the
  étale `π₁` of the affine line is already non-abelian, so the statement is about the tame or
  prime-to-`p` group there. Missing: the étale `π₁` of a curve and its comparison with the
  topological one.
* p. 22, Conjecture 5.5 and 5.5 bis (checked): the anabelian conjecture, `X ↦ (π₁(X) → π₁(K))` is
  fully faithful on anabelian (hyperbolic) curves over fields of finite type over `ℚ`; a margin
  marks part of it « un peu faux » and refers to § 7. Status: proved for hyperbolic curves (genus
  0: Nakamura; affine: Tamagawa; general, and over sub-`p`-adic fields: Mochizuki). Missing: the
  category of `π₁(K)`-outer extensions and the functor to it.
* p. 34, Conjecture « bordélique » 7.1 (located via Kokuno): the same for pairs `(X, S)`. Status:
  not compared with the literature here. Missing: as for 5.5, with the inertia at `S`.
* p. 128, Proposition (located via Kokuno): the cohomology of `U_ét` is computed on the Galois
  side when `H^i(ℰ, F) ≃ H^i(U_ét, F)`. Status: a conditional statement as transcribed; not
  compared. Missing: étale cohomology of curves (Mathlib has none) and the cohomology of the
  classifying topos of a profinite group.
* pp. 340, 355, the « conjecture fondamentale » (checked on p. 340, where it would identify the
  abelianised arithmetic group with `Ẑ^*` through the cyclotomic character): the arithmetic
  groups `Γ_{g,ν}` (outer automorphisms of `π̂_{g,ν}` respecting the loop structure, modulo the
  Teichmüller group) are all `Gal(ℚ̄/ℚ)`. Status: open; it is the conjecture of folder 143
  recorded in `OpenProblems/ModuliGalois.lean`, whose missing pieces apply here.
* pp. 345, 348, Lemme (margin « pas prouvé ») and Corollaire `Γ_{g,ν} ≃ Γ_{g,ν−1} ≃ ⋯` (located
  via Kokuno). Status: reading-dependent; the page itself marks the lemma as unproved. Missing:
  as above, and the forgetful maps `M_{g,ν} → M_{g,ν−1}` with their effect on `π₁`.
* p. 478 (checked): `Γ_ℚ → Γ_{0,3}` is expected to be an isomorphism, which he hopes to show
  from « le résultat du russe » that Deligne pointed out to him (presumably Belyi's theorem). Status: open
  for the surjectivity onto the group of loop-preserving outer automorphisms of `F̂₂` (the
  `(0, 3)` case of the « conjecture fondamentale »); the injectivity is Théorème 1 below.
* p. 482, Conjecture (located via Kokuno): the loop structure of `π` is the only one invariant
  under `Γ⁺`. Status: not compared with the literature here. The loop structures of the profinite
  groups of type `(g, ν)`, `ν ≥ 1`, are in `Grothendieck/GroupTheory/Folder140_2Loops.lean`.
  Missing: `Γ⁺` and its action.
* p. 490 (G. 249), Théorème 1 (checked): `Gal(ℚ̄/ℚ) → Autext_lac(Π̂_{0,3})` is injective, by
  Belyi's theorem. Status: true (Belyi, 1979, with the standard deduction). Missing: the outer
  Galois action on `π̂₁(ℙ¹_ℚ̄ − {0, 1, ∞})` and Belyi's theorem itself (every curve over `ℚ̄` is a
  cover of `ℙ¹` ramified over three points).
* pp. 490, 492, 494, Lemmes 1, 3, 4 (checked on pp. 490, 492): the steps of the proof of
  Théorème 1 (for `x ∈ U_{0,3}(ℚ)` the kernel of the action acts trivially, and so on). Status:
  parts of a proof of a known theorem. Missing: as for Théorème 1.
* p. 496, Corollaire 1 of Théorème 1 (checked): for a smooth curve `X` over a finite extension
  `K` of `ℚ`, there is a non-empty open `V ⊂ X` on whose `π₁(V_K̄)` the outer action of
  `Gal(K̄/K)` is faithful; faithfulness on `π₁(X_K̄)` itself, for `X` anabelian, is only presumed
  (« je présume », « à défaut de pouvoir le prouver »). Status: the presumed statement is true
  (affine hyperbolic curves: Matsumoto; proper hyperbolic curves: Hoshi and Mochizuki).
  Missing: as for Théorème 1, for an arbitrary curve.
* pp. 498–499, Corollaire 2 (checked on p. 498, where it begins): over a field of characteristic
  0, faithfulness of the outer action on `π₁(U)` passes to `π₁(V)` for every geometrically
  connected étale cover `V` of `U`; the proof rests on a Lemme 5 whose key step a margin marks
  « pas prouvé ! » (p. 499, checked). Status: not compared with the literature here; the Lemme 5 and
  its key step are proved for free profinite groups, i.e. for affine curves, in
  `Grothendieck/GroupTheory/Folder140_2Profinite.lean`.
* p. 505, Proposition (checked): `Γ_ℚ` acts faithfully (outer action) on `Π̂′_{0,3}`, the
  profinite completion of the quotient of `Π_{0,3}` by `ℓ₁² = ℓ_∞³ = 1` (the cartographic group
  of oriented maps, `≃ ℤ/2 * ℤ/3`); the page deduces it from Théorème 1 through the
  finite-index subgroup `Π_{0,3}`. Status: not compared with the literature here. Missing: as
  for Théorème 1, and the completion of a free product.
* p. 529, Théorème (checked): `Γ_ℚ` acts faithfully on `𝒯̂⁺_{1,1} = SL(2, ℤ)^` and on
  `𝒯̂⁺_{1,1}/±1`; Corollaire: `Γ_ℚ → Γ_{1,ν}` is injective, hence (with the conjecture) an
  isomorphism. Status: the faithfulness is not compared with the literature here; the
  « hence isomorphisms » rests on the « conjecture fondamentale », open. Missing: the stack
  `M_{1,1}` over `ℚ` and its étale `π₁`.
* pp. 542, 543, Proposition (checked on p. 542): exactly two critical orbits of `Γ_n` on
  `M_{1,1}[n]`, with stabilisers `ℤ/4` and `ℤ/6`, the automorphism groups of the « anharmonic »
  elliptic curves; Corollaire for `Γ′_n`. Status: classical (`j = 1728` and `j = 0`). The
  orders of the generators are in `Grothendieck/GroupTheory/Folder140_2Orders.lean`. Missing:
  the moduli schemes `M_{1,1}[n]` with their `Γ_n`-action and its ramification.
* p. 556 (located via Kokuno): `π₁(M_{1,1})` is a central extension of `π₁(M′_{1,1})` by
  `{±1}`. Status: classical over `ℂ` (`SL(2, ℤ) → PSL(2, ℤ)`); not checked over `ℚ` here.
  Missing: the étale `π₁` of a stack and the rigidification `M′_{1,1}`.

### Folder 140-3 (G. 293–650)

* G. 297–307, § 39 (located via Kokuno): congruence properties of the action of `Γ_ℚ` on
  `Π̂_{0,3}`, and the homomorphism `N_{1,1} → GL(2, Ẑ)`. Status: not compared with the literature
  here. Missing: as for Théorème 1 of 140-2, and the profinite completion of `SL(2, ℤ)` with its
  congruence quotient.

### Folder 140-4 (G. 650bis–787)

* p. 136, Théorème (located via Kokuno): a pro-étale pro-covering `U_∞` of `(U_{0,3,ℚ}, 𝔖₃)`.
  Status: not compared with the literature here. Missing: pro-étale covers and the quotient stack
  `(U_{0,3}, 𝔖₃)`.
* pp. 173–178 (checked on p. 173): a programme for Fermat's last theorem through the non-existence
  of splittings (sections of `π₁(X) → Gal`) other than those at infinity, via nilpotent
  approximations of `π₁`. Status: a programme, not a theorem; Fermat's last theorem was proved
  by other means (Wiles, Taylor–Wiles). Missing: sections of the fundamental exact sequence and
  the nilpotent quotients of `π̂₁`.

### Folder 141 (*Autour de…*)

* pp. 3, 5 (not checked): the Kummer sequence `0 → Γ(𝒪^*)/n → H¹(X, μ_n) → Pic(X)[n] → 0`.
  Status: classical (étale cohomology, from the Kummer sequence `1 → μ_n → 𝔾_m → 𝔾_m → 1` with
  `n` invertible). Missing: étale cohomology of schemes in Mathlib.

## References

* A. Grothendieck, cotes 140-1 to 140-4 and 141, *La Longue Marche à travers la théorie de
  Galois* (1981), pages as above
* `docs/review/folder-140-inventory.md`, `docs/review/folder-140-concordance.md`
* G. V. Belyi, On Galois extensions of a maximal cyclotomic field, 1979
* S. Mochizuki, The local pro-`p` anabelian geometry of curves, 1999
* M. Matsumoto, Galois representations on profinite braid groups on curves, 1996
* Y. Hoshi, S. Mochizuki, On the combinatorial anabelian geometry of nodally nondegenerate outer
  representations, 2011
-/
