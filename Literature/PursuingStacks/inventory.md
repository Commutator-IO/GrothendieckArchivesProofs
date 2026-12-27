# *Pursuing Stacks*, chapters I–IV: inventory of the statements precise enough to formalise

Step 1 of [issue #412](https://github.com/Commutator-IO/GrothendieckArchivesProofs/issues/412).
This file lists the statements of *Pursuing Stacks* about test categories, asphericity, basic
(fundamental) localisers and modelisers that are precise enough to be stated in Lean, with what
Mathlib, lean-pool and this repository already have, and a difficulty. Each statement is given in
one line, in our own words; the text is neither transcribed nor paraphrased, and the few words in
quotation marks are Grothendieck's terms.

## Sources and conventions

* **Published text.** A. Grothendieck, *À la poursuite des champs / Pursuing Stacks*, vol. I, ed.
  G. Maltsiniotis, Documents Mathématiques 20, SMF, 2022; and the edition by M. Carmona with
  U. Buchholtz, arXiv:2111.01000v2. Every statement below was checked against the LaTeX source of
  arXiv:2111.01000v2. **We have not seen the SMF volume**: the publisher's catalogue page, as
  recorded by the draft article `docs/homotopy-hypothesis/article.tex` of grothendieck-project,
  says that vol. I holds the first four chapters, sections 1–91 and 95–98; the arXiv edition calls
  its chapters Parts and puts §§ 1–13, 14–44, 45–66, 67–86 in Parts I–IV and §§ 87–109 in Part V.
  This inventory covers §§ 1–86, with a note on § 95 (the leaf kept in folder 114).
* **Citations.** Section numbers (§) are Grothendieck's own and are common to both editions; they
  are what Lean docstrings should cite. Numbers such as « Prop. 65.1 » or « Cor. 38.3 » are the
  arXiv edition's numbering of the unnumbered statements of a section, and « p. » is the
  typescript page printed in the margin of the arXiv edition; neither is checked against the SMF
  volume, so a docstring should cite « § 65, the first proposition of A) » rather than « 65.1 »
  until the SMF numbering is known.
* **Machine transcription.** The statements were located directly in the arXiv source, whose
  section labels make the machine transcription in KokunoYumeto/grothendieck-montpellier-archive
  unnecessary for this step; nothing here rests on it.
* **Library versions.** Mathlib `6c9a0a0` and lean-pool `107e1d5`; `lake-manifest.json` now pins
  lean-pool at `b3398b6`, where the modules used here are unchanged.

## Vocabulary and what already exists

| Grothendieck (§) | Modern name | Mathlib | lean-pool / GAP |
|---|---|---|---|
| `Cat`, `Â`, `A_{/F}` (§§ 28–30) | small categories, presheaves, category of elements | `Cat`, `Aᵒᵖ ⥤ Type u`, `CostructuredArrow yoneda F`, `Functor.Elements` | — |
| `i_A : Â → Cat`, `j_A = i_A^*` (§ 44 a) | category of elements and its right adjoint | — | `iAFunctor`, `iAStarFunctor`, `iAAdjunction` (lean-pool `HomotopyTheoryOfCategories/Presheaf`) |
| weak equivalence in `Cat` (§§ 17, 29) | Thomason weak equivalence (nerve is a weak homotopy equivalence) | `nerve`, `nerveFunctor`, `SSet`, `KanComplex`; no class of weak homotopy equivalences of simplicial sets or of small categories | `Winfty` (lean-pool), `Wmin` (GAP `Folder114`): the smallest basic localiser, by definition |
| aspheric category, aspheric map in `Cat` (§ 30) | `W`-aspherical category, `W`-aspherical functor (slices `A/b`) | for `W₀`: `Functor.Initial` (every `CostructuredArrow F b` connected) | `IsAspherical`, `IsAsphericalFunctor` (lean-pool `Localizer`) |
| `W_A`, weak equivalences of `Â` (§§ 29, 65) | `i_A⁻¹ W` | — | `presheafWeq` (lean-pool) |
| modelizer, model-preserving functor (§ 28) | category with a class `W` whose localisation is equivalent to `Hot`; functor inducing an equivalence of localisations | `MorphismProperty.Localization`, `Functor.IsLocalization`, `LocalizerMorphism`, `LocalizerMorphism.IsLocalizedEquivalence` | — |
| saturated, strongly saturated `W` (§§ 37, 48, 64) | two-out-of-three with retracts; `W` = arrows inverted by `W.Q` | `HasTwoOutOfThreeProperty`, `IsMultiplicative`, `ContainsIdentities` | — |
| basic localizer (§ 64), Loc 1)–3) (§ 72), Loc 4) (§ 81) | fundamental localiser (Maltsiniotis, Cisinski) and `π₀`-compatibility | — | `IsBasicLocalizer` (lean-pool), `LocalisateurFondamental` (GAP `Folder114`) |
| `W₀`, `W_∞` (§ 81) | functors bijective on `π₀`; minimal localiser | `Cat.connectedComponents`, `Functor.mapConnectedComponents` | `W₀`, `isBasicLocalizer_W₀`, `Winfty`, `Winfty_le`, `WNeg₁` (lean-pool); `W₀_localisateurFondamental`, `Wmin`, `Wmoins1_localisateurFondamental`, `Wmoins1_not_inclus_W₀` (GAP) |
| weak / local / strict test category (§§ 44, 65) | same names (Maltsiniotis 2005, Cisinski 2006) | — | `IsWeakTestCategory`, `IsLocalTestCategory`, `IsTestCategory`, `IsStrictTestCategory` (lean-pool), definitions only |
| `Δ`, `Δ_f`, `Δ̃`, cubes (§§ 34, 43) | simplex, semi-simplex, symmetric simplex, cube categories | `SimplexCategory`, `SemiSimplexCategory`; no symmetric simplices, no cube category | semi-simplex category is Reedy (lean-pool `CategoryTheoryToolkit`) |
| Lawvere element `L_A` (§§ 35, 44 b) | subobject classifier of `Â` (presheaf of sieves) | `Presheaf.classifier`, `HasClassifier (Cᵒᵖ ⥤ Type w)` | — |
| homotopy interval (§ 37), contractor / multiplicative interval (§§ 49, 51) | separated interval aspherical over the terminal object; interval with a multiplication having `δ₀` as unit and `δ₁` as zero | — | — |
| fibered / cofibered categories (§§ 47, 64 L 5) | Grothendieck fibrations | `Functor.IsFibered`, `Functor.IsPreFibered` | `IsGroupoidFibration` (lean-pool `Fibration`) |
| Grothendieck construction | — | `CategoryTheory.Grothendieck` | — |
| homotopy, contractibility and asphericity structures (§§ 51–60, 75–86) | — | — | — |

Two remarks on the existing definitions, for step 2:

* lean-pool's `IsWeakTestCategory` asks that `i_A^*` reflect and preserve weak equivalences and that
  the functor induced by **`i_A`** be an equivalence; the text's definition (§ 65 B, the first
  definition) asks that `A` be aspheric and that **`i_A^*`** be model-preserving, and the
  first proposition of § 65 B (and § 44 a, (i)–(viii)) shows these and several other forms
  equivalent. The equivalence of the two definitions is itself a statement to prove.
* lean-pool's `IsStrictTestCategory` asks that the localisation functor `Â → W_A⁻¹Â` preserve
  binary products; the text (§ 44 c (i)) asks it of `Â → Hot`, and proves the two equivalent only
  after admitting that `Cat → Hot` commutes with binary products (§ 44 c, footnote).

## Inventory

Difficulty: **F** formal, provable now from Mathlib and lean-pool's definitions; **M** needs new
definitions (intervals and homotopies in `Â`, the Lawvere object, `i_!`, products in `Â`) but no
comparison with spaces; **H** needs a substantial theory absent from Mathlib (weak homotopy
equivalences of small categories or simplicial sets, the Kan–Quillen model structure, cohomology
of topoi); **P** programmatic, not precise enough as written. « `W` » is a basic localizer; a
statement for ordinary weak equivalences only is marked `W_∞`. The last column says which step
of the issue the statement belongs to.

### Chapter I (§§ 1–13, the letter to Quillen)

No statement on test categories, asphericity or localisers: the chapter sets out the programme
(∞-groupoids, `n`-stacks) and ends with the definition of coherators (§ 13), which belong to step 4
and to the article's coherator section, not to this inventory: see [`coherators.md`](coherators.md)
for their comparison with Ara's definitions and lean-pool's `Model.lean`.

### Chapter II (§§ 14–44, test categories and test functors)

| § | Statement (our words) | Existing | Diff. | Step |
|---|---|---|---|---|
| 28 | A modelizer is a category with a class `W` that is exactly the class inverted by the localisation and whose localisation is equivalent to `Hot`; a functor between modelizers is model-preserving if it sends `W` into `W'` and induces an equivalence. | Mathlib localisation API | F (definitions) | 2 |
| 29 | Provisional definition: `A` is a test category if `i_A : Â → Cat` is model-preserving. | lean-pool `iALocalized` | F (definition) | 2 |
| 30 | Asphericity criterion: a functor `u : A → B` is aspheric iff every slice `A/b` is aspheric (taken as definition in the later sections). | lean-pool `IsAsphericalFunctor` | F | 2 |
| 30 | `(i_A j_A(B))/b ≅ i_A j_A(B/b)` over `B/b`; hence the counit `i_A j_A(B) → B` is a weak equivalence for all `B` iff it is aspheric for all `B` iff `A/j_A(B)` is aspheric whenever `B` has a final object. | lean-pool `iAAdjunction` | M | 2 |
| 31 | Conditions T 1)–T 3): `A` aspheric; every `a × b` (in `Â`) aspheric; an aspheric `I ∈ Â` with two disjoint subobjects isomorphic to the final object. | — | F (definitions) | 2 |
| 33 | Theorem: for `A` small, the composite `Â → Cat → Hot` commutes with finite products and is a localisation iff T 1)–T 3) hold (with a 1983 footnote saying (i) is too weak as stated). | — | H (`W_∞`); M in the `W`-relative form of § 65 D | 2 |
| 34 | A category with finite products (T 1')–T 2')) containing an interval with disjoint endpoints (T 3')) is a test category; `Δ̃` (non-empty finite sets), cubes with symmetries, and the subcategory of powers `I^n` are examples. | — | M | 2 |
| 35 | For a locally aspheric topos with a generating family of aspheric objects: any aspheric object aspheric over `e` ⇔ products of two aspheric objects aspheric ⇔ the same on generators; a totally aspheric topos is aspheric. | Mathlib `Presheaf.classifier` | H (topoi, Čech) ; M for `Â` | 2 |
| 35 | The Lawvere element is aspheric over `e` iff there is an interval aspheric over `e` with disjoint endpoints. (Also: a space is totally aspheric iff irreducible.) | — | M for `Â`; H for spaces | 2 |
| 36 | For `i : A → Cat` with each `i(a)` having a final object, `A` aspheric and `i^*(Δ₁)` aspheric over `e`, there is a natural aspheric map `A/C → C`. | — | M | 2 |
| 37 | Homotopy lemma: if `id_F` is homotopic, through a homotopy interval, to a constant map, then `F → e` is aspheric. | — | M | 2 |
| 37 | Comparison lemma for homotopy intervals: an object with a multiplication having unit `δ₀` and zero `δ₁`, receiving a map of intervals from a homotopy interval, is itself a homotopy interval; hence a homotopy interval exists iff the Lawvere element is one. | Mathlib `Presheaf.classifier` | M | 2 |
| 37 | Key result: for `i : A → Cat` with each `i(a)` having a final object, the map `A/C → C`, `(a, p) ↦ p(e_a)`, is a weak equivalence for all `C` under conditions a), and the further conditions b) make `A` a test category and `i` a test functor. | — | M (relative to `W`) | 2 |
| 38 | Corollaries: if `L_A` is aspheric over `e` and `A` is aspheric, `A` is a weak test category; if moreover `i^*(Δ₁)` is aspheric over `e`, then `i^*` and `i_A` are model-preserving; a map `i_!(I) → Δ₁` compatible with endpoints suffices. | — | M | 2 |
| 39 | If every `a ∈ A` is homotopic (through a homotopy interval) to a constant map, then `Â` is totally aspheric. Terminology: strict test categories, strict modelizers. | — | M | 2 |
| 40 | In `Cat`, the product of two weak equivalences is a weak equivalence; in particular `f × id_C`. | — | H (`W_∞`); M for a basic localizer with the relative Loc 3) | 3 |
| 41 | Role of the « inspiring assumption » (every autoequivalence of `Hot` is isomorphic to the identity) and of saturation. | — | P | — |
| 42 | If `M ⊆ Cat` is full and `i_A` factors through `M` for some test category `A`, then `(M, W ∩ M)` is a modelizer and `M → Cat` is model-preserving (e.g. posets). | — | M | 2 |
| 43 | `Δ` with its inclusion in `Cat` is a strict test category and a test functor; `Δ̃` is a strict test category, with test functor « non-empty subsets »; `Δ_f` is a weak test category but not a test category. | Mathlib `SimplexCategory`, `SemiSimplexCategory`, `nerve` | H (`Δ` needs asphericity of `Δ₁ × Δₙ`, § 34); F for « `Δ_f` not a test category » once local test is stated | 2 |
| 44 a | Weak test categories: eight conditions (i)–(viii) on `i_A`, `j_A` and the counit and unit, all equivalent to (ii)–(viii) and to (i) plus asphericity of `A`; (v) is the practical one. | lean-pool `IsWeakTestCategory` | M | **2** |
| 44 b | Local test categories: every `A/a` weak test ⇔ `A/F` weak test for aspheric `F` ⇔ a homotopy interval exists ⇔ `L_A` aspheric over `e` ⇔ `i_A j_A(C) → A × C` aspheric for all `C`. Test category = local test + aspheric. | lean-pool `IsLocalTestCategory`, `IsTestCategory` | M | **2** |
| 44 c | Strict test categories: `Â → Hot` commutes with binary products ⇔ test category with `Â` totally aspheric ⇔ T 2) plus a homotopy interval; neither of T 2), T 3) implies the other; `A/F` is test but not strict when `F` is an aspheric object with two disjoint non-empty subobjects (e.g. `Δₙ`, `n ≥ 1`). | lean-pool `IsStrictTestCategory` | M (the product statement needs `Cat → Hot` to commute with products, admitted in the text) | **2** |
| 44 d | Weak test functors and test functors `A → Cat`; proposition: for `i(a)` with final objects, « `i^*(Δ₁)` aspheric over `e` and `A` aspheric » ⇔ « a homotopy interval `I` with a map `i_!(I) → Δ₁` compatible with endpoints, and `A` aspheric », and both imply « `A` test and `i` weak test ». | — | M | **2** |
| 44, remarks | For a test functor with strict test category, `i_!` need not be model-preserving; open questions on whether `i_A` model-preserving forces weak test. | — | P | — |

### Chapter III (§§ 45–66, homotopy structures and contractibility structures)

| § | Statement (our words) | Existing | Diff. | Step |
|---|---|---|---|---|
| 45 | Recurring features of modelizers and modelizing functors. | — | P | — |
| 46 | For a weak test category `A` and `i : A → Cat`: `i^*` preserves weak equivalences ⇔ `i^*` preserves aspheric objects ⇔ `i` is a weak test functor (observation, for `M = Cat`). | — | M | **2** |
| 47 | A functor between two categories over `A`, cocartesian between cofibered (or cartesian between fibered) categories, which is a weak equivalence on each fibre, is a weak equivalence. | Mathlib `Functor.IsFibered` | M for `W` with the fibration axiom L 5); H for `W_∞` | **2** |
| 48 | Abstract homotopy notions for `(M, W)`: saturation a′)–c′); the homotopy lemma restated (homotopic maps have equal images in `W⁻¹M`, and one is in `W` iff the other is). | Mathlib localisation | M | 3 |
| 49 | Contractible homotopy intervals; when a Lawvere element exists it is a contractible and « strict » (multiplicative) homotopy interval. | — | M | — |
| 51 | Four basic homotopy notions (homotopy relation, homotopisms, homotopy intervals, contractibility) and the proposition: `X` with a section and with `Hom(X, X)` is contractible iff its contractor is; consequences for `Hom(Y, X)` and `Hom(X, Y)`; two corollaries on homotopisms and homotopic sections. | — | M | — |
| 52–53 | Corrections; compatibility of a functor with a homotopy structure. | — | M | — |
| 54 | For `W` saturated, a homotopy structure generated by `W`-aspheric intervals is compatible with `W`; the homotopy structure `h_W` and its maximality among compatible structures. | — | M | — |
| 55–56 | Maps between homotopy structures; working plan on canonical modelizers. | — | M / P | — |
| 57 | For `M` totally `0`-connected and `W` saturated: `h_W` equals the canonical structure (from `0`-connected intervals) iff two conditions hold; equivalent forms of contractibility via `Hom(Y, X)`. | — | M | — |
| 58 | A condition implying total `0`-connectedness; the category `Cat` modulo homotopy. | — | M | — |
| 59 | `Spaces` as a « next best » modelizer. | — | H / P | — |
| 60 | For a strictly totally aspheric topos, the weak equivalences are « geometric » and `h_W` is the canonical homotopy structure, generated by `0`-connected intervals from any `0`-connected generating set; start of the axioms on `W`. | — | H (topoi); M for `Â` | — |
| 61 | The « key result » revised: slices of `A/C → C` are `A/G` for a fibre product `G`; the map is weakly aspheric iff `i^*(t) : i^*(Fl(C)) → i^*(C)` is `W_A`-aspheric. | — | M | 2 |
| 62 | Under conditions on `W` and `A` aspheric over `e`, with each `i(a)` contractible: `W = f_i⁻¹(W)` for `f_i = i_A i^*`, and consequences. | — | M | 2 |
| 63 | If weakly aspheric maps of `Cat` are in `W`, a map `u` of `Â` is `W_A`-aspheric iff `i_A(u)` is weakly aspheric. | lean-pool `presheafWeq` | M | 2 |
| 64 | Saturation and strong saturation; axioms L 1) saturation, L 2) homotopy, L 3) final object, L 3′) interval, L 4) localisation, L 5) fibration; L 2) ⇒ L 3) ⇒ L 3′), and L 3) ⇒ L 2) under L 1), L 4); **definition of a basic localizer: L 1), L 3), L 4)**; L 5) with L 3′) and L 1) gives L 2) and L 4). | lean-pool `IsBasicLocalizer` (relative form of L 4)); GAP `LocalisateurFondamental` | F | **3** |
| 64 | Extra properties a) `f ∈ W ⇒ π₀(f)` bijective, a′), b) finite sums, c) finite products, d) opposite categories; if L 1), L 2) hold then `h_W` is the canonical homotopy structure unless `W⁻¹Cat` is trivial. | lean-pool `W₀` | F / M | **3** |
| 64 | For a basic localizer, a `W`-aspheric category `C` is aspheric over `e` (`C × A → A ∈ W` for all `A`). | lean-pool `IsBasicLocalizer` | F | **3** |
| 65 A | Totally `W`-aspheric `Â`: four equivalent conditions (products of objects of `A` aspheric; objects of `A` aspheric over `e`; products of aspheric objects aspheric; aspheric objects aspheric over `e`); L e) Mayer–Vietoris axiom. | GAP `Folder114.TotalementAspherique` (for the first form) | M | **2** |
| 65 B | Weak `W`-test category (definition) and four equivalent conditions. | lean-pool `IsWeakTestCategory` (other form) | M | **2** |
| 65 C | `W`-test and local `W`-test categories; local test ⇔ `L_Â = i_A^*(Δ₁)` aspheric over `e` ⇔ a separated interval aspheric over `e` exists; test ⇔ local test and `A` aspheric. | lean-pool `IsLocalTestCategory`, `IsTestCategory` | M | **2** |
| 65 D | Strict `W`-test category: four equivalent conditions (including T 1)–T 3) for `W`). | lean-pool `IsStrictTestCategory` (other form); T 1)–T 3) ⇒ strict: `isStrictTestCategory_of_separatingInterval` ([`TotallyAspheric.lean`](TotallyAspheric.lean)) | M | **2** |
| 65 E–F | Weak `W`-test functors and `W`-test functors with values in a modelizer; two theorems for `i : A → Cat` with contractible values (assuming L 5)): equivalent characterisations, and with `Â` totally aspheric, « `i^*` preserves `W` » suffices. | — | M | 2 |
| 66 | Terminology revised. | — | P | — |

### Chapter IV (§§ 67–86, asphericity structures and canonical modelizers)

| § | Statement (our words) | Existing | Diff. | Step |
|---|---|---|---|---|
| 67 | Variance of `Hot_A` in `A`; asphericity of a functor `i : A → B` in terms of `λ_i`, `i^*`, `i_A i^*`. | — | M | 3 |
| 68–71 | Digressions (« new continent », derivators, cohomological properties, group objects). | lean-pool `Derivator` (definitions) | P | — |
| 72 | **Loc 1)** mild saturation, **Loc 2)** homotopy condition `Δ₁ × X → X ∈ W`, **Loc 3)** localisation over a base; the text notes it uses Loc 3) only over the identity for now, and does not know whether that weak form implies the general one. | lean-pool `IsBasicLocalizer` (general Loc 3), final object instead of Loc 2)); GAP `LocalisateurFondamental` | F | **3** |
| 72 | For `i : A → B`: equivalent forms of `W`-asphericity (all `A/F → B/F` in `W`, or aspheric; same for representables; `i^*` preserves aspheric objects; …); all equivalent when `A`, `B` are aspheric pseudo-test categories. | lean-pool `IsAsphericalFunctor` | M | 3 |
| 72 | An aspheric `i` with `Â` totally aspheric makes `B̂` totally aspheric; an aspheric map from a totally aspheric category to a local test category makes both strict test categories. | — | M | 2 |
| 72 | Aspheric maps are stable under composition, have the right-cancellation property, contain isomorphisms, and are stable under base change along fibrations. | lean-pool `mem_of_isAsphericalFunctor` | F / M | 3 |
| 73 | A left adjoint between small categories is aspheric. | lean-pool `mem_of_isLeftAdjoint` (in `W`, not « aspheric ») | F | 3 |
| 74 | External products `F ⊠ G` of aspheric objects (and maps) are aspheric; products of totally aspheric categories are totally aspheric; `A × B` is local test if `A` is, test if `A` is and `B` aspheric, strict test if `A` is strict and `B` totally aspheric. | — | M | 2 |
| 74 | The diagonal `A → A × A` is aspheric iff `A` is totally aspheric; corollaries on `(i, i')` and `i ⊠ i'`; a lemma on presheaves on `A × A′`. | — | M | 2 |
| 75 | Asphericity structure on `M` (aspheric objects detected by `i^*` for some `i : A → M`); testing functors; the induced `W_M` is mildly saturated and independent of `(A, i)`; aspheric maps between aspheric objects. | — | M | — |
| 76–77 | Totally aspheric asphericity structures; the canonical functor `Hot_M → Hot`. | — | M | — |
| 78 | Modelizing asphericity structures: six equivalent conditions on `i : A → M`; a final object of a modelizing structure is aspheric (so pseudo-test categories are aspheric); pseudo-test functors; totally and locally aspheric functors. | — | M | — |
| 79 | Asphericity structure generated by a contractibility structure; the theorem characterising `i : A → M` with contractible values; corollaries on test functors and multiplicative intervals. | — | M | — |
| 80–81 | Canonical modelizers; **Loc 4)**: `f ∈ W ⇒ π₀(f)` bijective; **`W₀` is the coarsest basic localizer with Loc 4)** and **`W_∞`, the intersection of all basic localizers, is the finest**; the map from contractibility structures to `W`-asphericity structures, functorial in `W`. | lean-pool `W₀`, `Winfty`, `Winfty_le`; GAP `W₀_localisateurFondamental`, `Wmin`, `Wmin_inclus` | F | **3** |
| 82 | Injectivity of contractibility structures into `W`-asphericity structures, for `W` satisfying Loc 4); lemmas on homotopic sections; `π₀` of contractibility structures and of `Hom(X, Y)`. | — | M | — |
| 83–84 | Tautologies on the image; morphisms of asphericity structures induce equivalences of localisations when modelizing. | — | M | — |
| 85 | Left exactness of `f_!`: commutation with binary products iff on representables; if `A ⊆ Cat` generates by strict epimorphisms, `i_! : Â → Cat` commutes with finite products and some fibre products. | Mathlib left Kan extensions, `Presheaf` colimits | M | — |
| 86 | Bimorphisms of contractibility structures (« scholie »). | — | M / P | — |

## Notes for steps 2 and 3

**Three lists of axioms on `W`.** § 64 gives L 1)–L 5) and a)–d) (with L e) in § 65 A) and defines a
basic localizer by L 1), L 3), L 4); § 72 gives Loc 1)–3), « to be kept from now on », with the
homotopy condition as Loc 2) instead of the final-object axiom; § 81 adds Loc 4). The
« mild saturation » of § 72 includes the retract condition, while § 37 (about `p. 59`) calls mild
saturation only isomorphisms and two-out-of-three, the retract condition being « slightly
stronger ». GAP's `LocalisateurFondamental` (folder 114) and lean-pool's `IsBasicLocalizer` take
Maltsiniotis's LA–LC: retract condition, final-object axiom, and the localisation axiom over a
base (the strong form of § 72 Loc 3)). Step 3 should prove that this is equivalent to the text's
Loc 1)–3) (§ 64 gives the implications needed in the absolute form of L 4)).

**Loc 4) excludes `W₋₁`.** Loc 4) asks that every `f ∈ W` be bijective on `π₀`, i.e. `W ⊆ W₀`,
and the text itself glosses it so (§ 95, about p. 349). The class `W₋₁` contains the functor from
the two-point discrete category to `e`, which is not bijective on `π₀`
(`Folder114.Wmoins1_not_inclus_W₀`): so `W₋₁`, and the class of all functors, do not satisfy
Loc 4). This settles, at the level of the text, the open point of the article (§ 3, for
Proposition 114): the hypothesis `W ⊆ W₀` under which GAP proves (ii) ⇒ (iii)
(`Folder114.proposition4_ii_iii`) is exactly the page's Loc 4). Step 3 writes this in Lean: Loc 1)–4) in
`Literature/PursuingStacks/Localizers.lean` (with `IsBasicLocalizer W ↔ Loc 1) ∧ Loc 2) ∧ Loc 3)`),
and `Folder114.proposition4_loc4`.

**The leaf of folder 114 and the published p. 350.** The typed leaf numbered 350 kept in folder 114
(transcription `transcripts/114/batch-01.fr.tex`, p. 3) is not the text that the arXiv edition
prints as typescript p. 350. Both begin with the same condition on `i^*(C)` and `0`-connected
objects and the conclusion « strict test category », but the arXiv p. 350 (§ 95, the proposition
numbered 95.4 there, and its proof) has no « Proposition 4 » on total `W`-asphericity, and the
leaf's sentences on it (the condition « really depends on `W` ») are not in the arXiv text of
§§ 95–98. The leaf looks like a state of the page that was retyped; we have not seen the SMF
volume, which may differ. The `@[montpellier "114, 3"]` statements stay tied to the leaf, not to
§ 95.

**What step 2 can do without spaces.** In the `W`-relative form of § 65, with `W` a basic
localizer (lean-pool's `IsBasicLocalizer`), the statements of § 44 marked M, § 46, § 47 under the
fibration axiom, § 63 and § 65 A–D need no comparison with spaces. Their common ingredients, not
yet in Lean, are: products and the terminal object of `Â` seen through `i_A`, intervals with
disjoint endpoints in `Â`, homotopies `I × F → F`, and the Lawvere object as `i_A^*(Δ₁)` (or
Mathlib's `Presheaf.classifier`). Anything stated for « weak equivalences » without a `W`, and the
examples `Δ`, `Δ̃`, cubes (which need the asphericity of products of simplices, § 34), are for later.

## References

* A. Grothendieck, *À la poursuite des champs*, vol. I, ed. G. Maltsiniotis, Documents
  Mathématiques 20, SMF, 2022 (not seen).
* A. Grothendieck, *Pursuing Stacks*, ed. M. Carmona with U. Buchholtz, arXiv:2111.01000v2, §§ 1–86
  and § 95.
* G. Maltsiniotis, *La théorie de l'homotopie de Grothendieck*, Astérisque 301 (2005).
* D.-C. Cisinski, « Le localisateur fondamental minimal », Cahiers Top. Géom. Diff. Catég. 45
  (2004), 109–140.
* D.-C. Cisinski, *Les préfaisceaux comme modèles des types d'homotopie*, Astérisque 308 (2006).
* lean-pool `LeanPool/HomotopyTheoryOfCategories` (at `107e1d5`); GAP
  `Grothendieck/CategoryTheory/Folder114.lean`.
