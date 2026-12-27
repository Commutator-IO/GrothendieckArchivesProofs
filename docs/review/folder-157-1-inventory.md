# Folder 157-1 (*Les Dérivateurs*, chapters I–IV): inventory

Steps 2–3 of [issue #414](https://github.com/Commutator-IO/GrothendieckArchivesProofs/issues/414),
folder 157-1 only.

**Pages.** A page here is the archivists' page, i.e. the Montpellier PDF page minus one (the PDF
opens with a generated cover sheet); this is the edition's `\page{N}` convention. His own
pagination restarts with each chapter and is given as « his p. ». The facsimile is
`https://grothendieck.umontpellier.fr/157-1.pdf` (271 PDF pages, archivists' pages 1–270).

**Sources.** Statements were *located* with the AI transcription of KokunoYumeto
(`raw/clean_book/VI/pages/fr/157-1`, file `scanN` = our page `N − 1`), which is never used as
evidence. A row marked *facsimile* was checked on the facsimile page. The typed edition
(M. Künzer, with J. Malgoire and G. Maltsiniotis, `webusers.imj-prg.fr/~georges.maltsiniotis/groth/Derivateurs.html`)
is matched at chapter level only: its PDFs embed Type 3 fonts with no text layer, so the exact
section of each statement in it is not yet recorded.

`F157` is [`Grothendieck/CategoryTheory/Folder157Derivateurs.lean`](../../Grothendieck/CategoryTheory/Folder157Derivateurs.lean)
(namespace `Grothendieck.Folder157.Prederivator`).

## Structure

| Chapter | Title (typed edition) | Our pages | His pages | Typed edition |
|---|---|---|---|---|
| — | contents of the five folders, a question on `f^!` | 1–2 | — | — |
| I | Généralités sur les (pré)dérivateurs | 3–130 | 1–126, then unnumbered sheets 120–130 | `Der-ChI-234.pdf`, 76 pp. |
| II | Cofinalité (à droite et à gauche) | 131–245 | 1–99 (contents on p. 132: §§ 1–7) | `Der-ChII-234.pdf`, 65 pp. |
| III | Hom externes dans les dérivateurs | 246–258 | 1–12 | `Der-ChIII-567.pdf`, 10 pp. |
| IV | Diagrammes substantiels | 259–270 | 73–83 | `Der-ChIV-567.pdf`, 9 pp. |

Chapter II's own contents (p. 132): 1. Mise en train (his pp. 1–10); 2. locally filtering and
locally strictly 0-connected categories (11–36 ter); 3. cofinality and `W`-asphericity (37–49);
4. biaspheric functors (49–68); 5. formal dualities (69–83); 6. transporters, representabilisers
relative to `W` (83–89); 7. cofiltering and locally cofiltering morphisms (90–96).

## Chapter I: the definitions and the axioms

| Page | Statement (in our words) | Checked | Lean |
|---|---|---|---|
| 3 | `A(I) = Hom(I°, A)`, presheaves on an index category with values in a coefficient category; for `f : I → J`, `f* : A(J) → A(I)` and its successive adjoints | located | the presheaf convention is that of `F157.ofCategory` |
| 6 | a *dérivateur* on a sub-2-category `Dia` of `Cat` (possibly all of `Cat`) is a 2-functor `𝔻 : Dia° → Cat` with conditions; `f* : 𝔻(J) → 𝔻(I)`; assumed strict « pour simplifier » | facsimile | `F157.Prederivator` (with `Dia` = all small categories) |
| 7 | a 2-cell `u : f ⇒ g` gives `u* : g* ⇒ f*`; `(vu)* = u* v*`, `id* = id` | facsimile | `F157.Prederivator.map₂`, `map₂_comp`, `map₂_id` |
| 8 | first form of Der 1: every `f*` has a right and a left adjoint (`f_!`, `f^*`, `f_*`); left and right derivators | located | superseded by Der 3 of p. 37 |
| 9 | first form of Der 2: biadjoints for closed and open immersions; marginal `Dér 2'`: `𝔻(I ⊔ J) ≃ 𝔻(I) × 𝔻(J)` | located | superseded by Der 1 of p. 36 |
| 10–12 | the cartesian / cocartesian squares of a pair of complementary immersions, to be « globalised » as coefficients over `I × Δ₁ × Δ₁` | located | not formalised (heuristic) |
| 13 | the fundamental category `𝒜 = 𝔻(e)`; first form of Der 3: `𝔻(I) → Hom(I°, 𝒜)` is conservative; Cor.: so is `𝔻(I × J) → Hom(J°, 𝔻(I))` | facsimile | `F157.Prederivator.Der2` (in this form) |
| 14 | the prederivator of a category with equivalences: `ℳ_I = Hom(I°, ℳ)`, `Σ_I` the fibrewise equivalences, `𝒜_I = ℳ_I Σ_I⁻¹` | facsimile | `F157.sigmaI`, `F157.locMap`, `F157.locMap₂`, `F157.locMap₂_hcomp`, `F157.ofLocalization` (strict 2-functor) |
| 15 | `𝒜_I` is 2-functorial in `I`; « le plus fort » axiom is the existence of `f_!`, `f_*`, attributed to Thomason for Quillen model categories; unclear to Grothendieck whether `ℳ_I, Σ_I` comes from a model category; the derivator `HOT` | facsimile (top half) | 2-functoriality: `F157.ofLocalization`; the rest not formalised (see below) |
| 35 | the prederivator `𝔻_{ℳ,Σ}`, `𝔻_ℳ` for `Σ = ∅`; the 2-category `PREDER`; induced prederivators `𝔻_I = (J ↦ 𝔻(I × J))` | facsimile | `F157.ofCategory` (`Σ = ∅`); `𝔻_I` not formalised |
| 36 | dual prederivator `𝔻°(I) = 𝔻(I°)°`; **Der 1** a) `𝔻(I ⊔ J) → 𝔻(I) × 𝔻(J)` equivalence, b) `𝔻(∅)` final; Cor. for finite sums; **Der 2** `𝔻(I) → Hom(I°, 𝔻(e))` conservative | facsimile | `F157.Der1`, `F157.Der2`; `F157.ofCategory_der1`, `F157.ofCategory_der2` (Der 1, Der 2 for `𝔻_ℳ`, any `ℳ`); `F157.ofLocalization_der1` (Der 1 for `𝔻_{ℳ,Σ}` when `Σ` contains the identities; the page takes `Σ` « saturé », top of p. 36); `F157.ofLocalization_der2` (Der 2 for `𝔻_{ℳ,Σ}` when `Σ` is saturated and every `Σ_I` has a calculus of left fractions, hypothesis ours; `F157.ofLocalization_der2_right` with right fractions instead; for saturated `Σ` alone, `F157.sigmaI_of_isIso_fibre` covers morphisms `Q f`, and neither a proof nor a counterexample of the general case was found: with neither calculus, a morphism of `ℳ(I)[Σ_I⁻¹]` is a zigzag of arbitrary length, and the fibres of its pieces need not be invertible) |
| 37 | *dérivateur à gauche*: Der 1, Der 2 and the (g) axioms; **Der 3 (g)** right adjoints `f_*`, `(gf)_* ≃ g_* f_*`; Cor.: finite products in `𝔻(I)`; **Der 3 (d)** left adjoints `f_!`; the (g)/(d) convention | facsimile | `F157.Der3g`, `F157.Der3d`, `F157.IsLeftDerivator`, `F157.IsRightDerivator`; `F157.ofCategory_der3g`, `F157.ofCategory_der3d` (for `𝔻_ℳ` when `ℳ` has small limits, resp. colimits: Kan extensions; hypothesis ours); `F157.ofCategory_isLeftDerivator`, `F157.ofCategory_isRightDerivator`, `F157.ofCategory_isDerivator` |
| 38 | Der 4₀ (g), (d): for complementary immersions `i`, `j`, `i*i_* ≃ id`, essential image of `i_*`; marked « inutile comme axiome, va devenir un théorème » | facsimile | not formalised |
| 39 | **Der 4 (g)** (written « Der 5 », corrected to « Der 4 »): the base change `f_*(F)_y → Γ(X_{/y}, q*F)` is an isomorphism; the struck « Der 5 (g) » on constant coefficients | facsimile | `F157.Der4g`; its dual `F157.Der4d`; `F157.ofCategory_der4g`, `F157.ofCategory_der4d` (for `𝔻_ℳ` with small limits, resp. colimits: the comma squares are Guitart exact, `F157.overCell_guitartExact`, `F157.underCell_guitartExact`) |
| 40 | **Der 5 (g)**: for `α : X' → X` in Diag with every `x\X'` contractible, `Γ(X, F) → Γ(X', α*F)` is an iso (NB: `Γ(X, F) = f_*(F)` for `f : X → e`; the following lines, struck and marked « Faux ! », are not taken); **Cor. 1 (g)**: for `X` contractible (inserted) and `f : X → e`, `M → f_* f*(M)` is an iso | facsimile | for `𝔻_ℳ`: `F157.ofCategory_der5` (small limits; `Γ` is the limit, and `α` final, i.e. every `x\X'` connected, suffices), `F157.ofCategory_cor1` (any `ℳ`, `X` connected; `f*` is fully faithful, `F157.ofCategory_star_full`, `F157.ofCategory_star_faithful`) |
| 43 | **Cor. 5 (g)**: for `f : X → Y` fully faithful, `f* f_*(F) → F` is an iso (by Der 2 and the fibres `X_{/f(x)} ≃ X_{/x}`); **Cor. 3**: if `Z` has a final object `p : e → Z`, the canonical `f_*(F) → p*(F)` is an iso (`f : Z → e`) | facsimile | for `𝔻_ℳ`: `F157.ofCategory_cor5` (small limits), `F157.ofCategory_cor3` (any `ℳ`, via `F157.ofCategoryAdjunction`: `u ⊣ v` gives `u* ⊣ v*`) |
| 60 | Théorème 1 (`D`-costrict equivalences, three equivalent conditions); « Je vais renuméroter les 4 axiomes »: Dér 3 becomes the asphericity axiom | facsimile | not formalised |
| 61 | the renumbered list: Der 4 (g)/(d) existence of `f_*`/`f_!`, Der 5 (g)/(d) fibres of `f_*`/`f_!`; Théorème 2 | located | not formalised; `F157` keeps the numbering of pp. 36–39 |

## Chapter II: statements checked on the facsimile

Here `F157` names are in [`Folder157Ch2.lean`](../../Grothendieck/CategoryTheory/Folder157Ch2.lean)
(namespace `Grothendieck.Folder157`).

| Page | Statement (in our words) | Checked | Lean |
|---|---|---|---|
| 156 | **Définition 2.2**: `X` *faiblement filtrante à gauche* (*irréductible*): `X ≠ ∅` and any `a, b` receive arrows from a common `c`; b) *localement* so if every `X_{/a}` is; NB: such an `X` is `0`-connected, and the example `X = (0 ⇉ 1)` is weakly filtering but `X_{/1}` is not | facsimile | `F157.IsWeaklyCofiltering`, `F157.IsLocallyWeaklyCofiltering`, `F157.IsWeaklyCofiltering.isConnected`, `F157.walkingParallelPair_isWeaklyCofiltering`, `F157.not_isLocallyWeaklyCofiltering_walkingParallelPair` |
| 167 | **Lemme 2.10**: `S` cofiltering, `a, b ∈ S` ⇒ `a × b` is a `0`-connected object of `S^` | facsimile | `F157.lemma2_10` (connectedness of the category of spans `a ← x → b`, i.e. of elements of `a × b`; Mathlib's `Functor.initial_diag_of_isFiltered`) |

## Located, not yet checked on the facsimile

Labelled statements found with the transcription, by our page. Struck statements may be
included; nothing here is formalised.

* **Chapter I.** 40 (Remarque); 42 (Der 4 (g), Der 5 (g), Cor. 3 (g), Cor 1); 43 (Der 6 (g), in the margin); 44 (Remarque); 45 (Dér 6 (g)); 46 (Proposition); 47 (Prop); 48 (Proposition); 49 (Cor. 1, Cor 2, Théorème (g)); 55 (Prop. 1, Prop 2, Déf. 2); 56 (Proposition 2); 57 (Der 4 (g), Prop. 2'); 58 (Définition 3, Prop. 3, Der 5); 59 (Der 5' (g), Proposition 4, Der 4 (d)); 60 (Théorème 1, Dér 3); 61 (Der 5 (g), Théorème 2); 62 (Der 5 (d), Der 5 (g)); 63 (Cor. 1, Déf. 4, Cor. 2, Cor 2'); 64 (Corollaire 3, Prop. 5, Prop. 6); 65 (Th. 3); 68 (Proposition 1, Corollaire 1, Corollaire 2); 69 (Prop 1); 70 (Définition 1); 72 (Proposition 2); 74 (Définition 2, Proposition 3); 76 (Proposition 4, Cor, Proposition 5); 77 (Définition 3, Proposition 6); 78 (Lemme); 81 (Lemme); 90 (Der 3); 91 (Der 3); 92 (Proposition, Der 3, Définition); 93 (Der 3, Définition); 94 (Définition 1, Der 3, Prop. 1, Définition 2); 95 (Prop 2, Cor. 1); 96 (Prop 3, Cor. 2); 97 (Der 3, Prop. 4); 98 (Définition 3); 102 (Lemme); 104 (Der 3); 106 (Définition 1); 108 (Prop. 1, Prop. 1'); 109 (Définition 2, Prop 2, Prop. 3); 110 (Définition 3); 111 (Prop 6, Cor); 112 (Prop. 7, Définition 4); 113 (Prop. 8, Cor, Proposition 9); 114 (Définition 5); 118 (Proposition 10, Corollaire 1); 119 (Cor. 2).
* **Chapter II.** 139 (Prop); 142 (Proposition); 146 (Remarque); 155 (Proposition 2.1); 158 (Proposition 2.3); 159 (Définition 2.4, Proposition 2.5); 161 (Corollaire 2); 162 (Corollaire 2.8); 166 (Lemme 2.9); 169 (Corollaire 2.12); 170 (Définition 2.13); 171 (Cor. 2.14); 173 (Proposition 2.15); 175 (Corollaire 2.16, Corollaire 2.17); 176 (Corollaire 2.18); 177 (Prop. 2.19, Corollaire); 186 (Proposition 3.2); 188 (Définition 3.3, Corollaire 3.4); 195 (Proposition 4.1); 199 (Corollaire 4.2); 201 (Corollaire 4.3); 203 (Proposition 4.4); 208 (Corollaire 4.7); 210 (Corollaire 4); 216 (Proposition 5.1); 217 (Corollaire 5.2); 231 (Proposition 6.1); 234 (Définition 7.1, Remarque 7.2, Proposition 7.3); 235 (Corollaire 7.3, Remarque 7.4); 236 (Proposition 7.4); 237 (Lemme); 239 (Remarque 7.5).
* **Chapter III.** 250 (Théorème); 252 (Proposition).
* **Chapter IV** (pp. 259–270): the construction of *diagrammes substantiels* (objects of
  `𝔻(I)`, as opposed to diagrams `I° → 𝒜`), no labelled statement located.

## What Mathlib has

Bicategories, `Cat` as a strict bicategory, pseudofunctors and strict pseudofunctors, but no
bicategory dual reversing both 1- and 2-cells (`Bᶜᵒᵒᵖ` is noted as work in progress), hence the
direct definition of `Prederivator`. Localization of categories (`MorphismProperty.Localization`,
the strict universal property `Localization.Construction.lift`, `uniq`), mates
(`mateEquiv`), comma categories (`CostructuredArrow`, `StructuredArrow`) and Kan extensions.
No derivators, no homotopy category `Hot` of `Cat`, no fundamental localisers.

## Relation to Mathlib's homotopical algebra

What is formalised here sits on Mathlib as follows.

- `𝔻_{ℳ,Σ}(I) = ℳ(I)Σ_I⁻¹` is `MorphismProperty.Localization` of `Σ_I = W.functorCategory Iᵒᵖ`,
  the strict construction of `CategoryTheory.Localization.Construction`. Its strict universal
  property (`lift`, `fac`, `uniq`, `natTransExtension`) gives the strict 2-functor
  `F157.ofLocalization`. Any other localisation functor (`Functor.IsLocalization`) would give an
  equivalent prederivator, but only up to pseudo-natural equivalence.
- Der 1 for `𝔻_{ℳ,Σ}` is `Functor.IsLocalization.prod` (the localisation of a product, for
  morphism properties containing identities) together with
  `CategoryTheory.Localization.isEquivalence`.
- Der 3 and Der 4 for `𝔻_ℳ` are Mathlib's Kan extensions: `Functor.ranAdjunction`,
  `Functor.lanAdjunction`, and the base change morphisms `TwoSquare.ranBaseChange`,
  `TwoSquare.lanBaseChange`, which are invertible for Guitart exact squares
  (`TwoSquare.GuitartExact`, `Mathlib/CategoryTheory/GuitartExact/`). Der 4 is exactly the Guitart
  exactness of the comma squares `X_{/y}` and `y\X` (`F157.overCell_guitartExact`,
  `F157.underCell_guitartExact`).
- For `𝔻_{ℳ,Σ}` with `Σ ≠ ∅`, Der 3 asks for derived functors of `f*`. Mathlib has derived
  functors relative to localisations (`Functor.IsRightDerivedFunctor`, `Functor.totalRightDerived`,
  and the left versions, in `Mathlib/CategoryTheory/Functor/Derived/`), derivability structures
  (`LocalizerMorphism.IsRightDerivabilityStructure`), and model categories
  (`HomotopicalAlgebra.ModelCategory`, with the derivability structures of fibrant and cofibrant
  objects). It has no model structure on diagram categories `ℳ(I)` (projective or injective) and
  no theorem that `Ho(ℳ(I))` carries derived `f_*`, `f_!` for a model category `ℳ`. This is the
  result page 15 attributes to Thomason, and Grothendieck says there that he does not know whether
  `ℳ(I)` is itself a model category. So Der 3 and Der 4 for `𝔻_{ℳ,Σ}` are not formalised, and Der 2 only under a calculus of fractions (left or right).

