# Folder 157-2 (*Les Dérivateurs*, chapters V–VIII): inventory

Step 3 of [issue #414](https://github.com/Commutator-IO/GrothendieckArchivesProofs/issues/414),
folder 157-2. Same conventions as [the 157-1 inventory](folder-157-1-inventory.md).

**Pages.** A page here is the archivists' page, i.e. the Montpellier PDF page minus one. His own
pagination restarts with each chapter and is given as « his p. ». The facsimile is
`https://grothendieck.umontpellier.fr/157-2.pdf` (442 PDF pages, archivists' pages 1–441).

**Sources.** Statements were *located* with the AI transcription of KokunoYumeto
(`raw/clean_book/VI/pages/fr/157-2`, file `scanN` = our page `N − 1`), which is never used as
evidence. A row marked *facsimile* was checked on the facsimile page.

`P` is [`Grothendieck/CategoryTheory/Folder157PathCategory.lean`](../../Grothendieck/CategoryTheory/Folder157PathCategory.lean)
(namespace `Grothendieck.Folder157.Phi`).

## Structure

The chapter title sheets and the first page of each chapter were checked on the facsimile.

| Chapter | Title (on the title sheet or first page) | Our pages | His pages |
|---|---|---|---|
| V | « Catégories de Chemins et localisation »; first page « Catégories localisées et théorie homotopique » | 1–53 | from 1 (p. 2) |
| VI | « HOT »; first page « Le dérivateur HOT », dated 14.11.90 in the margin; p. 55 is a table of contents with page references | 54–257 | from 1 (p. 56) |
| VII | « Catégories de chemins (2) »; first page « Catégories de Chemins (nouvelle version) » | 258–431 | from 1 (p. 259) |
| VIII | « intégration des 1-types d'homotopie relatifs » | 432–441 | from 1 (p. 433) |

## Chapter V: statements checked on the facsimile

| Page | Statement (in our words) | Checked | Lean |
|---|---|---|---|
| 2 | The path category `Φ`: objects `ℤ`, one non-identity arrow `u_α` per `α ∈ ℤ`, an ordered set, the zigzag `⋯ -1 ← 0 → 1 ← 2 → ⋯`; `Φ_n` the full subcategory on `-n ≤ α ≤ n`; `Φ₁ = {-1 ← 0 → 1}` | facsimile | `P.instPartialOrder`, `P.Sub`, `P.phi1` |
| 3 | The retractions `ρ_{n,m} : Φ_m → Φ_n` (identity on `Φ_n`, `n` above, `-n` below) make `(Φ_n)` a projective system in `Pro(Cat)`; the degeneracy functor `Hom(Φ_n, X) → Hom(Φ_m, X)` they induce is fully faithful | facsimile | `P.clamp`, `P.clamp_monotone`, `P.clamp_of_mem`, `P.clamp_clamp`; `P.rho`, `P.degeneracy_full`, `P.degeneracy_faithful` (via `P.whiskeringLeft_full_of_retraction`: a retraction whose fibres are connected inside themselves) |
| 5 | The symmetry `{i} ↦ {-i}`; in a parenthesis: the automorphism group of `Φ_n` has two elements, the symmetry being the only non-trivial automorphism; the inclusions `α_n : ε → Φ_n`, `ε = {-1, +1}` discrete, `α_n(±1) = ±n`, are compatible with the `ρ_{n,m}`, whence `α_∞ : ε → Φ` in `Pro(Cat)` and `Hom(Φ, X) → X × X` | facsimile | `P.neg`, `P.negIso`, `P.neg_le_neg_iff`, `P.neg_neg`, `P.clamp_neg`, `P.neg_ne_self`; `P.orderIso_eq_id_or_neg` (every automorphism is the identity or the symmetry; for `n = 0` the two coincide); `P.alpha`, `P.clamp_alpha` (with `ε = ℤˣ`) |
| 18 | **Lemme**: the full subcategory of `Hom(Φ_k, Φ_l)` of the functors sending source to source and target to target is connected; NB: it is non-empty iff `k ≥ l`. A margin note says the functors are tacitly taken increasing on the vertices | facsimile | NB: `P.exists_srcTgt_iff` (for all order-preserving maps; the maps built for `k ≥ l`, the `ρ`, are also increasing on the vertices); `P.src`, `P.tgt`. The connectedness is not formalised (pp. 19–22 prove it by encoding a functor by the set of the arrows it contracts) |
| 20 | **Lemme (immédiat)**: an automorphism of `Φ_l` which is the identity on the source (or on the target) is the identity | facsimile | `P.orderIso_eq_self_of_src`, `P.orderIso_eq_self_of_tgt` |

Note on p. 2. For `α` odd, the page gives the target of `u_α` as `α - 1`. The picture of `Φ₁`
and the diagram `(*)` of p. 3 have `u_α : α + 1 → α` for `α` odd, and `P` follows them: in `Φ`,
`α ≤ β` iff `α = β`, or `α` is even and `β = α ± 1`. The page's sentence on the order mentions
`β = α + 1` only.

The parenthesis on automorphisms of p. 5 is in the running text, after « par rapport à
l'origine »; KokunoYumeto's transcription does not have it.

## Located, not yet checked on the facsimile

Pages with a labelled statement (Proposition, Lemme, Corollaire, Théorème, Définition), from the
transcription:

- **V**: 21 (Lemme 1); 22 (Lemme 2; Cor); 26 (Lemme); 36 (Corollaire; Corollaire); 38 (Proposition 1); 40 (Corollaire); 42 (Proposition 2).
- **VI**: 63 (Théorème); 65 (Corollaire); 66 (Lemme); 71 (Définition de); 72 (Lemme; Corollaire 1); 73 (Cor. 2; Cor. 3); 75 (Corollaire 1; Corollaire 2); 76 (Cor. 3); 78 (Lemme); 82 (Lemme); 86 (Théorème-emballage); 96 (Proposition 1); 99 (Lemme); 100 (Proposition 2); 115 (Prop); 122 (Lemme); 124 (Théorème; Prop); 128 (Prop); 129 (Prop; Prop; Prop; Prop); 145 (Lemme); 146 (Corollaire); 149 (Lemme); 162 (Théorème-Scholie 2); 167 (Corollaire); 172 (Prop 1); 173 (Corollaire 1); 174 (Corollaire 2); 175 (Lemme); 176 (Corollaire 3); 177 (Proposition 2); 180 (Corollaire 1); 184 (Der); 190 (Déf 1); 204 (Théorème); 205 (Proposition); 206 (Corollaire); 207 (Proposition); 208 (Corollaire 1 rectifié); 210 (Corollaire 2); 216 (Théorème); 218 (Proposition); 220 (Corollaire 1; Lemme); 222 (Corollaire 2); 223 (Lemme); 236 (Corollaire); 249 (Proposition).
- **VII**: 263 (Proposition 1; Corollaire; Proposition 2); 265 (Proposition 2); 267 (Proposition); 268 (Prop.); 269 (Proposition 4; Proposition); 270 (Corollaire; Définition; Cor.); 273 (Proposition 7); 289 (Propriétés); 290 (Proposition); 291 (Lemme; Prop 7); 292 (Cor 1); 293 (Corollaire 2); 294 (Cor.); 295 (Cor 4; Cor. 5); 296 (Cor 5); 297 (Proposition 8); 298 (Cor. 1); 300 (Corollaire 2); 318 (Remarque); 343 (Lemme 1); 344 (Proposition 1); 354 (Théorème d'homotopie pour les catégories de chemins); 357 (Théorème); 420 (Lemme).
- **VIII**: 436 (Th); 439 (Théorème); 440 (Théorème ?; Théorème ?); 441 (Corollaire).
