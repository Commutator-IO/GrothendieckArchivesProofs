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
and `C` is [`Grothendieck/CategoryTheory/Folder157PathConnected.lean`](../../Grothendieck/CategoryTheory/Folder157PathConnected.lean)
(both in namespace `Grothendieck.Folder157.Phi`), and `L` is
[`Grothendieck/CategoryTheory/Folder157LocalObjects.lean`](../../Grothendieck/CategoryTheory/Folder157LocalObjects.lean)
(namespace `Grothendieck.Folder157`). Arrows are named by their source vertex in
`C`; the page numbers the arrows of `Φ_k` from `1` to `2k`.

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
| 18 | **Lemme**: the full subcategory of `Hom(Φ_k, Φ_l)` of the functors sending source to source and target to target is connected; NB: it is non-empty iff `k ≥ l`. A margin note says the functors are tacitly taken increasing on the vertices, and that `Hom_cr` should be written, the connectedness lemma included | facsimile | `C.srcTgtHom_isConnected` (the `Hom_cr` version, `k ≥ l`; `C.SrcTgtHom`); NB: `P.exists_srcTgt_iff` (for all order-preserving maps); `P.src`, `P.tgt`. The proof codes a functor by its values on the vertices (`C.Adm`) and argues by induction on the length, splitting on the first arrow and joining the two cases by the move of the Cor. of p. 22 (`C.adm_connected`, `C.link_raise`), instead of the page's normal forms `E_0` |
| 19–20 | The coding by the set `E_φ` of contracted arrows: `card E = 2(k − l)`, the components of `E` not containing the first or last arrow are even, the parity condition c) on the first component; `φ` is determined by `E` | located; p. 20 bottom checked on the facsimile | not formalised as such; `C.lemma1` gives the determination of `φ` by `E` |
| 20 | **Lemme (immédiat)**: an automorphism of `Φ_l` which is the identity on the source (or on the target) is the identity | facsimile | `P.orderIso_eq_self_of_src`, `P.orderIso_eq_self_of_tgt` |
| 21 | **Lemme 1** (immédiat): if `E ∩ [1, j] = E' ∩ [1, j]`, `φ_E` and `φ_E'` agree on the target of `u_j` and on all earlier vertices; dually from `j` on | facsimile | `C.lemma1`, `C.lemma1_dual` |
| 22 | **Lemme 2**: moving an even segment `I = [r, s] ⊆ E`, `r ≠ 1`, `r − 1 ∉ E`, one step to the left gives an admissible `E'` and a morphism between `φ_E` and `φ_E'` in some direction; **Cor.**: the same to the right, `s ≠ 2k`, `s + 1 ∉ E`; then the normal forms `E_0 = [1, 2(k − l)]` (same parity) or `[1, 2(k − l) − 1] ∪ {2k}` | facsimile | `C.lemma2`, `C.lemma2_cor` (in terms of values: lower by `1` on the vertices `r, …, s`, resp. raise on `r + 1, …, s + 1`); the normal forms are not used |
| 26 | « On s'attend à ce que l'énoncé suivant soit vrai »: a **Lemme** on generalised intervals `I, I'` with source and target objects and on `Hom^!(I, I')` (continued p. 27) | facsimile | not formalised (an expected statement; generalised intervals are not defined in Lean here) |
| 36 | A first **Corollaire** is struck out. Second **Corollaire**: if `f` is a homotopism, the arrow `Hom_{Σ_Y}(a_Y, b_Y) → Hom_{Σ_X}(a_X, b_X)` is an isomorphism for all `a, b ∈ M` | facsimile | not formalised (needs the Scholie and homotopisms of `Cat`) |
| 37–38 | Setting (p. 37): an adjunction `φ ⊣ ψ`, `ψ` fully faithful, `W = W_φ`. **Proposition 1** (p. 38), « la proposition que j'avais oubliée »: for `K ∈ C`, (i), (i'), (i''), (ii), (ii'), (ii'') are equivalent; margin: (i''') a retraction of `K → ψφK` suffices, « NB Celle-ci sera même un iso » | facsimile | `L.prop1` (seven conditions, `List.TFAE`), `L.prop1_retraction` |
| 40–41 | **Corollaire**: if `H ≅ H' ∘ φ`, then `H` is representable iff `H'` is; then `K` satisfies the conditions of the Proposition, and `K' ≅ φK`, `K ≅ ψK'` | facsimile | `L.cor_isRepresentable_iff`, `L.cor_repr` (both categories with the same universe of morphisms) |
| 42 | **Proposition 2**: the analogue of Proposition 1 for an ind-object `K = (K_i)` of `C`, with `Φ, Ψ` between Ind-categories (p. 41: `Ψ` is fully faithful since `ψ` is) | facsimile | not formalised (needs the extension of `φ ⊣ ψ` to Ind-categories) |

Note on p. 2. For `α` odd, the page gives the target of `u_α` as `α - 1`. The picture of `Φ₁`
and the diagram `(*)` of p. 3 have `u_α : α + 1 → α` for `α` odd, and `P` follows them: in `Φ`,
`α ≤ β` iff `α = β`, or `α` is even and `β = α ± 1`. The page's sentence on the order mentions
`β = α + 1` only.

The parenthesis on automorphisms of p. 5 is in the running text, after « par rapport à
l'origine »; KokunoYumeto's transcription does not have it.

## Located, not yet checked on the facsimile

Pages with a labelled statement (Proposition, Lemme, Corollaire, Théorème, Définition), from the
transcription:

- **V**: none left before p. 53.
- **VI**: 63 (Théorème); 65 (Corollaire); 66 (Lemme); 71 (Définition de); 72 (Lemme; Corollaire 1); 73 (Cor. 2; Cor. 3); 75 (Corollaire 1; Corollaire 2); 76 (Cor. 3); 78 (Lemme); 82 (Lemme); 86 (Théorème-emballage); 96 (Proposition 1); 99 (Lemme); 100 (Proposition 2); 115 (Prop); 122 (Lemme); 124 (Théorème; Prop); 128 (Prop); 129 (Prop; Prop; Prop; Prop); 145 (Lemme); 146 (Corollaire); 149 (Lemme); 162 (Théorème-Scholie 2); 167 (Corollaire); 172 (Prop 1); 173 (Corollaire 1); 174 (Corollaire 2); 175 (Lemme); 176 (Corollaire 3); 177 (Proposition 2); 180 (Corollaire 1); 184 (Der); 190 (Déf 1); 204 (Théorème); 205 (Proposition); 206 (Corollaire); 207 (Proposition); 208 (Corollaire 1 rectifié); 210 (Corollaire 2); 216 (Théorème); 218 (Proposition); 220 (Corollaire 1; Lemme); 222 (Corollaire 2); 223 (Lemme); 236 (Corollaire); 249 (Proposition).
- **VII**: 263 (Proposition 1; Corollaire; Proposition 2); 265 (Proposition 2); 267 (Proposition); 268 (Prop.); 269 (Proposition 4; Proposition); 270 (Corollaire; Définition; Cor.); 273 (Proposition 7); 289 (Propriétés); 290 (Proposition); 291 (Lemme; Prop 7); 292 (Cor 1); 293 (Corollaire 2); 294 (Cor.); 295 (Cor 4; Cor. 5); 296 (Cor 5); 297 (Proposition 8); 298 (Cor. 1); 300 (Corollaire 2); 318 (Remarque); 343 (Lemme 1); 344 (Proposition 1); 354 (Théorème d'homotopie pour les catégories de chemins); 357 (Théorème); 420 (Lemme).
- **VIII**: 436 (Th); 439 (Théorème); 440 (Théorème ?; Théorème ?); 441 (Corollaire).
