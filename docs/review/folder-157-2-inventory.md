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
(namespace `Grothendieck.Folder157`). In chapter VI, `E` is
[`Grothendieck/CategoryTheory/Folder157LocalizedEquivalence.lean`](../../Grothendieck/CategoryTheory/Folder157LocalizedEquivalence.lean)
and `F` is [`Grothendieck/CategoryTheory/Folder157PathFactorisation.lean`](../../Grothendieck/CategoryTheory/Folder157PathFactorisation.lean),
`Loc` is [`Grothendieck/CategoryTheory/Folder157Localisateur.lean`](../../Grothendieck/CategoryTheory/Folder157Localisateur.lean),
`Comp` is [`Grothendieck/CategoryTheory/Folder157Composantes.lean`](../../Grothendieck/CategoryTheory/Folder157Composantes.lean),
`D` is [`Grothendieck/CategoryTheory/Folder157Dualite.lean`](../../Grothendieck/CategoryTheory/Folder157Dualite.lean),
`S` is [`Grothendieck/CategoryTheory/Folder157EquivalencesSurS.lean`](../../Grothendieck/CategoryTheory/Folder157EquivalencesSurS.lean),
`Adj` is [`Grothendieck/CategoryTheory/Folder157AdjointC.lean`](../../Grothendieck/CategoryTheory/Folder157AdjointC.lean)
`Q` is [`Grothendieck/CategoryTheory/Folder157Quillen.lean`](../../Grothendieck/CategoryTheory/Folder157Quillen.lean)
`I` is [`Grothendieck/CategoryTheory/Folder157ImageDirecte.lean`](../../Grothendieck/CategoryTheory/Folder157ImageDirecte.lean)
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

## Chapter VI: statements checked on the facsimile

| Page | Statement (in our words) | Checked | Lean |
|---|---|---|---|
| 56–58 | « Le dérivateur HOT » (dated 14.11.90): `W ⊆ Fl(Cat)` a « localisateur fondamental », axioms recalled from P.S.: L 1 (a) identities, b) two out of three, c) `gf, fg ∈ W ⇒ f, g ∈ W`), L 2, L 2 bis, L 3 (final object ⇒ `W`-aspheric) and its variants bis–quater, L 4 (`W`-aspheric functors are in `W`), L 5 (fibration axiom); « J'ai supposé tjrs L.1, L3, L4 »; complementary L a) (`π₀(f)` bijective), L b), L c), together « `W_∞ ⊂ W ⊂ W₀` » | facsimile | `Loc.Localisateur` (L 1, L 3, L 4), `Loc.FoncteurAspherique`; L a) is `Folder114.Loc4`; `Loc.localisateur_of_fondamental`, `Loc.W₀_localisateur`, `Loc.Localisateur.retract`; L 2, L 5, L b), L c) not formalised |
| 62 | « on utilise ici tacitement que `W_∞ ⊂ W`, i.e. L 3 quater »; margin: assumed from then on | facsimile | used as the hypothesis `Inclus Wmin W` in `Loc.lemme_p82` |
| 63 | After the diagram of 16 functors between `Fib S`, `Cofib S`, `Prop S`, `Parf S`, `Cat_{/S}` and their variants: « Je suis quasiment sûr du » **Théorème**: all these functors induce equivalences of the localized categories. A margin note refers to his comments pp. 32 ff., pp. 41 ff., and to the « théorème-scholie » of his pp. 70–81 | facsimile | not formalised (the categories of fibrations over `S` are not defined in Lean here) |
| 65 | **Corollaire** on the diagram `Fibsc_0 S → Cat_{/S} ← Cofibsc_0 S`, `r : Parf S → Cat_{/S}`; heavily corrected, its hypotheses and its proof struck out | facsimile | not formalised |
| 66–67 | **Lemme**: `p : (C, W) → (C', W')` and `φ : C' → C` compatible with the localizers, with arrows « à direction non précisée » `φp — id_C`, `pφ — id_{C'}` in `W`, `W'` argument by argument; then `p`, `φ` induce quasi-inverse equivalences of the localized categories. Moreover the same holds for `p_0 : C → C'_0` and `φ_0 = φ|C'_0` for a full subcategory `C'_0` through which `p` factors, with the induced localizer | facsimile | `E.lemme_p66`, `E.lemme_p66_sub` (`E.LinkedIn` for the arrows of either direction) |
| 71 | **Définition** of `Φ, Ψ` (I): the category of arrows `Fl(X) = Hom(Δ_1, X)` with `i_X`, source `σ_X` and target `β_X` | facsimile | not formalised as such (Mathlib's `Arrow X`) |
| 72 | **Lemme**: the fibres of `σ_X` are the categories under a point, those of `β_X` the categories over a point; `σ_X` fibrant and `β_X` cofibrant with contractible fibres, hence Hot-equivalences. **Corollaire 1**: `i_X` is a Hot-equivalence. The factorisation `f = f̄ ∘ i_f` through `X̄'` (pairs `(x', u : f(x') → y)`); margin **NB**: `π_f i_f = id` and `i_f π_f → id` | facsimile | `F.factorI` (`X̄'` is `Comma f (𝟭 X)`), `F.factor_i_comp_bar`, `F.factor_i_comp_pi`, `F.factorIPi`; the Hot-equivalence and fibration statements are not formalised (no Hot-equivalences in Mathlib) |
| 73 | **Cor. 2**: `f̄` has fibres `X'_{/x}`, is cofibred, even canonically split. **Cor. 3** (margin): `i_f` is an `X`-morphism, `f = f̄ ∘ i_f`, and a Hot-equivalence | facsimile | `F.factor_i_comp_bar` (the equation); the rest is not formalised |
| 74 | `Ψ(f)` is a morphism of split categories over `S`; `i_X : X → Ψ(X)` in `Cat_{/X}`, « c'est une Hot-équivalence, donc ∈ W » | facsimile | `Loc.factorI_mem` (from L 1, L 3, L 4: `i_X` is left adjoint to the projection, `Loc.factorAdj`; `Loc.Localisateur.mem_of_adjunction`) |
| 75 | **Corollaire 1**: if `f : X → Y` of `Cat_{/S}` is in `W`, so is `Ψ(f)`; it need not be in `W_S` (fibre by fibre) | facsimile | `Loc.cor1_p75` (`Ψ(f)` is `Comma.preLeft`); the warning is not formalised |
| 75–76 | **Corollaire 2**: for `X, Y` in `Prop S` (or `Fib hot S`), `Ψ(f)` is a `W`-equivalence fibre by fibre iff `f` is; argument: the square `X_s → Y_s` over `X_{/s} → Y_{/s}` with vertical arrows in `W`. **Cor. 3** (margin): for `X` in `Fib hot S`, `Ψ(X)` is in `Fib sc_0 S` (as written) | facsimile | `Loc.cor2_p76` (the square); `Comp.cor2_p76_fibres` with the strict fibres and the hypothesis `Comp.FibresDans` (fibre inclusions in `W`); `Comp.cor2_p76_fibration` for `X, Y` Hot-fibred (`Comp.FibrationTranches`, the definition of 157-1 p. 100 tested on the `Y_{/y}`); Cor. 3: `Comp.lemme_p82_fibration`. « Propre » is not formalised |
| 77–79 | II) Définition of `C : Cat_{/S} → Parf S`; the statements (2), (2₀) to be proved (« Essayons de le prouver »); p. 78 **Lemme** (marked, admitted, margin « ne sert à rien ! »): `f ∈ W` iff `π₀(f)` is bijective and each `f_i : X_i → Y_i` is in `W` | facsimile | `Loc.lemme_p78_pi0` (the `π₀` part, under L a)); « si »: `Comp.lemme_p78_rec` (for `W` fundamental, LA–LC, by LC over the discrete base `π₀(Y)`; `Comp.fComp`); `f ∈ W ⇒ f_i ∈ W` is not formalised |
| 82 | **Lemme**: for `Y` perfect over `S` (or only Hot-fibred), `Φ(Y)` is in `Fibsc_0 S` and `Ψ(Y)` in `Cofibsc_0 S`; for `Ψ(Y)` the arrow `Ψ(Y)_s → Ψ(Y)_t` is `Y_{/s} → Y_{/t}`, a Hot-equivalence | facsimile | `Comp.lemme_p82_fibration` for `Y` Hot-fibred (`Comp.FibrationTranches`); also `Loc.lemme_p82` (with `W_∞ ⊆ W`, transitions in `W_∞` are in `W`); perfect functors are not formalised |
| 86 | **Théorème-emballage**: a full subcategory `F` of `Cat_{/S}` containing `Fib_0 S`, `Parf S` or `Cofib_0 S`, with the induced (« grossier ») localiser; the inclusion `F → Cat_{/S}` induces an equivalence of the localized categories. Proof: `β : id → Φ_0 p_0` and `α : id → p_0 Φ_0` in `W` argument by argument | facsimile | `E.emballage` (the formal skeleton: `F` receives a `Φ : C → C` joined to the identity in `W`); `Fib_0 S`, `Parf S`, `Cofib_0 S` are not defined here |
| 96 | The four `W`-equivalences over `S`: a) « grossière », b) « par fibres », c) « locale », c') « colocale ». **Proposition 1**: 1) c) ⇒ a), c') ⇒ a); (2 fib) for `X, Y` Hot-fibred, b) ⟺ c) ⟺ c'), and a) ⇒ b) only with L 5 (margin) | facsimile | `S.EquivGrossiere`, `S.EquivParFibres`, `S.EquivLocale`, `S.EquivColocale`; `S.prop1_1_locale`, `S.prop1_1_colocale` (for `W` fundamental); `S.prop1_2_fib` (`S.HotFibre`), `S.prop1_2_fib_L5`; base change (« universelle ») is not formalised |
| 97 | (2 lisse) for `X, Y` smooth, b) ⟺ c'); (2 prop) for `X, Y` proper, b) ⟺ c); proof by the squares `X_s → _{s\}X`, `X_s → X_{/s}`. « Propre », « lisse »: 157-1, pp. 46–47 (facsimile) | facsimile | `S.Propre`, `S.Lisse` (157-1's definitions with `W`-aspherical for contractile), `S.Propre.fibresDans`, `S.Lisse.cofibresDans`; `S.prop1_2_propre(')`, `S.prop1_2_lisse(')` |
| 98 | L 5 (for `X, Y` Hot-fibred, `f ∈ W` ⇒ `W`-equivalence par fibres); L 6 | facsimile | `S.L5`; L 6 is not formalised |
| 99 | L 7 a), b); **Lemme**: L 7 ⟺ (`f ∈ W` iff `π₀(f)` bijective and the `f_i` in `W`); L 4 bis | facsimile | `S.L7a`, `S.L7b`, `S.ConditionComposantes`; `S.conditionComposantes_iff` (for `W` fundamental, the condition is L a) plus `f ∈ W ⇒ f_i ∈ W`), `S.L7b_of_conditionComposantes`; L 7 a) ⟺ the condition is not formalised; L 4 bis is LC (`Folder114.LocalisateurFondamental.theoremeA`) |
| 100 | The axioms of a « localiseur fondamental » (L 1, L 3 quater, L 4 bis, L 7); « L4 bis implique l'axiome dual »; **Proposition 2**: `f ∈ W ⟺ f^o ∈ W` | facsimile | `D.prop2_p100` (for `W` fundamental, LA–LC, through the twisted arrows `D.Tordu`, which are not on the page); `D.theoremeA_dual`, `D.aspherique_op_iff` |
| 121 | `C̄` should be right adjoint to `ρ : AΣ₀⁻¹ → AΣ⁻¹` (`A = Cat_{/S}`, `Σ₀ = W_S^d`, `Σ = W_S`), with unit `i` and counit `p = i⁻¹`; the first triangle identity is « tautologique » | facsimile | `Adj.adjonction_p121` (abstract: `Σ₀ ⊂ Σ`, `C(Σ) ⊂ Σ₀`, `i_X ∈ Σ`, a common retraction `r`); `C` built from paths is not formalised |
| 122–123 | **Lemme**: `i_{C(X)} = C(i_X) : C(X) ⇉ C²(X)` in `(Cat_{/S})(W_S^d)⁻¹`; proof by the composition of paths `r : C²(X) → C(X)` | facsimile | `Adj.lemme_p122` (abstract form of the proof) |
| 124–126 | **Théorème-Scholie**, I–III: the localizations of the 13 categories of the diagram p. 8 by `W_S`, `W_S^d`, `W_S^g`, `HOT_W^lc(S)`, `HOT_W(S)`, `HOT_W°(S)`; `ρ`, `σ` are localization functors | facsimile | not formalised (the categories of the diagram p. 8 are not defined); the margin of I is `E.emballage` (p. 86) |
| 126–127 | **Théorème-Scholie**, IV: `ρ` is left adjoint to `i`, `σ` right adjoint to `j`; hence `i`, `j` are fully faithful | facsimile | `Adj.adjonction_p121`, `Adj.cBar_pleinementFidele` (abstract setting) |
| 145 | **Lemme**: in `M_{/S}`, for `i : X → C` in `Cof₀` (left lifting property with respect to `Fib`) and `C'` in `Fib S`, `v : C → C'` exists; for `C` in `Fib S` (and `i ∈ W`) its class in `(Fib S) W_S⁻¹` does not depend on the choice | facsimile | `Q.lemme_p145` (`M_{/S}` as a category with a final object and binary products; `i ∈ W` is not used) |
| 146–147 | **Corollaire**: `u₁ i = u₂ i` with `C, C'` in `Fib S`, `i ∈ Cof₀` imply `u₁ = u₂` in `(Fib S) W_S⁻¹`; proof by a factorization of `diag_{C'}` | facsimile | `Q.cor_p146` |
| 149–151 | **Lemme**: Hyp 1 (`W_S = W_S^L` on `Fib S`) holds if the base change of an arrow of `W` by an arrow of `Fib` is in `W`; proof by factorizing `g = ḡ i`, `i ∈ W`, `ḡ ∈ Fib` | facsimile | `Q.lemme_p149` (for every base change `g`, through `Q.CubeChgt`) |
| 162–163 | **Théorème-Scholie 2**: `(M, W, Fib)` with 1°), 2°), factorization A) or B); I: `(Fib S) W_S⁻¹ → F W_S⁻¹ → (M_{/S}) W_S⁻¹` are equivalences | facsimile | `Q.scholie2_I_A` (case A), from `E.emballage`); `Q.scholie2_I_B` (case B), for `F = Fib S`: the functor `γ` of pp. 145–148, `Q.gammaB`, and the isomorphisms `i_X` of p. 149); the intermediate `F` in case B) are not formalised |
| 164–166 | **Théorème-Scholie 2**, II: for `W_S⁰ ⊂ W_S` with 3°), `i` is right adjoint to `ρ`, `Hom_{W_S⁰}(X, C(Y)) ≃ Hom_{W_S}(X, Y)`, and `i` is fully faithful, under B) or A') (path functor `Ch`) | facsimile | `Q.scholie2_II`, `Q.scholie2_II_pleinementFidele` (from `Adj.adjonction_p121`, given the retraction `r` that the composition of paths gives in A')); the construction from `Ch` and case B) are not formalised |
| 167 | **Corollaire**: for `Y` in `Fib S`, `Hom_{W_S⁰}(X, Y) ≃ Hom_{W_S}(X, Y)` | facsimile | `Q.cor_p167` |
| 188–190 | **Théorème 1**: for `f : S' → S`, `f_! : Cat_{/S'} → Cat_{/S}` is compatible with `(W_{S'}^d, W_S^d)`, dually with `(W_{S'}^g, W_S^g)`, trivially with `(W_{S'}, W_S)`; **Déf 1**: the induced `f_!` on `HOT_W`, `HOT_W^lc`, `HOT_W°` | facsimile | `I.theoreme1_colocale`, `I.theoreme1_locale` (for `W` fundamental; through `StructuredArrow.preEquivalence` and LC dual instead of the cartesian squares of p. 189); Déf 1 needs `HOT_W(S)` |

### Chapter VI after p. 167: statements not reachable with the current definitions

Located from the transcription; what each one needs, beyond what the repository defines.

| Page | Statement | Needs |
| --- | --- | --- |
| 172 | **Prop 1**: for `X` smooth over `S`, `f^* hot_{W,S}(X) ≃ hot_{W,S'}(X ×_S S')` | `HOT_W(S)` and `hot_{W,S}`, `f^*`, base change `X ↦ X ×_S S'` in `Cat` (strict fibre products of categories) |
| 173 | **Corollaire 1**: the same for `X` Hot-fibred over `S` | as p. 172, with L 6 bis on `W` |
| 174 | **Corollaire 2**: `f^* hot(X) ≃ hot(Φ(X) ×_S S') ≃ hot(C(X) ×_S S')` | as p. 172, and the functors `Φ` (157-1) and `C` on `Cat_{/S}` |
| 175 | **Lemme**: `𝔻`-colocal equivalences are stable under `𝔻`-proper base change | a derivator `𝔻` with relative homology `p_!`, Der 4 bis |
| 176 | **Corollaire 3**: Prop 1 for every `X` when base change preserves colocal `W`-equivalences | as p. 172 |
| 177–180 | **Proposition 2**: commutation of `ρ_S`, `ρ_{S'}` with `f^*`, ⟸ b), b'), b'') | `HOT_W`, `HOT_W^lc`, `Fib S`, `Fibsc S` in `Cat`, base change in `Cat` |
| 180 | **Corollaire 1**: for `p` a Hot-fibration, base change sends `W_S` into `W_{S'}` | base change in `Cat`, L 6 bis (157-1 p. 44) |
| 184 | Der 1, Der 2 for `HOT_W` (discussion) | the prederivator `HOT_W` |
| 204 | **Théorème 2**: `f_! ⊣ f^*` on `HOT_W`, `HOT_W^lc` | `HOT_W(S)`, `f^*`, `f_!` |
| 205 | **Proposition 4**: `×_S` on `HOT_W(S)` from `Liss S` | `HOT_W(S)`, fibre products in `Cat` |
| 206 | **Corollaire 1** (marked « Faux » by the author, counterexample pp. 207–208) | — |
| 207 | (struck-out Proposition) smooth base change compatible with `W^d` | base change in `Cat` |
| 208 | **Corollaire 1 rectifié**: `mult_X : Liss S → Cat_{/S}` compatible with `W_S^d` | fibre products in `Cat`, `Liss S` stable under base change |
| 210 | **Corollaire 2**: `f_! f^*(ξ) ≃ multhot_{S'}(ξ)` | as p. 204 |
| 216 | **Théorème 4**: base change `p^* f_! → f'_! q^*` | as p. 204, base change in `Cat` |
| 218 | **Proposition 5**: `f` is a `HOT_W`-equivalence iff `hot_W(f)` is an isomorphism | `HOT_W`, `Hot_W = HOT_W(e)` |
| 220 | **Corollaire 1** (of Th. 4); **Lemme**: `u ∈ W_S^d` iff `u_+` is an isomorphism (for `W` strongly saturated) | as p. 216, Dér 5' |
| 222 | (struck-out Corollaire 2) proper base change preserves `W^d` | base change in `Cat`, proper functors of 157-1 |
| 223 | **Lemme**: a universal `W`-equivalence `g` gives `g^*` compatible with `W_Z`, `W_{Z'}` | base change in `Cat` |
| 236 | **Corollaire**: for `Y` in `Fib_W S`, `Hom_{W_S^g}(X, Y) ≃ Hom_{W_S}(X, Y) ≃ Hom_{W_S^d}(X, Y)` | `C` on `Cat_{/S}` with its retraction; the abstract form is `Q.cor_p167` |
| 249 | **Proposition**: under W(4b), `HOT_W^lc(S) → HOT_W^lc!(S)` is an equivalence and `(ρ, i)`, `(σ, j)` are adjoint | `HOT_W^lc!`, axiom W(4b) |

## Located, not yet checked on the facsimile

Pages with a labelled statement (Proposition, Lemme, Corollaire, Théorème, Définition), from the
transcription:

- **V**: none left before p. 53.
- **VI**: after p. 167, see the table above (not reachable with the current definitions).
- **VII**: 263 (Proposition 1; Corollaire; Proposition 2); 265 (Proposition 2); 267 (Proposition); 268 (Prop.); 269 (Proposition 4; Proposition); 270 (Corollaire; Définition; Cor.); 273 (Proposition 7); 289 (Propriétés); 290 (Proposition); 291 (Lemme; Prop 7); 292 (Cor 1); 293 (Corollaire 2); 294 (Cor.); 295 (Cor 4; Cor. 5); 296 (Cor 5); 297 (Proposition 8); 298 (Cor. 1); 300 (Corollaire 2); 318 (Remarque); 343 (Lemme 1); 344 (Proposition 1); 354 (Théorème d'homotopie pour les catégories de chemins); 357 (Théorème); 420 (Lemme).
- **VIII**: 436 (Th); 439 (Théorème); 440 (Théorème ?; Théorème ?); 441 (Corollaire).
