# Folders 156-1 to 156-9: inventory of the labelled statements

Step 0 of [issue #203](https://github.com/Commutator-IO/GrothendieckArchivesProofs/issues/203):
one line per statement of *Vers une géométrie des formes* (June–July 1986) labelled proposition,
theorem, lemma, corollary or question in the modernised readings
([grothendieck-project](https://github.com/Commutator-IO/grothendieck-project),
`transcripts/156-N/156-N.modern.tex`), with the axioms it uses, its Lean name and its status.

The content is summarised in our words: the exact statement is the one of the page, in the
transcription (`transcripts/156-N/batch-*.fr.tex`); the reading says what it corrects. The axioms
are those named around the statement there; they are to be confirmed when it is formalised, since
the same name (At, Mag, C) changes meaning from one draft to the next. A combined label
(« Corollaires 1–4 ») is one line. Pages are the archive's.

## Status

Done: **proved**, the statement holds as the reading gives it; **corrected**, proved in a
corrected form, the original one being refuted; **refuted**, a counterexample is in Lean.
**partial**: part of the statement is proved, the note says what is missing.

Not started, with what to expect: **ready**, the page or the reading gives a proof or a clear
argument; **gap**, the proof is missing or incomplete there, or the statement is only wished for;
**suspect**, the reading gives a reason to think it false as written. These three describe the
sources, not a check by us: a « ready » statement can still turn out false.

| Folder | proved | corrected | refuted | partial | ready | gap | suspect | Total |
|---|---|---|---|---|---|---|---|---|
| 156-1 | 2 | · | · | 1 | · | 3 | · | 6 |
| 156-2 | · | · | · | · | 3 | 1 | · | 4 |
| 156-3 | 2 | 3 | · | · | 4 | · | · | 9 |
| 156-4 | 5 | 1 | 1 | 2 | 8 | 3 | · | 20 |
| 156-5 | · | · | 1 | 1 | 11 | · | · | 13 |
| 156-6 | 13 | · | · | 1 | 5 | 2 | · | 21 |
| 156-7 | 11 | · | 1 | 2 | 13 | 5 | · | 32 |
| 156-8 | 9 | 2 | · | 1 | 19 | 1 | 1 | 33 |
| 156-9 | 7 | 2 | 1 | · | 20 | · | · | 30 |
| **Total** | **49** | **8** | **4** | **8** | **83** | **15** | **1** | **168** |

## 156-1

Lean: `Grothendieck/Order/Folder156_1.lean`.

| No. | Page | Label | Content | Axioms | Lean | Status | Note |
|---|---|---|---|---|---|---|---|
| 1.1 | 5–6 | Corollaires 1–4 | `I°` is infinite; F2's two inclusions exclude each other; `J ↦ ∂J` is injective, with its image; a segment is determined by its lieux | F1, F2 | `SegModel.bd_inj` (injectivity, in a single-segment model only) | partial | Page proves only the first; the reading's footnote proves all four. |
| 1.2 | 7 | Corollaire 1 | A segment extends beyond a regular extremity | F1–F4 | `Data.Cor1`, `Axioms.cor1At_iff`, `exists_branch_disjoint`, `cor1At_of_shrink` | gap | Gap located: Cor. 1 at `(I, x)` ⇔ some `K` issued from `x` with `K ∩ I = {x}` (`cor1At_iff`); F1–F3, F′3 give only `K_{x,v} ∩ I_{x,u} = {x}` (`exists_branch_disjoint`). Proved under the added hypothesis `Shrink`. No model of F1–F5 where it fails found. |
| 1.3 | 8 | Corollaire 2 | If both extremities are regular, `I ⊂ J°` for some `J` | F1–F4 | `Data.Cor2`, `Axioms.cor2_of_cor1` | gap | Cor. 1 ⇒ Cor. 2 proved (`cor2_of_cor1`), so it holds under `Shrink`; same gap as 1.2. |
| 1.4 | 11 | Proposition | Four equivalent forms of `x ≼ y`; it is an order | F1, F2, F′3, F4 | `SegModel.le_iff`, `car_sub`, `le_swap`, `toPartialOrder` | proved | In pieces; one statement gathering the four conditions would be better. |
| 1.5 | 12–13 | Proposition | The order is bounded, dense, locally directed both ways, its segments are the intervals; converse | F1–F5, F′3 | `SegModel.biorder`, `intervals_axioms`, `intervals_segModel`, `intervals_le_iff` | proved | Not total in general: `Diamond.example_segModel`. |
| 1.6 | 15–17 | Théorème | Orientation of a connected regular model: a unique two-element `ω` with compatible bijections to `∂I` and `B_x` | F1–F5 | — | gap | Not proved on the page (« Si c'était faux, il faudrait le mettre en axiome »). Either verdict is possible. |

## 156-2

Lean: `Grothendieck/Order/Folder156_2.lean`.

| No. | Page | Label | Content | Axioms | Lean | Status | Note |
|---|---|---|---|---|---|---|---|
| 2.1 | 5 | Proposition | The two halves `X_{A,C}`, `X_{B,C}` of a faille cut at `C` satisfy a), b), c) | faille a)–c) | — | ready | Proof in the reading, after reduction to points. |
| 2.2 | 6 | Lemme | `c` has a conical neighbourhood in `Z = Z′ ∪ Z″` iff it has one in each | closed parts meeting in `c` | — | ready | `Z = Z′ ∪ Z″` is missing on the page. Needs a definition of conical neighbourhood. |
| 2.3 | 7 | Lemme | `D` is a lieu of `F_{B,C}` iff `C` is a lieu of `F_{A,D}` | faille, lieu | — | ready | Proof in the reading. |
| 2.4 | 9 | Proposition | The lieux of an oriented faille form a bounded, dense poset, locally directed both ways | faille, lieu | — | gap | Stated without proof; the reading sketches b) with small conical neighbourhoods. |

## 156-3

Lean: `Grothendieck/Order/Folder156_3.lean`.

| No. | Page | Label | Content | Axioms | Lean | Status | Note |
|---|---|---|---|---|---|---|---|
| 3.1 | 11 | Lemme | The ternary relation `R` determines a biordered tronçon | b), c) of p. 8 | `le_iff_readLe`, `order_eq_or_dual`, `cmp_iff_exists_btw`, `troncon_order_of_btw` | proved | Comparability read on `R` by density (`cmp_iff_exists_btw`), as the page says. |
| 3.2 | 13 | Lemme | For `x < y`, `u, v` between them and `u` between `x` and `v`: `x ≤ u ≤ v ≤ y` | order | `lemma_p13`, `lemma_p13'` | proved | With b), and with c) in its place (« une des deux suffit »). |
| 3.3 | 18 | Théorème | A closed moderate part determines its components `T_i` | tronçon, moderate position | — | ready | Not proved on the page; argument in the reading's footnote. |
| 3.4 | 19 | Proposition | Intersections and moderate joins of closed moderate parts, with their frontiers | tronçon, moderate position | — | ready | Not proved on the page; argument in the reading's footnote. |
| 3.5 | 27 | Proposition | The intersection of two pseudo-tronçons in moderate position is empty or a pseudo-tronçon | tronçon | — | ready | « Immédiat ». |
| 3.6 | 28 | Proposition | Three equivalent forms of « `T` and `T′` do not join »; the interstitial pseudo-tronçon | tronçon, `T ≺ T′` | `PT.Prop28`, `DO.not_prop28`, `PT.Prop28Set`, `DO.not_prop28Set`, `PT.prop28_corrected`, `interstitial_spec`, `interstitial_unique` | corrected | Fails with `≺` of the body of p. 27: `]-1,0[ ≺ {0′}` (doubled origin) satisfies a), not b), c). The set `{x ∣ T < x < T′}` is not a ps.-tronçon even in moderate position. Proved with moderate position as a standing hypothesis; `S` = ends `a, b`. |
| 3.7 | 28 | Corollaire 1 | The interstitial pseudo-tronçon to the left of `T` | tronçon | `PT.Cor1`, `DO.not_cor1`, `PT.cor1_corrected`, `cor1_unique` | corrected | The strict minorants of `]0,1[` (doubled origin) are no ps.-tronçon. Corrected: `S = 𝓛_{≤c}` or `𝓛_{<c}`, characterised by `(*)`. |
| 3.8 | 28 | Corollaire 2 | The same to the right, for `T` strictly bounded above | tronçon | `PT.Cor2`, `DO.not_cor2`, `PT.cor2_corrected`, `cor2_unique` | corrected | Dual of 3.7, same counterexample on `]-1,0[`. The second transcription reads « Cor 2 » as struck. |
| 3.9 | 29 | Proposition | `Φ ↦ X_Φ` is injective on finite flags of pseudo-tronçons | tronçon, `≪` on `Tr(L)` | — | ready | The `T_i` are the maximal pseudo-tronçons in `X_Φ`. |

## 156-4

Lean: `Grothendieck/Order/Folder156_4.lean`, `Folder156_4Axioms.lean` (axioms C of the fourth start, `Depart4`, and of the fifth start, `Depart5`).

| No. | Page | Label | Content | Axioms | Lean | Status | Note |
|---|---|---|---|---|---|---|---|
| 4.1 | 5–6 | Proposition | Two forms of the compatibility of two figures | topological model, pp. 1–4 | — | ready | The page's induction stops; the reading gives a direct argument by density of the open strata. |
| 4.2 | 38 | Proposition | `F` is a sub-figure of `G` iff `F` refines `G` and is compatible with it | Fig 2, Cont | — | ready | Short proof on the page. |
| 4.3 | 41 | Proposition | Three forms of « `F′` is a subdivision of `F` » | Cont 6, Cont 7 | — | ready | Cont 7 was added to close the proof. |
| 4.4 | 44 | Corollaire | Every open shadow of `F′` lies in the open shadow of a unique element of `F` | Cont 8 | — | ready | The author then objects with pseudo-discs: check the axioms are consistent with that case. |
| 4.5 | 48 | Corollaire 3 | `G ≤ F` iff `G` is compatible with `F` and refines it | C 4 (corrected) | `Depart4.cor3_p48` | proved | Fourth start (`Depart4.Contree`). `⇒` uses `Σ` reflexive, needed by the page's Cor. 2 but not stated. |
| 4.6 | 50 | Proposition | `G′ = {X ∈ F′ : X ≪ G}` is the largest sub-figure of `F′` refining `G` | C 1, C 3, C 6 | `Depart4.prop_p50` | proved | The page's argument through `F′ ∩ Ḡ′`. |
| 4.7 | 51 | Corollaire | `G′` is the infimum of `F′` and `G` for `≪` | C 4, C 6 | — | gap | The step from `Φ ⊂ Ḡ′` to `Φ ≪ G′` is not written on the page. Not attempted in Lean (fourth start). |
| 4.8 | 56 | Proposition | Sub-figures of `F` are the lower sets of `F̄`; non-empty families have infima | C 1–C 3 | `Depart5.not_prop_p56_a`, `prop_p56_a_of_supPrime`, `prop_p56_b`, `strates_injective` | corrected | a) fails under C 1–C 4: diamond `M₃` (`DiamondM3`), where Corollaire 1 of p. 54 fails too (`not_cor1_p54`); a) holds if the multistrates are sup-prime (the reading's added hypothesis). b) proved from C 1. |
| 4.9 | 56–57 | Proposition | For `F`, `G` disjoint, `𝔉_{≤F} × 𝔉_{≤G} ≃ 𝔉_{≤F∪G}` | C 1–C 3 | `Depart5.not_prop_p56_57` | refuted | In `M₃` the atoms `a`, `b` are disjoint and the sub-figure `c` of `a ∨ b` is no `F′ ∪ G′`. Under sup-primeness the page's argument should apply; not formalised. |
| 4.10 | 59–61 | Proposition | `(𝔉, ≤)` under C 1–C 3 is the same as `(𝓜, ≤, R)`, `R` reflexive, symmetric, hereditary | C 1–C 3, finite type | — | ready | Base of steps 4 and 8. |
| 4.11 | 62–63 | Proposition | Connected components of a figure and of the poset `F̄` | C 1–C 3 | — | ready |  |
| 4.12 | 73 | Lemme | If `F ≼ K ≤ F` then `K = F` | C 5 | `Depart5.lemma_p73`, `not_cor_p74`, `eq_axioms` | proved | Follows from the uniqueness in C 6 (a) alone, not from C 5. The Corollaire of p. 74 through which the page argues is not a consequence of C 1–C 8 (`not_cor_p74`: the page's model, closed parts of `0 < 1`, `≼` = equality), as the page says. |
| 4.13 | 76 | Proposition | The refinement of `F′` induced by `G ≪ F` | C 6 | `Depart5.prop_p76` | partial | Existence, maximality and strata proved (C 1, C 2, C 6 (a)(b)). The infimum property is Lemme 2 (4.15), open. |
| 4.14 | 77 | Lemme 1 | First half of the infimum property | C 6 (b) | `Depart5.lemma1_p77` | proved | Transitivity of the induction proved by the uniqueness in C 6 (a). |
| 4.15 | 78 | Lemme 2 | Second half of the infimum property | C 6 | — | gap | Abandoned on the page. No counterexample among set models (closed compatible parts of a poset, ≤ 6 figures) satisfying C 1–C 8; counterexamples exist once C 5 is dropped. |
| 4.16 | 78–79 | Proposition | A strate `X ≪ F` refines a smallest strate of `F` | C 6 (c), finite dimension | `Depart5.prop_p78_a` | partial | a) proved under sup-primeness, by C 2 and C 6 (c). b) uses the unproved commutation of induction with infima; no counterexample in the finite search. |
| 4.17 | 80 | Corollaire | `F ≪ G` induces an increasing map `F̄ → Ḡ` | as above | — | ready | Depends on 4.16 b). |
| 4.18 | 80–82 | Corollaire | If `G ≤ F`, every strate of `F` refining `G` is a strate of `G` | C 7, C 8 (a) | — | ready | C 8 (0) follows from C 6 (a) (`Depart5.c8₀_of_c6a`); the proof also needs the inverse images of 4.15. No counterexample in the finite search. |
| 4.19 | 82–83 | Corollaire | `≪` is antisymmetric | C 7₀, C 8 | `Depart5.raff_antisymm`, `raff_trans`, `remarque_p84_i` | proved | The page's proof, with `F ≤ H ≼ F ⇒ F = H` drawn from C 6 (a) (`eq_of_le_sd`) instead of C 8 (a). `≪` is an order under C 6 (a) and C 7₀ (Remarque (i), p. 84). |
| 4.20 | 88 | Proposition | The multishadow of a figure is an admissible family | fifth start | — | gap | The folder stops on the statement. 156-6 p. 45 turns it into axiom At 8. |

## 156-5

Lean: `Grothendieck/Order/Folder156_5.lean`, `Folder156_5Sets.lean` (page 31).

| No. | Page | Label | Content | Axioms | Lean | Status | Note |
|---|---|---|---|---|---|---|---|
| 5.1 | 1–2 | Proposition 1 | Three forms of « admissible family » | sets | — | ready |  |
| 5.2 | 6–7 | Proposition | Two forms of « sub-figure » | admissible | — | ready |  |
| 5.3 | 7–11 | Proposition | Equivalent forms of the compatibility of two figures | admissible | — | ready |  |
| 5.4 | 9–10 | Corollaires 1–3 | Traces, supports and unions of compatible figures | admissible | — | ready | The converse of 1) is false, as the page says. |
| 5.5 | 19–22 | Proposition | Equivalent forms of `F ≪ G` | admissible | — | ready |  |
| 5.6 | 22–23 | Proposition | Three forms of « `F` is a subdivision of `G` » | admissible | — | ready |  |
| 5.7 | 25 | Proposition | `F ≪ G` iff `F` is a sub-figure of a subdivision of `G` | admissible | — | ready |  |
| 5.8 | 28 | Proposition | `F.G`, and any family, has an infimum for `≪` | admissible | — | ready |  |
| 5.9 | 29 | Proposition | `F ↦ F.G` respects `≪`, `≼` and `≤` | admissible | — | ready |  |
| 5.10 | 29 | Corollaire | Axiom C 6 holds for set figures | admissible | — | ready | Not detailed on the page. |
| 5.11 | 31 | Corollaire | Four characterisations a)–d) of the extended subdivision `F′` | admissible | `Sets.not_corP31`, `example1_p31`, `example2_p31`, `condD_iff` | refuted | a) is struck on the page; b) ⇔ c) ⇔ d) ⇔ `F″ = F′` as stated is false on two points: `{{p},{p,q}}` subdividing `{{p,q}}` satisfies d) not b); `{{p},{q}}` subdividing `{{p},{p,q}}` with `G = {{p}}` satisfies b), c) not d). `condD_iff`: d) means `F′ ⊂ F″`. The true parts (b ⇔ c, c ∧ d characterise `F′`, a) holds) are not formalised. |
| 5.12 | 40 | Lemme | The coarsest topology finer than `τ` inducing `τ′₀` on a closed `T`, and its closed sets | topology | `glue_admits`, `le_glue` | partial | Proved for preorders (Alexandrov topologies). The page has any topological space, with (b) and (c). |
| 5.13 | 46 | Corollaire | Contractibility of the fibres passes from `J` to `I` | finite posets | — | ready | Needs a notion of (weakly) contractible poset; a fibre outside `J` has a greatest element. |

## 156-6

Lean: `Grothendieck/Order/Folder156_6.lean`, `Grothendieck/Order/Folder156_6Atelier.lean` (the structure `Atelier`, At 1–At 7 as fields, At 8–At 13 as `Atelier.At8` … `Atelier.At13`).

| No. | Page | Label | Content | Axioms | Lean | Status | Note |
|---|---|---|---|---|---|---|---|
| 6.1 | 23 | Proposition | `F ≤ G` iff `Multomb F` is a sub-figure of `Multomb G` | At 1, At 2, At 6 | `Atelier.prop23` | proved | The step « sub-figure » uses At 6 (the page: « connu et trivial »). |
| 6.2 | 23 | Corollaire | `Multomb` commutes with `∨` and `∧` of compatible figures | At 1, At 2 | `Atelier.multomb_sup`, `Atelier.multomb_inf` | proved | `F ≬ G` is the existence of `F ∨ G`. The NB (converse false) is not formalised. |
| 6.3 | 24–27 | Proposition | `G ≪ F` iff `Multomb G ≪ Multomb F` | At 4, At 5, At 7 | `Atelier.ll_iff_multombLl` | proved | `Multomb G ≪ Multomb F` as on p. 25: `Omb G ⊂ Omb F` and an increasing `f` making (1.42) commute (`MultombLl`). Converse uses At 4 only, not the growth of `f` (p. 27). |
| 6.4 | 32–33 | Théorème-scholie | Ateliers (At 1–At 7) are the same as pairs `(𝓜, 𝔉)` with At\*1–At\*4 | At 1–At 7 | — | gap | Not proved; the category is not specified, and nothing ensures At 6 and At 7. |
| 6.5 | 41 | Proposition | Specious closed parts of `𝔉` correspond to closed parts of `𝓜` | At 2 | `Atelier.speciousEquiv` | proved | An `Equiv`; only At 2 is used. `specious_iff` is the trivial case of p. 40. |
| 6.6 | 45–46 | Corollaire | Four forms of `X ≤ Y` by small shadows; bijection of sub-figures | At 1, At 2, At 5, At 8 | `Atelier.le_iff_omb`, `Atelier.multomb_injOn`, `Atelier.exists_multomb_eq` | proved | Four forms a)–d) and the bijection (1.53). Not formalised: « `F` élémentaire iff `multomb F` l'est ». `at8_iff_discrete`: At 8 is strong. |
| 6.7 | 49 | Lemme | `φ ↦ φ⁻¹` from increasing maps to maps of closed parts: injective, with its image | posets | `pull_injective`, `exists_pull`, `pull_iSup₂`, `pull_iInf₂` | proved | False for preorders: `not_pull_injective_preorder`. |
| 6.8 | 58 | Corollaire | Finitely specious set-theoretic ateliers correspond to pairs `(𝓛, 𝓜)` | Atens♯1, Atens♯2 | — | ready |  |
| 6.9 | 59 | Proposition | `F ∥ G` iff all their strates are pairwise disjoint | At 2, At 3 | `Atelier.disj_iff_strates` | proved | The counterexample of p. 60 to (1.58) (Atens♯) is not formalised. |
| 6.10 | 62 | Corollaire | Two figures are disjoint iff their lieux are; stability (1.58) | At 9, Atens 2 | — | ready |  |
| 6.11 | 64 | Proposition | `Inf≪(F′, G)` exists and is `{X ∈ F′ : X ≪ G}` | At 1, At 2, At 4, At 5, At 7 | `Atelier.prop64`, `Atelier.IsRestr.ll` | proved | `F′∣G` is the predicate `IsRestr` (formula (1.60)). |
| 6.12 | 65 | Lemme | A strate of `F′` with an interior refinement in `G` refines `G` | At 4, At 5, At 7 | `Atelier.lemma65` | proved |  |
| 6.13 | 66 | Corollaire 1 | If `F′ ≤ F` then `F′∣G = F′ ∧ G` | At 2, At 4, At 6 | `Atelier.restr_isGLB` | proved |  |
| 6.14 | 66 | Corollaire 2 | `G ↦ F′∣G` commutes with suprema and infima | At 2, At 4, At 5 | `Atelier.restr_isLUB`, `Atelier.restr_isGLB_of_nonempty` | proved | Infima of non-empty families. By `φ⁻¹` as on the page (`ll_iff_least_le`), stated on deployments rather than through `pull`. |
| 6.15 | 66 | Corollaire 3 | A refinement of `sup F_i` is known by its restrictions | At 2, At 4, At 5 | `Atelier.cor3_66` | proved | (i)–(iii). |
| 6.16 | 71–72 | Corollaire 4 | Which sets of lieux are discrete figures refining `F` | At 11 | — | gap | Stated without proof. |
| 6.17 | 72 | Corollaire 5 | A proper sub-figure `G < F` misses a lieu of `F` | At 2, At 3, At 5, At 8–At 10 | `Atelier.cor5_72` | proved | The page's first route (At 9, At 10). At 10 is the reading's restitution of the oblique note of p. 64. |
| 6.18 | 73 | Proposition (?) | `F′ ≬ G′` iff `F′∣K ≬ G′∣K` | At 4, then At 12 | `Atelier.prop73_of_compat` | partial | Direct sense (`F′ ≬ G′ ⇒ F′∣K ≬ G′∣K`, and `F′ ∨ G′ ≪ F ∨ G`) proved. The converse is not proved on the page; it became At 12. |
| 6.19 | 81 | Proposition | A figure disjoint from `F′` and not from `F` can be taken refining `F` | At 8–At 10, At 13 | — | ready |  |
| 6.20 | 82 | Lemme | `H ∥ F′` iff `H ∥ F′_G`, for `H ≪ G ≤ F` | At 4, At 9, At 10 | — | ready |  |
| 6.21 | 83–84 | Corollaire | Three forms of « `F′` is a subdivision of `F` » | At 4, At 13 | — | ready |  |

## 156-7

Lean: `Grothendieck/Order/Folder156_7.lean`, `Grothendieck/Order/Folder156_7Ficelle.lean`, `Grothendieck/Order/Folder156_7Grid.lean`, `Grothendieck/Order/Folder156_7ML.lean` (the structure `ML`, ML 0–ML 5 as fields).

| No. | Page | Label | Content | Axioms | Lean | Status | Note |
|---|---|---|---|---|---|---|---|
| 7.1 | 8 | Proposition 1 | `F′ ≬ G′` iff `F′_L ≬ G′_L` | At 1–At 7; `⇐` is At C | — | gap | Wished for: `⇐` is an axiom. A margin note says the criterion fails in the simplicial case. |
| 7.2 | 21 | Lemme 1 | `x_P = ∅` iff `x ∉ omb P` | At 1–At 7 | — | ready |  |
| 7.3 | 21 | Lemme 2 | `F_P = ∅` iff `F ∥ P` | At 1–At 7, At D for `⇒` | — | ready |  |
| 7.4 | 25 | Lemme 1 | Five forms of `X ≤ Y` for strates under a common bound | ML 0–ML 2 | `ML.lemme1` | proved | Hypothesis « `X`, `Y` under a common element » added, as the reading and the Lemme A of p. 40 do; the page's hypothesis is illegible. |
| 7.5 | 25 | Corollaire | Two distinct such strates have disjoint interiors | ML 1, ML 2 | `ML.cor26`, `ML.ml3_isLeast` | proved | With the NB of p. 26: the strate of ML 3 is least. |
| 7.6 | 27 | Lemme 2 | If `x ≪̊ Z ≪ X ≥ X′` and `x ≪ X′` then `Z ≪ X′` | ML 1 | `ML.lemme2_ll`, `ML.lemme2` | proved |  |
| 7.7 | 28–29 | Corollaires 1–4 | Refinements tested on shadows; transitivity of `≪̊` | ML 0–ML 3 | `ML.cor1_28`, `ML.cor2_28`, `ML.cor3_28`, `ML.cor4_29` | proved | Corollaire 4 is At 7. |
| 7.8 | 29–33 | Lemme 3 | Two strates of one multistrate are compatible | ML 0, ML 1, ML 5 | `ML.lemme3` | proved |  |
| 7.9 | 29–33 | Lemme 4 | Lemme 1 of p. 25 under `X ≬ Y` | ML 0, ML 2, ML 4 | `ML.lemme4` | proved |  |
| 7.10 | 29–33 | Lemme 5 | Compatibility is hereditary | ML 0, ML 1, ML 4, ML 5 | `ML.lemme5` | proved |  |
| 7.11 | 29–33 | Lemme 6 | If `X ≬ Y`, `Z ≪̊ X`, `Z ≪ Y` then `X ≤ Y`; corollary | ML 0–ML 4 | `ML.lemme6`, `ML.lemme6_cor` | proved | Compare `Folder156_8.le_of_compat_of_intLe`. |
| 7.12 | 29–33 | Lemme 7 | For lieux, `x ≬ y` iff `x = y` or `x ∥ y` | ML 0, ML 4 | `ML.lemme7` | proved | Part a). Part b) (`∥` is the disjunction of the built atelier) needs that atelier; see 7.13. |
| 7.13 | 29–33 | Lemme 8 | At L 2 holds in the constructed atelier | ML 0, ML 2, ML 4 | `ML.lemme8` | proved | Disjunction in the built atelier (`X ≬ Y`, no common strate) iff all lieux pairwise `∥`. |
| 7.14 | 33–37 | Théorème-Scholie | ML 0–ML 5 characterise the data coming from a specious atelier with At 1–At 7, At L 1–3, At CL | ML 0–ML 5 | — | ready | Its proof, Lemmes 1–8 (7.4–7.13), is formalised in `Folder156_7ML.lean`; the construction of the atelier `Φ` of p. 35 and the converse are not. |
| 7.15 | 42 | Proposition | Characteristic properties MΛ 0–MΛ 4 of an atelier with a dense part `Λ` | MΛ | — | ready |  |
| 7.16 | 76 | Lemme | `∣A∣ ⊂ ∣B∣ ⇒ supp A ⊂ supp B` | (iii)_𝓜 | — | ready | Same definitions as `img`, `supp`. |
| 7.17 | 76 | Corollaire | `A ↦ ∣A∣` is injective on supports and induces inclusion | (iii)_𝓜 | — | ready |  |
| 7.18 | 78 | Lemme 2 | Under Hyp, `∣A∣ = ∣supp A∣` and complements are respected | (iii)_𝓜, (vi a)_𝓜, Hyp | — | ready | Hyp′ for intersections. |
| 7.19 | 80 | Proposition | Under Supp¹, Supp², the supports are `𝔓(P)` | Supp¹_P, Supp²_P | `img_supp`, `img_cosupp`, `subset_supp_iff`, `supp_subset_supp_iff`, `orth_iff`, `supportsIso`, `supportsIso_cosupp` | proved |  |
| 7.20 | 86 | Corollaire | `X°_s = {Y ∈ Omb X : Y_{∂X} = ∅}` | At D, At supp | — | ready | The axiom is « un peu artificiel » (margin). |
| 7.21 | 89 | Lemme 1 | `X ∥ Y` iff the interiors of their strates are pairwise disjoint | At D₀, At L 2, At L 3 | — | ready |  |
| 7.22 | 89 | Lemme 2 | `Y ≪̊ X` iff `Y° ⊂ X°`; membership in `X°` | At L 1–At L 3 | — | ready |  |
| 7.23 | 93 | Théorème | `A ↦ S_A` embeds `𝔓(F̃)` in the supports, commuting with `∨`, `∧` and difference | At L 1–At L 3 | `thm93_a`, `thm93_sup`, `thm93_d`, `thm93_inf_false`, `thm93_diff_false`, `thm93_diff_false_cycle` | partial | Stated, as p. 96 does, for the formal lemma (`∥` symmetric antireflexive, `A_X = X°` non-empty and pairwise `∥`). (a), (b) for suprema, (d) proved; (b) for infima refuted (five-point graph) and (c) refuted (path of p. 98, five-cycle). In the clique ateliers of these graphs `X° = {X}`, so the counterexamples would refute (b), (c) for ateliers too; that they satisfy At L 1–At L 3 is checked in Book V (chapter `06af_support_counterexamples.tex`, AI-produced), not in Lean. |
| 7.24 | 93 | Lemme 3 | `X° ⊂ S_B ⇒ X ∈ B` | At L 1 | `lemme97_1` | partial | Formal form (p. 97, Lemme 1), from divisibility and Lemme 4 (7.25) as hypotheses; Lemme 4 itself is not formalised. |
| 7.25 | 93 | Lemme 4 | `X° ∥ Y°` for distinct compatible `X`, `Y` | At L 1 | — | ready |  |
| 7.26 | 97 | Lemme 3 | For supports, `S ∥ S′ ⇒ S′ = (S ∨ S′) ∩ ∁S` | symmetric relation | `path_lemma3_false` | refuted | Refuted on p. 98 by the author. Whether At L 1 restores it is open on the page. |
| 7.27 | 99 | Lemme | `X°_ℓ` is the supremum of the `X′°_ℓ` over a subdivision | At L 2, Supp¹, Supp² | — | gap | Only checked on a realisation by points. |
| 7.28 | 100 | Corollaire | If `Z` is disjoint from all `omb(X′)°`, it is from `omb(X)°` | At L 2, Supp¹, Supp² | — | gap | Equivalent to the previous one; the page proves one inclusion and stops. |
| 7.29 | 101–103 | Proposition 1 | `X ∥ Y` iff all strates are interiorly disjoint | Mag | — | ready | By definition. |
| 7.30 | 103–104 | Proposition 2 (?) | At C (specious) in a magasin | Mag 4, Mag 5″ | — | gap | `⇒` proved on the page; `⇐` needs a further axiom. |
| 7.31 | 103–104 | Lemme | Under C, interior lieux of two refinements avoiding `L` are disjoint | At C, Mag | — | ready |  |
| 7.32 | 104 | Proposition (?) | `X ∣∘∣ Y` iff `x ∥ y` for all interior lieux | Mag 5″, At L 1–3 | — | gap | `⇒` proved; `⇐` left open on the page. |

## 156-8

Lean: `Grothendieck/Order/Folder156_8.lean`; pages 30 and 89–101 also `Grothendieck/Order/Folder156_8Magasin.lean`.

| No. | Page | Label | Content | Axioms | Lean | Status | Note |
|---|---|---|---|---|---|---|---|
| 8.1 | 9 | Proposition 1₀ | Compatibility is reflexive, symmetric, hereditary | Mag 1–4 | `compat_refl`, `compat_symm`, `compat_mono` | proved |  |
| 8.2 | 9 | Proposition 2 | Distinct compatible elements are interiorly disjoint | Mag 4 | `dis_of_compat` | corrected | The margin writes an equivalence; the converse is refuted by `twoSegments_not_compat`. |
| 8.3 | 9 | Corollaire 1 | If `X ≶ Y` and `Z ≪̊ X` then `Z ≪ Y ⇔ X ≪ Y` | Mag 2–4 | `ref_iff_of_compat_of_intLe`, `le_of_compat_of_intLe` | proved | Book V of Kokuno's edition reads `X ≤ Y` on the right; the two forms agree by Corollaire 3. |
| 8.4 | 9 | Corollaire 2 | If `Z ≪̊ X`, `Z ≪̊ Y` and `X ≶ Y` then `X = Y` | Mag 2–4 | `eq_of_compat_of_intLe` | proved |  |
| 8.5 | 10 | Corollaire 3 | If `X ≶ Y` then `X ≪ Y ⇔ X ≤ Y` | Mag 2–4 | `ref_iff_le_of_compat` | proved | With `≪̊`, an earlier reading, it fails: `twoSegments_cor3_as_transcribed`. |
| 8.6 | 10 | Proposition 3 | `≪̊` is transitive | Mag 2–4 | `intLe_trans` | proved | The NB is `intLe_of_ref_of_ref`, with `subSegment_nb`. |
| 8.7 | 11 | Proposition 3 (second) | The restriction `G∣F′` of a refinement; it commutes with suprema and infima | Mag 1–4 | — | ready |  |
| 8.8 | 12 | Proposition 4 | `Raff(F) → ∏ Raff(F_i) ⇉ ∏ Raff(F_i ∩ F_j)` is exact | Mag 1–4 | — | suspect | Injectivity is clear. Gluing needs the union of compatible refinements to be a figure; p. 19 says ateliers need a further axiom. |
| 8.9 | 12 | Proposition 5 | `F′ ≶ G′` iff `F′_L ≶ G′_L` | Mag 1–4 | — | gap | No proof on the page. The case `L = ∅` is elementary (Mag 2, Mag 3). |
| 8.10 | 33–34 | Proposition | When `φ : I → 𝓜` is an indexed figure | Mag 1–4 | — | ready |  |
| 8.11 | 36–37 | Corollaires 1–6 | What a morphism a), c), d) of magasins preserves and reflects | Mag 1–4 | — | ready |  |
| 8.12 | 39 | Proposition | The faithful magasins are the `(𝓜, ≤, ≪̊)` with Mag 1′, Mag 2′ | Mag 1′, Mag 2′ | — | ready |  |
| 8.13 | 45–50 | Proposition | Four forms of « indexed figure of sets » | sets | — | ready | Formalise also the counterexamples of pp. 52–53. |
| 8.14 | 47 | Corollaire 1 | `j ≤ i` read on the `X_i` | (i), `X_j° ≠ ∅` | — | ready |  |
| 8.15 | 48 | Corollaire 2 | If all interiors are non-empty, `i ↦ X_i` is an embedding | (i) | — | ready |  |
| 8.16 | 69 | Théorème | Homomorphisms `𝓜 → Figél(P)` are the exact support functions | Mag 1–4, (i)–(iv) | — | ready |  |
| 8.17 | 76–77 | Proposition | For `𝓜` strictly divisible, `Σ_𝓜 ≃ Σ_𝓛` | Mag L | — | ready | Verification written out in the reading. |
| 8.18 | 77 | Corollaire | In the quasi-set case, `Σ_𝓜 ≃ 𝔓(𝓛)` | Mag L | — | ready |  |
| 8.19 | 85 | Proposition | For a fully faithful support function, `∣supp° Φ∣° = ∣Φ∣°` | Mag 1–4 | — | ready |  |
| 8.20 | 86 | Corollaires | `Φ ↦ supp° Φ` commutes with suprema, infima and difference | as above | — | ready |  |
| 8.20a | 92 | Lemme | Mag L 2 holds iff (i) `L` is divisible and (ii) `x ∥ ]a,b[ ⇒ x ≤ a or x ≥ b`; « ou encore » (iii) on the `L_{≤c}` | magasin of `L` | `magL2_iff`, `magL1_iff`, `iv_of_condII`; `anti_magL2_not_condIII`, `condIII'_of_condII`, `threeLines_condIII'_not_magL2` | corrected | Row added: the lemma was missing from the inventory. The (i)+(ii) form holds. (iii) as written fails on a two-element antichain; corrected to « `a` has a strict majorant » it follows from (i)+(ii) but does not imply (ii) (infinite model on three copies of ℚ). The reading's form without (i) is false: `fin2_condII_not_magL2`. Book V reads « b) résulte de a) », proved as `iv_of_condII`. |
| 8.20b | 93 | Lemme | The magasin of `L` is faithful iff `L` is totally ordered | magasin of `L` | `isFidele_iff` | proved | Row added. The page's four cases. |
| 8.20c | 93 | Corollaire | The magasin is « parfait » (Book V: « ponctuel ») iff `L` is totally ordered and divisible | magasin of `L` | `magL2_lieux_iff` | proved | Row added. The word is doubtful; formalised as quasi-ensembliste: Mag L 2 with pairwise disjoint lieux. |
| 8.21 | 96 | Proposition | A finite set of cells is pairwise compatible iff its vertices form a flag and its elements are interstitial | magasin of `L` | `compat_pairwise_iff` | proved | Direct proof, for any part `F` (the page: finite non-empty, by induction). Uses `compat_iff`, the NB of p. 91. Maximality of `F_T` not formalised. |
| 8.22 | 97–98 | Lemme et théorème | Finite figures of the magasin of `L` are flags of flags | magasin of `L` | `canonFig_dis_iff`, `canonFig_pairwise_dis_iff` | partial | Lemma (p. 97) and corollary (p. 98) proved, for finite flags. Missing: the theorem, `𝒯 ↦ F_𝒯` bijective onto the finite figures (only indicated on the page). |
| 8.23 | 99 | Lemme 1 | Under H, `supp X = supp° X̃ = Omb X` | magasin of `L`, H | `supp_tilde`, `supp_pt`; `supp_iv`, `ombInt_iv`, `supp_iv_left`, `supp_iv_right` | proved | With Cor. 1–4 of p. 100, the page's proof. `Omb X ⊂ supp X` without H: `ombSet_subset_supp_tilde`. Fails without H: `can_supp_segment`. |
| 8.24 | 107–108 | Lemme | When the union of two connected préfigures is a préfigure | magasin of `L` | — | ready |  |
| 8.25 | 108–110 | Théorème | Connected préfigures are `F_D ∖ α`; closed and open ones; components | magasin of `L`, H | — | ready |  |
| 8.26 | 114 | Lemme | Composition of intervals: `supp° {S_{a,b}, P_b, S_{b,c}} = supp° S_{a,c}` | magasin of `L` | — | ready | « Trivial (sans Hyp) ». |
| 8.27 | 115–117 | Théorème | Constructible supports are `Omb° Φ`, `Φ` a préfigure without redundant vertex | magasin of `L`, H | — | ready |  |
| 8.28 | 121–124 | Proposition | Data describing a préfigure, and conversely | magasin of `L` | — | ready |  |
| 8.29 | 124 | Corollaire 1 | `Φ` is irredundant iff `Δ_lac = Δ_int` | magasin of `L` | — | ready |  |
| 8.30 | 125 | Corollaire 2 | Under H, `supp° Φ = Omb° Φ₁ ⊔ Φ₀` for `Φ` irredundant | magasin of `L`, H | — | ready | « Pour mémoire ». |

## 156-9

Lean: `Grothendieck/Order/Folder156_9.lean`, `Grothendieck/Order/Folder156_9Spatios.lean`.

| No. | Page | Label | Content | Axioms | Lean | Status | Note |
|---|---|---|---|---|---|---|---|
| 9.1 | 5 | Proposition | If `X < Y`, `X′ ≪ X`, `Y′ ≪ Y` then `X′ < Y′` or `X′ = ex X = Y′ = or Y` | `𝒜(L)` | — | ready |  |
| 9.2 | 5 | Corollaire | With `≪̊`, `X′ < Y′` | `𝒜(L)` | — | ready | This is At 3. |
| 9.3 | 6 | Proposition | Strates are compatible iff equal or interiorly disjoint | `𝒜(L)` | — | ready |  |
| 9.4 | 6 | Corollaire | Préfigures of `𝒜(L)` are its finite chains | `𝒜(L)` | — | ready |  |
| 9.5 | 11 | Lemme | For `X ∈ 𝒜̂(L)`, `X ∣∘∣ Y` is tested on the finite strates interior to `X` | `𝒜̂(L)` | — | ready | Proof given for `I_{<a}`; check the other cases. |
| 9.6 | 15 | Théorème | `cosupp° F = cosupp°(Omb° F) = Omb°(F*)` | `𝒜̂(L)` | — | ready |  |
| 9.7 | 15 | Corollaire 1 | If `F* ≠ ∅`, `supp° F = Omb°(F**)` | `𝒜̂(L)` | — | ready |  |
| 9.8 | 49 | Proposition | A spatial atelier is an `(𝒜, ⊴, ∣∘∣)` with Atspat 1–3 | Atspat | — | ready |  |
| 9.9 | 71 | Lemme | A supremum-preserving `α_*` is determined by `α_* ∘ σ_E` | disposition | `lemme_p71`, `lemme_p71_injective`, `P71Bijection`, `lemme_p71_not_bijective` | corrected | The bijection of the page is refuted (two points, nothing disjoint, into the trivial disposition: `σ_E` is constant); the formula and the injection are proved. |
| 9.10 | 79 | Proposition 1 | `σ : Σ → Σ_Σ` is an isomorphism of spatios | spatios | `prop1`, `prop1Iso` | proved | Order isomorphism commuting with `∁`, inverse `Sup`. The spatios `Σ_E` of p. 78 is `Disposition.instSpatios`. |
| 9.11 | 80–83 | Proposition 2 | When `α : E → Σ` induces `Σ_E ≃ Σ` | disposition, spatios | `prop2`, `prop2_unique`, `prop2Iso` | proved | The page writes `σ` for `α` in the diagram and in a); `β ∘ α̃ = id` is shown directly rather than through the lemma of p. 82. |
| 9.12 | 82 | Lemme | If `A ≤ B`, `∁A ≤ B′` and `B ∣∘∣ B′` then `A = B`, `∁A = B′` | spatios | `lemme_p82` | proved |  |
| 9.13 | 83–86 | Corollaire 1 | Five forms of « `E′` is dense in `E` » | disposition | — | ready |  |
| 9.14 | 85 | Lemme | `ξ = Sup S′` tested on a sup-dense part | spatios | `lemme_p85` | proved |  |
| 9.15 | 86 | Corollaire 2 | Condition b) as injectivity of `β` | spatios | `cor2_p86` | proved | b′) ⇒ b) uses neither a) nor `β(Σ) ⊂ Σ_E`. |
| 9.16 | 87 | Corollaire 5 | Density tested with a finer order gives `Σ_E ≃ Σ_{E′}` | disposition | — | ready | Links to p. 11. |
| 9.17 | 89 | Proposition 3 | Three forms of « `α` and `β` are transposes » | disposition | — | ready |  |
| 9.18 | 91 | Corollaire | `supp°(ᾱ A) = supp°(ᾱ(supp° A))` | transposes | — | ready |  |
| 9.19 | 94 | Proposition 4 | Five forms of « `α` has a transpose » | disposition | — | ready |  |
| 9.20 | 104 | Corollaire 1 | Commuting with `∁` characterises comorphisms `A ↦ g⁻¹(A)` | sets, A) and B) p. 104 | — | ready | The page misplaces `f` and `f′`; corrected in the reading. Formalise A) and B) first. |
| 9.21 | 104 | Corollaire 2 | Faithful respect of disjointness | sets, A) and B) | — | ready |  |
| 9.22 | 104 | Corollaire 3 | Comorphisms along a surjection | sets, A) and B) | — | ready |  |
| 9.23 | 108 | Lemme 1 | `b ∨ b* = c` is solvable iff `b ∨ (∁b ∧ c) = c`; the largest `b*` | lattice, antitone `∁` | `lemme1`, `lemme1_max` | proved |  |
| 9.24 | 108 | Lemme 2 | Four forms of « `b ≤ c` generate a Boolean subalgebra » | spatios | `lemme2`, `Lemme2ivPage`, `lemme2_iv_page_iff`, `lemme2_iv_page_false`, `lemme2_iv_variant_iff`, `lemme2_ii_unit` | corrected | The last line of (iv) as we read it (`∁β ∧ (γ ∨ α) = α`) forces `c = 1`: refuted. The second transcription reads `∁γ` there, which is equivalent to (iii); the restored relations are equivalent too. (ii) needs `Σ ≠ 0` (one-element spatios: `n = 0`). The NB on `n` is not formalised. |
| 9.25 | 108–110 | Corollaire | Four forms of orthomodularity | spatios | `corollaire_p108` | proved | The cardinals in parentheses in (iii) are not formalised. |
| 9.26 | 110 | Question | Is every (finite) spatios orthomodular? If so, Boolean? | spatios | `o6_not_orthomodular`, `mo2_orthomodular`, `mo2_not_distrib` | refuted | All three answers are no, as he suspected for the first two. |
| 9.27 | 114 | Lemme 1 | When a disjoint family lies in a complete Boolean subalgebra | spatios | — | ready |  |
| 9.28 | 115 | Corollaire 1 | The same when `Sup e_i ≠ 1` | spatios | — | ready |  |
| 9.29 | 118 | Lemme 2 | When `A ∪ B` lies in a complete Boolean subalgebra | spatios | — | ready |  |
| 9.30 | 120–121 | Lemme 3 | Commensurability of a flag of figures | spatios | — | ready |  |

## Scholies

Not in the count. They restate what precedes them, often as an equivalence of data, and several
are needed for the comparison of the drafts (step 8).

| Folder | Pages |
|---|---|
| 156-4 | 23; 36–37 |
| 156-5 | 7 |
| 156-6 | 28; 54–55; 56 |
| 156-7 | 106–108, `≬`-magasins and `∣∘∣`-magasins |
| 156-8 | 15; 17; 20; 86–87 |
| 156-9 | 59; 79; 96–98 |

## Lean results on these folders outside the list

These statements carry no label in the readings.

| Folder | Pages | Lean | Result |
|---|---|---|---|
| 156-2 | 14–15 | `toComp_injective`, `riv_one_eq_zero_iff` | the rives of a subset embed in the clopen sets of `Ã` |
| 156-3 | 11–15 | `middle_iff`, `order_of_cuts` | the cuts determine the order up to reversal |
| 156-4 | 65–68 | `hexagon_saturated`, `hexagon_not_distrib` | the supports need not form a Boolean algebra |
| 156-5 | 12–14 | `sameComp_univ`, `not_C4` | `𝓜` is not connected and C 4 fails |
| 156-5 | 41–48 | `eq_glue_iff`, `threePoint_e_false` | characterisation e) is false; the corrected one |
| 156-6 | 40, 44–45 | `specious_iff`, `at8_iff_discrete` | specious families; At 8 in a trivial atelier |
| 156-7 | 81–83 | `supports_not_distrib`, `grid_orthomodular_iff` | supports of the two-strand string and of the grids |
| 156-8 | 102 | `can_supp_pa`, `can_supp_segment` | the « canular » computed correctly |
| 156-9 | 107 | `transpose_inverse` | transposes commuting with `∁` are inverse isomorphisms |
