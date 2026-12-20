# Where the two transcriptions differ

Our transcription (`transcripts/156-N/batch-*.fr.tex` in the edition) and the second, independent
transcription (Book V, page by page, `raw/clean_book/V/pages/fr/156-N/156-N_scanPPP.tex`, scan
number = our page + 1) are two machine readings of the same pages, neither checked throughout by a
person. Listed here are the disagreements recorded so far, in the Lean docstrings and the pull
requests #207–#250, on a symbol, a hypothesis or a word that bears on a statement. Pages are the
archive's. Where nothing is listed for a range of pages that was formalised, the two agree on the
statements used. The usual differences of spelling (Book V writes « Mog » for « Mag » and `≷` for
`≶`) are not listed.
[Back to the register](../README.md).

| Folder, page | Ours | Book V | Kept, and why |
|---|---|---|---|
| 156-1, 6 (margin at the foot, F′3) | fragments: « Il manque (6) de F3 … à partir de (F′3) : Soit $I \in S$, $u, v \in \tilde I^\circ$, alors … » | in full: « Il manque partie (b) de F3 ou F′3 », for $\partial I = \{x, y\}$, $u, v \in I^\circ$ some $w \in I^\circ$ with $u, v \in I^\circ_{x,w}$, « donc » some $w'$ in $I_{x,u} \cap I_{x,v}$; and a margin beside F3 sending to a « renforcement F′3 » on pp. 10 and 20 | Book V's: its second form is `Data.Axioms.F3'`; F′3 is on the page, not a reconstruction. |
| 156-1, 7 (margin of Cor. 1) | illegible | « prolongement d'un segment à une extrémité régulière » | No effect: the two agree on Corollaires 1 and 2. |
| 156-1, 5–8 (margin of F4) | « recollement » | « recomposition » | No effect on the axiom. |
| 156-1, 15 (Théorème) | « Si $\mathfrak{X}$ est régulier, et ses comp. connexes le sont » | « est régulier, ssi ses comp. connexes le sont » | No effect: the theorem is stated for a regular connected model (`Data.Theorem16`). |
| 156-1, 16 (relation a)) | an inserted clause, read only in part | « alors $o_J = o\vert J$ est un des deux ordres canoniques sur $J$ » | Same reading of a): $u$ least in $J$ for the order of p. 11 (`Data.Corr`). |
| 156-1, 17 (added lines) | illegible start; « S'il est vrai, il doit être immédiat » | « appartiennent à des classes distinctes (⟺ idem … $B_x$) », « Je n'ai pas la vérification ici »; « Sauf erreur, il doit être immédiat » | Book V's fills the gap; the « immédiat » step is `classes_le_two`, the rest is `orientable_iff`. |
| 156-2, throughout | « faille » | « ficelle » | Ours, the word of the modernised reading. |
| 156-2, 1 (cone) | « compact », doubtful | « compact » | Kept: needed for the levels of the cone (`Cone.exists_level_subset`, `Cone.not_exists_level_subset_nat`). |
| 156-2, 2 (NB (3)) | « Vraie pour $A$ sous-variété … dans une v[ariété] » | « Vraie pour $A$ sous-espace modéré compact dans esp. modéré $X$ » | Book V's is the true one: a non-compact closed submanifold (a line in $\mathbb{R}^2$) has no conical neighbourhood with compact base. Not formalised. |
| 156-2, 2 (margin NB (4)) | « (4) $A$ … $B = \emptyset$ » | « $A$ ouvert ⇔ $a$ isolé ⇔ $S = \emptyset$ » | Book V's; not formalised. |
| 156-2, 3 (margin NB) | « Si $(X, \{A,B\})$ est une faille et $C \subset U$ fermé … », the rest unread | that $(X/C, \{A, B\})$ is again a ficelle | Book V's; not formalised. |
| 156-2, 4 (Li a)) | parts $U_{A,C}$, $U_{B,C}$ | $X_{A,C}$, $X_{B,C}$ over a struck $U$ | Ours: p. 5 defines $X_{A,C}$ from $U_{A,C}$ (`side`, `xSide`). |
| 156-2, 5 (proof of the Proposition) | « $X \smallsetminus \{c\}$ ne serait pas connexe » | the same | Both slip: the contradiction is with $(X \smallsetminus A)/B$ connected (`prop_p5`). |
| 156-2, 6 (added condition on lieux) | « $C \in \{A,B\}$ ou $C$ régulièrement immergé dans $X$ » | « Li c) $C$ régulièrement immergé dans $U$ » | Ours (`IsLieuReg`). The two are equivalent by the locality NB (1) of p. 2, $U$ being an open neighbourhood of $C$ (not formalised). |
| 156-2, 6 (margin NB) | « Si $D$ est une partie fermée de $X$ telle que … $\mathcal{U}_{A,C}$ ou $D \subset \mathcal{U}_{B,C}$, alors $D$ … lieu … », mostly unread | that $C$ is still a lieu of the ficelle $(X/D, \{A, B\})$ | Book V's: a lieu of $F$ stays a lieu after contracting a closed $D$ on one side; the converse is what fails on p. 7 (`lieuComposantePage_false`). |
| 156-2, 8 | $\mathcal{F}_B$ illegible; « signifie simplement »; « disjoints » with $\Leftrightarrow$ | « $= \mathcal{L}$ »; « signifie aussi »; $\Rightarrow$ | Book V's for $\mathcal{F}_B$; Lean gives $\Leftrightarrow$ (`nb1_p9`). The claim is false either way (`ordreP8Page_false`). |
| 156-2, 9 (margin) | « $F_{A,C} \subset F_{A,D}$, $F_{A,C} = F_{A,D} \Rightarrow C = D$ » | « $X_{A,C} \subset X_{A,D}$ (and even $=$) does not imply $C \le D$ » | Book V's agrees with `lieuLe_iff`; not formalised. |
| 156-2, 10 (NB on triangulated spaces) | « Il y a alors $\infty$ de structures de faille réduite »; « triangulé » | « Il y a alors même une structure de ficelle réduite »; « triangulable » | Book V's; the modern reading's reservation about trees answers ours. Not formalised. |
| 156-2, 15 (bi-rive) | « ce qui implique, si $A$ n'est pas vide, que $\rho \neq \rho'$ »; margin NB « Cette algèbre … $\mathrm{Riv}(A)$ … faisceau … », mostly unread | « si $A$ n'est pas ouvert »; a margin NB: Riv is zero iff $A$ is open (as well as closed) | Book V's. The facsimile (crop of p. 15 viewed on 20 December, not committed) has « ouvert »: a detached « o » followed by a longer word than « vide », over a struck first letter; the margin is consistent with Book V's reading. With it the page is right (`riv_one_eq_zero_iff`). |
| 156-2, 17 (two mailles) | « compatibles » (bold, over struck words) | « comparables » (underlined), with « compatibles » struck | Book V's; not formalised. |
| 156-3, 17 (struck passage on the intersection) | mostly illegible, « larges » and « modérée » uncertain | read in full: the intersection of two closed (« larges ») sub-tronçons in moderate position is a tronçon, its frontier among theirs | No effect: the closed case of 3.5, proved for all pseudo-tronçons (`PT.prop27`, `PT.exists_inter`). |
| 156-3, 18 (Théorème) | « $I$ est unique »; struck words in 2° illegible | « $I$ est l'unique »; struck « $I = \emptyset$ ou » | Same content (`PT.thm18_unique`, `PT.union_eq_empty_iff`). |
| 156-3, 19 (Proposition) | « des parties modérées » for two parts, « fermées modérées » for families; margin partly read | « parties modérées ordonnées par l'inclusion »; the family statement called « Cor »; margin « Dém double récurrence sur nb de comp. conn. » | Closed moderate parts in both forms; Book V's margin is the proof followed (`PT.exists_modSup`). |
| 156-3, 27 (margin beside $\prec$) | a requirement: $T$, $T'$ must be in moderate position, disjoint | a claim: $\prec$ implies it | Ours: read as a claim the margin is false (`DO.prec_not_moderate`). Moderate position is a standing hypothesis of `PT.prop28_corrected`. |
| 156-3, 27 (subscript in $\mathcal{L}_{\le x}$) | hesitates between $\le$ and $<$ | the same | Page 28 has $<$. |
| 156-3, 28 (description of $S$) | $T \subset \mathcal{L}_{<x}$ | $T \subset \mathcal{L}_{<a}$ | Ours (`PT.Prop28Set`), the one that agrees with b). Both are refuted as a description of $S$. |
| 156-3, 28 (« Cor 2 ») | a second corollary | a struck beginning; the right interstitial defined « de même » | `PT.Cor2` formalises the « de même » sentence; the mathematics is the same. |
| 156-4, 41 (a) ⇒ b) of the Proposition) | $F \cup F_X$ | the same | Both slip: $F' \cup F_X$ is meant (`Depart3.prop_p41_ab`). |
| 156-4, 62 (struck paragraph after Corollaire 2) | « Je n'ai pas pu déduire … » | that not every non-empty figure need have a component, but figures of finite type do | No effect: struck; the Proposition is proved for any figure under sup-primeness (`Depart5.prop_p62`). |
| 156-4, 63 (margin) | fragmentary | « Dans tout ceci, on n'a pas besoin de C3 » | Book V's: C 3 is not used (`Depart5.prop_p62`). |
| 156-4, 74 (axiom invoked for the Lemma) | — | « C5 » over a struck « 6 » | No effect: the Lemma is proved from C 6 (a) (`Depart5.lemma_p73`). |
| 156-4, 78 (Proposition b)) | « caractérisé par » the induced sub-figure being $\neq X$ | an insertion citing « C12 », doubtful | No effect: the claim formalised, a least stratum exists, is common to both (`Depart5.PropP78b`, refuted). |
| 156-4, 80 (Corollaire, 4.18) | « Corollaire de prop. p. 78 »; $\tilde F$ the $X$ with $X \ll F$; « $G' \preccurlyeq G \preccurlyeq F$ » | « prop. page 76 »; $\tilde F$ the $X$ with $X \le F$; « $G' \ll G \preccurlyeq F$ », each sign over a struck $\le$ | Book V's: with ours the displayed inclusion is trivial, with Book V's it is the page's prose, which `Depart5.cor_p80_82` follows. |
| 156-4, 82 (reference in the Corollaire) | « p. 78 », doubtful | « prop. p. 76 » | The Proposition meant is that of pp. 78–79. |
| 156-4, 88 (margin) | « on utilise … » | « on a utilisé axiome d'invention » | No effect on the Proposition (`Depart5.not_prop_p88`). |
| 156-5, 1 (Proposition 1) | « pour tout $x \in L$ » in 1°, « $\forall x \in \mathfrak{L}$ » in β), $B \subset A$ in $\partial A$ | the same | Both slip: points of $\vert F \vert$ and strict inclusion are meant (`prop1_one_iff_two`). |
| 156-5, 7 (margin of the Proposition) | an illegible word | « pg 11 » | Book V's: d) is the Remarque of p. 11 (`prop_p7`). |
| 156-5, 8 (b) ⇒ c)) | « $\Psi$ fermé dans $\Psi$ » | « $\Phi \cap \Psi$ est $\Psi$-fermé dans $\Psi$ » | Neither as written: the argument needs $\mathfrak{L} \cap \Psi$ closed in $\mathfrak{L}$ (`prop_p7`). |
| 156-5, 9 (Corollaire 1) | « Corollaire ! » | « Corollaire 1 » | Label only (`cor1_p9`). |
| 156-5, 11 (Remarque) | — | — | Both give d) without proof; a) ⇒ d) ⇒ c) is ours (`compatD_of_compatA`, `compatC_of_compatD`). |
| 156-5, 19 (margin) | « et exiger $\vert F \vert \subset \vert G \vert$ » | « Cela implique » | No effect: it follows from a) (`prop_p19`). |
| 156-5, 22 (a) of the Proposition) | « élément maximal » | « minimal » | Ours: the proof needs maximal for $\le$ (`prop_p22`). |
| 156-5, 25 (Proposition) | « subdivision $G'$ de $G$ », $x \in \vert G \vert \smallsetminus \vert F \vert$ | « de $F$ », $\vert F \vert \smallsetminus \vert G \vert$ | Ours, which the proof needs (`prop_p25`). |
| 156-5, 28 | « demi-treillis » | « modération » | Ours: the infimum is proved (`prop_p28`). |
| 156-5, 31 (margin) | b), c), d) « équivalentes à a) » | « impliquées par a) » | No effect: a) is struck, and the Corollaire is refuted either way (`Sets.not_corP31`). |
| 156-5, 31–33 (proof of d) ⇒ b)) | $\varphi \vert F \smallsetminus G$ is « l'identité » | « l'inclusion can. » | Same mathematics. |
| 156-5, 40 (Lemme, (b)) | « fermée pour $\mathcal{T}'$ » | « pour $\tau$ » | (b) as the page's proof uses it (`lemma_p40_b`). |
| 156-5, 46 (Corollaire) | « surjectif » | « submersif » | No effect on the encoding of `cor_p46`. |
| 156-6, 23 | « Corollaire ! » | « Corollaire 1 » | Label only. |
| 156-6, 31 (At\*4) | $\Phi_A \cup \Psi_B$ | $\Phi_A \cup \Phi_B$ | Ours: Book V's is a slip (`Ensembliste.AtStar4`). |
| 156-6, 33 (margin NB on At\*4) | « il suffit » | « il ne suffit pas » | No effect on the refutation: both read At\*2 without the membership clause on p. 33 and with it on p. 31 (`Ensembliste.theoremeScholie_false`). |
| 156-6, 33 (long margin NB at the foot) | partly read | « merge At\*2 and At\*3 », Cor. $\Phi_A = \Psi_A$ | Book V's reading is proved: At\*3 for the refinement of p. 25 gives the equality part of At\*2 (`Ensembliste.atStar2_of_atStar3`). |
| 156-6, 41 | « spécieuses » | « spacieuses » | Ours, the word used elsewhere in the folder. |
| 156-6, 45 | $\partial X$ | $\delta X$ | Notation for the boundary only. |
| 156-6, 57 (axioms) | Atens♯1, Atens♯2 | « Atens t.f. 1, 2 » | Names only (`Ensembliste.IsAtensPair`). |
| 156-6, 64 (At 10) | hypothesis $X \between Y$ struck | hypothesis written in as an insertion | Book V's: the hypothesis is kept, as in the reading and on p. 83 (`Atelier.At10`). |
| 156-6, 72 (remark after Cor. 4) | ends « équivalente à At 10 » | ends « résulte aussi directement de At 10 » | Not formalised. |
| 156-6, 73 (struck converse) | $F' \vert K$ | $F' \vert K'$ | Ours; the converse is proved under At 12 (`Atelier.prop73`). |
| 156-6, 82 (Lemme) | no label | « Lemme » | Label only (`Atelier.lemma82`). |
| 156-6, 83 (Corollaire) | « Corollaire », $\mathrm{omb}(X)$ in (ii) | « Corollaire 1 », $\mathrm{domb}(X)$ | Neither: the proof uses $\mathrm{omb}\,F$, as `Atelier.cor83` does. |
| 156-6, 84 | a barred $\le$ | $\lneq$ | Same reading (strict); (iv) is struck and not formalised. |
| 156-7, 25 (Lemme 1, hypothesis) | an illegible word | no hypothesis | Neither alone: without a hypothesis the Lemme is false (`ML.lemme1_without_bound_false`); « under a common element » is added (`ML.lemme1`). |
| 156-7, 33 (Théorème-Scholie) | « il faut et suffit » | « il faut s. » | Same: both directions are proved (`theoreme_scholie`). |
| 156-7, 33, 35 | « atelier », « spécieux » | « atlas », « spacieux » | Ours, the words of the rest of the folder. |
| 156-7, 36 (figures of finite type) | read differently | for the figures of $\mathfrak{F}$ to be of finite type, iff $\mathfrak{F} = \mathfrak{F}_0$, an atelier only under b) | Not formalised. Both read « $\{\{X\}\}$ » in (iii), formalised as $\tilde X$. |
| 156-7, 86 (Corollaire) | the set of the second member « est contenu dans » $X^\circ$ by At supp 1 | « contient » | Book V's: At supp 1 gives that direction (`Atelier.cor86`). |
| 156-7, 94 (Lemme 3) | Lemme « 3 »; « mutuellement compatibles », doubtful | « 3\|8 »; « admissibles » | Same content: admissible is pairwise compatible (`Atelier.lemme3_94`). |
| 156-7, 95 (Lemme 4, case $L = Y$) | $Y' \le Y \le \partial X$, the first sign possibly $\ll$ | $Y' \ll Y \le \partial X$ | Book V's: the proof needs $Y' \ll Y$ (At D₀, `Atelier.lemme4_95`). |
| 156-7, 42 (MΛ 1) | $X' \ll X$ | $X' \le X$ | Book V's, as on p. 39 (`MLambda`). |
| 156-7, 76 | « Lemme ! » | « Lemme 1\|! » | Label only (`lemme76`). |
| 156-7, 99 | « dans le cas quasi-ensembliste » | « non quasi-ensembliste » | Neither decides: the Lemme is refuted for ateliers (`lemme99_false`). |
| 156-7, 103 (Proposition 2) | « ⇒ semble toujours vrai » | « sûrement toujours vrai » | Same claim; $\Rightarrow$ is proved (`MagSpec.prop2_103_mp`). |
| 156-7, 104 (margin) | « At L2 (?) » | « At L2⁺ » | No effect: the converse fails even with divisibility (`prop2_103_mpr_false`). |
| 156-8, 9 (margin, Proposition 2) | « si $X \neq Y$, $X \mathbin{\vert\circ\vert} Y \Leftrightarrow X \lessgtr Y$ », « $X \neq Y$ » uncertain | « Prop. $2_0$ : si $X \lessgtr Y$, $X \mathbin{\vert\circ\vert} Y \Leftrightarrow X \neq Y$ » | Book V's: the margin's proof (« ⇒ par Mag 3 a) », « Inv. ») fits it (`prop2_p9`); ours is refuted (`twoSegments_not_compat`). |
| 156-8, 9 (right side of Cor. 1) | $\ll$ overwritten into $\le$ (an earlier pass read $\ll$) | $X \le Y$ | Both forms are proved; they agree by Corollaire 3 (`le_of_compat_of_intLe`, `ref_iff_of_compat_of_intLe`). |
| 156-8, 10 (Cor. 3) | $\ll$, the ink not deciding against $\mathring{\ll}$ | — | $\ll$: with $\mathring{\ll}$ it is false (`twoSegments_cor3_as_transcribed`). |
| 156-8, 11 (Proposition 3) | « est croissante et » struck, « commutant aux » added | « est croissant et » kept, as an insertion | No effect: monotonicity is proved (`restr_mono`) along with the commutation. |
| 156-8, 12 (margin by Proposition 5) | « demande prop. 4 » | « descend après prop 4 » | No effect: our proof of Proposition 5 repeats the case split of Proposition 4 without using it. |
| 156-8, 12 (corollary of Proposition 5) | « $G' \le G$ » | « $G \le G$ » | Ours; Book V's is a slip. The Lean statement covers every $G' \ll G$ (`figPar_of_restr_eq_empty`). |
| 156-8, 30 (Mag 4′) | « alors *non* $X \mathbin{\vert\circ\vert} Y$ », « non » uncertain | the negation struck | The positive form, the only one compatible with Mag 4 of p. 7 (`IsMagasin'`). |
| 156-8, 35 (titles and NB) | « Morphismes de magasins »; « Variantes polyidéales »; the NB: the conditions « signifient que » $\varphi$ is injective (uncertain) | « Morphismes de maquettes »; « Variante polyédrale »; « impliquent » | No effect on the statements: the morphisms are those of magasins. The NB is formalised as an implication (`injective_of_trivial`). |
| 156-8, 37 (margin on the converse of c)) | « on devrait plutôt supposer » | « on n'a pas supposé pourtant » | Same formula, opposite tone; not formalised. |
| 156-8, 39 (Mag 4′ from Mag 2′ a)) | the remark is struck | the remark is inserted | Either way it holds: `isMagasin'_disOf_iff` proves Mag 4′ from Mag 2′ a). |
| 156-8, 45 (Proposition, 8.13) | the hypothesis $i \le j \Rightarrow X_i \subset X_j$ in the margin | in the body | Kept: without it the Proposition fails (`famCondI_not_condIII_without_mono`). |
| 156-8, 46 (margin on α), β), γ)) | mostly illegible | « non, cf page 44 » / « non plus, voir deuxième exemple » | Book V's, in agreement with `ex52_spec`, `ex53_spec`. |
| 156-8, 47 | « Cor. Main 1 », doubtful | « Corollaire 1 » | Label only (`fam_cor1`). |
| 156-8, 50 (Corollaire 3, b)) | illegible | « $i \neq j \Leftrightarrow X_i^\circ \cap X_j^\circ = \varnothing$ » | Book V's; the Corollaire is not struck in either (8.32, not formalised). |
| 156-8, 53 | $A_i - A_{i-1}$ | the same | Both slip: $A_i \smallsetminus A_{i+1}$ is meant (`ex53_spec`). |
| 156-8, 76 | $\mathrm{Omb}(A)$ | the same | Both slip: $\mathrm{Omb}^\circ(A)$ is meant (`prop_p76`). |
| 156-8, 91 (Mag 4) | relation illegible | $X < Y$ or $X \le Y$, doubtful index | Both forms of Mag 4 are proved for the magasin of $L$. |
| 156-8, 92 (after b)) | « b) vraisemblablement … (i) L soit div. », mostly illegible | « b) résulte de a) » | Book V's, which is what `iv_of_condII` proves (with divisibility). |
| 156-8, 93 (Corollaire) | « parfait », doubtful | « ponctuel » | Neither word decides; formalised as quasi-ensembliste (`magL2_lieux_iff`). |
| 156-8, 93 | « intérieur commun » | « raffinement interne commun » | Same mathematics. |
| 156-8, 107 (Lemme, 8.24) | « $\Phi \le_{\mathrm{pos}} \Psi$ » | « $\Phi <_{\mathrm{pos}} \Psi$ » | Neither: both are one-sided, and one-sided the lemma is false (`union_isPrefig_one_sided_false`); the reading's alternative is proved (`union_isPrefig_iff`). |
| 156-8, 108 (Théorème, 8.25) | $F_D$ « la figure fermée des strates constructibles », doubtful | « formée des strates interstitielles » | Both mean $F_D$ (`prefigConn`). |
| 156-8, 112 (margin) | « Ici il faut supposer $\Phi, \Psi$ des profigures » | « Oui, il faut supposer … des préfigures » | Same content; proved for préfigures (`supp_union_of_posLt'`). |
| 156-8, 116 (Théorème, 8.27) | « maximaux pour $\mathring{\ll}$ » | adds « (ou pour $\ll$, c'est pareil) », and « réunion disjointe » inserted | No effect on the statement (`eq_maximal_ombIntSet`, `ombInt_disjoint`). |
| 156-8, 117 (Théorème, 2)) | $\bar S = \mathrm{supp}^\circ(\bar\Phi)$, « je ne suis pas sûr », « Vérifier ! » | $S = \mathrm{Supp}^\circ(\bar\Phi)$, « on fera attention que $\bar\Phi$ peut fort bien être morcelée », « À vérifier ! » | Same claim, proved (`thm_p117_2`, `supp_clos_supp`). |
| 156-8, 122 (data of a préfigure) | the datum $\Psi$ numbered « 1°) » | « 4°) » | Numbering only (`PrefigData`). |
| 156-8, 124 (Proposition) | « Toute préfigure » | « Toute figure » | Ours: the statement is about préfigures (`prefigEquiv`). |
| 156-9, 5 (Corollaire, last line) | $X \triangleleft Y \Rightarrow X \mathbin{\vert o\vert} Y$ | a two-way arrow | Ours: the converse is false (`Strates.incid_iff_dis_false`). |
| 156-9, 6 (Corollaire) | « i.e. $\mathfrak{F}$ soit une figure » | « $\bar\Phi$ » | Same content (`Strates.cor_p6`). |
| 156-9, 9 ($\mathring{\ll}$ on $I_{<a}$) | $X \le a$ | $X < a$ | Book V's: with ours the Lemme of p. 11 is false (`Strates.lemme_p11_page_false`). |
| 156-9, 11 (Lemme) | « il f. et s. » | « il faut » | Ours: both directions hold (`Strates.lemme_p11`). |
| 156-9, 15 (Théorème) | « $\hat{\mathcal{A}}$-préfigure » | « $\hat{\mathcal{A}}$-polygone » | Ours (`Strates.IsHPrefig`). |
| 156-9, 46 (margin) | « qu'il faut supposer », uncertain | « rappeler\|supposer ici, comme condition (i) » | Same content: At 4 is assumed (`prop49`). |
| 156-9, 49 (Proposition) | « avec les seuls axiomes » | the same | Both: as listed, false (`prop49_page_false`); At 4 added (`prop49`). |
| 156-9, 49 (Atspat 2) | $X \trianglelefteq Y$ (a stroke after $\mathbin{\vert o\vert}$ noted) | $X \triangleleft Y$ | Book V's: with ours Atspat 2 contradicts antireflexivity (`atspat2_page_false`). |
| 156-9, 76–87 | « disposition » | « disjoncteur », « structure de disjonction » | Ours, the word of the rest of the folder. |
| 156-9, 83 (Corollaire 1 (ii)) | « surjection » struck | « est surjection » kept, underlined | Ours: with « surjection » onto $\mathfrak{P}(E')$, (ii) is not equivalent (`cor1_p83_surjection_false`). |
| 156-9, 89 (Proposition 3) | « transposées »; (iii) b) first relation ends in $\bar\alpha(A)$ | « prétransposées »; $\bar\alpha(A')$ | Ours for the word, the one of the rest of the folder; $\bar\alpha(A)$, the only one that typechecks (`prop3`). Both have $\mathrm{supp}^\circ_E(\bar\beta B)$ in the second relation, read $\mathrm{supp}^\circ_{E'}(\bar\beta A')$. |
| 156-9, 94 (Proposition 4) | « transposée »; (v) b) $\mathrm{supp}^\circ_{E'}(\alpha(x))$ | « prétransposée »; $\mathrm{supp}^\circ_{E'}(\bar\alpha(x))$ | Same mathematics: $\bar\alpha\{x\} = \alpha(x)$ (`prop4`). |
| 156-9, 104 (A)) | $S \wedge T$ and the non-empty Inf both in (ii), then (ii′), (iii′) | (ii), (ii′), (iii′), (iii″) | Labels only; all forms are in `A_p104`. |
| 156-9, 105 (Corollaires 1, 2) | « i.e. $f' : \Gamma \xrightarrow{\sim} E'$ » under (iii); in Cor. 2 (iii) the surjection is $g$ | the same clause under (iv); the surjection is $f$ | Both read $f'$ bijective and $g = f f'^{-1}$ (`cor1_p104`, `cor1_p104_g`). In Cor. 2 the surjection is $f$ (`cor2_p105`). |
| 156-9, 120 (Lemme 3) | passes from the definition of $A$ to p. 121 | a sentence: the $A''_i$ are formed of non-zero mutually disjoint elements, and mutually disjoint | Book V's sentence is proved (`lemme3_discrete`). Both write $\bigcup_{1 \le i \le n}$ in the definition of a commensurable flag and $\bigcup_{0 \le i \le n}$ in the lemma; the latter is used. |
| 156-9, 108 (Lemme 2 (iv), last line) | $\complement(\beta)$ | $\complement(\beta \vert \gamma)$, with $\gamma$ as first reading | Neither: with ours the line is false (`lemme2_iv_page_false`); with Book V's it is equivalent to (iii) (`lemme2_iv_variant_iff`). The restored relations are formalised (`Lemme2iv`). |
| 156-9, 108 (Lemme 2 (iv)) | « engendrent une sous-alg. de Boole … satisfaisant aux relations » | « … ou encore, on a les relations » | Book V's: the relations are the whole of (iv), as formalised. |
| 156-9, 108 (labels) | (iii) of Lemme 2; (iiii) of the Corollaire | « (iii\|iii′) »; « (iii!) » | Labels only. |

Both transcriptions agree on a misreading in one place: 156-8, p. 89, b) of $\mathring{\ll}$, where
both read $x \in \vert X \vert^\circ$ and $\vert Y \vert^\circ$ is meant. On 156-7, pp. 25–34 and
89–98, both read the numbering of ML (« ML 0 » on p. 29, « ML 4 » on p. 30, the renumbering of
p. 34, the footnote « l'axiome ML 4 est vide ») the same way.

Both transcriptions also write $\mathrm{omb}\,X$, $\mathrm{omb}\,Y$ for $\mathrm{omb}\,F$,
$\mathrm{omb}\,G$ in the corollaries of 156-6, p. 62.
