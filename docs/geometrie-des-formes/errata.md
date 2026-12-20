# Errata — false or incomplete statements

Every statement of folders 156-1 to 156-9 found false or incomplete so far: the refuted and
corrected ones, the false parts of partial ones, and the gaps whose failure is located. The
number is that of the chapter's status table (`—` for a statement outside the count); the status
itself is only in the chapter. Many of these are the author's own question marks: these are
private working notes, and several failures are pointed out on the page itself.
[Back to the register](README.md).

| No. | Page | What fails | Lean | Corrected form |
|---|---|---|---|---|
| [1.2](chapter-1-segments.md) | 156-1, 7 | The sketch needs a segment from $x$ meeting $I$ only in $x$; F3 gives disjointness near $x$ only. A failure forces a digon (`Data.Axioms.exists_digon_of_not_cor1At`). No countermodel found. | `Data.Axioms.cor1At_iff`, `Data.Axioms.exists_branch_disjoint` | Holds under the added hypothesis `Shrink` (`Data.Axioms.cor1At_of_shrink`), and without digons (`Data.Axioms.cor1_of_noDigon`), e.g. in the segment and interval models. |
| [1.3](chapter-1-segments.md) | 156-1, 8 | Rests on 1.2. | `Data.Axioms.cor2_of_cor1` | Holds wherever 1.2 does, e.g. without digons (`Data.Axioms.cor2_of_noDigon`). |
| — | 156-2, 15 | Bi-rive remark: « $A$ not empty » should be « $A$ not open ». | `riv_one_eq_zero_iff` | $\mathrm{Riv}(A, X) = 0$ iff $A$ is open. |
| [3.6](chapter-3-troncons.md) | 156-3, 28 | With $\prec$ as in the body of p. 27, a) does not give b) or c) (doubled origin); the interstitial is not $\{x \mid T < x < T'\}$. | `DO.not_prop28`, `DO.not_condC`, `DO.not_prop28Set` | In moderate position a), b), c) are equivalent; the interstitial is given by its ends (`PT.prop28_corrected`, `PT.interstitial_spec`). |
| [3.7](chapter-3-troncons.md) | 156-3, 28 | The strict minorants of a tronçon need not be a pseudo-tronçon. | `DO.not_cor1` | The left interstitial $\mathcal{L}_{\le c}$ or $\mathcal{L}_{<c}$ (`PT.cor1_corrected`). |
| [3.8](chapter-3-troncons.md) | 156-3, 28 | Dually for strict majorants. | `DO.not_cor2` | `PT.cor2_corrected`. |
| — | 156-3, 27 (margin) | Read as a claim (second transcription), « $\prec$ implies moderate position » is false. | `DO.prec_not_moderate` | Read as a requirement (our transcription). |
| [4.3](chapter-4-contrees.md) | 156-4, 41 | Both transcriptions write $F \cup F_X$ where $F' \cup F_X$ is meant. | — | $F' \cup F_X$ (`Depart3.prop_p41_ab`). |
| [4.7](chapter-4-contrees.md) | 156-4, 51 | The infimum property for $\ll$ fails in an eight-figure contrée of the fourth start; the unproved step is $\bar F' \cap \tilde G = \bar G'$. | `Depart4.not_cor_p51`, `Depart4.TwoCellsSets.contree` | — (no corrected form in the fourth start). |
| — | 156-4, 54 | Corollaire 1: $F \mapsto \bar F$ does not turn suprema into unions under C 1–C 4 ($M_3$). | `Depart5.not_cor1_p54` | True under sup-primeness (`Depart5.cor1_p54_of_supPrime`). |
| [4.8](chapter-4-contrees.md) | 156-4, 56 | a): not every closed part of $\bar F$ comes from a sub-figure ($M_3$). | `Depart5.not_prop_p56_a` | True under sup-primeness (`Depart5.prop_p56_a_of_supPrime`); b) holds (`Depart5.prop_p56_b`). |
| [4.9](chapter-4-contrees.md) | 156-4, 56–57 | For disjoint $F$, $G$, sub-figures of $F \cup G$ are not unions of sub-figures ($M_3$). | `Depart5.not_prop_p56_57` | Expected under sup-primeness; not formalised. |
| [4.10](chapter-4-contrees.md) | 156-4, 59–61 | Not every finite closed part of pairwise compatible multistrates is the set of strata of a figure ($M_3$). | `Depart5.not_prop_p61` | True under sup-primeness (`Depart5.prop_p61_of_supPrime`). |
| [4.11](chapter-4-contrees.md) | 156-4, 61–62 | The Lemme (a connected sub-figure of $F' \sqcup F''$ lies in one of them) fails in $M_3$. | `Depart5.not_lemma_p61` | True under sup-primeness (`Depart5.lemma_p61_of_supPrime`). |
| — | 156-4, 68 | The presumed Boolean algebra of saturated parts is not distributive in general. | `hexagon_not_distrib` | A complete ortholattice (`supp_union_cosupp`, `isSaturated_iInter`). |
| [4.12](chapter-4-contrees.md) | 156-4, 73–74 | The page's route goes through the Corollaire of p. 74, which does not follow from C 1–C 8 (as the page says). | `Depart5.not_cor_p74` | The Lemma holds by C 6 (a) (`Depart5.lemma_p73`). |
| [4.13](chapter-4-contrees.md), [4.15](chapter-4-contrees.md) | 156-4, 76–78 | The infimum property (Lemme 2, abandoned on the page) fails in an eight-figure model of C 1–C 8 with sup-prime multistrates. | `Depart5.not_propP76Inf`, `Depart5.not_lemma2_p78`, `Depart5.TwoCells.contree` | Under the NB of the margin of p. 78, induction commuting with infima (`Depart5.prop_p76_inf_of_infComm`, `Depart5.lemma2_p78_of_infComm`). |
| [4.16](chapter-4-contrees.md), [4.17](chapter-4-contrees.md) | 156-4, 78–80 | b): a multistrate need not refine a least stratum; hence the map of p. 80 is not defined. | `Depart5.not_prop_p78_b`, `Depart5.not_cor_p80` | Under `InfComm`, sup-primeness and finite dimension (`Depart5.prop_p78_b_of_infComm`, `Depart5.cor_p80_of_infComm`). |
| [4.19](chapter-4-contrees.md) | 156-4, 82–83 | The proof applies C 8 (a), stated for multistrates, to a figure. | — | Closed by C 6 (a) (`Depart5.eq_of_le_sd`, `Depart5.raff_antisymm`). |
| [4.20](chapter-4-contrees.md) | 156-4, 88 | The multishadow need not be admissible: on the closed segment $a, b < c$ the shadow of ${\downarrow} c$ has empty open part. | `Depart5.not_prop_p88` | — (156-6 makes it the axiom At 8). |
| [5.1](chapter-5-set-figures.md) | 156-5, 1 | Both transcriptions write « $x \in L$ » in 1° and « $x \in \mathfrak{L}$ » in β), and $B \subset A$ in $\partial A$. | — | Points of $\vert F \vert$; strict inclusion (`prop1_one_iff_two`, `stratum`). |
| — | 156-5, 12–14 | $\mathcal{M}$ is not connected and C 4 is not vacuous, for any $L$ with two points. | `not_C4`, `sameComp_univ` | — |
| [5.11](chapter-5-set-figures.md) | 156-5, 31 | b), c), d) are not equivalent, nor equivalent to $F'' = F'$. | `Sets.not_corP31`, `Sets.example1_p31`, `Sets.example2_p31` | Proved: b ⇔ c (`Sets.condB_iff_condC`); c and d together characterise $F'$ (`Sets.condC_condD_iff`); the struck a) holds (`Sets.subd_extended`). |
| — | 156-5, 41–48 | Characterisation e) is false (« ultra faux », p. 48). | `threePoint_e_false` | The closing condition of p. 48 (`eq_glue_iff_closure`). |
| [6.4](chapter-6-ateliers.md) | 156-6, 32–33 | At\*1–At\*5 as listed on p. 33 are satisfied by a two-point pair $H_0$ that comes from no atelier. | `Ensembliste.theoremeScholie_false`, `Ensembliste.not_prinMem_H₀` | Add the clause « $\Phi_A \in \mathfrak{F}_\mathcal{M}$ » of At\*2 (p. 31), which every atelier satisfies (`Ensembliste.atStar2_prinMem_multomb`); the corrected equivalence is not proved. |
| — | 156-6, 49 | The Lemma for preorders (the struck « pré ») is false. | `not_pull_injective_preorder` | For ordered sets (`pull_injective`, `exists_pull`). |
| [6.18](chapter-6-ateliers.md) | 156-6, 73 | Converse not proved on the page; made into At 12. | — | Holds under At 12, for figures through At 3 (`Atelier.prop73`); direct sense `Atelier.prop73_of_compat`. |
| — | 156-7, 5 | At 6 as written for a strate $X$ of $F$ is vacuous (by At 5). | `Atelier.at6_page` | $X \ll F$, as on pp. 6 and 23 (field `at6` of `Atelier`). |
| [7.23](chapter-7-supports.md) | 156-7, 93 | (b) fails for infima and (c) fails, for the formal lemma of p. 96 and for ateliers: the clique ateliers satisfy At 1–At 7, At L 1–At L 3, At CL, At D. | `thm93_inf_false`, `thm93_diff_false`, `thm93_diff_false_cycle`, `cliqueAtelier_axioms`, `thm93_inf_false_atelier`, `thm93_diff_false_atelier`, `thm93_diff_false_cycle_atelier` | (a) and (b) for suprema hold for ateliers (`Atelier.thm93_a_atelier`, `Atelier.thm93_sup_atelier`); (d) for the formal lemma (`thm93_d`). |
| [7.26](chapter-7-supports.md) | 156-7, 97 | $S \parallel S' \Rightarrow S' = (S \vee S') \cap \complement S$ (orthomodular law) fails; refuted by the author on p. 98. | `path_lemma3_false` | — |
| [8.2](chapter-8-magasins.md) | 156-8, 9 | The margin's equivalence is only an implication. | `twoSegments_not_compat` | $X \neq Y$, $X \lessgtr Y \Rightarrow X \mathbin{\vert\circ\vert} Y$ (`dis_of_compat`). |
| [8.5](chapter-8-magasins.md) | 156-8, 10 | With $\mathring{\ll}$ (a reading of the ink) the corollary fails. | `twoSegments_cor3_as_transcribed` | With $\ll$ (`ref_iff_le_of_compat`). |
| [8.20a](chapter-8-magasins.md) | 156-8, 92 | (iii) as written is not equivalent to Mag L 2; corrected it does not imply (ii); the reading's form without divisibility is false. | `anti_magL2_not_condIII`, `threeLines_condIII'_not_magL2`, `fin2_condII_not_magL2` | Mag L 2 iff (i) divisible and (ii) (`magL2_iff`). |
| — | 156-8, 102 | « Canular »: $\mathrm{supp}^\circ\{P_a\} = \{P_a, P_b\}$ is wrong. | `can_supp_pa` | $\mathrm{supp}^\circ\{P_a\} = \{P_a\}$; what fails without H is the interval case (`can_supp_segment`). |
| [8.24](chapter-8-magasins.md) | 156-8, 107 | Written one-sided (« $\Phi \le_{\mathrm{pos}} \Psi$ », Book V « $<_{\mathrm{pos}}$ »), the lemma is false: the condition is symmetric in $\Phi$, $\Psi$. | `union_isPrefig_one_sided_false` | « $\Phi <_{\mathrm{pos}} \Psi$ or $\Psi <_{\mathrm{pos}} \Phi$ » (`union_isPrefig_iff`), and likewise for $<^1$ (`components_iff`). |
| [9.8](chapter-9-spatios.md) | 156-9, 49 | Atspat 2 as our transcription reads it ($X \trianglelefteq Y \Rightarrow X \mathbin{\vert o\vert} Y$) contradicts the antireflexivity of Atspat 1: no stratum at all. | `atspat2_page_false` | The strict $X \triangleleft Y$, as Book V reads (`AtspatData`). The proposition itself is only partly proved. |
| [9.9](chapter-9-spatios.md) | 156-9, 71 | The announced bijection is only an injection. | `lemme_p71_not_bijective` | Formula and injection (`lemme_p71`, `lemme_p71_injective`). |
| [9.16](chapter-9-spatios.md) | 156-9, 87 | Corollaire 5 for an arbitrary preorder: $S \mapsto S \cap E'$ need not be injective (two points, chaotic preorder, $E' = \{1\}$). | `cor5_page_false` | For a preorder finer than the canonical order (`cor5_p87`). |
| [9.24](chapter-9-spatios.md) | 156-9, 108 | The last line of (iv) as we read it forces $c = 1$; (ii) fails in the one-element spatios. | `lemme2_iv_page_false`, `lemme2_ii_unit` | The restored relations (`lemme2`); with $\complement\gamma$, as the second transcription reads, the line is (iii) (`lemme2_iv_variant_iff`). |
| [9.26](chapter-9-spatios.md) | 156-9, 110 | The hopes (every spatios orthomodular; every finite one; orthomodular implies Boolean) all fail, as he suspected for the first two. | `o6_not_orthomodular`, `mo2_orthomodular`, `mo2_not_distrib` | — |
| [9.29](chapter-9-spatios.md) | 156-9, 118 | The generated algebra is said to be $\mathfrak{P}(\hat B)$; it is $\mathfrak{P}(\hat B \sqcup \{e_0\})$ when $\sup A \neq 1$. Checked by hand. | — | The lemma itself holds (`lemme2_p118`). |
| [9.30](chapter-9-spatios.md) | 156-9, 120 | The « il suffit » of Lemme 3: in the hexagon $O_6$, the flag $\{1\} \ll \{1, 3\}$ has $A$ commensurable but is not. | `lemme3_page_false` | With condition a) of Lemme 2 at each step (`lemme3_corrected`); the « il faut » holds (`lemme3_forward`). |

## Suspected, not yet checked

None at present. 8.8 (156-8, p. 12), listed here until #215, turned out true: the gluing of
refinements holds in $\mathrm{Fig}(\mathcal{M})$ under Mag 1–Mag 4 (`raff_glue`).
