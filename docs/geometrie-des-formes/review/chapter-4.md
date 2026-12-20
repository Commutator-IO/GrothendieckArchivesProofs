# Review of chapter IV (folder 156-4): Analysis situs, first mouture

- Date: 20 December 2026
- Reader: fresh AI reader, did not write the proofs
- Commit reviewed: `7af50892f896b676489888f185f33cc733e491a8` (origin/main)
- Register: [chapter-4-contrees.md](../chapter-4-contrees.md)
- Sources read: our transcription `transcripts/156-4/batch-01.fr.tex` to `batch-05.fr.tex`
  (pp. 1–88; pp. 41–88 line by line, pp. 1–40 for labelled statements); Book V pages
  `156-4_scan048`, `scan052`, `scan055`, `scan057`, `scan063`, `scan065`, `scan072`, `scan079`,
  `scan081`, `scan082`; the Lean files `Folder156_4.lean`, `Folder156_4Axioms.lean`,
  `Folder156_4Starts.lean`, `Folder156_4Rest.lean`, `Folder156_4Completions.lean`. Nothing was
  compiled.

Working notes of 10–14 June 1986, restarted five times. The author knows where they are thin: Lemme
2 of p. 78 is abandoned on the page, the Corollaire of p. 74 is said not to follow from the axioms,
p. 80 observes that C 5–C 7 are tautological for $\preccurlyeq$ the equality, and the folder stops
on the statement of p. 88. The verdicts below measure the axioms as written, not his intentions.

The fifth-start axioms in Lean were compared with pp. 53–86: `Depart5.C1` (p. 53), `Irred` (the
page's « $F = \operatorname{Sup} F_i \Rightarrow \exists i, F_i = F$ », so $\emptyset$ is not
irreducible, as the docstring says), `C2` (p. 54), `C3` (p. 58, the second version), `C4` (p. 64),
`C5` (p. 69), `C6a`, `C6b`, `C6c` (p. 71 and its margin), `C7₀` (p. 72), `C8₀` (p. 82), `C8`
(p. 86), and $\preccurlyeq$ an order (p. 52): each matches the page. The fourth-start `Depart4.C1`
to `C7` match pp. 45–50, with C 4 in the corrected form of the margin of p. 47.

## Statement by statement

| No. | Verdict | Note |
|---|---|---|
| 4.1 | *faithful* | Not formalised; reason accurate and consistent with #234 B. |
| 4.2 | *faithful with remarks* | p. 38, `Depart3.prop_p38`. Assumes $\ll$ reflexive (p. 32) and reads compatibility of figures pairwise (Fig 4): both stated. |
| 4.3 | *faithful* | p. 41, `Depart3.prop_p41_ab`, `prop_p41_bc`. a) ⇒ b) ⇒ c) as on the page, with $F' \cup F_X$ for the page's $F \cup F_X$ (both transcriptions, divergence 9). Partial reason accurate, consistent with #234 A. |
| 4.4 | *faithful* | Not formalised; consistent with #234 A. |
| 4.5 | *faithful with remarks* | p. 48, `Depart4.cor3_p48`. $\Sigma$ reflexive is an added hypothesis of ⇒, stated (the page's Cor. 2 needs it). |
| 4.6 | *faithful* | p. 50, `Depart4.prop_p50`. The page's « qui raffine $G'$ » read as « $G$ », which is what it proves. |
| 4.7 | *faithful with remarks* | p. 51, `Depart4.CorP51`, `Depart4.not_cor_p51`, `TwoCellsSets.contree`. Checked by hand that `TwoCellsSets` satisfies C 4 *in the margin's corrected form* (« ∃ subdivision qui induit $G'$ + $G' \cap F \subset G$ »), which the page's own proof of p. 51 invokes (« C 4 revu et corrigé »). It does not satisfy the C 4 of the body ($G' \cup (F \smallsetminus G)$ a subdivision of $F$): for $F = A \cup B$, $G = A$, $G' = X$ that union is no figure. The register should say the model is for the corrected C 4. |
| U p. 54 | *to correct* | Corollaire 1 of p. 54 is **labelled** but listed « unlabelled, not in the count », although it is refuted in part (`Depart5.not_cor1_p54`). Corollaire 2 of p. 54 (the image $\Phi$ is closed under unions of members of a member) fails in $M_3$ too ($\{a\} \cup \{b\} = \{a, b\}$ is no $\bar F$; hand check) and has no line (M2). |
| 4.8 | *faithful* | p. 56, `Depart5.PropP56a`, `not_prop_p56_a`, `prop_p56_a_of_supPrime`, `prop_p56_b`. $M_3$ satisfies C 1–C 4 (`DiamondM3.axioms`) and the page derives the Proposition from C 1, C 2 only. |
| 4.9 | *to correct* | pp. 56–57, `Depart5.PropP56b`, `not_prop_p56_57`. The refutation in $M_3$ is valid. But « under sup-primeness … not formalised » is inaccurate: `Depart5.lemma_p61_of_supPrime` proves inside its body that for $F', F''$ disjoint with supremum $F$ and $G \le F$, $G = (G \wedge F') \sqcup (G \wedge F'')$ with the two parts disjoint, i.e. the surjectivity of $(F', G') \mapsto F' \cup G'$ under sup-primeness; and 4.11 cites « 4.9 under sup-primeness ». Extract it as a named theorem (with injectivity, $F' = (F' \cup G') \wedge F$, also short) and make 4.9 *corrected* (M3). |
| 4.10 | *faithful* | pp. 59–61, `Depart5.PropP61`, `not_prop_p61`, `prop_p61_of_supPrime`. $M_3$ has all figures of finite type, so it meets the page's hypotheses. |
| 4.11 | *faithful* | pp. 61–63, `Depart5.LemmaP61`, `not_lemma_p61`, `lemma_p61_of_supPrime`, `prop_p62`, `prop_p62_bij`. `Connexe` is the page's definition. The disjointness half of Corollaire 1 of p. 62 (two components are equal or disjoint) is in `prop_p62`; say so. |
| U pp. 65–68 | *faithful* | `hexagon_hyp`, `hexagon_not_distrib`. The page writes « Je présume » a Boolean algebra: his conjecture, correctly reported as false. |
| 4.12 | *faithful* | p. 73, `Depart5.lemma_p73`. Statement as on the page; the different route is stated. |
| U pp. 73–75, 84 | *faithful with remarks* | The Corollaire of p. 73 ($\ll$ is an order) and the Corollaire of p. 74 are labelled; « not in the count » should say why (M2). `not_cor_p74` uses the page's own model and agrees with the page. |
| 4.13 | *faithful with remarks* | p. 76, `Depart5.prop_p76`, `PropP76Inf`, `not_propP76Inf`, `prop_p76_inf_of_infComm`. The infimum half is false in `TwoCells`; true under `InfComm`, whose reading of the NB is a choice (M4). |
| 4.14 | *faithful* | p. 77, `Depart5.lemma1_p77`. Uses transitivity of $\preccurlyeq$ (p. 52, an order). |
| 4.15 | *faithful with remarks* | p. 78, `Lemma2P78`, `not_lemma2_p78`, `lemma2_p78_of_infComm`. Abandoned on the page (« J'abandonne »): his own gap. The counterexample satisfies C 1–C 8 (fields of `Depart5.Contree`) and sup-primeness; checked by hand on the figures listed. Correction rests on the reading of the NB (M4). |
| 4.16 | *faithful with remarks* | pp. 78–79, `prop_p78_a`, `PropP78b`, `not_prop_p78_b`, `prop_p78_b_of_infComm`. a) is proved under sup-primeness; the page's step « donc ∃ $i$ tel que $X \in G_i$ » itself needs that an irreducible below a supremum lies below a term, i.e. sup-primeness, so the added hypothesis is what the page uses silently. b): « dimension finie » is the page's own condition (p. 79), rendered `WellFoundedLT`. |
| 4.17 | *faithful* | p. 80, `CorP80`, `not_cor_p80`, `cor_p80_of_infComm`, `cor_p80_mono`. |
| 4.18 | *faithful with remarks* | pp. 80–82, `Depart5.cor_p80_82`. The register follows the page's prose (« toute strate … qui raffine la sous-figure $G$ de $F$ … est strate de $G$ »). The transcriptions differ on this page and `review/transcriptions.md` has no line: ours « Corollaire de prop. p. 78 », $\tilde F$ = the $X$ with $X \ll F$, « $G' \preccurlyeq G \preccurlyeq F$ »; Book V « prop. page 76 », $\tilde F$ = the $X$ with $X \le F$, « $G' \ll G \preccurlyeq F$ », each sign over a struck $\le$. With ours the displayed inclusion is trivial; with Book V's it is the prose. Add the line (M5). |
| 4.19 | *faithful* | pp. 82–83, `Depart5.raff_antisymm`. The repair (C 6 (a) where the page invokes C 8 (a) for a figure) is stated; Book V's working version is cited neutrally. |
| 4.20 | *faithful with remarks* | p. 88, `PropP88`, `not_prop_p88`. Valid against C 1–C 8: the closed segment with $\preccurlyeq$ the equality. But the page announces on p. 86 « axiomes de disjonction et de support » to come, and p. 80 says C 5–C 7 are tautological for the equality; the statement is the last line of the folder, without proof. Say « false under C 1–C 8 as written; the author announces further axioms (p. 86) », rather than a bare *refuted*. |

Counts: 11 faithful, 8 faithful with remarks, 1 to correct (numbered statements); of the three
unlabelled lines, one faithful, one faithful with remarks, one to correct.

## Main comments

**M1 — The main finding holds.**
*Location:* 4.7, 4.13, 4.15, 4.16 b), 4.17.
*Observation:* the eight-figure model (points $a < d < p, q$, $a < d' < x$; subdivisions $P_D
\preccurlyeq D$, $X \preccurlyeq A, B, A \cup B$) was re-checked by hand on the instances used:
C 6 (a) and its characterisation for $G = A, D, \{a\}$ under $X \preccurlyeq A \cup B$; the
corrected C 4 for the pairs $(A \cup B, A)$, $(A, D)$; $X$ refines $A$ and $B$ but not $D$. C 5
holds because every non-empty figure contains $a$, which is degenerate geometrically but allowed by
the axioms. The infimum property needs more than C 1–C 8, as the register says.
*Evidence:* `Depart5.TwoCells.contree`, `Depart4.TwoCellsSets.contree`, `not_lemma2_p78`,
`not_cor_p51`; hand check of the instances.
*Action:* none beyond 4.7 (mention the corrected C 4).

**M2 — Many labelled statements have no line.**
*Location:* chapter document, sections 3 and 4.
*Observation:* the register keeps 20 rows; these labelled statements have none, or only an
« unlabelled » mention: p. 24 Cor., Scholie; p. 26 Corollaire; p. 29 Cor.; p. 33 Cor.; p. 34
Corollaire; p. 37 Proposition (sous-contrée); p. 39 Cor., Remarque; p. 41 Cor. 1; p. 43 Cor.;
p. 47 Cor. 1, Cor. 2 ($\ll$ an order, fourth start); p. 49 Cor.; p. 50 Cor.; p. 53 Corollaire;
p. 54 Corollaires 1, 2; p. 55 Remarque 1°–3°; p. 57 Remarque and NB; p. 58 two Cor. (C 3);
p. 62 Corollaire 1; p. 63 the components of the contrée; p. 64 Corollaires 1–3 (after C 4); p. 65
Lemme (finite type of the components); p. 70 Corollaire (cosupports closed for $\preccurlyeq$);
p. 73 Corollaire; p. 74 Corollaire; p. 86 Cor. of C 8. Some are struck or trivial, two are false
in $M_3$ (Cor. 1 and 2 of p. 54), and the p. 64–65 block is where C 4 is motivated.
*Evidence:* our transcription, batches 2–5; `Depart5.not_cor1_p54`; hand check for Cor. 2.
*Action:* add rows for at least p. 47 Cor. 2, p. 54 Cor. 1–2, p. 62 Cor. 1, p. 64 Cor. 1–3, p. 65
Lemme, p. 70 Corollaire, p. 73–74 Corollaires, p. 86 Cor., each with a status or « not formalised »
and the reason; and stop calling the p. 54 corollary « unlabelled ».

**M3 — 4.9 under sup-primeness is already in Lean.**
*Location:* 4.9 (pp. 56–57); `Depart5.lemma_p61_of_supPrime`.
*Observation:* see the line for 4.9. The register says « should apply; not formalised » for 4.9
and « by 4.9 under sup-primeness » for 4.11: the two lines disagree.
*Evidence:* the body of `lemma_p61_of_supPrime` (`hlub`, `hdisj`), read by hand.
*Action:* extract the decomposition and its injectivity as `prop_p56_57_of_supPrime`; status of
4.9 to *corrected*; update the totals.

**M4 — The NB of p. 78 can be read two ways.**
*Location:* margin of p. 78; `Depart5.InfComm`; 4.13, 4.15–4.17.
*Observation:* both transcriptions read « $F' \mapsto G'$, sous-fig $F$ → sous-fig $G$, commute aux
$\operatorname{Sup}_{\le}$ quelc. et aux $\operatorname{Inf}_{\le}$ quelconques ». In the letters
of Lemme 2, beside which it stands ($G' = G \cap F'$), it says that $F' \mapsto G \wedge F'$
commutes with suprema: a distributivity, which `TwoCells` satisfies (it is sup-prime), so it would
not save Lemme 2. In the letters of Lemme 1 ($G \preccurlyeq F$ fixed, $G'$ induced on $F' \le F$)
it says that induction commutes with suprema (C 6 (c)) and infima, which is `InfComm` and does
save it. The register takes the second reading without comment. It is the better one (the Sup
half repeats C 6 (c) of p. 71, and the Inf half would be trivial in the first reading), but it is a
reading.
*Evidence:* our transcription and Book V `156-4_scan079`; `InfComm` (checked by hand).
*Action:* say in 4.15 and in the docstring of `InfComm` that the letters fit Lemme 1's square, and
that read on Lemme 2's square the NB is a distributivity that does not repair the Lemme.

**M5 — Transcription differences to record.**
*Location:* `review/transcriptions.md`.
*Observation:* p. 80 (4.18): reference p. 78 or p. 76, the definition of $\tilde F$ ($\ll$ or
$\le$), the first sign ($\preccurlyeq$ or $\ll$); see the line for 4.18. Also p. 51: our reading of
the proof's second diagram was corrected on the facsimile (note in our transcription); no effect on
4.7.
*Evidence:* our transcription p. 80; Book V `156-4_scan081`.
*Action:* add the p. 80 line.
