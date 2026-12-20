# Review of chapter V (folder 156-5): algèbre des figures, figures of sets

- Date: 20 December 2026
- Reader: fresh AI reader, did not write the proofs
- Commit reviewed: `7af50892f896b676489888f185f33cc733e491a8` (origin/main)
- Register: [chapter-5-set-figures.md](../chapter-5-set-figures.md)
- Sources read: our transcription `transcripts/156-5/batch-01.fr.tex` to `batch-03.fr.tex`
  (pp. 1–48; pp. 1–14, 31, 40–48 line by line, the rest for labelled statements); Book V pages
  `156-5_scan014`, `scan015`, `scan046`, `scan047`; the Lean files `Folder156_5.lean`,
  `Folder156_5Sets.lean`, `Folder156_5Model.lean`, `Folder156_5Contree.lean`. Nothing was compiled.

Working notes of 14–18 June 1986. The author corrects himself on the page (« c'est faux !! »,
« ultra faux » at pp. 31, 48), and several verdicts below agree with his own second thoughts.

## Statement by statement

| No. | Verdict | Note |
|---|---|---|
| 5.1 | *faithful with remarks* | pp. 1–2, `prop1_one_iff_two`, `prop1_two_three`, `prop1_three_one`, `admissible_iff`. 1° and β) for points of $\vert F \vert$ where both transcriptions write $x \in L$ (divergence 6), and strict inclusion in $\partial A$: both slips, stated. `Admissible` is 1° plus non-empty open strata, the definition of p. 3. |
| 5.2 | *faithful* | pp. 6–7, `prop_p6`. Proved without the margin's saturation, which only weakens a hypothesis. |
| 5.3 | *faithful with remarks* | pp. 7–11, `prop_p7`. d) has no proof on the page; the « dans $\Psi$ » of b) ⇒ c) is a slip in both transcriptions (divergence 7). |
| 5.4 | *faithful* | pp. 9–10, `cor1_p9`, `cor2_p9`, `cor3_p10`, `cor1_p9_converse_false`. The converse failing is the page's own remark. |
| U pp. 10–11 | *faithful with remarks* | The set model of the axioms. Its C 3, C 6 (b)(c), C 8 (0), C 8 are checked against the statements of 156-4, not against 156-5 (p. 26 has only « C8 trivial »), as the register says. Note that this model satisfies C 1–C 3, C 5–C 8 and fails C 4, so it does not test the infimum results of 156-4 under the full list. |
| U pp. 12–14 | *to correct* | Listed « unlabelled, not in the count », but p. 13 carries a labelled **Prop.** (both transcriptions): if card $L \le 1$, $\mathcal{M}$ is connected; if card $L \ge 1$ [read $> 1$], the multiplicities with a minimal element lie in one component; hence, for finite figures, $\mathcal{M}$ is connected and C 4 automatic. The second half is false: the multiplicity $\{L\}$ is comparable to no other (`sameComp_univ`), and p. 14's « en tous cas, $\mathcal{M}$ connexe » fails with it (`not_C4`). Count it as a refuted statement. |
| 5.5 | *faithful* | pp. 19–22, `prop_p19`, `raff_iff_spec`, `raff_antisymm`. « $A \cap F$ » for $A \cap B$ is a slip, stated. |
| 5.6 | *faithful with remarks* | pp. 22–23, `prop_p22`, `raff_union`. Ours « maximal », Book V « minimal »; the proof needs maximal. The Corollaire of p. 23 used here (`raff_union`) is labelled and should be named in the line. |
| 5.7 | *faithful with remarks* | p. 25, `prop_p25`. Ours $\vert G \vert \smallsetminus \vert F \vert$, Book V the reverse; ours is what the proof needs; stated. |
| 5.8 | *faithful* | p. 28, `prop_p28`, `prop_p28_family`, `interFig_eq_inter`. The empty family's infimum $\{L\}$ is a convention not on the page; stated. |
| 5.9 | *faithful* | p. 29, `prop_p29`; also covers the second Proposition of p. 28 ($F' \preccurlyeq F \Rightarrow F'.G \preccurlyeq F.G$). |
| 5.10 | *faithful* | p. 29, `cor_p29`, `setFig_c6a`. |
| 5.11 | *faithful with remarks* | p. 31, `Sets.CorP31`, `Sets.not_corP31`, `example1_p31`, `example2_p31`. `CorP31` matches the page (F″ a subdivision of F inducing G′; b), c), d) and « characterises F′ »). Both examples re-checked by hand. Example 1 uses the empty sub-figure $G = \emptyset$; a non-empty one does as well (on $\{p, q, r\}$: $F = \{\{r\}, \{p, q\}\}$, $G = G' = \{\{r\}\}$, $F'' = \{\{r\}, \{p\}, \{p, q\}\}$ satisfies d), not b), and $F'' \neq F'$; hand check), which forestalls the objection that $G = \emptyset$ is degenerate. |
| 5.12 | *to correct* | p. 40, `glue_admits`, `le_glue`, `lemma_p40_a`–`d`. The status is *proved*, but the register's own note and divergence 8 say that (d), « `glue` is the specialisation preorder of `glueTop` », is not proved, and #234 B lists 5.12 (d) as open. One place must give way: either status *partial* with that reason, or the link proved and the #234 item ticked (M3). |
| U pp. 41–48 | *to correct* | Listed « unlabelled », but the corollary of p. 45 is a labelled **Corollaire**; so are the Corollaire of p. 44 (a part of $\mathcal{U}$ has the same closure for $\tau$ and $\tau'$) and the first two Corollaires of p. 46 (quotient topology; surjective with 0-connected fibres), which have no line. The Lean results cited (`glue_downClosed_iff`, `eq_glue_iff_closure`) cover p. 44–45 in the preorder encoding. |
| 5.13 | *faithful* | p. 46 (third Corollaire), `cor_p46`. *Partial* and its reason (no nerves of posets in Mathlib) are accurate and match #234 B. The encoding through an arbitrary property $P$ that holds with a greatest element is a fair rendering of the page's one step. |

Counts: 7 faithful, 5 faithful with remarks, 1 to correct (numbered statements); of the three
unlabelled lines, one faithful with remarks and two to correct.

## Main comments

**M1 — Labelled statements counted as « unlabelled ».**
*Location:* p. 13 (Prop.), p. 44, p. 45, p. 46 (Corollaires).
*Observation:* the register's rule counts labelled statements; these four pages carry labels in
both transcriptions (Book V `156-5_scan014`, `scan046`, `scan047`) and are filed as unlabelled or
not at all. The Prop. of p. 13 is the one that is false (`not_C4`), which makes it the most
important to count.
*Evidence:* our transcription pp. 13, 44–46; Book V pages above.
*Action:* number them (5.3a or after 5.4 for p. 13; after 5.12 for pp. 44–46), give p. 13 the status
*refuted* with `not_C4`, `sameComp_univ`, and pp. 44–45 *proved* in the preorder encoding if the
cited lemmas are accepted as their statements; recompute the totals.

**M2 — Other statements without a line.**
*Location:* pp. 3, 14, 21, 23, 24.
*Observation:* p. 3 Remarques (β) is automatic when the family is finite or artinian); p. 14 NB
(the construction $F \boxtimes G$ and its open strata); p. 21 Corollaire (a form of b) of 5.5); p. 23
Corollaire (used inside 5.6 as `raff_union`); p. 24 NB. Minor, but p. 21 and p. 23 are labelled.
*Evidence:* our transcription (checked by hand).
*Action:* mention them in the lines of 5.5 and 5.6, or as « not in the count » with a reason.

**M3 — 5.12 (d) is not a missing theory.**
*Location:* 5.12 (d), divergence 8, #234 B.
*Observation:* #234 files « `glue` is the specialisation preorder of `glueTop` » under « the
theory is missing ». It is not: `lemma_p40_d` already shows `glueTop` is Alexandrov, `glue_admits`
and `le_glue` make `glue` the least preorder of $\mathfrak{T}$, and `lemma_p40_a`, `lemma_p40_b`
make `glueTop` the coarsest topology of $\mathfrak{T}$. What remains is the order-reversing
correspondence between Alexandrov topologies and preorders, which Mathlib's
`Topology.IsUpperSet`/`AlexandrovDiscrete` and specialisation-order API essentially provide.
*Evidence:* the statements of the five lemmas named (read, not built).
*Action:* move the item in #234 from B to « not done yet », and set 5.12 to *partial* until it is
proved.

**M4 — Scope of the set model.**
*Location:* U pp. 10–11, `setFig_axioms`, `not_C4`.
*Observation:* the set model is the author's « poorest model »; it fails C 4 because of $\{L\}$,
not for a deep reason. Restricting to figures whose members are proper parts of $L$, or adding a
point, might restore C 4; the page's intended repair is unclear. Nothing to correct; worth one
sentence so that readers of chapter IV do not take `not_C4` as a defect of the whole axiom list.
*Evidence:* `sameComp_univ`, `not_compatible_univ` (checked by hand).
*Action:* optional sentence in the chapter document.
