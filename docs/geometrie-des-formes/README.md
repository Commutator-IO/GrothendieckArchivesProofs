# *Vers une géométrie des formes* — register

A. Grothendieck, *Vers une géométrie des formes (topologiques)*, handwritten notes of June–July
1986, University of Montpellier, Grothendieck fonds, folders 156-1 to 156-9 (chapters I to IX,
with the beginning of a chapter IX bis), written between 5 June and 15 July 1986. This folder holds
what is read rather than compiled: one register per chapter, the errata, and the review. The work
is tracked in [issue #203](https://github.com/Commutator-IO/GrothendieckArchivesProofs/issues/203).

## Sources

1. Our transcription, what is on the page: `transcripts/156-N/batch-*.fr.tex` in
   [grothendieck-project](https://github.com/Commutator-IO/grothendieck-project).
2. The second transcription, Book V of an independent edition, page by page in French (scan
   number = our page + 1).
3. Our modernised reading, `transcripts/156-N/156-N.modern.tex`: what the mathematics needs; its
   footnotes give missing hypotheses, gaps and counterexamples.

The page decides what a statement is; sources 1 and 2 are two machine readings of it, neither
checked throughout by a person. Source 3 explains and corrects, and never replaces the statement.
The statements are summarised in our words; the exact wording is on the page.

## Chapters

| Chapter | Folder, dates | Document | Lean files |
|---|---|---|---|
| I. Segments and lieux | 156-1, 5–7 June | [chapter-1-segments.md](chapter-1-segments.md) | `Grothendieck/Order/Folder156_1.lean`, `Grothendieck/Order/Folder156_1Orientation.lean`, `Grothendieck/Order/Folder156_1Completions.lean`, `Grothendieck/Order/Folder156_1Finish.lean` |
| II. Failles, lieux and rives | 156-2, 6–7 June | [chapter-2-failles.md](chapter-2-failles.md) | `Grothendieck/Order/Folder156_2.lean`, `Grothendieck/Order/Folder156_2Failles.lean` |
| III. Tronçons and cuts | 156-3, 8–9 June | [chapter-3-troncons.md](chapter-3-troncons.md) | `Grothendieck/Order/Folder156_3.lean`, `Grothendieck/Order/Folder156_3Moderate.lean` |
| IV. Analysis situs, first mouture | 156-4, 10–14 June | [chapter-4-contrees.md](chapter-4-contrees.md) | `Grothendieck/Order/Folder156_4.lean`, `Grothendieck/Order/Folder156_4Axioms.lean`, `Grothendieck/Order/Folder156_4Starts.lean`, `Grothendieck/Order/Folder156_4Rest.lean`, `Grothendieck/Order/Folder156_4Completions.lean`, `Grothendieck/Order/Folder156_4Finish.lean` |
| V. Algèbre des figures | 156-5, 14–18 June | [chapter-5-set-figures.md](chapter-5-set-figures.md) | `Grothendieck/Order/Folder156_5.lean`, `Grothendieck/Order/Folder156_5Sets.lean`, `Grothendieck/Order/Folder156_5Model.lean`, `Grothendieck/Order/Folder156_5Contree.lean`, `Grothendieck/Order/Folder156_234.lean` (5.12 (d)) |
| VI. Analysis situs, second mouture | 156-6, 18–22 June | [chapter-6-ateliers.md](chapter-6-ateliers.md) | `Grothendieck/Order/Folder156_6.lean`, `Grothendieck/Order/Folder156_6Atelier.lean`, `Grothendieck/Order/Folder156_6Lieux.lean`, `Grothendieck/Order/Folder156_6Scholie.lean`, `Grothendieck/Order/Folder156_6Answers.lean`, `Grothendieck/Order/Folder156_6Finish.lean`, `Grothendieck/Order/Folder156_6Open.lean` |
| VII. Analysis situs, third mouture | 156-7, 23–26 June | [chapter-7-supports.md](chapter-7-supports.md) | `Grothendieck/Order/Folder156_7.lean`, `Grothendieck/Order/Folder156_7ML.lean`, `Grothendieck/Order/Folder156_7Ficelle.lean`, `Grothendieck/Order/Folder156_7Grid.lean`, `Grothendieck/Order/Folder156_7Atelier.lean`, `Grothendieck/Order/Folder156_7Supports.lean`, `Grothendieck/Order/Folder156_7Answers.lean`, `Grothendieck/Order/Folder156_7Finish.lean` |
| VIII. Analysis situs, fourth mouture | 156-8, 26 June – 4 July | [chapter-8-magasins.md](chapter-8-magasins.md) | `Grothendieck/Order/Folder156_8.lean`, `Grothendieck/Order/Folder156_8Magasin.lean`, `Grothendieck/Order/Folder156_8Figures.lean`, `Grothendieck/Order/Folder156_8Prefigures.lean`, `Grothendieck/Order/Folder156_8Supports.lean`, `Grothendieck/Order/Folder156_8Data.lean`, `Grothendieck/Order/Folder156_8Completions.lean`, `Grothendieck/Order/Folder156_8Answers.lean`, `Grothendieck/Order/Folder156_8Finish.lean` |
| IX. Dispositions and spatios | 156-9, 5–15 July | [chapter-9-spatios.md](chapter-9-spatios.md) | `Grothendieck/Order/Folder156_9.lean`, `Grothendieck/Order/Folder156_9Spatios.lean`, `Grothendieck/Order/Folder156_9Transposes.lean`, `Grothendieck/Order/Folder156_9Strates.lean`, `Grothendieck/Order/Folder156_9Completions.lean` |

Chapters IV, VI, VII and VIII are four successive versions (« moutures ») of the same *Analysis
situs*; their axioms (C, At, ML, Mag) change meaning from one to the next, and each has its own
Lean structure. [versions.md](versions.md) compares them by theorems (results V.1–V.10, not in
the count below).

## Status

Each chapter document has, for each labelled statement (proposition, theorem, lemma, corollary or
question of the modernised reading; a combined label such as « Corollaires 1–4 » is one line), its
content, its Lean declarations and its status, in the order of the pages. The status is held in
the chapter's status table and nowhere else.

- **proved**: the statement holds as the reading gives it, proved in Lean;
- **corrected**: the original form is refuted in Lean and a corrected form is proved;
- **refuted**: a counterexample is in Lean;
- **partial**: part of the statement is proved; the notes say what is missing;
- **not formalised**: looked at and left out of Lean, with the reason.

For statements nobody has started, what the sources lead one to expect: **ready**, the page or the
reading gives a proof or a clear argument; **gap**, the proof is missing or incomplete there, or
the statement is only wished for; **suspect**, the reading gives a reason to think it false as
written. These describe the sources, not a check: a *ready* statement can still turn out false.

Totals, recomputed from the nine status tables by `scripts/check_register.py`:

| Folder | proved | corrected | refuted | partial | not formalised | ready | gap | suspect | Total |
|---|---|---|---|---|---|---|---|---|---|
| 156-1 | 3 | · | · | 3 | · | · | · | · | 6 |
| 156-2 | 1 | 1 | · | 2 | · | · | · | · | 4 |
| 156-3 | 7 | 2 | · | · | 1 | · | · | · | 10 |
| 156-4 | 15 | 13 | 4 | 2 | 11 | · | · | · | 45 |
| 156-5 | 15 | 1 | 1 | 1 | 2 | · | · | · | 20 |
| 156-6 | 35 | 2 | · | · | 2 | · | · | · | 39 |
| 156-7 | 43 | 7 | 4 | 1 | 6 | · | · | · | 61 |
| 156-8 | 34 | 1 | · | 1 | · | · | · | · | 36 |
| 156-9 | 25 | 5 | 1 | · | · | · | · | · | 31 |
| **Total** | **178** | **32** | **10** | **10** | **22** | **·** | **·** | **·** | **252** |

The register had 168 rows: the 165 of the inventory and 8.20a–c, added by #207. Row 8.25a
(156-8, p. 112, a lemma on supports missing from the inventory) was added by #220, hence 169.
Added rows take a letter so that the other numbers do not change. The answers to the fresh-reader
reviews of chapters I–V added the labelled statements those reviews found without a row, with the
next free numbers of their chapter: 3.10, 4.21–4.45, 5.14–5.20 (33 rows), hence 202. The answers
to the reviews of chapters VI–IX added in the same way, placed at their page, 6.22–6.39,
7.33–7.61, 8.31–8.32 and 9.31 (50 rows), hence 252.

Statements outside the count — unlabelled results, scholies — appear in the chapter documents at
their page, marked « not in the count ».

## Errata and review

- [versions.md](versions.md): the four drafts of *Analysis situs* compared, draft by draft
  and axiom by axiom.
- [errata.md](errata.md): every false or incomplete statement found so far, with its Lean
  counterexample and corrected form.
- [review/transcriptions.md](review/transcriptions.md): where our transcription and Book V differ,
  and which reading was kept.
- [review/review.md](review/review.md): the review, to be written by a fresh reader.

## Checking

```bash
python3 scripts/check_register.py
```

checks that every Lean name cited on a **Lean:** line or in a status table is declared in
`Grothendieck/Order/Folder156_*.lean`, and that the totals above are those of the nine tables.
