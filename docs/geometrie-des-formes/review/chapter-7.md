# Review of chapter VII (folder 156-7): ML axioms, supports, magasin spécial

- Date: 20 December 2026.
- Reader: fresh AI reader, did not write the proofs.
- Commit reviewed: `origin/main` at `3a4bae24049b37c7859ee04892ce3e93a382c835`. The 156-7 register
  and the six Lean files (`Folder156_7.lean`, `Folder156_7ML.lean`, `Folder156_7Ficelle.lean`,
  `Folder156_7Grid.lean`, `Folder156_7Atelier.lean`, `Folder156_7Supports.lean`) are the same as at
  `7af5089`.
- Sources read: our transcription (`transcripts/156-7/batch-01` to `batch-06`, pp. 1–113), the
  second transcription (Book V pages 156-7 scans 009, 026, 043, 094, 096, 097, 100, 101, 104, 105,
  which are our pp. 8, 25, 42, 93, 95, 96, 99, 100, 103, 104), the modernised reading, and the Lean
  statements, not their docstrings. Nothing was compiled.

These are private working notes from June 1986. Much of what fails below the author flags himself:
« On voudrait » (p. 8), « Lemme 1 (?) » (p. 89), « J'aimerais prouver le Théorème » (p. 93), « ?
Faux » in the margin of the formal Lemme (p. 96), « Faux » beside Lemme 3 (p. 97), « Rideau… »
(p. 98), « Proposition 2 (?) » and « Proposition (?) » (pp. 103–104).

## Statement by statement

Each line compares the Lean statement with the page.

| No. | Page | Verdict | Remark |
|---|---|---|---|
| 7.1 | 8 | *faithful with remarks* | `prop1_8_mp` holds unconditionally, `prop1_8_mpr` under At L 3 and At CL. *Partial* is accurate, since the page wishes for `⇐` and then posits it as At CD 1. The margin says the criterion is « faux dans le cas simplicial » and that this is « un contre-ex. à At 11 » (of 156-6): the author believes `⇐` can fail, which supports leaving it open. #234 does not list 7.1 (M4). |
| 7.2 | 21 | *faithful* | `lemme1_21` drops the hypotheses `P ≤ Q` and `x ∈ omb Q`. This generalises the statement. |
| 7.3 | 21 | *faithful* | `lemme2_21`. At D is used for `⇒` only, as the page says. |
| 7.4 | 25 | *faithful with remarks* | `ML.lemme1` adds « `X`, `Y` under a common element ». The hypothesis is necessary: without it the Lemme is false (M3). Book V reads no hypothesis on p. 25 (scan 026), where ours has `\ill{}`. The proof of the page applies ML 1, which needs a common upper bound, and Lemme A of p. 40 states one. The added hypothesis is the right correction, but the register should say that it is needed and why. |
| 7.5 | 26 | *faithful* | `ML.cor26`, `ML.ml3_isLeast`, under a common bound as in 7.4. |
| 7.6 | 27 | *faithful* | `ML.lemme2_ll`, `ML.lemme2`. ML 1 in its generalised form (« On admettra ML 1 sous forme généralisée »), which is the ML 1 of p. 34 and the field `ml1`. |
| 7.7 | 28–29 | *faithful* | `ML.cor1_28` … `ML.cor4_29`. |
| 7.8 | 29–30 | *faithful* | `ML.lemme3`. |
| 7.9 | 30 | *faithful* | `ML.lemme4`. |
| 7.10 | 30–31 | *faithful* | `ML.lemme5`. |
| 7.11 | 32 | *faithful* | `ML.lemme6_cor`, `ML.lemme6`. |
| 7.12 | 32 | *faithful with remarks* | The register says « Part a) only ». Part b) (`x ∥ y` iff `x`, `y` are disjoint in the built atelier) is proved, as `ML.disj_tilde_lieu` in `Folder156_7Atelier.lean`. Cite it and drop « Part a) only ». |
| 7.13 | 33 | *faithful* | `ML.lemme8`, stated on the data. Its reading in the atelier is `ML.atL2`. |
| 7.14 | 33–37 | *faithful with remarks* | `theoreme_scholie` omits « spécieux » on the atelier side. Necessity is therefore stronger than the page. Sufficiency does not assert that `Φ` is specious, which holds by construction but is not stated. The register says the page « does not say » that `Φ` satisfies At D. P. 22 (c) states At L 2 + At L 3 ⇒ At D, so the page does imply it (M5). |
| 7.15 | 42 | *faithful with remarks* | `prop42`, necessity only. *Partial* is accurate: pp. 43–49 end with « on tourne en rond ». MΛ 1 is read with `X' ≤ X`, and Book V scan 043 confirms that reading (a rotated `≤`). #234 does not list 7.15 (M4). |
| 7.16 | 76 | *faithful* | `lemme76`, `lemme76_converse`. `lemme76_converse_false` supplies the counterexample that p. 75 announces. |
| 7.17 | 76 | *faithful* | `cor76`, `cor76_injective`. |
| 7.18 | 78 | *faithful* | `lemme2_78` without (vi a)_𝓜, which generalises the page. |
| 7.19 | 80 | *faithful* | `img_supp`, `img_cosupp`, `subset_supp_iff`, `supp_subset_supp_iff`, `orth_iff`, `supportsIso`. The order isomorphism onto `𝔓(P)` is more than the page writes, and is correct under Supp². |
| 7.20 | 86 | *faithful* | `cor86`. `Y_{∂X} = ∅` is read as `Y ∥ ∂X`. The page itself makes the two equivalent under At D, which is a hypothesis of `cor86`. |
| 7.21 | 89 | *faithful with remarks* | The page labels it « Lemme 1 (?) », « OK sous réserve de At L2, L3 ». Lean adds At D, which p. 22 (c) derives from At L 2 + At L 3 (M5). |
| 7.22 | 89 | *faithful with remarks* | The page assumes At L 1–At L 3. Lean adds At D, which the page's own proof uses (p. 90, « par At D »). |
| 7.23 | 93 | *to correct* | The status should be *corrected*, not *refuted*. (a), (b) for suprema and (d) are proved for ateliers (`Atelier.thm93_a_atelier`, `Atelier.thm93_sup_atelier`, `Atelier.thm93_d_atelier`), and (b) for infima and (c) are refuted. The register gives *corrected* to 5.11 and 7.30, where the true parts are proved and the rest refuted. The counterexamples satisfy every hypothesis the page uses (At L 1–At L 3, p. 99). The reference « Book V's chapter on support counterexamples » names no file (M7), and the author's own « ? Faux » beside the formal Lemme (p. 96) is not mentioned (M8). |
| 7.24 | 93–94 | *faithful* | `Atelier.lemme3_94`, with « `B ∪ {X}` admissible » as pairwise compatibility. |
| 7.25 | 93–95 | *faithful with remarks* | `Atelier.lemme4_95`. The reading `Y' ≪ Y` on p. 95 is confirmed by Book V scan 096; ours reads `Y' ≤ Y`. |
| 7.26 | 97 | *faithful with remarks* | `path_lemma3_false` is the author's own path. The page marks the Lemme « Faux » in the margin. `lemme3_97_false_atelier` answers his hope (p. 98) that At L 1 restores it: it does not. |
| 7.27 | 99 | *faithful with remarks* | `lemme99_false` satisfies every hypothesis as read. `F ≼ X` is the definition recalled on p. 100 (`F ≪ X`, `supp F = supp X`), and both transcriptions agree on it (Book V scan 101). The witness is degenerate, though: `F ≼ X` holds because both cosupports are empty (M6). |
| 7.28 | 100 | *faithful with remarks* | `lemme99_false`, `Atelier.Cor100`. Book V reads a « ? » in the margin beside this Corollaire. |
| 7.29 | 101–103 | *faithful with remarks* | `MagSpec.prop1_103`. Mag 1″–Mag 3″ are not written on the page. The encoding (Prat Λ 1, 3, 4 of p. 51 with `Λ = 𝓜`) and the reading of Mag 5″ with conclusion `X' |∘| Y'` are recorded in divergence 13. |
| 7.30 | 103–104 | *faithful with remarks* | `prop2_103_mpr_false` in `N6` satisfies Mag 1″–5″ and divisibility (the « axiome genre At L1 » the page asks for, read as every element having an interior lieu). The counterexample rests on `|∘|` being primitive: `X` and `Y`, which share the strate `K`, are simply not declared `|∘|`. That is legitimate for the structure as encoded. |
| 7.31 | 104 | *faithful* | `MagSpec.lemme104` holds for all lieux, which generalises the page. |
| 7.32 | 104–105 | *faithful with remarks* | `prop104_mpr_false`, the same `N6`. The direct sense is the page's argument (« à cause de Mag 5″ »). |

Counts: 17 *faithful*, 14 *faithful with remarks*, 1 *to correct*.

## Main comments

**M1. Labelled statements of the folder missing from the register.**
- *Location.* The status table of chapter 7. It jumps from p. 8 (7.1) to p. 21 (7.2), and from
  p. 42 (7.15) to p. 76 (7.16).
- *Observation.* The following statements are labelled on the page, not struck, and have no row:
  - p. 8, Cor. Main 1 and Cor. Main 2 (consequences of At CD 1; the Cor 1 and Cor 2 above them are
    struck);
  - p. 9, Cor. 1–3 and a marginal « Corollaire 4 » of At CD 1′₀;
  - p. 14, a second « Proposition », which restates 7.1;
  - p. 16, a Proposition (`F' ∥ G' ⟺ F'_L ∥ G'_L`), its Cor. Main 1 (At D₀), and a « Prop. » under
    At pol 1;
  - p. 17, the Proposition for specious ateliers and Cor. Main 1 (gluing under At C);
  - p. 18, Corollaire 2, a « Prop. » (At supp for figures) and a « Question »;
  - p. 19, Cor 1–3 of At ens;
  - p. 20, the « Cor » of At L 2 and the « Cor » of At L 3;
  - p. 40, Lemmes A, B, C and their Corollaire;
  - p. 41, Lemmes A′ and B;
  - p. 48, Lemme 1;
  - p. 49, Lemmes 2 and 3 (« ne passent pas »);
  - p. 54, a Proposition on the canonical morphism into `Fig(𝓛)`;
  - p. 55, Lemme 1;
  - p. 96, the formal Lemme (Lean `thm93_*` and `SJ`, cited only inside 7.23);
  - p. 97, Lemmes 1 and 2 (Lean `lemme97_1`, `lemme97_2`, cited only inside 7.23 and 7.24);
  - p. 102, « Cor. de Mag 4″ » (Lean `MagSpec.io_of_compat`, listed as « not in the count »).

  The struck p. 44 and p. 7 are excluded. The modernised reading treats most of these in prose, which
  may explain why the inventory skipped them, but the README counts « each labelled statement ».
- *Evidence.* Checked by hand against `transcripts/156-7/batch-01` to `batch-06`.
- *Action.* Add lettered rows (7.1a, …, 7.15a, …). Several are already proved: p. 96, p. 97, and
  p. 102. Others restate ML lemmas with `Λ` in place of `𝓛` (pp. 40–41), and can be marked *ready* or
  proved by copying the ML proofs. Lemmes 2 and 3 of p. 49 are failed attempts the author abandons and
  should be recorded as such.

**M2. 7.23 is corrected, not refuted.**
- *Location.* 7.23, p. 93.
- *Observation.* Three of the five assertions hold for ateliers and are proved, and two are refuted.
  Elsewhere the register calls this *corrected* (5.11, « its true parts proved »; 7.30, « the
  corrected form is the direct sense »).
- *Evidence.* `Atelier.thm93_a_atelier`, `Atelier.thm93_sup_atelier`, `Atelier.thm93_d_atelier`,
  `thm93_inf_false_atelier`, `thm93_diff_false_atelier`.
- *Action.* Change the status to *corrected* and recompute the totals (156-7: 24 proved, 3
  corrected, 3 refuted, 2 partial).

**M3. The hypothesis added to Lemme 1 of p. 25 is necessary.**
- *Location.* 7.4, `ML.lemme1`; register divergence 1.
- *Observation.* Without « `X`, `Y` under a common element », the Lemme is false under ML 0–ML 5.
  Take `M = {X, Y, x}` with the discrete order and `≪` generated by `x ≪ X` and `x ≪ Y`, and `∥`
  empty. ML 0–ML 5 hold: ML 1 with `Z' = Z`, ML 2 and ML 3 with `x`, and ML 5 vacuously. Here `x ∈
  omb(X)° ∩ omb(Y)` but `X ≰ Y`. Book V reads the opening of p. 25 with no hypothesis, and ours has
  an illegible word. If the page indeed has none, the statement as written is false and 7.4 would be
  *corrected*.
- *Evidence.* Checked by hand.
- *Action.* Add the three-element witness to `Folder156_7ML.lean` (a `decide` proof, like `D9`).
  Say in divergence 1 that the hypothesis is forced, not just plausible.

**M4. #234 does not record 7.1 and 7.15.**
- *Location.* Issue #234; register 7.1 and 7.15 (*partial*).
- *Observation.* Issue #203 says that #239 recorded the blockers of 7.1 and 7.15 in #234. The body
  of #234 (20 December, no comments) lists neither. Its section C has only 1.2, 1.3, 1.6, 7.27–7.28
  and 6.4.
- *Evidence.* `gh api …/issues/234`.
- *Action.* Add to #234 section C: 7.1 `⇐` from At 1–At 7 alone (the margin's simplicial example
  is not reconstructed), and 7.15 sufficiency with `≪` an order.

**M5. At L 2 + At L 3 ⇒ At D (p. 22 (c)) would remove a hypothesis everywhere.**
- *Location.* 7.14 (the register says the page does not claim At D for `Φ`), 7.21, 7.22, 7.24,
  7.23 (a), (d).
- *Observation.* P. 22 (c) states At L 2 + At L 3 ⇒ At D ⇒ At D₀. Lean carries At D as a separate
  hypothesis next to At L 2 and At L 3 in most theorems of pp. 89–95.
- *Evidence.* Checked by hand: the implication is on the page. It was not checked in Lean.
- *Action.* Prove `Atelier.atD_of_atL2_atL3` or find a counterexample. Then correct the sentence on
  At D in 7.14 and drop the hypothesis where it becomes redundant.

**M6. The witness for 7.27 has trivial supports.**
- *Location.* 7.27, 7.28; `lemme99_false`, `N9`.
- *Observation.* In `N9`, `F = P̃ ≼ X̃` holds because the cosupports of `P̃` and `X̃` are both empty:
  the lieu `z` meets `q`, `u` and `y`. So « same support » carries no information. The counterexample
  satisfies the definition of p. 100 as written, so the verdict stands. But it does not test the
  author's intended reading, which is the realisation by points of p. 100, where `≼` means `|F| =
  |X|`. The register already leaves that version open.
- *Evidence.* `lemme99_false`, the `hempty` step.
- *Action.* Say this in the register entry. Optionally, look for a witness in which the cosupports
  are non-empty.

**M7. Book V reference without a file.**
- *Location.* 7.23, « What Book V's chapter on support counterexamples claims is now checked in
  Lean ».
- *Observation.* The other Book V citations of the chapter name the chapter file (7.1:
  `06o_optional_implications.tex`; 6.4: `06k_atstar_representation.tex`). This one does not, so it
  cannot be checked.
- *Evidence.* Register text.
- *Action.* Name the file of the working version of 15 December 2026.

**M8. The author's own « Faux ».**
- *Location.* 7.23, 7.26, pp. 96–97.
- *Observation.* The margin of p. 96 has « ? Faux » beside the formal Lemme, and that of p. 97 has
  « Faux » beside Lemme 3. The register presents the refutation of (b) for infima as « a new
  counterexample ». That is true of the five-point graph, but the reader should know that the
  author had already withdrawn the formal Lemme.
- *Evidence.* Our transcription pp. 96–97.
- *Action.* Add one sentence to 7.23 and to errata row 7.23.

## Answers (21 December 2026)

- **M1.** Fixed: rows 7.33–7.61 added at their pages, new numbers after the existing ones.
  Proved: 7.33–7.36, 7.38, 7.39 (pp. 8–9, 16, under At D: `Atelier.corMain1_8`,
  `Atelier.corMain2_8`, `Atelier.cor2_9`, `Atelier.lemme2_21`), 7.47, 7.48 (p. 20), 7.50, 7.54
  (pp. 40–41), 7.60 (p. 97), 7.61 (p. 102). Corrected: 7.37 (p. 14, = 7.1), 7.59 (p. 96, the
  formal Lemme). Partial: 7.49, 7.51, 7.53 (Lemmes A, C, A′). Ready: 7.46, 7.52, 7.58. Not
  formalised: 7.40, 7.41, 7.55, 7.57. Gap: 7.42–7.45, 7.56 (Lemmes 2, 3 of p. 49, the failed
  attempt, recorded as such). The struck statements of pp. 7, 8 and 44 stay out.
- **M2, 7.23.** Fixed: *corrected*; the totals are recomputed.
- **M3, 7.4.** Fixed: the three-element datum is in Lean (`ML.lemme1_without_bound_false`);
  7.4 is *corrected* (Book V reads no hypothesis, ours is illegible); divergence 1 says the
  hypothesis is forced; an errata row and a transcription row are added.
- **M4.** Replied: 7.1 and 7.15 are settled by #255 (7.1 converse refuted from At 1–At 7,
  `Atelier.not_prop1_8Mpr_N7`; 7.15 sufficiency proved with `≪` an order,
  `MLambdaOrd.prop42_sufficiency`), so #234 needs no entry. 7.1 is *corrected*, 7.15 *proved*;
  former gaps 12 and 15 are replaced.
- **M5.** Fixed: At L 2 + At L 3 ⇒ At D is proved (`Atelier.atD_of_atL2_atL3`). 7.14's sentence
  is corrected; versions without At D of 7.21, 7.22, 7.23 (a), (d), 7.24 are added
  (`…_of_atL`; the existing declarations are kept, not renamed).
- **M6.** Fixed: 7.27 says that in `N9` « same support » holds because both cosupports are empty,
  and that the reading by points is not tested. No witness with non-empty cosupports was sought.
- **M7.** Fixed: the Book V chapter is named, `06af_support_counterexamples.tex`.
- **M8.** Fixed: 7.23, 7.26, 7.59 and errata row 7.23 mention « ? Faux » (p. 96) and « Faux »
  (p. 97).
- **7.12.** Fixed: part b) is `ML.disj_tilde_lieu`; « Part a) only » dropped.
- **7.15, 7.1 (from #255).** Fixed: rows updated.
