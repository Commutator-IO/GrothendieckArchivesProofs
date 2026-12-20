# Review of chapter I (folder 156-1): segments and lieux

- Date: 20 December 2026
- Reader: fresh AI reader, did not write the proofs
- Commit reviewed: `7af50892f896b676489888f185f33cc733e491a8` (origin/main)
- Register: [chapter-1-segments.md](../chapter-1-segments.md)
- Sources read: our transcription `transcripts/156-1/batch-01.fr.tex`, `batch-02.fr.tex` (pp. 1–26,
  whole); Book V pages `156-1_scan007`–`scan009`, `scan017`, `scan021`–`scan023`; the Lean files
  `Folder156_1.lean`, `Folder156_1Orientation.lean`, `Folder156_1Completions.lean`. Nothing was
  compiled; Lean statements were read, not elaborated.

These are working notes of 5–7 June 1986. The chapter starts three times, and several of the gaps
below are the author's own: he writes on p. 17 that he has not checked the orientation statement
and that it should become an axiom if false.

## Statement by statement

| No. | Verdict | Note |
|---|---|---|
| 1.1 | *faithful with remarks* | `Data.SegModel.bd_inj` is Cor. 3 a) of p. 5 only inside a model-segment; the register says so. The four corollaries are easy in general from F1, F2 (hand check: Cor. 1 by iterating F1 inside $I_{x,z}$; Cor. 3 a) by the F2 case split that `bd_inj` already uses, with $I$ in place of the whole model; Cor. 4 because $x \in \partial I$ cannot lie in $J^\circ$ when $\tilde J = \tilde I$, by F2 on $J$). « Partial » is accurate; the gap is effort, not mathematics (M5). |
| 1.2 | *to correct* | p. 7, `Data.Cor1At`, `Data.Shrink`, `Data.Axioms.cor1At_of_shrink`. `Cor1At` is faithful to the page (both transcriptions agree). But the status « proved under the added hypothesis `Shrink` » overstates: the conclusion of `Shrink I x` does not use its antecedents and is the right-hand side of `cor1At_iff`, so for $x$ regular `Shrink I x` is equivalent to the corollary at $(I, x)$ (M1). The real partial results are `cor1_of_noDigon` and `interleave_of_not_cor1At`. |
| 1.3 | *to correct* | p. 8, `Data.Cor2`, `Data.Axioms.cor2_of_cor1`. Faithful statement, and Cor. 1 ⇒ Cor. 2 is the page's « appliqué deux fois ». Same wording problem as 1.2: « proved under `Shrink` » should read « holds wherever 1.2 does, e.g. without digons » (M1). |
| 1.4 | *faithful with remarks* | p. 11, `Data.le`, `le_iff`, `car_sub`, `le_swap`, `toPartialOrder`. `Data.le` is (ii) with the page's conventions for $[x_0, x_0]$ and $[x_0, x_1]$ (for $b = x_1$ the only segment with ends $x_0, x_1$ inside $I$ is $I$, by F1). (i) ⇔ (ii) is `car_sub` plus $x \in [x_0, x]$; (ii) ⇔ (ii bis) is exactly `le_swap`. The four conditions are proved in pieces, as the register says. |
| 1.5 | *faithful* | pp. 12–13, `Data.SegModel.biorder`, `intervals_axioms`, `intervals_segModel`, `intervals_le_iff`, `Diamond.example_segModel`. `LocDirDown` is the page's « si $x < y_1, y_2$ ∃ $y$, $x < y \le y_1, y_2$ » word for word, `LocDirUp` its dual (« dualement »). No hypothesis added: the converse needs density, both directednesses, $\bot \neq \top$, as the page lists. The diamond model is a real model (non-total, dense, locally directed). |
| 1.6 | *faithful with remarks* | pp. 15–17, `Data.Theorem16`, `Data.Orientable`, `classes_le_two`, `orientable_iff`, `theorem16_intervals`. `Orientable` keeps the core of the Théorème (two classes, the ends of each segment separated); the page's « de façon unique » and the bijections $\omega_S \simeq \omega_{\mathcal{L}}$ are not encoded, harmless since they follow from two classes. With no segment, `Orientable` holds vacuously although « exactement deux classes » fails; irrelevant for a regular non-empty model. Relation a) read through `Data.Corr` is the reading Book V also gives (« $o_J = o \vert J$ »). « Partial » and the reason are accurate and match #234 C. |

Counts: 1 faithful, 3 faithful with remarks, 2 to correct.

## Main comments

**M1 — `Shrink` is the conclusion restated.**
*Location:* 1.2, 1.3 (pp. 7–8); status lines of the register, #203 and #234.
*Observation:* `Data.Shrink I x` says: for every $K, u, v, I_u, K_v$ satisfying the hypotheses of F3's
disjointness, there exist $K', v'$ with $\partial K' = \{x, v'\}$ and $\tilde K' \cap \tilde I = \{x\}$.
The conclusion mentions none of the bound variables, and `exists_branch_disjoint` always supplies
the antecedent. So for $x$ regular, `Shrink I x` ⇔ « some $K$ issued from $x$ meets $I$ only in
$x$ » ⇔ `Cor1At I x y` (`cor1At_iff`). « Proved under `Shrink` » is therefore a tautology, not a
partial result.
*Evidence:* reading of `Data.Shrink`, `Data.Axioms.cor1At_iff`, `Data.Axioms.cor1At_of_shrink`
(checked by hand, no build).
*Action:* in the register (1.2, 1.3, table and divergence 1) replace « proved under the added
hypothesis `Shrink` » by « open; holds in every model without digons (`cor1_of_noDigon`), and a
failure must interleave with $I$ near $x$ (`interleave_of_not_cor1At`) ». Keep `Shrink` in Lean
(names are cited) but say in its docstring that it is equivalent to the conclusion. This is the
author's own sketch (p. 7) left with a gap, not an error of statement: no countermodel is known.

**M2 — F′3 is read, not reconstructed.**
*Location:* axiom F′3, margin at the foot of p. 6; divergence 5; `Data.Axioms.F3'`.
*Observation:* our transcription reads the margin only in fragments, which is why the register
calls F′3 « the reading's reconstruction ». Book V (`156-1_scan007`) reads it in full: « Il manque
partie (b) de F3 ou F′3 »: for $\partial I = \{x, y\}$ and $u, v \in I^\circ$ there is $w \in
I^\circ$ with $u, v \in I^\circ_{x,w}$, « donc » a $w'$ with $w' \in I_{x,u} \cap I_{x,v}$. The
second form is exactly `F3'` at the extremity $x$; the first is `F3'` at $y$, up to strictness,
which F1–F2 give. Book V also has a margin beside F3 sending to « renforcement F′3 » on pp. 10 and
20.
*Evidence:* Book V page above; `Data.Axioms.F3'` (checked by hand).
*Action:* change divergence 5 from « Gap » to a recorded reading supported by Book V, and add the
line to `review/transcriptions.md` (ours: fragmentary; Book V: the statement above; kept: Book V's,
which is `F3'`).

**M3 — F3 is the margin's form.**
*Location:* p. 6, F3; `Data.Axioms.F3`.
*Observation:* the body has $u \in I^\circ$, $v \in J^\circ$; the margin (both transcriptions)
says rather $u \in I \smallsetminus \{x\}$, $v \in J \smallsetminus \{x\}$. Lean uses the margin,
a weaker axiom. The docstring says so; the chapter document does not.
*Evidence:* `Data.Axioms.F3` (checked by hand).
*Action:* one sentence in section 2 or 5 of the chapter document.

**M4 — pages 8–9 and 18–26 have no row.**
*Location:* chapter document, section 3.
*Observation:* the register stops at p. 17. Statements left out:
- p. 8, « F5 équivaut à F′5 » (order two ⇔ the interiors through $x$ form a filter base): a claimed
  equivalence, not formalised.
- p. 9, Remarque 2: the restriction to any $\mathcal{L}' \subset \mathcal{L}$ satisfies F1–F5. By hand,
  F1–F3, F′3 and F5 pass to the restriction; the existence half of F4 needs the glued segment to
  stay inside $\mathcal{L}'$, which the page itself refuses to assert (« on n'affirme pas
  égalité », p. 7). Possibly false; not settled.
- p. 8 margin, in Book V only: the moderate arcs of a tame space satisfy F1–F4 but not F5.
- p. 18: in the linear case $\preccurlyeq$ is an order, strictly directed both ways and locally
  directed; p. 20: conversely a connected order, locally strictly directed, with $a' < a < a''$
  for all $a$, gives a regular connected model. `intervals_axioms` covers the converse once
  density is known, which the margin of p. 18 says follows.
- p. 21, Exemple: such an order need not be directed upwards (an easy check).
- p. 22, axiom F6 and its consequences a), b); pp. 23–26, réseaux and the case analysis of two
  consecutive segments, which stops mid-sentence.
Most of these are his own unfinished attempts.
*Evidence:* our transcription pp. 8–9, 18–26; Book V `156-1_scan009` (checked by hand).
*Action:* add rows marked *not formalised* with the reason, or one paragraph « pp. 18–26, not in
the count » listing them; at least F5 ⇔ F′5, Remarque 2, F6 and the p. 21 example.

**M5 — Corollaires 2–4 of p. 5 are within reach.**
*Location:* 1.1.
*Observation:* Cor. 3 a) holds in any model, not only a model-segment: the proof of `bd_inj` works
with $I$ in place of the whole model. Cor. 1, 2, 4 follow from F1, F2 in a few lines (sketches in
the line for 1.1).
*Evidence:* `Data.SegModel.bd_inj`; hand check.
*Action:* optional: generalise `bd_inj` to $S_I$ and add the other three, which would make 1.1
*proved*.
