# Chapter I — Segments and lieux (folder 156-1)

*Vers une géométrie des formes (topologiques)*, chapter I, handwritten notes of 5–7 June 1986,
folder 156-1 (26 pages). Lean: `Grothendieck/Order/Folder156_1.lean`,
`Grothendieck/Order/Folder156_1Orientation.lean` (Corollaire 1 and digons, the orientation theorem),
`Grothendieck/Order/Folder156_1Completions.lean` (the shape of a failure of Corollaire 1).
[Back to the register](README.md).

## 1. What the chapter does

The chapter tries to describe a one-dimensional « form » (a graph whose edges are continua) by
two primitive notions only: *lieux* (points) and *segments*, each segment carrying a set of
lieux and two extremities. It starts three times; the third start (from page 5) keeps the
axioms F1 (divisibility), F2, F3 (branches at a lieu), F4 (gluing two segments at a regular
lieu) and F5 (a regular lieu has order two), plus a filtering condition F′3 that the reading
reconstructs from the foot of page 6. The main result (pages 10–13) is that a model which is a
single segment is the same thing as a bounded poset, dense and locally directed both ways, the
segments being the intervals; the order need not be total. The chapter then tries to orient the
connected models (pages 15–17), meets a counterexample (page 21), adds a sixth axiom, and calls
the resulting object a *réseau*.

Mathlib has partial orders, `DenselyOrdered`, `BoundedOrder` and the intervals `Set.Icc`, but no
axiomatics of segments and lieux, and no notion of a « locally directed » order. The setting
chosen is a structure `Data L S` (a type of lieux, a type of segments, for each segment its set
of lieux and its set of extremities) and a `Prop`-valued structure `Data.Axioms` with one field
per axiom, named after his numbering.

## 2. Setting and notation

| His term | Current name | Lean |
|---|---|---|
| lieu | point | the type `L` |
| segment $I$ | arc, closed interval | the type `S` |
| $\tilde I$, the lieux of $I$ | carrier | `Data.car` |
| $\partial I$, extremities | endpoints | `Data.bd` |
| $I^\circ = \tilde I \smallsetminus \partial I$ | interior | `Data.intr` |
| $I_{x,z}$, sub-segment given by F1 | sub-interval | `Data.IsSub` |
| lieu régulier | interior point of some arc | `Data.Regular` |
| branche, $I \mathrel{R_x} J$ | germ of arc at $x$ | `Data.SameBranch` |
| lieu d'ordre deux | point of valence two | `Data.OrderTwo` |
| axioms F1–F5, F′3 (pp. 5–8) | — | `Data.Axioms` (fields `F1`, `F2`, `F3`, `F3'`, `F4`, `F5`) |
| modèle-segment (p. 10) | a model that is one arc | `Data.SegModel` |
| the order of p. 11 from an extremity $x_0$ | — | `Data.le`, `Data.SegModel.toPartialOrder` |
| localement filtrant (p. 12) | locally directed | `LocDirDown`, `LocDirUp` |
| the intervals of a poset | — | `Seg`, `intervals` |
| no digon (ours) | a segment is determined by its extremities | `Data.NoDigon` |
| $\coprod \partial I \amalg \coprod B_x$, the relation $R$ of p. 16 | — | `Data.Ext`, `Data.Corr`, `Data.Elem`, `Data.OrRel` |
| orientation (pp. 15–17) | — | `Data.Orientable`, `Data.Theorem16` |

## 3. Results, in the order of the pages

**1.1 — Corollaires 1–4 (pp. 5–6).** From F1 and F2: the interior $I^\circ$ of a segment is
infinite; the two inclusions offered by F2 exclude each other; $J \mapsto \partial J$ is
injective, with an explicit image; a segment is determined by its lieux.
**Lean:** `Data.SegModel.bd_inj` in `Grothendieck/Order/Folder156_1.lean`. Status: *partial*.
Only the injectivity of $J \mapsto \partial J$ is proved, and only in a model that is a single
segment (`SegModel`), where it follows from the uniqueness clause of F1. The page proves only
the first corollary; the reading's footnote proves all four. The other three are not formalised.

**1.2 — Corollaire 1 (p. 7).** A segment extends beyond a regular extremity: if
$\partial I = \{x, y\}$ and $x$ is regular, some segment $J \supset I$ has $x \in J^\circ$.
**Lean:** `Data.Cor1` (the statement as on the page), `Data.Axioms.cor1At_iff`,
`Data.Axioms.exists_branch_disjoint`, `Data.Shrink`, `Data.Axioms.cor1At_of_shrink` in
`Grothendieck/Order/Folder156_1.lean`. Status: *partial*. Open under F1–F5 alone (no proof, no countermodel); proved in every model without digons, and a failure must
interleave with $I$ near $x$ (both below). The page's sketch takes a segment $K$
issued from $x$ in the other branch and glues it to $I$ by F4; that needs $K \cap I = \{x\}$.
`cor1At_iff` shows that this is exactly what is needed: for $x$ regular, the conclusion at
$(I, x)$ holds iff some $K$ issued from $x$ meets $I$ only in $x$. `exists_branch_disjoint`
shows what F1, F2, F′3, F3 do give: $K_{x,v} \cap I_{x,u} = \{x\}$, disjointness near $x$ only.
The hypothesis `Shrink` (such a $K_{x,v}$ can be shortened to avoid $I \smallsetminus \{x\}$),
under which the page's sketch goes through (`cor1At_of_shrink`), is no partial result: for $x$
regular it amounts to the right-hand side of `cor1At_iff`, that is, to the conclusion. No model of
F1–F5, F′3 where the corollary fails has been found.
Narrowed by #223 (`Data.Axioms.exists_digon_of_not_cor1At`, `Data.NoDigon`,
`Data.Axioms.cor1_of_noDigon`, `Data.SegModel.cor1`, `intervals_noDigon`, `intervals_cor1` in
`Grothendieck/Order/Folder156_1Orientation.lean`): if Corollaire 1 fails at $(I, x)$, some $w \in I \smallsetminus \{x\}$ is joined to
$x$ by two distinct segments, a digon. Take $w \in K_{x,v} \cap I \smallsetminus \{x\}$: $I_{x,w}$
and $(K_{x,v})_{x,w}$ have the same extremities and differ, since by F′3 $I_{x,w}$ shares an
initial piece with $I_{x,u}$, which $K_{x,v}$ avoids. So Corollaire 1 holds in every model where
a segment is determined by its extremities (the hypothesis `NoDigon`, ours), in particular in
the segment model and the interval models. The natural candidate for a countermodel (the
quotient by $t \mapsto t + 1$ of the line with doubled integers) breaks F1.
Narrowed again by #239 (`Data.Axioms.interleave_of_not_cor1At`,
`Data.Axioms.not_sub_of_branch_disjoint` in `Grothendieck/Order/Folder156_1Completions.lean`): in a failure at $(I, x)$, every
initial piece of the $K_{x,v}$ of F3 contains both a lieu of $I \smallsetminus \{x\}$ and a lieu
off $I$. A countermodel would have no first point where $K$ meets or leaves $I$ (crossings at
gaps, as over $\mathbb{Q}$, since F5 forbids lieux of order three). A model of this shape was
sketched by hand, not checked; no proof was found.

**1.3 — Corollaire 2 (p. 8).** If both extremities of $I$ are regular, $\tilde I \subset J^\circ$
for some segment $J$.
**Lean:** `Data.Cor2`, `Data.Axioms.cor2_of_cor1` in `Grothendieck/Order/Folder156_1.lean`.
Status: *partial*. What is missing: as for 1.2. That Corollaire 1 implies Corollaire 2 (« appliqué deux fois ») is proved, as on
the page; so 1.3 holds wherever 1.2 does, for instance without digons
(`Data.Axioms.cor2_of_noDigon` in `Grothendieck/Order/Folder156_1Orientation.lean`), and inherits its gap.

**1.4 — Proposition (p. 11).** For a model-segment with extremities $x_0, x_1$, four conditions
defining $x \preccurlyeq y$ from $x_0$ are equivalent, and the relation is an order.
**Lean:** `Data.SegModel.le_iff`, `Data.SegModel.car_sub`, `Data.SegModel.le_swap`,
`Data.SegModel.toPartialOrder` in `Grothendieck/Order/Folder156_1.lean`. Status: *proved*.
The relation is `Data.le` ($a \le b$ iff $a = b$ or $a$ lies on the segment from $x_0$ to $b$);
`le_iff` reads it on any segment with extremities $x_0, b$, `car_sub` says
$[x_0, b] \subset [x_0, c]$ for $b \in [x_0, c]$, `toPartialOrder` makes it an order, and
`le_swap` says that exchanging the extremities gives the opposite order. The four forms are
proved in pieces rather than as one equivalence. The page's argument is followed.

**1.5 — Proposition (pp. 12–13).** The order of p. 11 has a least element $x_0$ and a greatest
$x_1$, is dense (« infiniment divisible ») and locally directed downwards and upwards, and its
segments are exactly the intervals $[a, b]$, $a < b$. Conversely every such poset is a
model-segment.
**Lean:** `Data.SegModel.biorder`, `intervals_axioms`, `intervals_segModel`, `intervals_le_iff`,
`Diamond.example_segModel` in `Grothendieck/Order/Folder156_1.lean`. Status: *proved*.
`biorder` is the forward direction and uses F1, F2, F′3, F4 only (F3 and F5 are not needed);
F′3 gives the local directedness and F4 makes every interval a segment. The converse
(`intervals_axioms`, `intervals_segModel`) holds on any dense poset locally directed both ways,
F4 even without its regularity hypothesis; `intervals_le_iff` says that the order read back is
the given one. `Diamond.example_segModel` is a model-segment whose order is not total (an open
square standing on a vertex in $\mathbb{Q}^2$), which is why the chapter does not assume
segments totally ordered. The page's argument is followed.

**1.6 — Théorème (pp. 15–17).** A connected regular model has an orientation: the equivalence
relation $R$ on the extremities and branches ($\coprod \partial I \amalg \coprod B_x$), generated
by a) passing to a sub-segment and b) its counterpart for branches, has exactly two classes, and
the two extremities of each segment lie in distinct classes.
**Lean:** `Data.Ext`, `Data.Corr`, `Data.Elem`, `Data.OrRel`, `Data.Orientable`,
`Data.Theorem16`, `Data.Axioms.classes_le_two`, `Data.Axioms.orientable_iff`,
`intervals_invariant`, `theorem16_intervals` in `Grothendieck/Order/Folder156_1Orientation.lean`. Status: *partial*. Stated as on the
page (`Theorem16`); a) is read with the order of p. 11 on $I$ ($u$ the least element of $J$ for
the order with least element $x$). Proved: the step the page calls « immédiat », at most two
classes in a regular connected model (`classes_le_two`); hence the theorem is equivalent to the
two extremities of a single segment lying in distinct classes (`orientable_iff`), which is the
statement the page proposes to make an axiom. Proved in full for regular connected interval
models, the linear case (`theorem16_intervals`), where the orientation is the order. Not proved
and not refuted in general: a loop of overlapping segments reversing the order would give a
non-orientable model, and none was found or excluded; #239 did not advance it (nothing built
or excluded). The page has no proof; ours for the bound:
a sub-segment carries the classes of $I$; at a regular $z$ inside $L_0$, F3 compares a segment
issued from $z$ with $L_0{}_{a,z}$ and $L_0{}_{b,z}$, and it shares an initial piece with one of
them, since three segments meeting pairwise only in $z$ contradict F5 and F′3; connectedness
propagates. Only a) and b) are used, not $R_x$.

## 4. Status table

| No. | Page | Label | Axioms | Lean | Status | Notes |
|---|---|---|---|---|---|---|
| 1.1 | 5–6 | Corollaires 1–4 | F1, F2 | `Data.SegModel.bd_inj` | partial | Injectivity of `J ↦ ∂J` only, in a single-segment model. The page proves only the first corollary; the reading's footnote proves all four. |
| 1.2 | 7 | Corollaire 1 | F1–F4 | `Data.Cor1`, `Data.Axioms.cor1At_iff`, `Data.Axioms.exists_branch_disjoint`, `Data.Axioms.cor1At_of_shrink`, `Data.Axioms.exists_digon_of_not_cor1At`, `Data.Axioms.cor1_of_noDigon`, `Data.SegModel.cor1`, `intervals_cor1`, `Data.Axioms.interleave_of_not_cor1At` | partial | Gap located: Cor. 1 at `(I, x)` ⇔ some `K` issued from `x` with `K ∩ I = {x}`. A failure forces a digon, and `K` interleaves with `I` near `x`, so Cor. 1 holds without digons (segment and interval models). `Shrink` is equivalent to the conclusion. No model of F1–F5 where it fails found. |
| 1.3 | 8 | Corollaire 2 | F1–F4 | `Data.Cor2`, `Data.Axioms.cor2_of_cor1`, `Data.Axioms.cor2_of_noDigon` | partial | Cor. 1 ⇒ Cor. 2 proved, so it holds wherever 1.2 does, e.g. without digons; same gap. |
| 1.4 | 11 | Proposition | F1, F2, F′3, F4 | `Data.SegModel.le_iff`, `Data.SegModel.car_sub`, `Data.SegModel.le_swap`, `Data.SegModel.toPartialOrder` | proved | In pieces; one statement gathering the four conditions would be better. |
| 1.5 | 12–13 | Proposition | F1–F5, F′3 | `Data.SegModel.biorder`, `intervals_axioms`, `intervals_segModel`, `intervals_le_iff` | proved | Not total in general: `Diamond.example_segModel`. F3, F5 not used. |
| 1.6 | 15–17 | Théorème | F1–F5 | `Data.Theorem16`, `Data.Axioms.classes_le_two`, `Data.Axioms.orientable_iff`, `theorem16_intervals` | partial | At most two classes proved; so the theorem ⇔ the two ends of one segment are in distinct classes, the page's proposed axiom. Proved for interval models. Open in general. |

## 5. Divergences and doubts

1. **Gap** (1.2, p. 7). The sketch of Corollaire 1 uses a segment $K$ issued from $x$ with
   $K \cap I = \{x\}$; F3 provides disjointness only near $x$. Evidence: `cor1At_iff` (the
   condition is necessary and sufficient), `exists_branch_disjoint` (what the axioms give).
   Closed in models without digons (`exists_digon_of_not_cor1At`, `cor1_of_noDigon`); a failure
   must interleave with $I$ near $x$ (`interleave_of_not_cor1At`); no countermodel found. F3 is
   taken in the form of the margin of p. 6, $u \in I \smallsetminus \{x\}$, $v \in J
   \smallsetminus \{x\}$, a weaker axiom than the body's.
2. **Gap** (1.3, p. 8). Corollaire 2 rests on Corollaire 1 (`cor2_of_cor1`), same gap.
3. **Gap** (1.6, pp. 15–17). The orientation theorem has no proof on the page; the author
   says so himself. The « immédiat » bound of two classes holds (`classes_le_two`); what remains
   is exactly the axiom the page proposes (`orientable_iff`). Open outside interval models
   (`theorem16_intervals`).
4. **Gap** (pp. 5–6). Of Corollaires 1–4 the page proves only the first; the reading's footnote
   supplies the rest. Checked by hand.
5. **Gap** (axiom F′3, foot of p. 6). The filtering condition F′3 is the reading's
   reconstruction of a margin that our transcription has only in fragments; Book V reads it in
   full, and its reading supports `F3'` (see `review/transcriptions.md`). The forward direction
   of 1.5 needs it (`Data.SegModel.dir_down`, `Data.SegModel.dir_up`). Checked by hand.
6. **Gap** (1.6, p. 16). Relation a) is read with the order of p. 11 on $I$: $u$ is the least
   element of $J$ for the order with least element $x$ (`Data.Corr`); branches are represented
   by the pairs $(I, x)$, identified by $R_x$. Checked by hand.
