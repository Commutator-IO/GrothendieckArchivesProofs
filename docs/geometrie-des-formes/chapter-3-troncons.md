# Chapter III — Tronçons and cuts (folder 156-3)

*Réseaux via découpages*, chapter III, handwritten notes of 8–9 June 1986, folder 156-3
(40 pages). Lean: `Grothendieck/Order/Folder156_3.lean`.
[Back to the register](README.md).

## 1. What the chapter does

The chapter proposes to rebuild everything from the single operation of *cutting*: which lieux
can be cut together without interfering (« position modérée »), and, for each finite set of
cuts, how the rest falls into pieces. It treats the line, but a line that need not be totally
ordered: a *tronçon ordonné* (p. 8) is a poset locally directed both ways, directed, dense, with
more than one element. It shows that the order is recovered, up to reversal, from the
betweenness relation (pp. 11–13), and betweenness from the cuts (pp. 14–15). It then studies the
*moderate* parts of a tronçon — finite unions of pieces and points — which form a partial
Boolean algebra where only parts in moderate position can be combined, and the *pseudo-tronçons*
and their interstitials (pp. 24–29). The last page leaves the original question (« Ça doit avoir
été fait depuis longtemps (Hilbert ?) »).

Mathlib has partial orders, intervals, `DenselyOrdered` and directed sets, and nothing on
betweenness or moderate parts. The setting chosen: `Troncon α`, a `Prop`-structure on a partial
order with the axioms a)–d) of page 8 as fields; strict and non-strict betweenness `Btw`,
`BtwLe`; pseudo-tronçons encoded by their ends (`PT`: lower and upper end, each with whether it
belongs to the part); the tronçon with doubled origin `DO` as the counterexample.

## 2. Setting and notation

| His term | Current name | Lean |
|---|---|---|
| tronçon ordonné (p. 8) | dense poset, locally directed both ways | `Troncon` |
| $\mathcal{R}(a, b, c)$, $\bar{\mathcal{R}}(a, b, c)$ (p. 11) | strict / non-strict betweenness | `Btw`, `BtwLe` |
| « disjoints » (comparable) | comparable | `Cmp` |
| $C(\varepsilon)$, its pieces (pp. 8, 14) | complement of a 0-sphere and its components | `InC`, `SamePiece`, `piece` |
| the order read on betweenness (pp. 11–13) | — | `ReadLe` |
| pseudo-tronçon (pp. 24–27), $\partial T$ | interval given by its ends | `PT`, `PT.Valid`, `PT.carrier`, `PT.ends` |
| $T \prec T'$ (p. 27) | $T$ entirely below $T'$ | `PT.Prec`, `PT.PrecM` (with the margin) |
| position relative modérée (p. 26) | ends forming a chain | `PT.Moderate` |
| « se raccorder » (p. 27) | abutting | `PT.Raccord` |
| pseudo-tronçon interstitiel (p. 28) | — | `PT.interstitial`, `PT.leftInterstitial`, `PT.rightInterstitial` |
| tronçon à origine dédoublée (p. 22) | the line with doubled origin | `DO` |

## 3. Results, in the order of the pages

*Unlabelled, pp. 11–15 (not in the count).* The cuts determine the order up to reversal: in a
3-chain the middle element is the one whose two adjacent pieces are disjoint; a bijection between
tronçons that preserves comparability and the partitions of the $C(\varepsilon)$ is an order
isomorphism or anti-isomorphism; comparability alone is not enough, already on $\mathbb{Q}$. The
reading's form of $\bar{\mathcal{R}}$ (« $\mathcal{R}(a,b,c)$ or $b \in \{a, c\}$ ») fails for
incomparable $a, c$.
**Lean:** `piece_above`, `piece_below`, `piece_between`, `middle_iff`, `btw_transport`,
`order_of_cuts`, `cmp_alone_insufficient`, `btwLe_iff`, `btwLe_reading_fails` in
`Grothendieck/Order/Folder156_3.lean`. Only density (c) and directedness (b) are used.

**3.1 — Lemme (p. 11).** The ternary relation $\mathcal{R}$ determines a biordered tronçon: a
bijection between tronçons preserving strict betweenness is an order isomorphism or an
anti-isomorphism.
**Lean:** `le_iff_readLe`, `order_eq_or_dual`, `cmp_iff_exists_btw`, `troncon_order_of_btw` in
`Grothendieck/Order/Folder156_3.lean`. Status: *proved*. `le_iff_readLe` reads the order from
any pair $a < b$ on a poset directed both ways (pp. 11–13); `order_eq_or_dual` is the statement
when comparability is also preserved; `cmp_iff_exists_btw` reads comparability on betweenness by
density, as the page says, so `troncon_order_of_btw` needs only strict betweenness. The page's
argument is followed.

**3.2 — Lemme (p. 13).** For $x < y$, if $u, v$ are between $x$ and $y$ and $u$ is between $x$
and $v$, then $x \le u \le v \le y$.
**Lean:** `lemma_p13`, `lemma_p13'` in `Grothendieck/Order/Folder156_3.lean`. Status: *proved*.
`lemma_p13` with the hypothesis b) of the page, `lemma_p13'` with c) in its place (« une des deux
suffit »). Elementary case analysis, as on the page.

**3.3 — Théorème (p. 18).** A closed moderate part of a tronçon determines its components $T_i$.
**Lean:** none. Status: *ready*. Not proved on the page; argument in the reading's footnote.

**3.4 — Proposition (p. 19).** Intersections and moderate joins of closed moderate parts, with
their frontiers.
**Lean:** none. Status: *ready*. Not proved on the page; argument in the reading's footnote.

*Unlabelled, p. 22 (not in the count).* The tronçon with doubled origin (two incomparable points
$0$, $0'$ between the negative and positive rationals) satisfies a)–d) of p. 8.
**Lean:** `DO.troncon` in `Grothendieck/Order/Folder156_3.lean`.

**3.5 — Proposition (p. 27).** The intersection of two pseudo-tronçons in moderate position is
empty or a pseudo-tronçon.
**Lean:** none. Status: *ready*. « Immédiat » on the page.

**3.6 — Proposition (p. 28).** For pseudo-tronçons $T \prec T'$ with $a = \sup T$,
$b = \inf T'$, three conditions are equivalent: a) $T$ and $T'$ do not « se raccorder »;
b) some $x$ separates them; c) some pseudo-tronçon $S$ fits between them, abutting both. The
interstitial $S$ is described as the set of $x$ with $T < x < T'$.
**Lean:** `PT.Prop28`, `PT.Prop28Set` (the page), `DO.not_prop28`, `DO.not_condC`,
`DO.not_prop28Set` (counterexamples), `PT.sup_le_inf`, `PT.prop28_corrected`,
`PT.interstitial_spec`, `PT.interstitial_unique` (corrected form) in
`Grothendieck/Order/Folder156_3.lean`. Status: *corrected*. With $\prec$ as in the body of
p. 27, the statement fails: in `DO`, $]-1, 0[ \prec \{0'\}$ satisfies a) but neither b) nor c).
The description of $S$ as $\{x \mid T < x < T'\}$ fails even in moderate position (for
$]-1,0[$ and $]0,1[$ it gives $\{0, 0'\}$). Corrected: in a tronçon, for $T$, $T'$ in moderate
position (a standing hypothesis — b) does not imply it), a), b), c) are equivalent, and the
interstitial is the pseudo-tronçon with ends $a$, $b$ containing $a$ iff $a \notin T$ and $b$ iff
$b \notin T'$, unique. Moderate position is used once, for $\sup T \le \inf T'$ (`sup_le_inf`).
The page's argument ($a \le b$, then $x$ between $a$ and $b$) is followed, completed.

**3.7 — Corollaire 1 (p. 28).** For a tronçon $T$ strictly bounded below, the set of its strict
minorants is a pseudo-tronçon $S \prec T$, abutting $T$, without minorant.
**Lean:** `PT.Cor1` (the page), `DO.not_cor1`, `PT.cor1_corrected`, `PT.cor1_unique` in
`Grothendieck/Order/Folder156_3.lean`. Status: *corrected*. The strict minorants of $]0,1[$ in
`DO` are $\mathcal{L}_{<0} \cup \{0, 0'\}$, no pseudo-tronçon. Corrected: the left interstitial
is $\mathcal{L}_{\le c}$ or $\mathcal{L}_{<c}$ ($c$ the lower end of $T$), characterised by the
conditions $(*)$; « sans minorant » is read « without strict minorant ».

**3.8 — Corollaire 2 (p. 28).** The same on the right, for $T$ strictly bounded above.
**Lean:** `PT.Cor2`, `DO.not_cor2`, `PT.cor2_corrected`, `PT.cor2_unique` in
`Grothendieck/Order/Folder156_3.lean`. Status: *corrected*. Dual of 3.7, same counterexample on
$]-1, 0[$. The second transcription reads « Cor 2 » as struck; `Cor2` formalises the « de même »
sentence.

**3.9 — Proposition (p. 29).** $\Phi \mapsto X_\Phi$ is injective on finite flags of
pseudo-tronçons.
**Lean:** none. Status: *ready*. The $T_i$ are the maximal pseudo-tronçons in $X_\Phi$.

## 4. Status table

| No. | Page | Label | Axioms | Lean | Status | Notes |
|---|---|---|---|---|---|---|
| 3.1 | 11 | Lemme | b), c) of p. 8 | `le_iff_readLe`, `order_eq_or_dual`, `cmp_iff_exists_btw`, `troncon_order_of_btw` | proved | Comparability read on `R` by density, as the page says. |
| 3.2 | 13 | Lemme | order | `lemma_p13`, `lemma_p13'` | proved | With b), and with c) in its place (« une des deux suffit »). |
| 3.3 | 18 | Théorème | tronçon, moderate position | — | ready | Not proved on the page; argument in the reading's footnote. |
| 3.4 | 19 | Proposition | tronçon, moderate position | — | ready | Not proved on the page; argument in the reading's footnote. |
| 3.5 | 27 | Proposition | tronçon | — | ready | « Immédiat ». |
| 3.6 | 28 | Proposition | tronçon, `T ≺ T′` | `PT.Prop28`, `DO.not_prop28`, `PT.Prop28Set`, `DO.not_prop28Set`, `PT.prop28_corrected`, `PT.interstitial_spec`, `PT.interstitial_unique` | corrected | Fails with `≺` of the body of p. 27 (doubled origin). Proved with moderate position as a standing hypothesis; `S` = ends `a, b`. |
| 3.7 | 28 | Corollaire 1 | tronçon | `PT.Cor1`, `DO.not_cor1`, `PT.cor1_corrected`, `PT.cor1_unique` | corrected | The strict minorants of `]0,1[` (doubled origin) are no ps.-tronçon. Corrected: `S = 𝓛_{≤c}` or `𝓛_{<c}`. |
| 3.8 | 28 | Corollaire 2 | tronçon | `PT.Cor2`, `DO.not_cor2`, `PT.cor2_corrected`, `PT.cor2_unique` | corrected | Dual of 3.7. The second transcription reads « Cor 2 » as struck. |
| 3.9 | 29 | Proposition | tronçon, `≪` on `Tr(L)` | — | ready | The `T_i` are the maximal pseudo-tronçons in `X_Φ`. |

## 5. Divergences and doubts

1. **False** (3.6, p. 28). Without moderate position the Proposition fails:
   $]-1, 0[ \prec \{0'\}$ in the doubled origin satisfies a) and not b), c) (`DO.not_prop28`,
   `DO.not_condC`). Corrected under moderate position (`PT.prop28_corrected`).
2. **False** (3.6, p. 28). The interstitial is not $\{x \mid T < x < T'\}$ even in moderate
   position (`DO.not_prop28Set`); it is described by its ends (`PT.interstitial_spec`).
3. **False** (3.7, 3.8, p. 28). The strict minorants (majorants) of a tronçon need not form a
   pseudo-tronçon (`DO.not_cor1`, `DO.not_cor2`).
4. **False** (margin of p. 27, as the second transcription reads it). Read as a claim, « $\prec$
   implies moderate position », the margin is false (`DO.prec_not_moderate`); our transcription
   reads it as a requirement, which is how $\prec$ is taken in the corrected statements.
5. **False** (the reading, p. 11). « $\bar{\mathcal{R}}(a,b,c)$ iff $\mathcal{R}(a,b,c)$ or
   $b \in \{a, c\}$ » fails for incomparable $a, c$ (`btwLe_reading_fails`); the exact condition
   is `btwLe_iff`. The lemma of p. 13 never meets the bad case.
6. **Gap** (3.3, 3.4, pp. 18–19). Stated without proof on the page; the reading's footnotes give
   arguments. Checked by hand.
