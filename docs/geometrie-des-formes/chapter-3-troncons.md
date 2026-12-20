# Chapter III — Tronçons and cuts (folder 156-3)

*Réseaux via découpages*, chapter III, handwritten notes of 8–9 June 1986, folder 156-3
(40 pages). Lean: `Grothendieck/Order/Folder156_3.lean`, `Grothendieck/Order/Folder156_3Moderate.lean`
(closed moderate parts and flags, pp. 17–29).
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
| partie fermée modérée (pp. 17–19): its components $T_i$ | finite family of closed pseudo-tronçons, pairwise disjoint, in moderate position | `PT.ModFam` |
| $\dot X = \bigcup \dot T_i$ (pp. 17, 29) | frontier: the ends, without the extreme elements of $\mathcal{L}$ | `PT.frontier` |
| drapeau fini de $(\mathrm{Tr}(\mathcal{L}), \ll)$ (p. 29) | finite chain of pseudo-tronçons for $\ll$ | `IsFlag` |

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

**3.3 — Théorème (p. 18).** In a tronçon $\mathcal{L}$, let $X$ be the union of a finite family
$I$ of closed pseudo-tronçons, pairwise disjoint and in moderate position. 1° $I$ is determined by
$X$: the $T_i$ are the components of $X$, its maximal pseudo-tronçons. 2° $\dot X = \emptyset$
iff $X = \emptyset$ or $X = \mathcal{L}$.
**Lean:** `PT.ModFam`, `PT.thm18_unique`, `PT.thm18_comps`, `PT.union_eq_empty_iff`,
`PT.thm18_frontier` in `Grothendieck/Order/Folder156_3Moderate.lean`. Status: *proved*. The hypothesis is that $\mathcal{L}$ is a
tronçon (p. 8); the page says « tronçon biordonné ». $\dot T$ is the set of ends of $T$ without
the extreme elements of $\mathcal{L}$, unless $T$ is that point (pp. 17, 29). The page gives no
proof; the reading's footnote is followed: two disjoint closed pseudo-tronçons in moderate
position are $\ll$-comparable (their ends form a chain), then the argument of p. 29 (3.9). 2°
follows from 1° applied to the family $\{\mathcal{L}\}$.

**3.4 — Proposition (p. 19).** For closed moderate parts $X$, $Y$ in moderate position, $X \cap
Y$ is a closed moderate part, and there is a least closed moderate part $X \cup_{\mathrm{mod}} Y$
containing $X \cup Y$; the components of both have their ends among those of $X$ and $Y$. The
same holds for finite families (« Cor » in Book V).
**Lean:** `PT.prop19_inter`, `PT.prop19_sup`, `PT.prop19_inter_family`, `PT.prop19_sup_family`,
`PT.exists_modSup`, `PT.exists_hull` in `Grothendieck/Order/Folder156_3Moderate.lean`. Status: *proved*. Moderate position is
read on all the ends of the components (p. 26), which differs from $\dot X \cup \dot Y$ only by
extreme elements of $\mathcal{L}$; the frontier inclusions are stated on all ends. The
intersection needs no tronçon axiom; the family version of the intersection asks for a non-empty
family. The page gives no proof. The intersection is built component by component, as the reading
says (`PT.exists_inter`). For the join, the margin as Book V reads it is followed (« double
récurrence sur nb de comp. conn. »): by induction on the number of components, two components
that meet are replaced by their hull (`PT.exists_modSup`, `PT.exists_hull`). Minimality by the
argument of p. 29: each member lies in a single component of any closed moderate part containing
it.

*Unlabelled, p. 22 (not in the count).* The tronçon with doubled origin (two incomparable points
$0$, $0'$ between the negative and positive rationals) satisfies a)–d) of p. 8.
**Lean:** `DO.troncon` in `Grothendieck/Order/Folder156_3.lean`.

**3.5 — Proposition (p. 27).** The intersection of two pseudo-tronçons in moderate position is
empty or a pseudo-tronçon, whose ends are among theirs.
**Lean:** `PT.prop27`, `PT.exists_inter`, `PT.valid_of_nonempty` in `Grothendieck/Order/Folder156_3Moderate.lean`. Status:
*proved*. As on the page, and without any tronçon axiom: data with a point are a pseudo-tronçon
(`PT.valid_of_nonempty`). The encoding `PT` carries the ends as data, since the points do not
always determine them (divergence 9). The page says « Immédiat », and the proof is the immediate one: the
intersection runs from the larger lower end to the smaller upper end, each end kept iff it lies in
both parts. The struck passage of p. 17, which Book V reads in full, states the closed case (« tronçons larges »).

**3.6 — Proposition (p. 28).** For pseudo-tronçons $T \prec T'$ with $a = \sup T$,
$b = \inf T'$, three conditions are equivalent: a) $T$ and $T'$ do not « se raccorder »;
b) some $x$ separates them; c) some pseudo-tronçon $S$ fits between them, abutting both. The
interstitial $S$ is described as the set of $x$ with $T < x < T'$.
**Lean:** `PT.Prop28`, `PT.Prop28Set` (the page), `DO.not_prop28`, `DO.not_condC`,
`DO.not_prop28Set` (counterexamples), `PT.sup_le_inf`, `PT.prop28_corrected`,
`PT.interstitial_spec`, `PT.interstitial_unique` (corrected form) in
`Grothendieck/Order/Folder156_3.lean`. Status: *corrected*. In Lean $a$, $b$ are
the ends of a chosen closure of $T$, $T'$ (p. 25), not a supremum and an infimum. Read so, and with
$\prec$ as in the body of p. 27, the statement fails: in `DO`, $]-1, 0[ \prec \{0'\}$ satisfies a) but neither b) nor c).
The description of $S$ as $\{x \mid T < x < T'\}$ fails even in moderate position (for
$]-1,0[$ and $]0,1[$ it gives $\{0, 0'\}$). Corrected: in a tronçon, for $T$, $T'$ in moderate
position (a standing hypothesis — b) does not imply it), a), b), c) are equivalent, and the
interstitial is the pseudo-tronçon with ends $a$, $b$ containing $a$ iff $a \notin T$ and $b$ iff
$b \notin T'$, unique. Moderate position is used once, for $\sup T \le \inf T'$ (`sup_le_inf`).
The page's argument ($a \le b$, then $x$ between $a$ and $b$) is followed, completed.
The counterexamples depend on that reading: in `DO`, $]-1, 0[$ has no supremum ($0$ and $0'$ are
two minimal upper bounds). If $a$ is the supremum of $T$ and $b$ the infimum of $T'$, as the page
writes, then $T \prec T'$ gives $a \le b$, and the Proposition and the description of $S$ hold as
stated. Checked by hand; not in Lean.

**3.7 — Corollaire 1 (p. 28).** For a tronçon $T$ strictly bounded below, the set of its strict
minorants is a pseudo-tronçon $S \prec T$, abutting $T$, without minorant.
**Lean:** `PT.Cor1` (the page), `DO.not_cor1`, `PT.cor1_corrected`, `PT.cor1_unique` in
`Grothendieck/Order/Folder156_3.lean`. Status: *corrected*. The strict minorants of $]0,1[$ in
`DO` are $\mathcal{L}_{<0} \cup \{0, 0'\}$, no pseudo-tronçon. Corrected: the left interstitial
is $\mathcal{L}_{\le c}$ or $\mathcal{L}_{<c}$ ($c$ the chosen lower end of $T$), characterised by the
conditions $(*)$; « sans minorant » is read « without strict minorant ».

**3.8 — Corollaire 2 (p. 28).** The same on the right, for $T$ strictly bounded above.
**Lean:** `PT.Cor2`, `DO.not_cor2`, `PT.cor2_corrected`, `PT.cor2_unique` in
`Grothendieck/Order/Folder156_3.lean`. Status: *corrected*. Dual of 3.7, same counterexample on
$]-1, 0[$. The second transcription reads « Cor 2 » as struck; `Cor2` formalises the « de même »
sentence.

**3.9 — Proposition (p. 29).** In a tronçon, $\Phi \mapsto X_\Phi = \bigcup_{T \in \Phi} T$ is
injective on the finite flags of $(\mathrm{Tr}(\mathcal{L}), \ll)$; the union is disjoint, and the
members of $\Phi$ are the maximal pseudo-tronçons in $X_\Phi$.
**Lean:** `IsFlag`, `PT.prop29`, `PT.prop29_comps`, `PT.flag_pairwiseDisjoint` in `Grothendieck/Order/Folder156_3Moderate.lean`.
Status: *proved*. Stated on parts of $\mathcal{L}$, because the encoding `PT` by ends is not
unique; the empty flag is admitted. The page gives no proof; the reading's footnote is followed: a
convex part of $X_\Phi$ meeting two members $A \ll B$ would contain a point between $A$ and the
next member, which lies in no member. So the members are the maximal pseudo-tronçons in $X_\Phi$,
and $\Phi \mapsto X_\Phi$ is injective.

## 4. Status table

| No. | Page | Label | Axioms | Lean | Status | Notes |
|---|---|---|---|---|---|---|
| 3.1 | 11 | Lemme | b), c) of p. 8 | `le_iff_readLe`, `order_eq_or_dual`, `cmp_iff_exists_btw`, `troncon_order_of_btw` | proved | Comparability read on `R` by density, as the page says. |
| 3.2 | 13 | Lemme | order | `lemma_p13`, `lemma_p13'` | proved | With b), and with c) in its place (« une des deux suffit »). |
| 3.3 | 18 | Théorème | tronçon, moderate position | `PT.thm18_unique`, `PT.thm18_comps`, `PT.union_eq_empty_iff`, `PT.thm18_frontier` | proved | Not proved on the page; the reading's footnote. `𝓛` a tronçon (the page: « biordonné »). |
| 3.4 | 19 | Proposition | tronçon, moderate position | `PT.prop19_inter`, `PT.prop19_sup`, `PT.prop19_inter_family`, `PT.prop19_sup_family` | proved | Also for finite families. Moderate position read on all ends of the components. |
| 3.5 | 27 | Proposition | none | `PT.prop27`, `PT.exists_inter` | proved | « Immédiat ». No tronçon axiom needed. |
| 3.6 | 28 | Proposition | tronçon, `T ≺ T′` | `PT.Prop28`, `DO.not_prop28`, `PT.Prop28Set`, `DO.not_prop28Set`, `PT.prop28_corrected`, `PT.interstitial_spec`, `PT.interstitial_unique` | corrected | With `a`, `b` the ends of chosen closures, fails for `≺` of the body of p. 27 (doubled origin); with `a = Sup T`, `b = Inf T′` true as stated (by hand, not in Lean). Proved with moderate position as a standing hypothesis; `S` = ends `a, b`. |
| 3.7 | 28 | Corollaire 1 | tronçon | `PT.Cor1`, `DO.not_cor1`, `PT.cor1_corrected`, `PT.cor1_unique` | corrected | The strict minorants of `]0,1[` (doubled origin) are no ps.-tronçon. Corrected: `S = 𝓛_{≤c}` or `𝓛_{<c}`. |
| 3.8 | 28 | Corollaire 2 | tronçon | `PT.Cor2`, `DO.not_cor2`, `PT.cor2_corrected`, `PT.cor2_unique` | corrected | Dual of 3.7. The second transcription reads « Cor 2 » as struck. |
| 3.9 | 29 | Proposition | tronçon, `≪` on `Tr(L)` | `PT.prop29`, `PT.prop29_comps`, `PT.flag_pairwiseDisjoint` | proved | On parts of `𝓛`; the empty flag admitted. |

## 5. Divergences and doubts

1. **False** (3.6, p. 28), for $a$, $b$ the ends of chosen closures (divergence 9); true with $a =
   \sup T$, $b = \inf T'$ (checked by hand). Without moderate position the Proposition fails:
   $]-1, 0[ \prec \{0'\}$ in the doubled origin satisfies a) and not b), c) (`DO.not_prop28`,
   `DO.not_condC`). Corrected under moderate position (`PT.prop28_corrected`).
2. **False** (3.6, p. 28), in the same sense. The interstitial is not $\{x \mid T < x < T'\}$
   even in moderate position (`DO.not_prop28Set`); it is described by its ends (`PT.interstitial_spec`).
3. **False** (3.7, 3.8, p. 28). The strict minorants (majorants) of a tronçon need not form a
   pseudo-tronçon (`DO.not_cor1`, `DO.not_cor2`).
4. **False** (margin of p. 27, as the second transcription reads it). Read as a claim, « $\prec$
   implies moderate position », the margin is false (`DO.prec_not_moderate`); our transcription
   reads it as a requirement, which is how $\prec$ is taken in the corrected statements. The
   counterexample is divergence 9 again: $]-1, 0[$ has no supremum.
5. **False** (the reading, p. 11). « $\bar{\mathcal{R}}(a,b,c)$ iff $\mathcal{R}(a,b,c)$ or
   $b \in \{a, c\}$ » fails for incomparable $a, c$ (`btwLe_reading_fails`); the exact condition
   is `btwLe_iff`. The lemma of p. 13 never meets the bad case.
6. **Gap** (3.3, 3.4, 3.9, pp. 18–19, 29). Stated without proof on the page; the reading's
   footnotes and the margin of p. 19 give the arguments, which work (`PT.thm18_unique`,
   `PT.prop19_sup`, `PT.prop29`).
7. **Gap** (3.3, p. 18). The page asks for a « tronçon biordonné »; a tronçon (p. 8) is enough.
   $\dot X$ is read without the extreme elements of $\mathcal{L}$, as on pp. 17 and 29
   (`PT.thm18_frontier`). Checked by hand.
8. **Gap** (3.4, p. 19). « Moderate position » of two closed moderate parts is read on all the
   ends of their components, not on $\dot X \cup \dot Y$; the two differ only by extreme elements
   of $\mathcal{L}$. Checked by hand.
9. **False** (NB in the margin of p. 25). The writing $T' = T \smallsetminus \alpha$, $T$ closed, is
   not unique in a tronçon that is not totally ordered: in the doubled origin $]-1, 0[ = [-1, 0]
   \smallsetminus \{-1, 0\} = [-1, 0'] \smallsetminus \{-1, 0'\}$, so there is no smallest closure.
   This is what makes 3.6 fail when $a$, $b$ are read as ends. Checked by hand (`DO.lt_iff`,
   `DO.not_cmp`).
