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

In a tronçon that is not totally ordered a pseudo-tronçon's ends are not determined by its points:
in the doubled origin `DO`, $]-1, 0[$ is $[-1, 0] \smallsetminus \{-1, 0\}$ and
$[-1, 0'] \smallsetminus \{-1, 0'\}$, and has no supremum (`DO.two_closures`, `DO.not_isLUB_T₁`).
So the encoding `PT` carries its ends as data, and « $\partial T$ » in 3.5–3.8 means the chosen
ends. The margin of p. 25 claims the closure unique; that is false (divergence 9).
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
*proved*, for pseudo-tronçons given with their ends (the ends are data, see section 2). As on the
page, and without any tronçon axiom: data with a point are a pseudo-tronçon
(`PT.valid_of_nonempty`). The page says « Immédiat », and the proof is the immediate one: the
intersection runs from the larger lower end to the smaller upper end, each end kept iff it lies in
both parts. The struck passage of p. 17, which Book V reads in full, states the closed case (« tronçons larges »).

**3.6 — Proposition (p. 28).** For pseudo-tronçons $T \prec T'$ with $a = \sup T$,
$b = \inf T'$, three conditions are equivalent: a) $T$ and $T'$ do not « se raccorder »;
b) some $x$ separates them; c) some pseudo-tronçon $S$ fits between them, abutting both. The
interstitial $S$ is described as the set of $x$ with $T < x < T'$.
**Lean:** `PT.Prop28Sup`, `PT.Prop28SetSup`, `PT.prop28_sup`, `PT.prop28Set_sup`,
`PT.sup_le_inf_of_isLUB`, `PT.moderate_of_le` (the page, with $a$, $b$ a genuine supremum and
infimum); `PT.Prop28`, `PT.Prop28Set` ($a$, $b$ the ends of chosen closures), `DO.not_prop28`,
`DO.not_condC`, `DO.not_prop28Set`, `DO.not_isLUB_T₁`, `DO.two_closures`, `PT.sup_le_inf`,
`PT.prop28_corrected`, `PT.interstitial_spec`, `PT.interstitial_unique` in
`Grothendieck/Order/Folder156_3.lean`. Status: *proved*. The page states the Proposition « si
$a = \operatorname{Sup} T$, $b = \operatorname{Inf} T'$ » (both transcriptions). With $a$, $b$ a
genuine supremum and infimum (`IsLUB`, `IsGLB`), in any tronçon, a), b), c) are equivalent with
$\prec$ as in the body of p. 27 (`prop28_sup`), and under a) the set $\{x \mid T < x < T'\}$ is the
interstitial pseudo-tronçon of ends $a$, $b$ (`prop28Set_sup`). The moderate position follows:
$T \prec T'$ makes every point of $T'$ an upper bound of $T$, so $a \le b$
(`sup_le_inf_of_isLUB`), and the ends form the chain $c \le a \le b \le d$ (`moderate_of_le`);
then the page's argument ($a \le b$, then $x$ between $a$ and $b$), completed
(`prop28_corrected`). The earlier counterexamples read $a$, $b$ as the ends of a chosen closure
(`PT.Prop28`, `PT.Prop28Set`): in `DO`, $]-1, 0[ \prec \{0'\}$ satisfies a) but neither b) nor c)
(`DO.not_prop28`), and for $]-1,0[$, $]0,1[$ the set is $\{0, 0'\}$ (`DO.not_prop28Set`). But
$]-1, 0[$ has no supremum there (`DO.not_isLUB_T₁`), so they do not refute the page; the real
fault is the uniqueness of closures claimed in the margin of p. 25 (`DO.two_closures`,
divergence 9). With chosen ends, moderate position is the standing hypothesis that makes it true
(`prop28_corrected`), and the interstitial is unique (`interstitial_unique`).

**3.7 — Corollaire 1 (p. 28).** For a tronçon $T$ strictly bounded below, the set of its strict
minorants is a pseudo-tronçon $S \prec T$, abutting $T$, without minorant.
**Lean:** `PT.Cor1` (the page), `DO.not_cor1`, `PT.cor1_corrected`, `PT.cor1_unique` in
`Grothendieck/Order/Folder156_3.lean`. Status: *corrected*. Valid as stated: the Corollaire does
not assume an infimum, and the strict minorants of $]0,1[$ in `DO` are
$\mathcal{L}_{<0} \cup \{0, 0'\}$, no pseudo-tronçon. Corrected: the left interstitial is
$\mathcal{L}_{\le c}$ or $\mathcal{L}_{<c}$ ($c$ the chosen lower end of $T$: the ends are data,
section 2), characterised by the conditions $(*)$; « sans minorant » is read « without strict
minorant ».

**3.8 — Corollaire 2 (p. 28).** The same on the right, for $T$ strictly bounded above.
**Lean:** `PT.Cor2`, `DO.not_cor2`, `PT.cor2_corrected`, `PT.cor2_unique` in
`Grothendieck/Order/Folder156_3.lean`. Status: *corrected*. Dual of 3.7, same counterexample on
$]-1, 0[$, same remark on the chosen end. The second transcription reads « Cor 2 » as struck; `Cor2` formalises the « de même »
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

**3.10 — Théorème (pp. 20–21).** For closed moderate parts $Y \subset X$ in moderate position,
with $C_{\mathrm{mod}}(Y, X)$ the points of $X \smallsetminus Y$ in moderate position with $Y$,
there is a least closed moderate $Z$ containing $C_{\mathrm{mod}}(Y, X)$ (« $Z = X -_{\mathrm{mod}} Y$ »),
and with $F$ the relative frontier of $Y$ in $X$, $C_{\mathrm{mod}}(Y, X) = C_{\mathrm{mod}}(F, Z)$.
**Lean:** none. Status: *not formalised*: the end of p. 20 is overwritten with interlinear
additions and read only in part (our transcription), so the hypotheses on $Z$ are not settled.

*Unlabelled, pp. 16, 19–20, 25, 30–40 (not in the count).* Not formalised, with the reason:
- p. 16, Remarques (1): a largest full subcategory of tronçons with a)–c′), stable under reversal.
  Not formalised.
- p. 19, Ex: $[a, b] \cup_{\mathrm{mod}} [b, c] = [a, c]$; p. 20: $\mathcal{L}$ is totally ordered iff
  $\mathcal{L}_{\le b} \cup_{\mathrm{mod}} \mathcal{L}_{\ge b} = \mathcal{L}_{\le b} \cup \mathcal{L}_{\ge b}$
  for every $b$. Easy consequences of 3.4, not formalised.
- p. 25, the boxed $\partial T = (\dot T \cap T) \sqcup (T \cap \partial \mathcal{L})$: not stated in
  Lean (`PT.frontier` encodes $\dot T$ only). The margin NB of p. 25 (uniqueness of the
  closure): false outside totally ordered tronçons (`DO.two_closures`, divergence 9).
- pp. 30–31: $X'$, the largest moderate part disjoint from $X$ and in moderate position with it,
  its flag of interstitials, and $n' \in \{n-1, n, n+1\}$ with the three cases; pp. 31–33,
  « Propriétés » 1)–8) of $\mathcal{M} = \mathrm{Mod}(L)$ (involutive anti-isomorphism
  $X \mapsto X'$, closure, frontier) and the three equivalent conditions of p. 33 (rare ⇔
  finite); pp. 34–36, 1)–7) for $\mathcal{M}_A$; pp. 37–38, the components of $A = X_\Phi$ are its
  $T_i$ (close to 3.9); p. 39, the Boolean algebra generated by mutually moderate parts is
  determined by the chain of their frontier points. Not formalised: the folder closes by dropping
  the question (p. 40), and these pages build on the ends of pseudo-tronçons, which are not
  determined by their points outside the totally ordered case.

## 4. Status table

| No. | Page | Label | Axioms | Lean | Status | Notes |
|---|---|---|---|---|---|---|
| 3.1 | 11 | Lemme | b), c) of p. 8 | `le_iff_readLe`, `order_eq_or_dual`, `cmp_iff_exists_btw`, `troncon_order_of_btw` | proved | Comparability read on `R` by density, as the page says. |
| 3.2 | 13 | Lemme | order | `lemma_p13`, `lemma_p13'` | proved | With b), and with c) in its place (« une des deux suffit »). |
| 3.3 | 18 | Théorème | tronçon, moderate position | `PT.thm18_unique`, `PT.thm18_comps`, `PT.union_eq_empty_iff`, `PT.thm18_frontier` | proved | Not proved on the page; the reading's footnote. `𝓛` a tronçon (the page: « biordonné »). |
| 3.4 | 19 | Proposition | tronçon, moderate position | `PT.prop19_inter`, `PT.prop19_sup`, `PT.prop19_inter_family`, `PT.prop19_sup_family` | proved | Also for finite families. Moderate position read on all ends of the components. |
| 3.5 | 27 | Proposition | none | `PT.prop27`, `PT.exists_inter` | proved | « Immédiat ». No tronçon axiom needed. |
| 3.6 | 28 | Proposition | tronçon, `T ≺ T′`, `a = Sup T`, `b = Inf T′` | `PT.Prop28Sup`, `PT.prop28_sup`, `PT.Prop28SetSup`, `PT.prop28Set_sup`, `PT.Prop28`, `DO.not_prop28`, `DO.not_isLUB_T₁`, `DO.two_closures`, `PT.prop28_corrected` | proved | As stated, with `a`, `b` a genuine Sup and Inf: a), b), c) equivalent and `S = {x ∣ T < x < T′}` (any tronçon). The doubled-origin counterexamples read `a`, `b` as ends of a chosen closure (`]-1,0[` has no Sup there); the real fault is the margin of p. 25 (closure unique), false. |
| 3.7 | 28 | Corollaire 1 | tronçon | `PT.Cor1`, `DO.not_cor1`, `PT.cor1_corrected`, `PT.cor1_unique` | corrected | The strict minorants of `]0,1[` (doubled origin) are no ps.-tronçon. Corrected: `S = 𝓛_{≤c}` or `𝓛_{<c}`. |
| 3.8 | 28 | Corollaire 2 | tronçon | `PT.Cor2`, `DO.not_cor2`, `PT.cor2_corrected`, `PT.cor2_unique` | corrected | Dual of 3.7. The second transcription reads « Cor 2 » as struck. |
| 3.9 | 29 | Proposition | tronçon, `≪` on `Tr(L)` | `PT.prop29`, `PT.prop29_comps`, `PT.flag_pairwiseDisjoint` | proved | On parts of `𝓛`; the empty flag admitted. |
| 3.10 | 20–21 | Théorème | closed moderate parts | — | not formalised | End of p. 20 read only in part; hypotheses on `Z` unsettled. |

## 5. Divergences and doubts

1. **Reading** (3.6, p. 28). Read with $a$, $b$ the ends of a chosen closure, and without
   moderate position, the Proposition fails: $]-1, 0[ \prec \{0'\}$ in the doubled origin
   satisfies a) and not b), c) (`DO.not_prop28`, `DO.not_condC`). But the page says
   $a = \operatorname{Sup} T$, and $]-1, 0[$ has no supremum there (`DO.not_isLUB_T₁`); with a
   genuine supremum and infimum the Proposition holds as stated (`PT.prop28_sup`). With chosen
   ends it holds under moderate position (`PT.prop28_corrected`).
2. **Reading** (3.6, p. 28). Likewise $\{x \mid T < x < T'\}$ is not the interstitial for chosen
   ends, even in moderate position (`DO.not_prop28Set`), and is for a genuine supremum and
   infimum (`PT.prop28Set_sup`).
3. **False** (3.7, 3.8, p. 28). The strict minorants (majorants) of a tronçon need not form a
   pseudo-tronçon (`DO.not_cor1`, `DO.not_cor2`).
4. **False** (margin of p. 27, as the second transcription reads it). Read as a claim, « $\prec$
   implies moderate position », the margin is false (`DO.prec_not_moderate`); our transcription
   reads it as a requirement, which is how $\prec$ is taken in the corrected statements. The
   counterexample again uses $]-1, 0[$, which has no supremum: it shows that $\prec$ does not make
   the chosen ends comparable, the fault of divergence 9 seen once more.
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
9. **False** (margin NB of p. 25). « The writing $T' = T \smallsetminus \alpha$ is unique, $T$
   the smallest closed sub-tronçon containing $T'$ » (both transcriptions) fails outside totally
   ordered tronçons: in the doubled origin $]-1, 0[$ is $[-1, 0] \smallsetminus \{-1, 0\}$ and
   $[-1, 0'] \smallsetminus \{-1, 0'\}$, neither closure containing the other (`DO.two_closures`).
   This, and not the relation $\prec$, is what makes the earlier reading of 3.6 fail.
