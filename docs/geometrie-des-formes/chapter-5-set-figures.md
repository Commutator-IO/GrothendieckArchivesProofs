# Chapter V — Algèbre des figures: figures of sets (folder 156-5)

*Algèbre des figures*, chapter V, handwritten notes of 14–18 June 1986, folder 156-5 (48 pages).
Lean: `Grothendieck/Order/Folder156_5.lean` (pp. 12–14, 38–48),
`Grothendieck/Order/Folder156_5Sets.lean` (p. 31).
[Back to the register](README.md).

## 1. What the chapter does

Between the first mouture of the *Analysis situs* (156-4) and the second (156-6), the chapter
builds the poorest model of the axioms C: a *figure* of a set $L$ is an *admissible family* of
parts of $L$ — every point of its support lies in a least member, and every member $A$ has a
non-empty open stratum $A^\circ = A \smallsetminus \bigcup_{B \subsetneq A} B$. Sub-figure,
refinement $\ll$ and subdivision $\preccurlyeq$ are defined on such families and the axioms are
checked one by one. On 18 June (p. 36) the author sees that a figure is a part $S \subset L$ with
an « ultra-topologie », a topology where every union of closed sets is closed — an Alexandrov
topology, that is a preorder, the members being the closures of the points — and the comparisons
become closed subspace, continuous inclusion and finer topology. The last problem, extending a
subdivision of a member to the whole figure, becomes gluing two topologies along a closed set
(pp. 38–48), where the author corrects himself several times (« c'est faux !! », « ultra faux »).

Mathlib has Alexandrov topologies and specialisation preorders, `LowerSet`, closure operators;
it has no admissible families. The setting chosen: figures as finite families
`Finset (Finset L)` with the folder's own definitions (`Sets.IsFigure`, `Sets.SubFig`,
`Sets.Raff`, `Sets.Subd`) for page 31; figures as `Set (Set L)` for pages 12–14; and, for pages
38–48, ultra-topologies encoded directly by their specialisation preorders (closed sets are the
down-closed sets, a finer topology has a smaller preorder).

## 2. Setting and notation

| His term | Current name | Lean |
|---|---|---|
| strate ouverte $A^\circ$ (p. 1) | — | `stratum`, `Sets.ostrat` |
| famille admissible, figure (pp. 1–4) | poset-stratified set; Alexandrov space | `Admissible`, `Sets.IsFigure` |
| support $\vert F \vert$ | union of the members | `Sets.supp` |
| sous-figure (p. 6) | closed sub-family | `SubFig`, `Sets.SubFig` |
| compatible (p. 7) | sub-figures of a common figure | `Compatible` |
| multiplicité (p. 11) | figure with a greatest member | `Mult` |
| raffinement $F \ll G$ (pp. 19–22, form a)) | — | `Sets.Raff` |
| subdivision $F \preccurlyeq G$ (pp. 22–23) | refinement with the same support | `Sets.Subd` |
| $\varphi(A)$, least member containing $A$ | — | `Sets.IsPhi` |
| subdivision induite $F''.G$ (p. 29) | trace | `Sets.trace` |
| ultra-topologie (p. 36) | Alexandrov topology, specialisation preorder | a relation `r` with `IsPre` |
| fermé | down-closed set | `DownClosed` |
| topologie recollée $\tau'$ (pp. 40–41) | glued topology | `glue` |
| $\mathfrak{T}$ (p. 40) | topologies finer than $\tau$ inducing $\tau'_0$ | `Admits` |

## 3. Results, in the order of the pages

**5.1 — Proposition 1 (pp. 1–2).** Three forms of « admissible family » (least member containing
each point; non-empty open strata; the partition into open strata).
**Lean:** none (the definition is `Admissible`, `Sets.IsFigure`). Status: *ready*.

**5.2 — Proposition (pp. 6–7).** Two forms of « sub-figure »: $G \subset F$ closed in $F$, or $G$
admissible with the induced partition.
**Lean:** none. Status: *ready*.

*Scholie (p. 7, not in the count).*

**5.3 — Proposition (pp. 7–11).** Equivalent forms of the compatibility of two figures, starting
with « $F \cup G$ is admissible and $F$, $G$ are sub-figures of it ».
**Lean:** none. Status: *ready*.

**5.4 — Corollaires 1–3 (pp. 9–10).** For compatible $F$, $G$: traces on $\vert F \vert \cap
\vert G \vert$ agree; supports determine inclusion; unions of compatible figures.
**Lean:** none. Status: *ready*. The converse of 1) is false, as the page says.

*Unlabelled, pp. 12–14 (not in the count).* The page asserts that the poset $\mathcal{M}$ of
multiplicities is connected, so that the axiom C 4 of the first mouture is vacuous. False for
every $L$ with two points, already with finite figures: the multiplicity $\{L\}$ is alone in its
component, and $\{L\}$, $\{\{x\}\}$ are incompatible multiplicities in different components.
**Lean:** `sameComp_univ`, `not_compatible_univ`, `not_C4` in
`Grothendieck/Order/Folder156_5.lean`.

**5.5 — Proposition (pp. 19–22).** Equivalent forms of $F \ll G$ (form a): every $A \in F$ has a
least member $\varphi(A)$ of $G$ containing it, and $A \cap B$ is a union of members of $F$).
**Lean:** none (form a) is the definition `Sets.Raff`). Status: *ready*.

**5.6 — Proposition (pp. 22–23).** For $F \ll G$, three forms of « $F$ is a subdivision of $G$ »:
$F$ maximal among refinements of $G$; $\vert F \vert = \vert G \vert$; a third.
**Lean:** none (the definition used is $\vert F \vert = \vert G \vert$, `Sets.Subd`). Status:
*ready*.

**5.7 — Proposition (p. 25).** $F \ll G$ iff $F$ is a sub-figure of a subdivision of $G$.
**Lean:** none. Status: *ready*. The page's $G' = F \amalg \coprod \{\{x\}\}$.

**5.8 — Proposition (p. 28).** $F.G$ is the infimum of $F$ and $G$ for $\ll$; every family has an
infimum, of support $\bigcap \vert F_i \vert$.
**Lean:** none. Status: *ready*.

**5.9 — Proposition (p. 29).** $F \mapsto F.G$ respects $\ll$, $\preccurlyeq$ and $\le$.
**Lean:** none. Status: *ready*.

**5.10 — Corollaire (p. 29).** Axiom C 6 holds for set figures: the subdivision of $G \le F$
induced by $F' \preccurlyeq F$ is $F'.G$, and it is unique.
**Lean:** none (`Sets.trace` is $F'.G$). Status: *ready*. Not detailed on the page.

**5.11 — Corollaire (p. 31).** Among the subdivisions $F''$ of $F$ inducing $G'$ on the
sub-figure $G$, $F' = G' \cup (F \smallsetminus G)$ is characterised by each of: a) the largest
for $\preccurlyeq$ (struck on the page, margin « Ultra faux »); b) $\varphi$ induces a bijection
$F'' \smallsetminus G' \to F \smallsetminus G$; c) every $A^\circ$, $A \in F \smallsetminus G$, is
an open stratum of $F''$; d) $F'' \supset F \smallsetminus G$.
**Lean:** `Sets.CorP31` (b) ⇔ c) ⇔ d) ⇔ $F'' = F'$, as stated), `Sets.example1_p31`,
`Sets.example2_p31`, `Sets.not_corP31`, `Sets.condD_iff` in
`Grothendieck/Order/Folder156_5Sets.lean`. Status: *refuted*. On two points $p, q$:
$F = \{\{p,q\}\}$, $G = G' = \emptyset$, $F'' = \{\{p\},\{p,q\}\}$ satisfies d) not b), and
$F'' \neq F'$; $F = \{\{p\},\{p,q\}\}$, $G = G' = \{\{p\}\}$, $F'' = \{\{p\},\{q\}\}$ satisfies b)
and c) not d), and $F'' \neq F'$. These are the reading's examples, checked by `decide`.
`condD_iff`: d) says exactly $F' \subset F''$. The true parts (b ⇔ c; c and d together
characterise $F'$; a) holds) are not formalised.

**5.12 — Lemme (p. 40).** For $T$ closed in $(S, \tau)$ and $\tau'_0$ finer than $\tau$ on $T$,
the set $\mathfrak{T}$ of topologies finer than $\tau$ inducing $\tau'_0$ has a coarsest element
$\tau'$, with explicit closed sets (points (a)–(d)).
**Lean:** `glue`, `glue_isPreorder`, `glue_admits`, `le_glue` in
`Grothendieck/Order/Folder156_5.lean`. Status: *partial*. Proved for ultra-topologies (preorders):
the glued preorder of point (d) is in $\mathfrak{T}$ and every element of $\mathfrak{T}$ is finer
(point (a)). The page has arbitrary topological spaces, and points (b), (c) are not formalised.

*Unlabelled, pp. 41–48 (not in the count).* The corollary of p. 45 ($\tau$ is final for
$(S, \tau') \to S$ and $(T, \tau|_T) \to S$); characterisation e) of pp. 41–42 is false, as
p. 48 says (« ultra faux »), on a three-point model; the closing condition of p. 48 (every part
of $U = S \smallsetminus T$ has the same closure for $\tau$ and $\tau'$) characterises $\tau'$.
**Lean:** `glue_downClosed_iff`, `threePoint_e_false`, `eq_glue_iff`, `eq_glue_iff_closure` in
`Grothendieck/Order/Folder156_5.lean`. No finiteness is needed.

**5.13 — Corollaire (p. 46).** If the fibres $\varphi^{*-1}(J_{\le x})$ are weakly contractible,
so are the $\varphi^{-1}(I_{\le x})$.
**Lean:** none. Status: *ready*. Needs a notion of (weakly) contractible poset; a fibre outside
$J$ has a greatest element.

## 4. Status table

| No. | Page | Label | Axioms | Lean | Status | Notes |
|---|---|---|---|---|---|---|
| 5.1 | 1–2 | Proposition 1 | sets | — | ready |  |
| 5.2 | 6–7 | Proposition | admissible | — | ready |  |
| 5.3 | 7–11 | Proposition | admissible | — | ready |  |
| 5.4 | 9–10 | Corollaires 1–3 | admissible | — | ready | The converse of 1) is false, as the page says. |
| 5.5 | 19–22 | Proposition | admissible | — | ready |  |
| 5.6 | 22–23 | Proposition | admissible | — | ready |  |
| 5.7 | 25 | Proposition | admissible | — | ready |  |
| 5.8 | 28 | Proposition | admissible | — | ready |  |
| 5.9 | 29 | Proposition | admissible | — | ready |  |
| 5.10 | 29 | Corollaire | admissible | — | ready | Not detailed on the page. |
| 5.11 | 31 | Corollaire | admissible | `Sets.not_corP31`, `Sets.example1_p31`, `Sets.example2_p31`, `Sets.condD_iff` | refuted | a) is struck on the page; b) ⇔ c) ⇔ d) ⇔ `F″ = F′` is false on two points. The true parts are not formalised. |
| 5.12 | 40 | Lemme | topology | `glue_admits`, `le_glue` | partial | Proved for preorders (Alexandrov topologies). The page has any topological space, with (b) and (c). |
| 5.13 | 46 | Corollaire | finite posets | — | ready | Needs a notion of (weakly) contractible poset. |

## 5. Divergences and doubts

1. **False** (5.11, p. 31). The four characterisations are not equivalent (`Sets.not_corP31`,
   `Sets.example1_p31`, `Sets.example2_p31`). The margin of p. 42 says the author had forgotten a
   condition at p. 31.
2. **False** (pp. 12–14). $\mathcal{M}$ is not connected and C 4 is not vacuous (`not_C4`).
3. **False** (e), pp. 41–42, refuted by the author on p. 48). Checked in Lean on his three-point
   model (`threePoint_e_false`).
4. **Gap** (5.10, p. 29). Not detailed on the page. Checked by hand.
5. **Gap** (5.11, pp. 32–33). The proof of b ⇔ c ⇔ d rests on a lemma announced and never
   written; the two examples refute it in each direction. Checked by hand.
