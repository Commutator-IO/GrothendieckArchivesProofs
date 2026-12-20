# Chapter V — Algèbre des figures: figures of sets (folder 156-5)

*Algèbre des figures*, chapter V, handwritten notes of 14–18 June 1986, folder 156-5 (48 pages).
Lean: `Grothendieck/Order/Folder156_5.lean` (pp. 12–14, 38–48),
`Grothendieck/Order/Folder156_5Sets.lean` (p. 31), `Grothendieck/Order/Folder156_5Model.lean`
(pp. 1–11 and the true parts of p. 31).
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

**5.1 — Proposition 1 (pp. 1–2).** For a family $F$ of parts of a set, equivalent: 1° every
point of $\vert F \vert$ lies in a least member; 2° α) $A \cap B$ is the union of the members it
contains and β) every point lies in an open stratum; 3° γ) the open strata partition $\vert F
\vert$, δ) every member is a union of open strata, η) $A^\circ \subset B$, $A^\circ \neq \emptyset$
imply $A \subset B$. Admissible means 1° with non-empty open strata.
**Lean:** `Cond1`, `CondAlpha`, `CondBeta`, `CondGamma`, `CondDelta`, `CondEta`,
`prop1_one_iff_two`, `prop1_two_three`, `prop1_three_one`, `least_of_mem_stratum`,
`admissible_iff` in `Grothendieck/Order/Folder156_5Model.lean`. Status: *proved*. For any family of parts of any set. 1° and
β) are stated for points of $\vert F \vert$; both transcriptions write « $x \in L$ » and « $x \in
\mathfrak{L}$ » (divergence 6). $\partial A$ uses strict inclusion (both write $B \subset A$). His
proof: the key step 2° ⇒ 3° is that a point of $A^\circ$ lying in $B$ lies in a member $C \subset
A \cap B$, which cannot be strictly inside $A$.

**5.2 — Proposition (pp. 6–7).** For $\Psi \subset F$, $F$ admissible: $\Psi$ is closed in $F$
(a sub-figure) iff $\Psi$ is admissible and its partition into open strata is induced by that of
$F$ on $\vert \Psi \vert$.
**Lean:** `stratum_subFig`, `admissible_of_subFig`, `Rel`, `SubfamCondB`, `prop_p6` in `Grothendieck/Order/Folder156_5Model.lean`.
Status: *proved*. b) ⇒ a) needs neither the saturation of $\vert \Psi \vert$ added in the margin
nor more than $R_\Psi \subset R_F$. His proof: a closed sub-family has the same open strata and
least members (p. 6); for b) ⇒ a), a point of $B^\circ$ lies in some $C^\circ$ of $\Psi$, in
$B^\circ$'s class, and $C = B$ by η) and leastness.

*Unlabelled, pp. 10–11 (not in the count).* The set model of the axioms C of the first mouture:
the admissible families ordered by sub-figure satisfy C 1 (a bounded family has its union for
supremum) and C 2 (a figure is the supremum of its multiplicities $F_A$, which are irreducible).
With `not_C4`, C 4 fails; C 3 and C 5–C 8 are not formalised (they rest on 5.3, 5.5–5.10).
**Lean:** `SetFig`, `setFig_c1`, `setFig_c2`, `isLUB_union`, `val_eq_union`, `irred_restrict` in
`Grothendieck/Order/Folder156_5Model.lean`.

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
`Grothendieck/Order/Folder156_5Sets.lean`; `Sets.condB_iff_condC`, `Sets.condC_condD_iff`,
`Sets.eq_of_condC_condD`, `Sets.condC_extended`, `Sets.subd_extended` in `Grothendieck/Order/Folder156_5Model.lean`. Status:
*corrected*. As stated, refuted: On two points $p, q$:
$F = \{\{p,q\}\}$, $G = G' = \emptyset$, $F'' = \{\{p\},\{p,q\}\}$ satisfies d) not b), and
$F'' \neq F'$; $F = \{\{p\},\{p,q\}\}$, $G = G' = \{\{p\}\}$, $F'' = \{\{p\},\{q\}\}$ satisfies b)
and c) not d), and $F'' \neq F'$. These are the reading's examples, checked by `decide`.
`condD_iff`: d) says exactly $F' \subset F''$. The true parts are proved (#226): b) ⇔ c)
(`condB_iff_condC`, his argument of p. 33 made precise: open strata of $F''$ and of $F$ outside
$\vert G \vert$); c) and d) together characterise $F'$ (`condC_condD_iff`, the reading's
correction); and a), struck on the page with « Ultra faux », is true: every subdivision $F''$ of
$F$ inducing $G'$ subdivides $F'$, so $F'$ is the largest (`subd_extended`, the reading's
argument).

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
| 5.1 | 1–2 | Proposition 1 | sets | `prop1_one_iff_two`, `prop1_two_three`, `prop1_three_one`, `admissible_iff` | proved | For points of `|F|` (both transcriptions: « `x ∈ L` »). |
| 5.2 | 6–7 | Proposition | admissible | `prop_p6`, `stratum_subFig`, `admissible_of_subFig` | proved | b) ⇒ a) without the margin's saturation. |
| 5.3 | 7–11 | Proposition | admissible | — | ready |  |
| 5.4 | 9–10 | Corollaires 1–3 | admissible | — | ready | The converse of 1) is false, as the page says. |
| 5.5 | 19–22 | Proposition | admissible | — | ready |  |
| 5.6 | 22–23 | Proposition | admissible | — | ready |  |
| 5.7 | 25 | Proposition | admissible | — | ready |  |
| 5.8 | 28 | Proposition | admissible | — | ready |  |
| 5.9 | 29 | Proposition | admissible | — | ready |  |
| 5.10 | 29 | Corollaire | admissible | — | ready | Not detailed on the page. |
| 5.11 | 31 | Corollaire | admissible | `Sets.not_corP31`, `Sets.example1_p31`, `Sets.example2_p31`, `Sets.condB_iff_condC`, `Sets.condC_condD_iff`, `Sets.subd_extended` | corrected | b) ⇔ c) ⇔ d) ⇔ `F″ = F′` is false on two points. True: b) ⇔ c); c) ∧ d) ⇔ `F″ = F′`; the struck a). |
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
   written; the two examples refute it in each direction. What is true is proved
   (`Sets.condB_iff_condC`, `Sets.condC_condD_iff`), and the struck a) holds
   (`Sets.subd_extended`), against the margin « Ultra faux ».
6. **Misprint** (5.1, pp. 1–2). Both transcriptions write « pour tout $x \in L$ » in 1° and
   « $\forall x \in \mathfrak{L}$ » in β) where points of $\vert F \vert$ are meant
   (`prop1_one_iff_two`). Checked by hand.
