# Chapter VI — Analysis situs, second mouture: ateliers (folder 156-6)

*Analysis situs (deuxième mouture)*, chapter VI, handwritten notes of 18–22 June 1986, folder
156-6 (93 pages). Lean: `Grothendieck/Order/Folder156_6Atelier.lean` (the structure `Atelier`),
`Grothendieck/Order/Folder156_6.lean` (pp. 40, 44–45, 49–50).
[Back to the register](README.md).

## 1. What the chapter does

Eight days after the first mouture, the chapter axiomatises an *atelier* (« algèbre de
figures »): a set $\mathfrak{F}$ of figures with two orders, $\le$ (sous-figure) and $\ll$
(raffinement), $F \le G \Rightarrow F \ll G$, subject to At 1–At 7. The indecomposable pieces are
the *multistrates* (strictly irreducible elements); the *lieux* are the figures no refinement
makes finer and play the part of points. The organising idea is the *shadow*: the shadow of a
figure is the set of lieux it covers, its *multiombre* the family of shadows of its strates.
Then come the axioms of lieux At 8–At 10, the gluing of refinements At 11 (a sheaf condition),
the compatibility criterion At 12 and At 13, and at the end the *subdivisions*. The page notes
« Non, ça ne suffit pas » and « J'espère que je n'ai pas oublié d'axiome ! ».

Mathlib has `IsLUB`, `IsGLB`, `LowerSet`, the Alexandrov topology of a preorder and completely
join-irreducible elements in some forms, but no structure with two compatible orders. The setting
chosen: one structure `Atelier 𝔉` over a partial order, with $\ll$ as a field `ll` and At 1–At 7
as fields `at1` … `at7` numbered as in this draft (its At 5 and At 6 are exchanged in 156-7);
At 8–At 13 are propositions `Atelier.At8` … `Atelier.At13`, gathered in `Atelier.AxiomsLieux`.
Each theorem assumes only the axioms it uses. Nothing is shared with the C of 156-4, the ML of
156-7 or the Mag of 156-8.

## 2. Setting and notation

| His term | Current name | Lean |
|---|---|---|
| atelier (At 1–At 7) | — | `Atelier` (fields `ll`, `at1` … `at7`) |
| multistrate (1.20), « strictement irréductible » | completely sup-prime element | `Atelier.IsMult` |
| déploiement $\tilde F$ | strates below $F$ | `Atelier.depl` |
| compatible $F \between G$ (1.12) | bounded above | `Atelier.Compat` |
| disjoint $F \parallel G$ (1.12) | compatible with bottom meet | `Atelier.Disj` |
| raffinement intérieur $X \mathring{\ll} Y$ (1.43) | — | `Atelier.IntLl` |
| lieu (1.26) | atom for $\ll$ | `Atelier.IsLieu` |
| grande ombre $\mathrm{Omb}\,F$, petite ombre $\mathrm{omb}\,F$ | — | `Atelier.Omb`, `Atelier.omb` |
| $\mathrm{omb}(X)^\circ$ (1.52) | — | `Atelier.ombInt` |
| multiombre, petite multiombre (1.7), (1.9) | — | `Atelier.Multomb`, `Atelier.multomb` |
| restriction $F' \vert G$ (1.60) | — | `Atelier.IsRestr` |
| At 8–At 13 | — | `Atelier.At8` … `Atelier.At13`, `Atelier.AxiomsLieux` |
| partie spécieuse (p. 41) | closed under bounded suprema | `Atelier.IsSpeciousPart`, `Atelier.Env` |
| partie fermée of an ordered set | down-set | `LowerSet` (`Folder156_6.lean`) |

## 3. Results, in the order of the pages

**6.1 — Proposition (p. 23).** $F \le G$ iff $\tilde F \subset \tilde G$ iff
$\mathrm{Multomb}\,F \subset \mathrm{Multomb}\,G$ iff $\mathrm{Multomb}\,F$ is a sub-figure of
$\mathrm{Multomb}\,G$.
**Lean:** `Atelier.prop23` in `Grothendieck/Order/Folder156_6Atelier.lean`. Status: *proved*.
Uses At 1, At 2, At 6; the last step uses At 6, which the page calls « connu et trivial ».

**6.2 — Corollaire (p. 23).** $\mathrm{Multomb}$ commutes with $\vee$ and $\wedge$ of compatible
figures.
**Lean:** `Atelier.multomb_sup`, `Atelier.multomb_inf` in
`Grothendieck/Order/Folder156_6Atelier.lean`. Status: *proved*. Compatibility is stated as the
existence of $F \vee G$. The NB (the converse is false) is not formalised.

**6.3 — Proposition (pp. 24–27).** $G \ll F$ iff $\mathrm{Multomb}\,G \ll \mathrm{Multomb}\,F$.
**Lean:** `Atelier.ll_iff_multombLl` in `Grothendieck/Order/Folder156_6Atelier.lean`. Status:
*proved*. $\mathrm{Multomb}\,G \ll \mathrm{Multomb}\,F$ is encoded as on p. 25:
$\mathrm{Omb}\,G \subset \mathrm{Omb}\,F$ and an increasing $f : \tilde G \to \tilde F$ making the
square (1.42) commute, read as $Z \mathring{\ll} X \Rightarrow Z \mathring{\ll} f X$
(`MultombLl`). The direct sense uses At 5 and At 7, the converse At 4 only, not the growth of
$f$, as p. 27 notes.

*Scholie (p. 28, not in the count).*

**6.4 — Théorème-scholie (pp. 32–33).** Ateliers (At 1–At 7) are the same as pairs
$(\mathcal{M}, \mathfrak{F})$ with At\*1–At\*4.
**Lean:** none. Status: *gap*. Not proved; the category is not specified, and nothing in the
list ensures At 6 and At 7.

*Unlabelled, p. 40 (not in the count).* In $\mathfrak{F} = \mathfrak{P}(I)$ ordered by inclusion,
a closed family (an abstract simplicial complex) is specious iff it is $\mathfrak{P}(I')$; for
$I$ finite, stability under binary unions suffices, and not for $I = \mathbb{N}$.
**Lean:** `specious_iff`, `specious_of_union`, `finite_parts_not_specious` in
`Grothendieck/Order/Folder156_6.lean`.

**6.5 — Proposition (p. 41).** $\mathfrak{F}' \mapsto \mathfrak{F}' \cap \mathcal{M}$ and
$\mathcal{M}' \mapsto \mathrm{Env}(\mathcal{M}')$ are inverse bijections between specious closed
parts of $\mathfrak{F}$ and closed parts of $\mathcal{M}$.
**Lean:** `Atelier.speciousEquiv` in `Grothendieck/Order/Folder156_6Atelier.lean`. Status:
*proved*. An `Equiv`; only At 2 is used (the page names At 1–At 3).

*Unlabelled, pp. 44–45, 49–50 (not in the count).* In the trivial atelier of an ordered set
($\ll := \le$), At 8 holds iff the order is equality; the « successeur » reading is strictly
weaker.
**Lean:** `at8_iff`, `at8_iff_discrete`, `at8Cover_not_at8` in
`Grothendieck/Order/Folder156_6.lean`.

**6.6 — Corollaire (pp. 45–46).** For two strates $X$, $Y$ of one figure, a) $X \le Y$,
b) $\mathrm{omb}\,X \subset \mathrm{omb}\,Y$, c) $\mathrm{omb}(X)^\circ \subset \mathrm{omb}\,Y$,
d) $\mathrm{omb}(X)^\circ \cap \mathrm{omb}\,Y \neq \emptyset$ are equivalent; and
$F' \mapsto \mathrm{multomb}\,F'$ is a bijection from sub-figures of $F$ onto closed sub-families
of $\mathrm{multomb}\,F$ (1.53).
**Lean:** `Atelier.le_iff_omb`, `Atelier.multomb_injOn`, `Atelier.exists_multomb_eq` in
`Grothendieck/Order/Folder156_6Atelier.lean`. Status: *proved*. Under At 8 (with At 1, At 2,
At 5). Not formalised: « $F$ élémentaire iff $\mathrm{multomb}\,F$ l'est ».

**6.7 — Lemme (p. 49).** For ordered sets $I$, $I'$, $\varphi \mapsto \varphi^{-1}$ from increasing
maps $I \to I'$ to maps between closed parts is injective, and its image is formed of the maps
commuting with arbitrary unions and intersections.
**Lean:** `pull_injective`, `exists_pull`, `pull_iSup₂`, `pull_iInf₂` in
`Grothendieck/Order/Folder156_6.lean`. Status: *proved*. Existence needs no antisymmetry on $I'$,
only uniqueness does: for preorders injectivity fails (`not_pull_injective_preorder`), which
confirms the struck « pré ». Arbitrary unions cannot be weakened to finite ones
(`topOnly_ne_pull`).

**6.8 — Corollaire (p. 58).** Finitely specious set-theoretic ateliers correspond to pairs
$(\mathcal{L}, \mathcal{M})$.
**Lean:** none. Status: *ready*. Axioms Atens♯1, Atens♯2; set-theoretic ateliers not encoded.

*Scholies (pp. 54–55, 56; not in the count).*

**6.9 — Proposition (p. 59).** $F \parallel G$ iff all their strates are pairwise disjoint.
**Lean:** `Atelier.disj_iff_strates` in `Grothendieck/Order/Folder156_6Atelier.lean`. Status:
*proved*. Uses At 2, At 3. The counterexample of p. 60 to (1.58) (Atens♯) is not formalised.

**6.10 — Corollaire (p. 62).** Two figures are disjoint iff their lieux are; stability (1.58).
**Lean:** none. Status: *ready*. Axioms At 9, Atens 2.

**6.11 — Proposition (p. 64).** For $F' \ll F$ and $G \le F$, $\mathrm{Inf}^{\ll}(F', G)$ exists
and is the sub-figure $\{X \in F' \mid X \ll G\}$ (1.60).
**Lean:** `Atelier.prop64`, `Atelier.IsRestr.ll` in `Grothendieck/Order/Folder156_6Atelier.lean`.
Status: *proved*. Uses At 1, At 2, At 4, At 5, At 7; At 1, At 2, At 5 are left implicit on the
page.

**6.12 — Lemme (p. 65).** If $F' \ll F$, $X' \le F'$, $G \le F$, $Z \mathring{\ll} X'$ and
$Z \ll G$, then $X' \ll G$.
**Lean:** `Atelier.lemma65` in `Grothendieck/Order/Folder156_6Atelier.lean`. Status: *proved*.

**6.13 — Corollaire 1 (p. 66).** If $F' \le F$ then $F' \vert G = F' \wedge G$.
**Lean:** `Atelier.restr_isGLB` in `Grothendieck/Order/Folder156_6Atelier.lean`. Status:
*proved*. Uses At 6, left implicit on the page.

**6.14 — Corollaire 2 (p. 66).** $G \mapsto F' \vert G$ commutes with suprema and infima.
**Lean:** `Atelier.restr_isLUB`, `Atelier.restr_isGLB_of_nonempty`, `Atelier.ll_iff_least_le` in
`Grothendieck/Order/Folder156_6Atelier.lean`. Status: *proved*. Infima of non-empty families. The
page's proof by $\varphi^{-1}$ is followed: $X \ll G \iff \varphi X \le G$ (`ll_iff_least_le`),
stated on deployments rather than through `pull`.

**6.15 — Corollaire 3 (pp. 66–67).** For $F' \ll F = \sup F_i$ and $F'_i = F' \vert F_i$:
(i) $F'_i \ll F_i$; (ii) $F'_i$ and $F'_j$ induce the same refinement of $F_i \wedge F_j$;
(iii) $F' = \sup F'_i$.
**Lean:** `Atelier.cor3_66` in `Grothendieck/Order/Folder156_6Atelier.lean`. Status: *proved*.

**6.16 — Corollaire 4 (pp. 71–72).** Which sets of lieux are discrete figures refining $F$.
**Lean:** none. Status: *gap*. Stated without proof (axiom At 11).

**6.17 — Corollaire 5 (p. 72).** A proper sub-figure $G < F$ misses a lieu of $F$: some lieu
$x \ll F$ is disjoint from $G$.
**Lean:** `Atelier.cor5_72` in `Grothendieck/Order/Folder156_6Atelier.lean`. Status: *proved*.
The page's first route, by At 8, At 9, At 10. At 10 is the reading's restitution of an oblique,
partly legible note of p. 64.

**6.18 — Proposition (?) (p. 73).** $F' \between G'$ iff $F' \vert K \between G' \vert K$.
**Lean:** `Atelier.prop73_of_compat` in `Grothendieck/Order/Folder156_6Atelier.lean`. Status:
*partial*. The direct sense is proved ($F' \between G' \Rightarrow F' \vert K \between G' \vert K$,
and $F' \vee G' \ll F \vee G$). The converse is not proved on the page; it became At 12.

**6.19 — Proposition (p. 81).** A figure disjoint from $F'$ and not from $F$ can be taken refining
$F$.
**Lean:** none. Status: *ready*. Axioms At 8–At 10, At 13; needs the stability (1.58).

**6.20 — Lemme (p. 82).** $H \parallel F'$ iff $H \parallel F'_G$, for $H \ll G \le F$.
**Lean:** none. Status: *ready*.

**6.21 — Corollaire (pp. 83–84).** Three forms of « $F'$ is a subdivision of $F$ ».
**Lean:** none. Status: *ready*. Axioms At 4, At 13.

## 4. Status table

| No. | Page | Label | Axioms | Lean | Status | Notes |
|---|---|---|---|---|---|---|
| 6.1 | 23 | Proposition | At 1, At 2, At 6 | `Atelier.prop23` | proved | The step « sub-figure » uses At 6 (the page: « connu et trivial »). |
| 6.2 | 23 | Corollaire | At 1, At 2 | `Atelier.multomb_sup`, `Atelier.multomb_inf` | proved | `F ≬ G` is the existence of `F ∨ G`. The NB (converse false) is not formalised. |
| 6.3 | 24–27 | Proposition | At 4, At 5, At 7 | `Atelier.ll_iff_multombLl` | proved | Encoded as on p. 25 (`MultombLl`). Converse uses At 4 only, not the growth of `f` (p. 27). |
| 6.4 | 32–33 | Théorème-scholie | At 1–At 7 | — | gap | Not proved; the category is not specified, and nothing ensures At 6 and At 7. |
| 6.5 | 41 | Proposition | At 2 | `Atelier.speciousEquiv` | proved | An `Equiv`; only At 2 is used. `specious_iff` is the trivial case of p. 40. |
| 6.6 | 45–46 | Corollaire | At 1, At 2, At 5, At 8 | `Atelier.le_iff_omb`, `Atelier.multomb_injOn`, `Atelier.exists_multomb_eq` | proved | Four forms a)–d) and the bijection (1.53). Not formalised: « `F` élémentaire iff `multomb F` l'est ». `at8_iff_discrete`: At 8 is strong. |
| 6.7 | 49 | Lemme | posets | `pull_injective`, `exists_pull`, `pull_iSup₂`, `pull_iInf₂` | proved | False for preorders: `not_pull_injective_preorder`. |
| 6.8 | 58 | Corollaire | Atens♯1, Atens♯2 | — | ready |  |
| 6.9 | 59 | Proposition | At 2, At 3 | `Atelier.disj_iff_strates` | proved | The counterexample of p. 60 to (1.58) (Atens♯) is not formalised. |
| 6.10 | 62 | Corollaire | At 9, Atens 2 | — | ready |  |
| 6.11 | 64 | Proposition | At 1, At 2, At 4, At 5, At 7 | `Atelier.prop64`, `Atelier.IsRestr.ll` | proved | `F′∣G` is the predicate `IsRestr` (formula (1.60)). |
| 6.12 | 65 | Lemme | At 4, At 5, At 7 | `Atelier.lemma65` | proved |  |
| 6.13 | 66 | Corollaire 1 | At 2, At 4, At 6 | `Atelier.restr_isGLB` | proved |  |
| 6.14 | 66 | Corollaire 2 | At 2, At 4, At 5 | `Atelier.restr_isLUB`, `Atelier.restr_isGLB_of_nonempty` | proved | Infima of non-empty families. By `φ⁻¹` as on the page (`ll_iff_least_le`). |
| 6.15 | 66 | Corollaire 3 | At 2, At 4, At 5 | `Atelier.cor3_66` | proved | (i)–(iii). |
| 6.16 | 71–72 | Corollaire 4 | At 11 | — | gap | Stated without proof. |
| 6.17 | 72 | Corollaire 5 | At 2, At 3, At 5, At 8–At 10 | `Atelier.cor5_72` | proved | The page's first route (At 9, At 10). At 10 is the reading's restitution of the oblique note of p. 64. |
| 6.18 | 73 | Proposition (?) | At 4, then At 12 | `Atelier.prop73_of_compat` | partial | Direct sense proved. The converse is not proved on the page; it became At 12. |
| 6.19 | 81 | Proposition | At 8–At 10, At 13 | — | ready |  |
| 6.20 | 82 | Lemme | At 4, At 9, At 10 | — | ready |  |
| 6.21 | 83–84 | Corollaire | At 4, At 13 | — | ready |  |

## 5. Divergences and doubts

1. **Gap** (6.4, pp. 32–33). The Théorème-scholie is not proved; the category is not specified
   and the page doubts its own list. Checked by hand.
2. **Gap** (6.16, pp. 71–72). Stated without proof. Checked by hand.
3. **Gap** (6.18, p. 73). The converse is not proved; the author makes it an axiom (At 12).
   Direct sense: `Atelier.prop73_of_compat`.
4. **Gap** (At 10, p. 64). The axiom is an oblique note read by fragments; the statement used is
   the reading's restitution, and the two transcriptions disagree on whether its hypothesis
   $X \between Y$ is struck. `Atelier.cor5_72` depends on it. Checked by hand.
5. **Gap** (6.1, 6.11, 6.13). Hypotheses the page leaves implicit (At 6 in 6.1 and 6.13; At 1,
   At 2, At 5 in 6.11) are written out in Lean. Checked by hand.
6. **False** (Lemme of p. 49 for preorders, as first written). The struck « pré » is needed:
   `not_pull_injective_preorder`.
