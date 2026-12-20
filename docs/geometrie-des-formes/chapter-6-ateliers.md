# Chapter VI — Analysis situs, second mouture: ateliers (folder 156-6)

*Analysis situs (deuxième mouture)*, chapter VI, handwritten notes of 18–22 June 1986, folder
156-6 (93 pages). Lean: `Grothendieck/Order/Folder156_6Atelier.lean` (the structure `Atelier`),
`Grothendieck/Order/Folder156_6.lean` (pp. 40, 44–45, 49–50), `Grothendieck/Order/Folder156_6Lieux.lean`
(lieux, gluing and subdivisions, pp. 59–84; the set ateliers of p. 57; the At* of pp. 31–33),
`Grothendieck/Order/Folder156_6Scholie.lean` (the Théorème-scholie of pp. 32–33, corrected).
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
| At\*1–At\*5 (pp. 31–33) on a set of set figures | — | `Ensembliste.AtStar1` … `Ensembliste.AtStar5` |
| the clause « $\Phi_A \in \mathfrak{F}_\mathcal{M}$ » of At\*2 (p. 31) | — | `Ensembliste.PrinMem` |
| set ateliers, Atens♯1, Atens♯2, finitely specious (pp. 54–58) | — | `Ensembliste.IsAtensPair`, `Ensembliste.IsAtensFS` |
| Atens 2 (p. 61) | two distinct lieux are compatible | `Atelier.Atens2` |
| refinement of set figures (p. 25) | $\vert \Psi \vert \subset \vert \Phi \vert$ and an increasing $f$ making (1.42) commute | `Ensembliste.RaffE` |
| the corrected list At\*1–At\*5 with the clause of p. 31 | — | `Ensembliste.IsAtStarPair` |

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
$(\mathcal{M}, \mathfrak{F})$ of set figures with At\*1–At\*5 as listed on p. 33.
**Lean:** `Ensembliste.theoremeScholie_false`, `Ensembliste.AtStar1` … `Ensembliste.AtStar5`,
`Ensembliste.PrinMem`, `Ensembliste.atStar2_prinMem_multomb`, `Ensembliste.prinMem_relabel`,
`Ensembliste.not_prinMem_H₀` in `Grothendieck/Order/Folder156_6Lieux.lean`;
`Ensembliste.theoremeScholie_corrige`, `Ensembliste.IsAtStarPair`, `Ensembliste.RaffE`,
`Ensembliste.isAtStarPair_range_MultombM`, `Ensembliste.ofAtStar`, `Ensembliste.ofAtStar_at6`,
`Ensembliste.ofAtStar_at7`, `Ensembliste.unitIso`, `Ensembliste.unitIso_ll`,
`Ensembliste.counit`, `Ensembliste.relabel_counit`, `Ensembliste.subFig_of_subset`,
`Ensembliste.atStar2_of_atStar3`, `Ensembliste.atStar3_raffE_H₀`, `Atelier.ll_iff_raffE`,
`Atelier.MultombM` in `Grothendieck/Order/Folder156_6Scholie.lean`. Status: *corrected*. The list of p. 33 is too short.
On two points $\{0, 1\}$, with $U_0 = \{\{0\}, \{0, 1\}\}$, the pair $H_0 = \{\emptyset, U_0\}$
satisfies At\*1–At\*5, but comes from no atelier, even after relabelling its points: the pair
$\{\mathrm{Multomb}\,F\}$ of an atelier always satisfies the clause « $\Phi_A \in
\mathfrak{F}_\mathcal{M}$ » that At\*2 carries in its first form (p. 31), by At 6, and so does any
relabelling of it, while $(U_0)_{\{0\}} = \{\{0\}\} \notin H_0$. The page itself worries
(« J'espère que je n'ai pas oublié d'axiome ! »). The witness is the one of Book V, *Tame
topology and finite figures*, working version of 15 December 2026, chapter
`06k_atstar_representation.tex` (AI-produced, no human review), here checked in Lean.

Corrected (#243, `theoremeScholie_corrige`): with the clause « $\Phi_A \in \mathfrak{F}_\mathcal{M}$ »
of p. 31 restored, and At\*3 read with the refinement of set figures that p. 25 defines
(`RaffE`), the equivalence holds. (1) For an atelier, the pair $(\mathcal{M}, \{\mathrm{Multomb}\,
F\})$ satisfies the corrected list (`isAtStarPair_range_MultombM`). (2) Such a pair gives an
atelier on $\mathfrak{F}_\mathcal{M}$, ordered by inclusion with $\ll$ = `RaffE`, satisfying
At 1–At 7 (`ofAtStar`). (3) Both round trips: $F \mapsto \mathrm{Multomb}\,F$ is an order
isomorphism onto the rebuilt atelier matching $\ll$ (`unitIso`, `unitIso_ll`), and $p \mapsto
\Phi_{A(p)}$ a bijection of the points onto the multistrates of the rebuilt atelier, relabelling
$\mathfrak{F}_\mathcal{M}$ into $\{\mathrm{Multomb}\,F\}$ (`counit`, `relabel_counit`). At 6 and
At 7 come back from the list without At\*3 (`ofAtStar_at6`, `ofAtStar_at7`: admissibility,
At\*1, At\*2 and its clause); At\*3 and At\*5 are needed only to recover the points, and At\*4
gives At 3. The margin NB at the foot of p. 33, as Book V reads it (merge At\*2 and At\*3), is
proved: At\*3 for `RaffE` implies the equality part of At\*2 (`atStar2_of_atStar3`). The clause
cannot be dropped even with At\*3 read with `RaffE`: $H_0$ satisfies it and fails the corrected
list (`atStar3_raffE_H₀`). Direction (1) follows his route (pp. 24–31: Proposition of pp. 24–27
on set figures, At 6 for the clause, At 7 for the square). Direction (2) is not on the page,
which gives only the Corollaire of p. 31 and the bracket of p. 32; it follows Book V's chapter
cited above, adapted (At 6, At 7 proved without At\*3). The category of p. 32 (« (quasi-) »,
read with doubt) is not specified on the page; the two constructions and the two round trips are
given explicitly, functoriality and naturality are not formalised.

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

**6.8 — Corollaire (pp. 57–58).** Finitely specious set-theoretic ateliers of finite type in
$\mathcal{L}$ correspond to the sets $\mathcal{M}$ of elementary figures of finite type with
Atens♯1 ($\{\{x\}\} \in \mathcal{M}$) and Atens♯2 (the multistrates of a member are members), by
$\mathfrak{F} \mapsto$ its multistrates and $\mathcal{M} \mapsto$ the figures of finite type whose
multistrates are in $\mathcal{M}$.
**Lean:** `Ensembliste.cor57`, `Ensembliste.IsAtensPair`, `Ensembliste.IsAtensFS`,
`Ensembliste.multOf`, `Ensembliste.figOf` in `Grothendieck/Order/Folder156_6Lieux.lean`. Status: *proved*. Set ateliers are
encoded as in the Scholie of pp. 54–55, as parts of $\mathrm{Fig}(\mathcal{L})$ (figures of
finite type, Atens\*1, Atens\*2, finitely specious); At 1–At 8 are not derived again. The page
gives no proof (a corollary of the Scholie). Ours: the two maps are inverse; going back from
$\mathcal{M}$ needs every figure whose principal sub-figures are in $\mathfrak{F}$ to be in it, by
induction on finite unions of compatible principal sub-figures, $\mathfrak{F}$ being finitely
specious.

*Scholies (pp. 54–55, 56; not in the count).*

**6.9 — Proposition (p. 59).** $F \parallel G$ iff all their strates are pairwise disjoint.
**Lean:** `Atelier.disj_iff_strates` in `Grothendieck/Order/Folder156_6Atelier.lean`. Status:
*proved*. Uses At 2, At 3. The stability (1.58) beside it (refinements of disjoint figures are
disjoint) is proved from At 11, as on p. 70 (Corollaire 3 (i)), with (1.59) (two lieux are
disjoint iff compatible and distinct): `Atelier.disj_of_ll`, `Atelier.disj_iff_of_isLieu` in
`Grothendieck/Order/Folder156_6Lieux.lean`. His proof: restrict $F'$, $G'$ to the strates of $F$, $G$, glue by At 11 into $H'
\ll F \vee G$; a common sub-figure of $F'$ and $G'$ refines $F$ and $G$, hence is empty. The
counterexample of p. 60 to (1.58) for Atens♯ is not formalised.

**6.10 — Corollaire (p. 62).** Under At 9 and Atens 2 (two distinct lieux are compatible), two
figures are disjoint iff their lieux are pairwise disjoint; second corollary: (1.58) « si At 9 ».
**Lean:** `Atelier.cor62`, `Atelier.Atens2`, `Atelier.disj_of_omb`, `Atelier.disj_of_ll_of_atens2`,
`Atelier.disj_iff_omb` in `Grothendieck/Order/Folder156_6Lieux.lean`; `atelierN4`,
`atelierN4_at8`, `atelierN4_at9`, `page62_cor2_false` in `Grothendieck/Order/Folder156_6Page62.lean`.
Status: *corrected*. The first corollary holds, the second is false as written. Stated in an abstract atelier, Atens 2
(a property of the set ateliers) taken as a hypothesis. $\Leftarrow$ needs At 9 alone
(`disj_of_omb`). The second corollary, stated « dans le cas des ateliers quelconques », fails in a
six-element atelier satisfying At 1–At 9 (`page62_cor2_false`): the multistrates are $a$, $b$, $x$,
$y$, incomparable for $\le$, with $x \ll a$, $y \ll b$, and $a \between b$ the only compatible pair;
the figures are $\emptyset$, $a$, $b$, $a \vee b$, $x$, $y$. The lieux $x$, $y$ are not compatible,
so At 9 holds vacuously; $a \parallel b$, but $x$ and $y$ are not disjoint. It holds with Atens 2
added (`disj_of_ll_of_atens2`), and (1.58) holds under At 11 (`disj_of_ll`). With At 11 in place of
Atens 2 the criterion holds in any atelier (`disj_iff_omb`). The page's route: $\Leftarrow$ by At 9
on pairs of strates and the Proposition of p. 59; $\Rightarrow$ because a lieu cannot refine two
disjoint figures, then Atens 2 and (1.59). No support argument (the reading's footnote uses
one).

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

**6.16 — Corollaire 4 (pp. 71–72).** A set $S$ of lieux is the set of strates of a (discrete)
figure refining $F$ iff $S \subset \mathrm{omb}\,F$ and, for every strate $X$ of $F$, $S \cap
\mathrm{omb}\,X$ is the set of strates of a figure.
**Lean:** `Atelier.cor4_72` in `Grothendieck/Order/Folder156_6Lieux.lean`. Status: *proved*. Under At 11. The page gives no
proof. Ours: necessity by restriction to each strate (Proposition of p. 64); sufficiency by
gluing with At 11, the strates of the glued figure being exactly $S$ (At 4). The example in
parentheses (finite, pairwise disjoint) is not formalised.

**6.17 — Corollaire 5 (p. 72).** A proper sub-figure $G < F$ misses a lieu of $F$: some lieu
$x \ll F$ is disjoint from $G$.
**Lean:** `Atelier.cor5_72` in `Grothendieck/Order/Folder156_6Atelier.lean`. Status: *proved*.
The page's first route, by At 8, At 9, At 10. At 10 is the reading's restitution of an oblique,
partly legible note of p. 64.

**6.18 — Proposition (?) (p. 73).** $F' \between G'$ iff $F' \vert K \between G' \vert K$.
**Lean:** `Atelier.prop73_of_compat` in `Grothendieck/Order/Folder156_6Atelier.lean`;
`Atelier.prop73`, `Atelier.prop73_of_restr_compat` in `Grothendieck/Order/Folder156_6Lieux.lean`. Status: *proved*. The direct
sense ($F' \between G' \Rightarrow F' \vert K \between G' \vert K$, and $F' \vee G' \ll F \vee G$)
needs no further axiom. The converse is not proved on the page; it became At 12 (pp. 76–77),
stated for multistrates, and holds under it. The passage to figures is ours: by At 3 it is
enough to treat a strate $X'$ of $F'$ and a strate $Y'$ of $G'$, which lie in $F' \vert X$, $G'
\vert Y$ for strates $X$, $Y$; then $(F' \vert X) \vert (X \wedge Y) \le F' \vert K$, and At 12
applies.

**6.19 — Proposition (p. 81).** For $F' \ll F$: if some figure is disjoint from $F'$ and not
from $F$, one can be found that moreover refines $F$ (a lieu of $F$).
**Lean:** `Atelier.prop81`, `Atelier.exists_lieu_disj` in `Grothendieck/Order/Folder156_6Lieux.lean`. Status: *proved*. Under
At 9, At 10, At 11, At 13; the figure found is a lieu of $F$, non-empty because $G \not\parallel
F$. His reduction (pp. 81–82): a strate $Y$ of $G$ meeting a strate $X$ of $F$ witnesses At 13 for
$X$ and $F' \vert X$, which gives a lieu $z$ of $X$ disjoint from $F' \vert X$, hence from $F'$
by the Lemme of p. 82.

**6.20 — Lemme (p. 82).** For $F' \ll F$, $G \le F$ and $H \ll G$: $H \parallel F'$ iff $H
\parallel F' \vert G$.
**Lean:** `Atelier.lemma82` in `Grothendieck/Order/Folder156_6Lieux.lean`. Status: *proved*. Under At 9, At 10, At 11; At 11
enters through (1.58), where the page writes « on sait par hyp. ». His proof: by At 9 and the
Proposition of p. 59, compare a lieu $x$ of $H$ with a lieu $x'$ of $F'$; if $x' \ll G$ then $x'
\ll F' \vert G$ and (1.58) applies, otherwise $x$, $x'$ are interior to different strates of $F$
and At 10 applies.

**6.21 — Corollaire (pp. 83–84).** For $F' \ll F$, equivalent: (i) every figure disjoint from
$F'$ is disjoint from $F$; (ii) no lieu of $F$ is disjoint from $F'$; (iii) $F'$ is maximal for
$\le$ among the refinements of $F$ (a subdivision).
**Lean:** `Atelier.cor83` in `Grothendieck/Order/Folder156_6Lieux.lean`. Status: *proved*. Under At 8–At 11 and At 13. The page
writes (ii) with $\mathrm{omb}\,X$; its proof uses $\mathrm{omb}\,F$, as the Lean does. (iv),
struck, is not formalised. His proof: (i) ⇒ (ii) since a lieu of $F$ disjoint from $F'$ would be
disjoint from $F$; (ii) ⇒ (i) by 6.19; (ii) ⇒ (iii) by Corollaire 5 of p. 72; (iii) ⇒ (ii)
because $F' \vee x \ll F$, checked strate by strate with At 4.

## 4. Status table

| No. | Page | Label | Axioms | Lean | Status | Notes |
|---|---|---|---|---|---|---|
| 6.1 | 23 | Proposition | At 1, At 2, At 6 | `Atelier.prop23` | proved | The step « sub-figure » uses At 6 (the page: « connu et trivial »). |
| 6.2 | 23 | Corollaire | At 1, At 2 | `Atelier.multomb_sup`, `Atelier.multomb_inf` | proved | `F ≬ G` is the existence of `F ∨ G`. The NB (converse false) is not formalised. |
| 6.3 | 24–27 | Proposition | At 4, At 5, At 7 | `Atelier.ll_iff_multombLl` | proved | Encoded as on p. 25 (`MultombLl`). Converse uses At 4 only, not the growth of `f` (p. 27). |
| 6.4 | 32–33 | Théorème-scholie | At 1–At 7; At\*1–At\*5 | `Ensembliste.theoremeScholie_false`, `Ensembliste.not_prinMem_H₀`, `Ensembliste.theoremeScholie_corrige`, `Ensembliste.atStar3_raffE_H₀` | corrected | The list of p. 33 lacks the clause « `Φ_A ∈ 𝔉_𝓜` » of At\*2 (p. 31): two-point witness, as in Book V. With the clause and `RaffE` (p. 25): both constructions, At 1–At 7, both round trips. Naturality not formalised. |
| 6.5 | 41 | Proposition | At 2 | `Atelier.speciousEquiv` | proved | An `Equiv`; only At 2 is used. `specious_iff` is the trivial case of p. 40. |
| 6.6 | 45–46 | Corollaire | At 1, At 2, At 5, At 8 | `Atelier.le_iff_omb`, `Atelier.multomb_injOn`, `Atelier.exists_multomb_eq` | proved | Four forms a)–d) and the bijection (1.53). Not formalised: « `F` élémentaire iff `multomb F` l'est ». `at8_iff_discrete`: At 8 is strong. |
| 6.7 | 49 | Lemme | posets | `pull_injective`, `exists_pull`, `pull_iSup₂`, `pull_iInf₂` | proved | False for preorders: `not_pull_injective_preorder`. |
| 6.8 | 57–58 | Corollaire | Atens♯1, Atens♯2 | `Ensembliste.cor57` | proved | In the Scholie's encoding (parts of `Fig(𝓛)`). |
| 6.9 | 59 | Proposition | At 2, At 3 | `Atelier.disj_iff_strates`, `Atelier.disj_of_ll` | proved | (1.58) proved from At 11, as on p. 70 (`disj_of_ll`). The counterexample of p. 60 to (1.58) (Atens♯) is not formalised. |
| 6.10 | 62 | Corollaires | At 9, Atens 2 | `Atelier.cor62`, `page62_cor2_false`, `Atelier.disj_of_ll_of_atens2`, `Atelier.disj_of_ll` | corrected | First corollary proved (abstract atelier, Atens 2 as hypothesis). The second, (1.58) « si At 9 », is false in a six-element atelier with At 1–At 9; true with Atens 2, or under At 11. |
| 6.11 | 64 | Proposition | At 1, At 2, At 4, At 5, At 7 | `Atelier.prop64`, `Atelier.IsRestr.ll` | proved | `F′∣G` is the predicate `IsRestr` (formula (1.60)). |
| 6.12 | 65 | Lemme | At 4, At 5, At 7 | `Atelier.lemma65` | proved |  |
| 6.13 | 66 | Corollaire 1 | At 2, At 4, At 6 | `Atelier.restr_isGLB` | proved |  |
| 6.14 | 66 | Corollaire 2 | At 2, At 4, At 5 | `Atelier.restr_isLUB`, `Atelier.restr_isGLB_of_nonempty` | proved | Infima of non-empty families. By `φ⁻¹` as on the page (`ll_iff_least_le`). |
| 6.15 | 66 | Corollaire 3 | At 2, At 4, At 5 | `Atelier.cor3_66` | proved | (i)–(iii). |
| 6.16 | 71–72 | Corollaire 4 | At 11 | `Atelier.cor4_72` | proved | Stated without proof; ours by At 11. |
| 6.17 | 72 | Corollaire 5 | At 2, At 3, At 5, At 8–At 10 | `Atelier.cor5_72` | proved | The page's first route (At 9, At 10). At 10 is the reading's restitution of the oblique note of p. 64. |
| 6.18 | 73 | Proposition (?) | At 4, then At 12 | `Atelier.prop73_of_compat`, `Atelier.prop73` | proved | Both senses; the converse under At 12 (passage to figures by At 3, ours). |
| 6.19 | 81 | Proposition | At 9–At 11, At 13 | `Atelier.prop81`, `Atelier.exists_lieu_disj` | proved | The figure found is a lieu of `F`. |
| 6.20 | 82 | Lemme | At 9–At 11 | `Atelier.lemma82` | proved | At 11 through (1.58) (« on sait par hyp. »). |
| 6.21 | 83–84 | Corollaire | At 8–At 11, At 13 | `Atelier.cor83` | proved | (ii) with `omb F`, as the page's proof. (iv), struck, not formalised. |

## 5. Divergences and doubts

1. **False** (6.4, pp. 32–33). As listed on p. 33, At\*1–At\*5 do not characterise the pairs of
   ateliers: the clause « $\Phi_A \in \mathfrak{F}_\mathcal{M}$ » of At\*2 (p. 31) is missing
   (`Ensembliste.theoremeScholie_false`). The page doubts its own list. With the clause restored
   the equivalence holds (`Ensembliste.theoremeScholie_corrige`). The question of At 6 and At 7
   (whether the list ensures them) is settled: yes, from admissibility, At\*1, At\*2 and the
   clause alone (`Ensembliste.ofAtStar_at6`, `Ensembliste.ofAtStar_at7`).
2. **Gap** (6.16, pp. 71–72). Stated without proof; holds by At 11 (`Atelier.cor4_72`).
3. **Gap** (6.18, p. 73). The converse is not proved on the page; the author makes it an axiom
   (At 12), under which it holds for figures (`Atelier.prop73`).
4. **Gap** (At 10, p. 64). The axiom is an oblique note read by fragments; the statement used is
   the reading's restitution, and the two transcriptions disagree on whether its hypothesis
   $X \between Y$ is struck. At L 3 of 156-7, p. 20, has the same form, which supports it
   (`at10_iff_atL3`). `Atelier.cor5_72` depends on it. Checked by hand.
5. **Gap** (6.1, 6.11, 6.13). Hypotheses the page leaves implicit (At 6 in 6.1 and 6.13; At 1,
   At 2, At 5 in 6.11) are written out in Lean. Checked by hand.
6. **False** (Lemme of p. 49 for preorders, as first written). The struck « pré » is needed:
   `not_pull_injective_preorder`.
7. **False** (6.10, p. 62). The second corollary, (1.58) « si At 9 », fails in a six-element
   atelier satisfying At 1–At 9 (`page62_cor2_false`). It holds with Atens 2 added
   (`Atelier.disj_of_ll_of_atens2`); (1.58) itself holds from At 11 (`Atelier.disj_of_ll`).
8. **Gap** (6.20, p. 82). « on sait par hyp. » refers to (1.58), which needs At 11
   (`Atelier.lemma82`). Checked by hand.
9. **Misprint** (6.21, p. 83). (ii) is written with $\mathrm{omb}\,X$ where the proof, and the
   statement, need $\mathrm{omb}\,F$ (`Atelier.cor83`). Checked by hand.
