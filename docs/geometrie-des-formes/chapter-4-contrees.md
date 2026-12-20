# Chapter IV — Analysis situs, first mouture: contrées (folder 156-4)

*Analysis situs (première mouture)*, chapter IV, handwritten notes of 10–14 June 1986, folder
156-4 (88 pages). Lean: `Grothendieck/Order/Folder156_4.lean` (supports, pp. 65–68),
`Grothendieck/Order/Folder156_4Axioms.lean` (the axioms C of the fourth and fifth starts),
`Grothendieck/Order/Folder156_4Starts.lean` (third start, p. 51 of the fourth, pp. 59–63 of the
fifth), `Grothendieck/Order/Folder156_4Rest.lean` (pp. 76–88 and the eight-figure model),
`Grothendieck/Order/Folder156_4Completions.lean` (the components of a figure, pp. 62–63),
`Grothendieck/Order/Folder156_4Finish.lean` (4.21, 4.24–4.27, 4.30, 4.41, 4.42, 4.45).
[Back to the register](README.md).

## 1. What the chapter does

The chapter tries to say what a map cut into regions is when the paper is forgotten: to describe
a geometric « form » by how its pieces fit, touch and can be cut again. It starts from a
stratified space (pp. 1–6): *strates* are closed pieces whose interior is a connected manifold,
a *figure* is such a cutting, a *multistrate* a piece with its boundary. Two operations make a
figure finer: taking a part (*sous-figure*) and cutting again without changing what is covered
(*subdivision*); combining them gives *raffinement*. The smallest objects are the *lieux*, and
each figure casts a *shadow* on them. The frame is restarted five times in five days. The fourth
start (pp. 45–51) takes a *contrée* to be a triple $(\mathcal{M}, \mathfrak{F}, \Sigma)$ with
axioms C 1–C 7; the fifth (pp. 52–88) takes a set $\mathfrak{F}$ of figures with two orders,
$\le$ (sous-figure) and $\preccurlyeq$ (subdivision), and axioms C 1–C 8. The folder ends on the
statement that the multishadow of a figure is an admissible family (p. 88).

Mathlib has partial orders, `IsLUB`, `IsGLB`, complete lattices and the Birkhoff representation
of finite distributive lattices, nothing on stratified spaces or pairs of orders. Because the two
lists named « C » differ, they get two namespaces with one structure each, fields named after
his numbering: `Depart4.Contree` (fourth start, C 4 in the corrected form of the margin of
p. 47) and `Depart5.Contree` (fifth start). The third start (pp. 32–44, axioms Fig and Cont) is
in `Depart3`, with the axioms as propositions on a set of figures. Each theorem assumes only the
axioms it uses. The topological model of pp. 1–31 is not encoded.

The main finding concerns the infimum property of the induced refinement (4.7, 4.13, 4.15–4.17).
It does not follow from the axioms, C 5 included: one model with eight figures satisfies C 1–C 8
of the fifth start, with sup-prime multistrates, and C 1–C 7 of the fourth, and refutes all of
these statements as written. What the page's plan needs is the margin NB of p. 78, that the
induced subdivision commutes with infima (`Depart5.InfComm`); under it the plan goes through.

## 2. Setting and notation

| His term | Current name | Lean |
|---|---|---|
| multistrate (fourth start) | element of $\mathcal{M}$ | the type `M` (`Depart4`) |
| figure (fourth start) | down-closed part of $\mathcal{M}$ | `Depart4.Contree.fig` |
| figure élémentaire $F_X$ | principal down-set | `Depart4.IsElem` |
| $\Sigma$, « $F'$ subdivise $F$ » | subdivision | `Depart4.Contree.Sd` |
| C 1–C 7 (pp. 45–50) | — | `Depart4.C1` … `Depart4.C7`, fields of `Depart4.Contree` |
| raffinement $G \ll F$ | — | `Depart4.Raff`, `Depart4.RaffM` |
| compatible, disjoint (pp. 46, 48) | — | `Depart4.Compat`, `Depart4.Disj` |
| figure (fifth start), $\le$ | element of a poset $\mathfrak{F}$ | the type `𝔉` (`Depart5`) |
| $\preccurlyeq$, subdivision | a second order | `Depart5.Contree.sd` |
| multistrate (fifth start) | completely sup-irreducible element | `Depart5.Irred` |
| strates $\bar F$ | irreducibles below $F$ | `Depart5.strates` |
| C 1–C 8 (pp. 53–86) | — | `Depart5.C1` … `Depart5.C8`, `Depart5.C6a`, `Depart5.C6b`, `Depart5.C6c`, `Depart5.C7₀`, `Depart5.C8₀` |
| $G \ll F$ (p. 73) | $G \le F' \preccurlyeq F$ | `Depart5.Raff` |
| (reading's hypothesis) multistrates sup-prime | completely sup-prime | `Depart5.SupPrime` |
| contrée (fifth start) | — | `Depart5.Contree` |
| Fig 1, Fig 2, Fig 4 (third start, pp. 33–34) | — | `Depart3.Fig1`, `Depart3.Fig2`, `Depart3.Fig4` |
| raffinement, compatible, subdivision (third start, pp. 38–40) | — | `Depart3.RaffF`, `Depart3.CompatF`, `Depart3.IsSubdiv` |
| NB of the margin of p. 78 | induction commutes with infima | `Depart5.InfComm` |
| the eight-figure model | — | `Depart5.TwoCells`, `Depart4.TwoCellsSets` |
| lieu, ombre, multiombre (pp. 87–88) | — | `Depart5.IsLieu`, `Depart5.ombre`, `Depart5.multiombre` |
| cosupport, support, partie saturée (pp. 65–68) | polar, double polar, Galois-closed set | `cosupp`, `supp`, `IsSaturated` (`Folder156_4.lean`) |

## 3. Results, in the order of the pages

**4.1 — Proposition (pp. 5–6).** In the topological model, two forms of the compatibility of two
figures (traces of strata saturated on both sides).
**Lean:** none. Status: *not formalised*: the topological model (stratified spaces) is not
encoded, and the page's induction on the dimension stops; the reading gives a direct argument by
density of the open strata.

*Scholie (p. 23, not in the count).*

**4.31 — Cor. (p. 24).** a) $\widehat{\mathcal{L}}_X = \widehat{\mathcal{L}}_Y$ iff $X = Y$; b)
$\widehat{\mathcal{L}}_X \subset \widehat{\mathcal{L}}_Y$ (closed in it) iff $X \le Y$.
**Lean:** none. Status: *not formalised*: the shadows of the second start (pp. 21–31) are not encoded.

**4.32 — Corollaire (p. 26).** For a figure $F$, $X \mapsto X^\circ$ is a bijection of $F$ onto the
classes of an equivalence relation on $|F|$ (the open strata partition the support).
**Lean:** none. Status: *not formalised*: second start. For an infinite figure the open strata need not cover the support
(errata, row « 156-4, 26 », hand check); they do for a finite figure.

**4.33 — Cor. (p. 29).** A family of figures is « en configuration » iff for $i \neq j$ every
multistrate of $F_i$ and every multistrate of $F_j$ are compatible.
**Lean:** none. Status: *not formalised*: second start, configurations not encoded.

**4.34 — Cor. (p. 33).** (If $\mathcal{M} \neq \emptyset$.) A consequence of Fig 3, partly illegible.
**Lean:** none. Status: *not formalised*: the statement is not read in full.

**4.35 — Corollaire (p. 34).** (From Cont 2, Cont 3, Cont 5.) The finite figures are the finite
parts of $\mathcal{M}$ closed for $\le$ and formed of pairwise compatible multiplicities.
**Lean:** none. Status: *not formalised*: third start (the namespace Depart3 encodes Fig 1, Fig 2, Fig 4 only). The fifth start's analogue
(4.10) is false without sup-primeness.

**4.36 — Proposition (p. 37).** A sous-contrée $\mathcal{M}' \subset \mathcal{M}$ (closed for $\ll$),
with the induced relations, is a contrée.
**Lean:** none. Status: *not formalised*: the axioms Cont of the third start are not encoded as a structure.

**4.2 — Proposition (p. 38).** $F$ is a sub-figure of $G$ iff $F$ refines $G$ and is compatible
with it.
**Lean:** `Depart3.prop_p38`, `Depart3.Fig2`, `Depart3.RaffF`, `Depart3.CompatF` in `Grothendieck/Order/Folder156_4Starts.lean`.
Status: *proved*. Third start, from Fig 2 and the reflexivity of $\ll$. Compatibility of two
figures is read as pairwise compatibility of their elements (Fig 4, p. 34). The page's proof:
$X \ll Y$ and $X$ compatible with $Y$ give $X \le Y$, so $X \in G$, $G$ being closed.

*Scholie (pp. 36–37, not in the count).*

**4.37 — Cor. (p. 39).** Refinements of two disjoint figures are disjoint.
**Lean:** none. Status: *not formalised*: third start, disjointness of figures not encoded there.

**4.3 — Proposition (p. 41).** For a refinement $F'$ of $F$, three forms of « $F'$ is a
subdivision of $F$ » (maximal among the refinements of $F$): a) that; b) no $X$ refining $F$ has
its elementary figure disjoint from $F'$; c) the same for lieux.
**Lean:** `Depart3.IsSubdiv`, `Depart3.prop_p41_ab`, `Depart3.prop_p41_bc` in `Grothendieck/Order/Folder156_4Starts.lean`.
Status: *partial*. a) ⇒ b) (Fig 1, Fig 4) and b) ⇒ c) (« tautologique ») are proved, by the
page's proof. c) ⇒ a), « à vérifier » on the page, is not formalised: it needs the open shadows
$\mathcal{L}^\circ_X$ of the third start, Cont 6, Cont 7, and that the open shadows of the
elements of $F'$ cover $\mathcal{L}_{F'}$, which none of Cont 1–Cont 8 states (the page: « il
faut un axiome pour l'assurer »). Both
transcriptions write $F \cup F_X$ where $F' \cup F_X$ is meant (divergence 9).

**4.38 — Cor. 1 (p. 41).** For a sub-figure $F'$ of $F$ and $X \in F \smallsetminus F'$, every lieu
$x \in X^\circ$ is disjoint from $F'$.
**Lean:** none. Status: *not formalised*: third start, lieux and open shadows not encoded.

**4.39 — Cor (p. 43).** If no $X_1 \in \mathcal{M}$ has $Y \ll X_1 < X$, then $\tilde Y^\circ \subset
\tilde X^\circ$.
**Lean:** none. Status: *not formalised*: third start, open shadows not encoded.

**4.4 — Corollaire (p. 44).** If $F'$ refines $F$, every open shadow of an element of $F'$ lies in
the open shadow of a unique element of $F$.
**Lean:** none. Status: *not formalised*: it rests on Cont 8 and on open shadows of the third
start, and the page itself says (p. 42) « il manque quelque chose »; the author then objects with
pseudo-discs.

**4.40 — Cor. 1 (p. 47).** Every subdivision of a sub-figure of $F$ is induced by a subdivision of
$F$.
**Lean:** `Depart4.cor1_p47` in `Grothendieck/Order/Folder156_4Axioms.lean`. Status: *proved*: it
is the first clause of C 4 in the corrected form of the margin (`Depart4.C4`), which the page marks
« OK ».

**4.21 — Cor. 2 (p. 47).** In the fourth start, the refinement $F \ll G$ is an order.
**Lean:** `Depart4.Swap.not_cor2_p47`, `Depart4.Swap.contree`, `Depart4.raff_refl`,
`Depart4.raff_trans` in `Grothendieck/Order/Folder156_4Finish.lean`. Status: *refuted*, as stated: $\Sigma$ is a primitive relation with
no property of its own, and in the contrée `Swap` (two incompatible points, $\Sigma$ exchanging
them; C 1–C 7 hold) $\{0\} \ll \{0\}$ fails. With $\Sigma$ reflexive and transitive, $\ll$ is
reflexive and transitive, by the corrected C 4, as the page announces (« pour ceci on va poser
C 4 »); antisymmetry is not settled. The fifth start's form is proved (`Depart5.remarque_p84_i`,
4.28, 4.19).

**4.5 — Corollaire 3 (p. 48).** $G \le F$ iff $G$ is compatible with $F$ and refines it.
**Lean:** `Depart4.cor3_p48` in `Grothendieck/Order/Folder156_4Axioms.lean`. Status: *proved*.
Fourth start, by the corrected C 4, as on the page. The direction $\Rightarrow$ assumes $\Sigma$
reflexive, which the page needs for $\ll$ to be an order (its Corollaire 2) but does not state.

**4.41 — Cor (p. 49).** For disjoint $F$, $G$ and $F' \ll F$, $G' \ll G$: $F'$, $G'$ are disjoint
and $F' \cup G' \ll F \cup G$; for subdivisions, $F' \cup G'$ subdivides $F \cup G$.
**Lean:** `Depart4.cor_p49`, `Depart4.cor_p49_sd`, `Depart4.exists_glue_disj` in `Grothendieck/Order/Folder156_4Finish.lean`. Status:
*partial*. Disjointness by C 5 (twice), and $F' \cup G' \ll F \cup G$ by gluing with C 7 (a
subdivision of $\emptyset$ is empty, by C 5). For subdivisions, the glued subdivision of $F \cup
G$ contains $F' \cup G'$ and induces $F'$ and $G'$ (C 6); that it is $F' \cup G'$ itself is what
the page draws from C 4 as first written (« $G' \cup (F \smallsetminus G)$ est une
subdivision »), which the margin corrects; it is not derived from the corrected C 4. The page
writes $G' \ll F$ for $G' \ll G$.

**4.6 — Proposition (p. 50).** For $G \le F$ and $F' \ll F$,
$G' = \{X \in F' \mid X \ll G\}$ is the largest sub-figure of $F'$ refining $G$.
**Lean:** `Depart4.prop_p50` in `Grothendieck/Order/Folder156_4Axioms.lean`. Status: *proved*.
Uses C 1, C 3, C 6; the page's argument through $F' \cap \bar G'$.

**4.42 — Cor (p. 50).** Two subdivisions of $F$ are equal iff they induce the same subdivision on
each elementary sub-figure $F_X$.
**Lean:** `Depart4.cor_p50`, `Depart4.inter_mem` in `Grothendieck/Order/Folder156_4Finish.lean`. Status: *proved*, from the uniqueness
in C 7 over the cover by the $F_X$; the induced subdivisions agree on the $F_X \cap F_Y$ by the
uniqueness in C 6 (with C 3 for $F_X \cap F_Y \in \mathfrak{F}$).

**4.7 — Corollaire (p. 51).** $G'$ is the infimum of $F'$ and $G$ for $\ll$: every figure $\Phi$
refining $F'$ and $G$ refines $G'$.
**Lean:** `Depart4.CorP51`, `Depart4.not_cor_p51`, `Depart4.TwoCellsSets.contree` in `Grothendieck/Order/Folder156_4Starts.lean`.
Status: *refuted*. In the eight-figure model as a contrée of the fourth start (C 1–C 7, C 4
corrected): $G = A \subset F = A \cup B$, $F' = B$, $G' = D$, and $\Phi = X$ refines $A$ and $B$
but not $D$. The page's proof asserts $\bar F' \cap \tilde G = \bar G'$ without argument
(induction commuting with intersection); that is the step that fails. The model satisfies C 4 in
the corrected form of the margin of p. 47 (« ∃ subdivision qui induit $G'$ + $G' \cap F \subset
G$ »), which the page's own proof of p. 51 invokes (« C 4 revu et corrigé »); it does not satisfy
the C 4 of the body ($G' \cup (F \smallsetminus G)$ a subdivision of $F$: for $F = A \cup B$,
$G = A$, $G' = X$ that union is no figure).

**4.43 — Corollaire (p. 53).** $\mathfrak{F}$ has a least element, the supremum of the empty family.
**Lean:** `Depart5.cor_p53` in `Grothendieck/Order/Folder156_4Axioms.lean`. Status: *proved*, from
C 1, as on the page.

**4.22 — Corollaire 1 (p. 54).** $F \mapsto \bar F$ is injective and an order isomorphism onto
its image $\Phi$, turning suprema into unions.
**Lean:** `Depart5.Cor1P54`, `Depart5.not_cor1_p54`, `Depart5.cor1_p54_of_supPrime`,
`Depart5.strates_injective` in `Grothendieck/Order/Folder156_4Axioms.lean`. Status: *corrected*.
Suprema to unions fails under C 1–C 4: in the diamond $M_3$ the strata of $a \vee b$ are
$a, b, c$. It holds when the multistrates are sup-prime. The injectivity half holds under C 2.

**4.23 — Corollaire 2 (p. 54).** The set $\Phi$ of the $\bar F$ satisfies a) if $A \in \Phi$ and the
$A_i \in \Phi$ lie in $A$, then $\bigcup A_i \in \Phi$; b) every multistrate $X$ lies in a least
$A_X \in \Phi$.
**Lean:** `Depart5.Cor2P54`, `Depart5.not_cor2_p54`, `Depart5.cor2_p54_of_supPrime` in
`Grothendieck/Order/Folder156_4Axioms.lean`. Status: *corrected*. a) fails in $M_3$: $\{a\}$ and
$\{b\}$ lie in $\{a, b, c\} = \bar 1$, and $\{a, b\}$ is no $\bar F$. Under C 1, C 2 and
sup-primeness a) holds (the supremum of the $A_i$'s figures, by 4.22), and b) always holds
($A_X = \bar X$).

**4.8 — Proposition (p. 56).** a) The sub-figures of $F$ are, through $F' \mapsto \bar F'$, the
down-closed parts of $\bar F$; b) every non-empty family of figures has an infimum, with
$\overline{\bigwedge F_i} = \bigcap \bar F_i$.
**Lean:** `Depart5.PropP56a` (the page's a)), `Depart5.not_prop_p56_a`,
`Depart5.prop_p56_a_of_supPrime`, `Depart5.prop_p56_b`, `Depart5.strates_injective` in
`Grothendieck/Order/Folder156_4Axioms.lean`. Status: *corrected*. a) fails under C 1–C 4: in
$M_3$ (`DiamondM3`, which satisfies C 1–C 4) the closed part $\{a, b\}$ of the strata of $1$ is
the set of strata of no figure. a) holds when the multistrates are sup-prime, the hypothesis the
reading adds. b) is proved from C 1 alone.

**4.9 — Proposition (pp. 56–57).** For disjoint $F$, $G$, $(F', G') \mapsto F' \cup G'$ is a
bijection $\mathfrak{F}_{\le F} \times \mathfrak{F}_{\le G} \to \mathfrak{F}_{\le F \cup G}$.
**Lean:** `Depart5.PropP56b`, `Depart5.not_prop_p56_57` in
`Grothendieck/Order/Folder156_4Axioms.lean`; `Depart5.prop_p56_57_of_supPrime` in
`Grothendieck/Order/Folder156_4Starts.lean`. Status: *corrected*. In $M_3$ the atoms $a$, $b$ are
disjoint, $a \cup b = 1$, and the sub-figure $c$ of $1$ is no $F' \cup G'$. Under C 1, C 2 and
sup-primeness the bijection holds, by the page's argument (`prop_p56_57_of_supPrime`):
surjectivity, $H' = (H' \wedge F) \sqcup (H' \wedge G)$ since a stratum of $H'$ lies under $F$ or
$G$; injectivity, $F' = (F' \cup G') \wedge F$ since a stratum of $F' \cup G'$ under $F$ and under
$G'$ lies under $F$ and $G$, hence is empty. The same decomposition was the step of the Lemme of
pp. 61–62 (`lemma_p61_of_supPrime`), now named.

**4.44 — Cor (margin of p. 58).** $F$ and $G$ are compatible iff their strata are pairwise
compatible.
**Lean:** `Depart5.cor_p58_compat` in `Grothendieck/Order/Folder156_4Axioms.lean`. Status:
*proved*: « if » is C 3, « only if » the NB of the page.

**4.45 — Cor (p. 58).** For $F$, $G$ compatible, $H$ is compatible with $F \cup G$ iff with $F$ and
with $G$; likewise for a configuration $(F_i)$.
**Lean:** `Depart5.cor2_p58` in `Grothendieck/Order/Folder156_4Axioms.lean`;
`Depart5.cor2_p58_family`, `Depart5.Ex445.not_cor2_p58`, `Depart5.Ex445.axioms` in `Grothendieck/Order/Folder156_4Finish.lean`. Status:
*corrected*. « Only if » holds outright. « If » does not follow from C 1–C 3: in the ten-element
`Ex445` (three diamonds $M_3$ sharing atoms: $a, b, c < a \vee b$, $a, h, d < a \vee h$, $b, h,
e < b \vee h$), C 1–C 3 hold, $h$ is compatible with $a$ and with $b$, not with $a \vee b$
(its stratum $c$ is incompatible with $h$). Under C 3 and sup-primeness it holds, for two
figures and for a family.

**4.10 — Proposition (pp. 59–61).** Under C 1–C 3, with figures of finite type, $(\mathfrak{F},
\le)$ is the same as $(\mathcal{M}, \le, R)$ with $R$ reflexive, symmetric and hereditary, the
figures being the closed pairwise compatible parts.
**Lean:** `Depart5.PropP61`, `Depart5.not_prop_p61`, `Depart5.prop_p61_of_supPrime`,
`Depart5.le_iff_strates_subset`, `Depart5.compat_hered`, `Depart5.bddAbove_of_compat` in
`Grothendieck/Order/Folder156_4Starts.lean`. Status: *corrected*. False in $M_3$: $\{a, b\}$ is a finite closed part of pairwise
compatible multistrates and the set of strata of no figure (`not_prop_p61`). With sup-prime
multistrates, the reading's hypothesis, $F \mapsto \bar F$ is an order isomorphism onto the
finite closed pairwise compatible parts: under C 2 it is an order embedding
(`le_iff_strates_subset`); compatibility is hereditary; a finite compatible family is bounded
by induction (C 3, sup-primeness, C 1), and a) of p. 56 under sup-primeness gives the figure.

**4.11 — Proposition (pp. 61–63).** Lemme (pp. 61–62): if $F = F' \sqcup F''$ with $F'$, $F''$
disjoint, a connected sub-figure of $F$ lies in $F'$ or in $F''$. Proposition (pp. 62–63): $F_0
\le F$ is a connected component of $F$ iff $\bar F_0$ is a connected component of the poset
$\bar F$, and $F$ is the disjoint union of its components.
**Lean:** `Depart5.Connexe`, `Depart5.LemmaP61`, `Depart5.not_lemma_p61`,
`Depart5.lemma_p61_of_supPrime` in `Grothendieck/Order/Folder156_4Starts.lean`;
`Depart5.prop_p62`, `Depart5.prop_p62_bij`, `Depart5.connexe_iff`, `Depart5.decomp_iff`,
`Depart5.IsComponent`, `Depart5.IsPosetComponent` in `Grothendieck/Order/Folder156_4Completions.lean`. Status: *corrected*. The
Lemme fails in $M_3$ (the atom $c$ is a connected sub-figure of $a \sqcup b = 1$ under neither)
and holds under sup-primeness, by the page's argument ($G = (G \wedge F') \sqcup (G \wedge F'')$,
disjoint, by 4.9 under sup-primeness, `prop_p56_57_of_supPrime`). The disjointness half of
Corollaire 1 of p. 62 is in `prop_p62` (4.24). The Proposition of pp. 62–63 is proved (#239) under C 1,
C 2 and sup-primeness: $F_0 \le F$ is a component iff $\bar F_0$ is a component of the ordered
set $\bar F$, $F_0 \mapsto \bar F_0$ is a bijection, distinct components are disjoint and $F$ is
their supremum. C 3 is not used, as the margin of p. 63 says in Book V's reading. The page gives
only the Lemme; the reading's comment is followed: by a) of p. 56, $F = F' \sqcup F''$ disjoint
iff $\bar F$ splits into two closed parts with no comparability between them.

**4.24 — Corollaire 1 (p. 62).** Two connected components $F_0$, $F_1$ of $F$ are equal or
disjoint, and then $F = F_0 \amalg F_1$ (« $\amalg H$ » struck).
**Lean:** `Depart5.prop_p62` in `Grothendieck/Order/Folder156_4Completions.lean`;
`Depart5.not_cor1_p62`, `Depart5.cor1_p62_two` in `Grothendieck/Order/Folder156_4Finish.lean`. Status: *corrected*. Equal or disjoint is
proved under C 1, C 2 and sup-primeness (`prop_p62`, which also gives $F$ the supremum of all its
components). The clause $F = F_0 \amalg F_1$, as read with « $\amalg H$ » struck, is false for
three components (the finite parts of $\{0, 1, 2\}$: $\{0\}$, $\{1\}$ are components of
$\{0, 1, 2\}$); it holds when $F_0 \neq F_1$ are the only components. The struck Corollaire 2
has no row.

**4.25 — Corollaires 1–3 (p. 64).** After C 4: the image of $\mathfrak{F} \to \prod \mathfrak{F}_i$
(the components of $\mathcal{M}$) contains the families with almost all $F_i = \emptyset$; it is a
bijection for $I$ finite; for figures of finite type (finite), the image is exactly those families.
**Lean:** `Depart5.IsCompFamily`, `Depart5.InComps`, `Depart5.cor1_p64`,
`Depart5.eq_of_compFamily`, `Depart5.cor2_p64`, `Depart5.cor3_p64` in `Grothendieck/Order/Folder156_4Finish.lean`. Status: *proved*, under
C 1–C 4 and sup-primeness (the reading's standing hypothesis up to p. 68). $F_i$ is the supremum
of the strata of $F$ in $\mathcal{M}_i$, indexed by the quotient of $\mathcal{M}$ by
comparability. The page's justification of Cor. 1 is C 4 itself; ours: C 4 and C 3 bound a finite
family, sup-primeness computes the strata of the supremum. Injectivity is the statement of
p. 63.

**4.26 — Lemme (p. 65).** $F$ is of finite type (finite) iff its components $F_i$ are and almost
all are empty.
**Lean:** `Depart5.lemme_p65`, `Depart5.strates_comp` in `Grothendieck/Order/Folder156_4Finish.lean`. Status: *proved*, under C 2 and
sup-primeness, « of finite type » read as finitely many strata (equivalently, by C 2, finitely
many sub-figures): the strata of $F_i$ are those of $F$ in $\mathcal{M}_i$.

*Unlabelled, pp. 65–68 (not in the count).* The page presumes that the saturated parts form a
Boolean algebra. They form a complete ortholattice, not in general Boolean: the seven-element
model `Hexagon` satisfies the hypotheses of pp. 58–61 and its saturated parts are the six-element
hexagon, which is not distributive.
**Lean:** `cosupp_antitone`, `isSaturated_iInter`, `supp_union_cosupp`, `hexagon_hyp`,
`hexagon_saturated`, `hexagon_not_distrib` in `Grothendieck/Order/Folder156_4.lean`.

**4.27 — Corollaire (p. 70).** The cosupport in $\mathfrak{F}$ of a figure $G$ (the figures
disjoint from $G$) is closed for $\le$ and for $\preccurlyeq$, hence a sub-contrée.
**Lean:** `Depart5.cor_p70` in `Grothendieck/Order/Folder156_4Axioms.lean`;
`Depart5.IsSousContree`, `Depart5.cor_p70_sousContree`, `Depart5.not_cor_p70_sousContree` in
`Grothendieck/Order/Folder156_4Finish.lean`. Status: *corrected*. Closed downwards for $\le$ and both ways for $\preccurlyeq$ (C 5) is
proved. « Hence a sub-contrée », with Définition 1 of p. 71 (closed for $\le$, stable under
suprema, closed for $\preccurlyeq$): stability under suprema fails in $M_3$ with
$\preccurlyeq$ the equality (C 1–C 8 hold): $a$, $b$ are disjoint from $c$, $a \vee b \ge c$ is
not. Under C 2, C 3 and sup-primeness the cosupport is a sous-contrée.

**4.12 — Lemme (p. 73).** If $F \preccurlyeq K \le F$ then $K = F$.
**Lean:** `Depart5.lemma_p73` in `Grothendieck/Order/Folder156_4Axioms.lean`. Status: *proved*.
The proof is not the page's: the page derives the Lemma from C 5 and the Corollaire of p. 74
(a strict sub-figure has a figure disjoint from it and not from $F$), and says that Corollaire
does not follow from C 1–C 4. The Lemma follows from the uniqueness in C 6 (a) alone: $K$ and $F$
are both subdivisions of $K$ contained in $F$.

**4.28 — Corollaire (p. 73).** $\ll$ is transitive.
**Lean:** `Depart5.raff_trans` in `Grothendieck/Order/Folder156_4Axioms.lean`. Status: *proved*,
by C 7₀, as on the page.

**4.29 — Corollaire (p. 74).** A strict sub-figure $K < F$ has a figure disjoint from it and not
from $F$.
**Lean:** `Depart5.CorP74`, `Depart5.not_cor_p74`, `Depart5.eq_axioms` in
`Grothendieck/Order/Folder156_4Axioms.lean`. Status: *refuted*. It does not follow from C 1–C 8,
in the page's own model (the closed parts of $0 < 1$, $\preccurlyeq$ the equality), as the page
itself says; the Lemme of p. 73 does not need it (4.12).

*Unlabelled, pp. 75, 84 (not in the count).* With $\preccurlyeq$ the equality C 5–C 8 hold (p. 75,
« tautologiques »); Remarque (i) of p. 84, $\ll$ is an order under C 6 (a) and C 7₀; C 8 (0)
follows from C 6 (a).
**Lean:** `Depart5.eq_axioms`, `Depart5.remarque_p84_i`, `Depart5.c8₀_of_c6a`,
`Depart5.eq_of_le_sd` in `Grothendieck/Order/Folder156_4Axioms.lean`.

**4.13 — Proposition (p. 76).** For $G \ll F$ and $F' \le F$, there is a largest sub-figure $G'$
of $G$ refining $F'$ (the refinement of $F'$ induced by $G$); its strata are the strata of $G$
refining $F'$, and $G'$ is the infimum of $G$ and $F'$ for $\ll$.
**Lean:** `Depart5.prop_p76` in `Grothendieck/Order/Folder156_4Axioms.lean`;
`Depart5.PropP76Inf`, `Depart5.not_propP76Inf`, `Depart5.prop_p76_inf_of_infComm` in `Grothendieck/Order/Folder156_4Rest.lean`.
Status: *corrected*. Existence, maximality and the strata are proved from C 1, C 2, C 6 (a)(b),
as on p. 77 ($G' = G \wedge \bar F'$). The infimum half is false in the eight-figure model
(`not_propP76Inf`: $A \ll A \cup B$, $B \le A \cup B$, the induced $G'$ is $D$, and $X$ refines $A$
and $B$ but not $D$). It holds under `InfComm`, the NB of the margin of p. 78, by the page's plan:
Lemme 1, then Lemme 2 under `InfComm` (C 1, C 2, C 6 (a)(b), C 7₀).

**4.14 — Lemme 1 (p. 77).** If $G \preccurlyeq F$, $F' \le F$ and $G'$ is the subdivision of $F'$
induced by $G$, every $K$ refining $G$ and $F'$ refines $G'$.
**Lean:** `Depart5.lemma1_p77` in `Grothendieck/Order/Folder156_4Axioms.lean`. Status: *proved*.
The page's argument, with C 6 (b); the transitivity of induction, used without being said, is
proved from the uniqueness in C 6 (a).

**4.15 — Lemme 2 (p. 78).** For $G \le F$ and $F' \le F$, every $K$ refining $G$ and $F'$
refines $G \wedge F'$: the second half of the infimum property of 4.13.
**Lean:** `Depart5.Lemma2P78`, `Depart5.not_lemma2_p78`, `Depart5.lemma2_p78_of_infComm`,
`Depart5.InfComm` in `Grothendieck/Order/Folder156_4Rest.lean`. Status: *corrected*. Abandoned on the page. False in the
eight-figure model `TwoCells` (`not_lemma2_p78`): points $a < d < p, q$ and $a < d' < x$; figures
the closed parts $\emptyset$, $\{a\}$, $D = {\downarrow} d$, $A = {\downarrow} p$, $B = {\downarrow}
q$, $A \cup B$, $P_D = {\downarrow} d'$, $X = {\downarrow} x$; subdivisions $P_D \preccurlyeq D$ and
$X \preccurlyeq A, B, A \cup B$. It satisfies C 1–C 8 (`Depart5.TwoCells.contree`), its
multistrates are sup-prime (`Depart5.TwoCells.supPrime`), and $X$ refines $A$ and $B$ but not $A
\wedge B = D$. C 5 holds because every non-empty figure contains $a$. An earlier search (« no
counterexample among set models with at most six figures satisfying C 1–C 8 ») stopped too
early: adding a bottom point to a counterexample without C 5 keeps the other axioms and makes C 5
hold, so C 5 cannot be what makes the lemma true. Proved under `InfComm`, the NB in the margin of
p. 78 (for a fixed $P \preccurlyeq F$, the induced subdivision sends $A \wedge B$ to $A' \wedge
B'$): C 7₀ gives $\bar F \preccurlyeq F$ inducing $\bar G$, each stratum of $K$ lies under $\bar G$
and, by C 6 (b), under $\bar F'$, and `InfComm` identifies their infimum with the subdivision
induced on $G \wedge F'$. `InfComm` is a reading of the NB. Both transcriptions have « $F' \mapsto
G'$, sous-fig $F$ → sous-fig $G$, commute aux Sup quelc. et aux Inf quelconques ». In the letters of
Lemme 1 ($G \preccurlyeq F$ fixed, $G'$ induced on $F' \le F$) it says that induction commutes with
suprema (C 6 (c)) and infima: `InfComm`. In the letters of Lemme 2, beside which it stands
($G' = G \cap F'$), it says that $F' \mapsto G \wedge F'$ commutes with suprema, a distributivity
that `TwoCells` satisfies (it is sup-prime), so that reading does not repair the Lemme. The first
reading is kept: its Sup half repeats C 6 (c), and its Inf half would be trivial in the second.

**4.16 — Proposition (pp. 78–79).** For $X \in \mathcal{M}$ with $X \ll F$: a) some strate $Y$ of
$F$ has $X \ll Y$; b) among them there is a least one.
**Lean:** `Depart5.prop_p78_a` in `Grothendieck/Order/Folder156_4Axioms.lean`;
`Depart5.PropP78b`, `Depart5.not_prop_p78_b`, `Depart5.prop_p78_b_of_infComm` in `Grothendieck/Order/Folder156_4Rest.lean`.
Status: *corrected*. a) is proved under sup-primeness, by C 2 and C 6 (c): the subdivision is the
supremum of those induced on the strata, and $X$, irreducible, lies under one. The page uses the
commutation of induction with suprema instead. b) is false in `TwoCells` (`not_prop_p78_b`): $X$
refines the strata $A$ and $B$ of $A \cup B$ and no smaller one, so there is no least. b) holds
under `InfComm`, sup-primeness and well-foundedness (`WellFoundedLT`, the page's finite
dimension), by the page's argument: take $Y$ minimal, Lemme 2 gives $X \ll Y \wedge Y'$, a) a
stratum $Z$ of $Y \wedge Y'$ with $X \ll Z$, and minimality $Z = Y$.

**4.17 — Corollaire (p. 80).** If $F \ll G$, sending a strate of $F$ to the least strate of $G$ it
refines is defined and is an increasing map $\bar F \to \bar G$.
**Lean:** `Depart5.CorP80`, `Depart5.not_cor_p80`, `Depart5.cor_p80_of_propP78b`,
`Depart5.propP78b_of_corP80`, `Depart5.cor_p80_mono`, `Depart5.cor_p80_of_infComm` in `Grothendieck/Order/Folder156_4Rest.lean`.
Status: *corrected*. Equivalent to 4.16 b) (`cor_p80_of_propP78b`, `propP78b_of_corP80`), hence
false in `TwoCells` and true under the same hypotheses. The monotonicity (« trivial ») is the
page's (`cor_p80_mono`).

**4.18 — Corollaire (pp. 80–82).** If $G \le F$, every strate of $F$ refining $G$ is a strate of
$G$: $\bar F \cap \mathcal{M}_{\ll G} = \bar G$.
**Lean:** `Depart5.cor_p80_82` in `Grothendieck/Order/Folder156_4Rest.lean` (C 8 (0) is redundant: `Depart5.c8₀_of_c6a`).
The register follows the page's prose. The transcriptions differ on p. 80 (`review/transcriptions.md`):
ours « Corollaire de prop. p. 78 », $\tilde F$ the $X$ with $X \ll F$, « $G' \preccurlyeq G
\preccurlyeq F$ »; Book V « prop. page 76 », $\tilde F$ the $X$ with $X \le F$, « $G' \ll G
\preccurlyeq F$ », each sign over a struck $\le$. With ours the displayed inclusion is trivial;
with Book V's it is the prose.
Status: *proved*. From C 6 (b) applied to the subdivision $F \preccurlyeq F$ and the sub-figure
$G$, whose induced subdivision is $G$ itself, with $\preccurlyeq$ reflexive. Not the page's route
(inverse images and C 8 (0)), which needs Lemme 2 for a multistrate.

**4.19 — Corollaire (pp. 82–83).** If $F \ll G$ and $G \ll F$ then $F = G$.
**Lean:** `Depart5.raff_antisymm`, `Depart5.raff_trans`, `Depart5.remarque_p84_i` in
`Grothendieck/Order/Folder156_4Axioms.lean`. Status: *proved*. The page's proof: from
$F \le G' \preccurlyeq G \le F' \preccurlyeq F$, C 7₀ gives $F \le H \preccurlyeq F$, then
$F = H$, then the Lemme of p. 73. The step $F = H$ is drawn from C 6 (a) (`eq_of_le_sd`) where
the page invokes C 8 (a), which is stated for multistrates only. Book V, *Tame topology and
finite figures*, working version of 15 December 2026, chapter `05r_abstract_calculus`
(AI-produced, no human review), reaches the same no-cycle law from C 6 (a).

**4.30 — Cor. (p. 86).** For $F = \coprod F_i$, $\mathrm{Subdiv}(F) \simeq \prod_i \mathrm{Subdiv}(F_i)$.
**Lean:** `Depart5.subdivEquiv`, `Depart5.glue_cond`, `Depart5.isLeast_of_sd` in `Grothendieck/Order/Folder156_4Finish.lean`. Status:
*proved*: restriction by C 6 (a), gluing by C 8, mutually inverse by the uniqueness in C 6 (a); on
pairwise disjoint figures the condition of C 8 is empty, a subdivision of the empty figure being
empty (C 5).

**4.20 — Proposition (p. 88).** The multishadow of a figure (the shadows of its strata, a
shadow being the set of lieux refining a figure) is an admissible family of parts of
$\mathcal{L}$: a) every member has a non-empty open part; b) the intersection of two members is
the union of the members it contains.
**Lean:** `Depart5.IsLieu`, `Depart5.ombre`, `Depart5.multiombre`, `Depart5.PropP88`,
`Depart5.not_prop_p88`, `Depart5.Segment.axioms`, `Depart5.eq_axioms` in `Grothendieck/Order/Folder156_4Rest.lean` and
`Grothendieck/Order/Folder156_4Axioms.lean`. Status: *refuted*, under C 1–C 8 as written; the author
announces further axioms (« axiomes de disjonction et de support », p. 86), and p. 80 already
notes that C 5–C 7 are tautological for $\preccurlyeq$ the equality. The statement is the last
line of the folder, without proof. On the closed segment $a, b < c$
with $\preccurlyeq$ the equality (C 1–C 4 by `Segment.axioms`, C 5–C 8 by `eq_axioms`), the
shadow of ${\downarrow} c$ is the union of those of $\{a\}$ and $\{b\}$, members strictly inside
it, so a) fails. 156-6 p. 45 turns it into the axiom At 8.

## 4. Status table

| No. | Page | Label | Axioms | Lean | Status | Notes |
|---|---|---|---|---|---|---|
| 4.1 | 5–6 | Proposition | topological model, pp. 1–4 | — | not formalised | The topological model is not encoded; the page's induction stops. |
| 4.2 | 38 | Proposition | Fig 2 | `Depart3.prop_p38` | proved | The page's proof. Compatibility of figures read pairwise (Fig 4). |
| 4.3 | 41 | Proposition | Fig 1, Fig 4; Cont 7 for c) ⇒ a) | `Depart3.prop_p41_ab`, `Depart3.prop_p41_bc` | partial | a) ⇒ b) ⇒ c) proved. c) ⇒ a) (« à vérifier ») needs a covering axiom the page says is missing. `F ∪ F_X` read `F′ ∪ F_X`. |
| 4.4 | 44 | Corollaire | Cont 8 | — | not formalised | Rests on Cont 8 and open shadows; the page says (p. 42) « il manque quelque chose ». |
| 4.5 | 48 | Corollaire 3 | C 4 (corrected) | `Depart4.cor3_p48` | proved | Fourth start. `⇒` uses `Σ` reflexive, needed by the page's Cor. 2 but not stated. |
| 4.6 | 50 | Proposition | C 1, C 3, C 6 | `Depart4.prop_p50` | proved | The page's argument through `F′ ∩ Ḡ′`. |
| 4.7 | 51 | Corollaire | C 1–C 7 (fourth start) | `Depart4.not_cor_p51`, `Depart4.TwoCellsSets.contree` | refuted | Eight-figure model. The failing step is the unproved `F̄′ ∩ G̃ = Ḡ′`. |
| 4.8 | 56 | Proposition | C 1–C 3 | `Depart5.not_prop_p56_a`, `Depart5.prop_p56_a_of_supPrime`, `Depart5.prop_p56_b`, `Depart5.strates_injective` | corrected | a) fails under C 1–C 4 in `M₃` (`Depart5.DiamondM3`), where Cor. 1 of p. 54 fails too (`Depart5.not_cor1_p54`); a) holds under sup-primeness. b) from C 1. |
| 4.9 | 56–57 | Proposition | C 1–C 3 | `Depart5.not_prop_p56_57`, `Depart5.prop_p56_57_of_supPrime` | corrected | In `M₃` the sub-figure `c` of `a ∨ b` is no `F′ ∪ G′`. Under C 1, C 2 and sup-primeness the bijection holds (surjectivity and injectivity), by the page's argument. |
| 4.10 | 59–61 | Proposition | C 1–C 3, finite type | `Depart5.not_prop_p61`, `Depart5.prop_p61_of_supPrime`, `Depart5.le_iff_strates_subset` | corrected | False in `M₃`; true with sup-prime multistrates. |
| 4.11 | 61–63 | Proposition | C 1, C 2, sup-prime | `Depart5.not_lemma_p61`, `Depart5.lemma_p61_of_supPrime`, `Depart5.prop_p62`, `Depart5.prop_p62_bij` | corrected | False in `M₃`; Lemme and Proposition proved under sup-primeness. C 3 not needed (margin of p. 63, Book V). |
| 4.12 | 73 | Lemme | C 5 | `Depart5.lemma_p73`, `Depart5.not_cor_p74`, `Depart5.eq_axioms` | proved | From the uniqueness in C 6 (a) alone, not C 5. The Corollaire of p. 74 the page argues through does not follow from C 1–C 8, as the page says. |
| 4.13 | 76 | Proposition | C 6 | `Depart5.prop_p76`, `Depart5.not_propP76Inf`, `Depart5.prop_p76_inf_of_infComm` | corrected | Existence, maximality, strata proved. The infimum half is false (`TwoCells`), true under `InfComm` (NB of p. 78). |
| 4.14 | 77 | Lemme 1 | C 6 (b) | `Depart5.lemma1_p77` | proved | Transitivity of the induction proved by the uniqueness in C 6 (a). |
| 4.15 | 78 | Lemme 2 | C 6, C 7₀ | `Depart5.not_lemma2_p78`, `Depart5.TwoCells.contree`, `Depart5.lemma2_p78_of_infComm` | corrected | Abandoned on the page. False in an eight-figure model of C 1–C 8 with sup-prime multistrates; true under `InfComm`. |
| 4.16 | 78–79 | Proposition | C 6 (c), finite dimension | `Depart5.prop_p78_a`, `Depart5.not_prop_p78_b`, `Depart5.prop_p78_b_of_infComm` | corrected | a) under sup-primeness. b) false (`TwoCells`); true under `InfComm`, sup-primeness, well-foundedness. |
| 4.17 | 80 | Corollaire | as above | `Depart5.not_cor_p80`, `Depart5.cor_p80_of_infComm`, `Depart5.cor_p80_mono` | corrected | Equivalent to 4.16 b). |
| 4.18 | 80–82 | Corollaire | C 6 (b) | `Depart5.cor_p80_82` | proved | C 6 (b) for `F ≼ F`; not the page's route. C 8 (0) follows from C 6 (a) (`Depart5.c8₀_of_c6a`). |
| 4.19 | 82–83 | Corollaire | C 7₀, C 8 | `Depart5.raff_antisymm`, `Depart5.raff_trans`, `Depart5.remarque_p84_i` | proved | The page's proof, with `F ≤ H ≼ F ⇒ F = H` from C 6 (a) instead of C 8 (a). |
| 4.20 | 88 | Proposition | fifth start | `Depart5.PropP88`, `Depart5.not_prop_p88` | refuted | False under C 1–C 8 as written (closed segment `a, b < c`, `≼` the equality: a) fails); the author announces further axioms (p. 86). 156-6 p. 45 turns it into axiom At 8. |
| 4.21 | 47 | Cor. 2 | C 4 (corrected), fourth start | `Depart4.Swap.not_cor2_p47`, `Depart4.raff_refl`, `Depart4.raff_trans` | refuted | False as stated (Σ has no property; model `Swap`, C 1–C 7). With Σ reflexive and transitive, ≪ is a preorder; antisymmetry not settled. |
| 4.22 | 54 | Corollaire 1 | C 1, C 2 | `Depart5.not_cor1_p54`, `Depart5.cor1_p54_of_supPrime`, `Depart5.strates_injective` | corrected | Suprema to unions fails in `M₃`; true under sup-primeness. Injectivity from C 2. |
| 4.23 | 54 | Corollaire 2 | C 1, C 2 | `Depart5.Cor2P54`, `Depart5.not_cor2_p54`, `Depart5.cor2_p54_of_supPrime` | corrected | a) fails in `M₃` (`{a} ∪ {b}` is no `F̄`); true under sup-primeness. b) always. |
| 4.24 | 62 | Corollaire 1 | C 1, C 2, sup-prime | `Depart5.prop_p62`, `Depart5.not_cor1_p62`, `Depart5.cor1_p62_two` | corrected | Equal or disjoint proved. `F = F₀ ⊔ F₁` false for three components; true when they are the only two. |
| 4.25 | 64 | Corollaires 1–3 | C 1–C 4, sup-prime | `Depart5.cor1_p64`, `Depart5.eq_of_compFamily`, `Depart5.cor2_p64`, `Depart5.cor3_p64` | proved | Decomposition along the components of `𝓜`; finite type read as finitely many strata. |
| 4.26 | 65 | Lemme | C 2, sup-prime | `Depart5.lemme_p65` | proved | Finite type read as finitely many strata. |
| 4.27 | 70 | Corollaire | C 5 | `Depart5.cor_p70`, `Depart5.cor_p70_sousContree`, `Depart5.not_cor_p70_sousContree` | corrected | Closed for `≤`, `≼` proved; « sous-contrée » (stable under suprema) false in `M₃`, true under C 2, C 3, sup-primeness. |
| 4.28 | 73 | Corollaire | C 7₀ | `Depart5.raff_trans` | proved | As on the page. |
| 4.29 | 74 | Corollaire | C 1–C 8 | `Depart5.not_cor_p74`, `Depart5.eq_axioms` | refuted | Does not follow from the axioms, in the page's own model, as the page says. |
| 4.30 | 86 | Cor. | C 5, C 6 (a), C 8 | `Depart5.subdivEquiv` | proved | `Subdiv(∐ Fᵢ) ≃ ∏ Subdiv(Fᵢ)`. |
| 4.31 | 24 | Cor. | second start | — | not formalised | Shadows of the second start not encoded. |
| 4.32 | 26 | Corollaire | Cont 2 (second start) | — | not formalised | Open strata cover the support only for finite figures (errata, hand check). |
| 4.33 | 29 | Cor. | second start | — | not formalised | Configurations not encoded. |
| 4.34 | 33 | Cor. | Fig 3 | — | not formalised | Partly illegible. |
| 4.35 | 34 | Corollaire | Cont 2, 3, 5 | — | not formalised | Third start; the fifth start's analogue (4.10) needs sup-primeness. |
| 4.36 | 37 | Proposition | Cont (third start) | — | not formalised | Sous-contrée; axioms Cont not encoded as a structure. |
| 4.37 | 39 | Cor. | third start | — | not formalised | Disjointness not encoded in the third start. |
| 4.38 | 41 | Cor. 1 | third start | — | not formalised | Lieux and open shadows not encoded. |
| 4.39 | 43 | Cor | third start | — | not formalised | Open shadows not encoded. |
| 4.40 | 47 | Cor. 1 | C 4 (corrected) | `Depart4.cor1_p47` | proved | The first clause of the corrected C 4. |
| 4.41 | 49 | Cor | C 5, C 7 | `Depart4.cor_p49`, `Depart4.cor_p49_sd` | partial | Disjointness and `F' ∪ G' ≪ F ∪ G` proved; `F' ∪ G'` itself a subdivision rests on C 4 as first written, not derived. |
| 4.42 | 50 | Cor | C 3, C 6, C 7 | `Depart4.cor_p50` | proved | From the uniqueness in C 7. |
| 4.43 | 53 | Corollaire | C 1 | `Depart5.cor_p53` | proved | Least figure, the supremum of `∅`. |
| 4.44 | 58 | Cor (margin) | C 3 | `Depart5.cor_p58_compat` | proved | Compatible iff strata pairwise compatible. |
| 4.45 | 58 | Cor | C 3 | `Depart5.cor2_p58`, `Depart5.cor2_p58_family`, `Depart5.Ex445.not_cor2_p58` | corrected | « If » false under C 1–C 3 (`Ex445`); true under sup-primeness, for two figures and for a family. |

## 5. Divergences and doubts

1. **False** (4.8 a), p. 56, and Corollaire 1, p. 54). Under C 1–C 4 the strata do not turn
   suprema into unions, and not every closed part of $\bar F$ comes from a sub-figure
   (`Depart5.not_cor1_p54`, `Depart5.not_prop_p56_a`, diamond $M_3$). The reading's sup-primeness
   repairs both (`Depart5.cor1_p54_of_supPrime`, `Depart5.prop_p56_a_of_supPrime`).
2. **False** (4.9, pp. 56–57; 4.23, p. 54). The decomposition of sub-figures of $F \cup G$ fails
   in $M_3$ (`Depart5.not_prop_p56_57`), and so does Corollaire 2 a) of p. 54
   (`Depart5.not_cor2_p54`); both hold under sup-primeness (`Depart5.prop_p56_57_of_supPrime`,
   `Depart5.cor2_p54_of_supPrime`).
3. **Gap** (4.12, p. 73). The page's route goes through the Corollaire of p. 74, which does not
   follow from the axioms (`Depart5.not_cor_p74`); the Lemma itself holds by another route
   (`Depart5.lemma_p73`).
4. **Gap** (4.19, pp. 82–83). The page invokes C 8 (a), stated for multistrates only, for an
   arbitrary figure; closed by C 6 (a) (`Depart5.eq_of_le_sd`).
5. **Gap** (4.5, p. 48). The reflexivity of $\Sigma$ is used but not stated (`Depart4.cor3_p48`
   takes it as a hypothesis).
6. **False** (4.7, p. 51; 4.13, p. 76; 4.15, p. 78; 4.16 b), pp. 78–79; 4.17, p. 80). The
   infimum property of the induced refinement does not follow from the axioms, C 5 included: the
   eight-figure model satisfies C 1–C 8 (`Depart5.TwoCells.contree`, sup-prime) and C 1–C 7 of
   the fourth start (`Depart4.TwoCellsSets.contree`) and refutes all five (`Depart4.not_cor_p51`,
   `Depart5.not_propP76Inf`, `Depart5.not_lemma2_p78`, `Depart5.not_prop_p78_b`,
   `Depart5.not_cor_p80`). The earlier finite search had stopped at six figures; a
   counterexample without C 5 becomes one with C 5 by adding a bottom point. The NB in the margin
   of p. 78 (`Depart5.InfComm`) is what the plan needs: under it 4.13, 4.15, 4.16 b), 4.17 hold
   (`Depart5.prop_p76_inf_of_infComm`, `Depart5.lemma2_p78_of_infComm`,
   `Depart5.prop_p78_b_of_infComm`, `Depart5.cor_p80_of_infComm`).
7. **False** (presumption of p. 68). The saturated parts need not form a Boolean algebra
   (`hexagon_not_distrib`).
8. **False** (4.20, p. 88), under C 1–C 8 as written. The multishadow need not be admissible
   (`Depart5.not_prop_p88`); the folder stops on the statement, the author having announced
   further axioms of disjunction and support (p. 86), and 156-6 makes it an axiom.
9. **Misprint** (4.3, p. 41). Both transcriptions write $F \cup F_X$ where $F' \cup F_X$ is meant
   (`Depart3.prop_p41_ab`). Checked by hand.
10. **False** (4.10, 4.11, pp. 59–62). Without sup-primeness both fail in $M_3$
    (`Depart5.not_prop_p61`, `Depart5.not_lemma_p61`); with it they hold
    (`Depart5.prop_p61_of_supPrime`, `Depart5.lemma_p61_of_supPrime`).
11. **Gap** (4.3, p. 41). c) ⇒ a) (« à vérifier ») needs that the open shadows of the elements
    of $F'$ cover $\mathcal{L}_{F'}$, which no axiom Cont 1–Cont 8 states; not formalised. Nor is
    the Remarque (ii), (iii) of pp. 84–85. The Proposition of pp. 62–63 (4.11) is now proved
    under sup-primeness (`Depart5.prop_p62`).
