# Chapter VIII — Analysis situs, fourth mouture: magasins (folder 156-8)

*Analysis situs (quatrième mouture)*, chapter VIII, handwritten notes of 26 June – 4 July 1986,
folder 156-8 (126 pages). Lean: `Grothendieck/Order/Folder156_8.lean` (the axioms Mag 1–Mag 4,
pp. 7–10, and the supports of pp. 89–102), `Grothendieck/Order/Folder156_8Magasin.lean` (p. 30
and the magasin of an ordered set, pp. 89–101), `Grothendieck/Order/Folder156_8Figures.lean`
(figures, refinements, indexed figures, morphisms and faithful magasins, pp. 8–39),
`Grothendieck/Order/Folder156_8Prefigures.lean` (préfigures, components and supports, pp. 96–125),
`Grothendieck/Order/Folder156_8Supports.lean` (indexed families, support functions, interior
supports, pp. 45–88), `Grothendieck/Order/Folder156_8Data.lean` (the data of a préfigure,
pp. 118–124), `Grothendieck/Order/Folder156_8Completions.lean` (the closed support of p. 117),
`Grothendieck/Order/Folder156_8Finish.lean` (8.31, 8.32),
`Grothendieck/Order/Folder156_8Answers.lean` (Proposition 2 of p. 9 as Book V reads it, the
Corollaire 2 of p. 13, the remark of p. 38).
[Back to the register](README.md).

## 1. What the chapter does

The fourth mouture keeps only the *pieces* and three relations between two pieces: one is a face
of the other ($\le$), one is lodged inside the other (interior incidence $\mathring{\ll}$, or the
refinement $\ll$), their interiors do not meet ($\mathbin{\vert\circ\vert}$). A *magasin* is the
set of pieces with these relations under Mag 1–Mag 4 (p. 7); an *atelier* is the set of
*figures*, finite pairwise compatible sets of pieces closed under faces. Page 30 tells the
history of the four moutures and takes interior incidence as primitive (Mag 1′–Mag 4′). The
*support* of a set of pieces is what is disjoint from everything disjoint from it, a double
negation; a *support function* realises pieces as parts of a set. The last third is a test bench:
the magasin of an ordered set $L$ (points $P_x$ and intervals $S_{a,b}$), where everything is
computed — figures are flags of flags, supports are unions of intervals — down to a classification
of the vertices of a *préfigure* in five kinds. The folder stops in the middle of a formula,
taken up in chapter IX.

Mathlib has orders, `Set.Icc`, `Set.Ioo`, `IsChain`, `DenselyOrdered` and polarities, nothing on
magasins. The setting chosen: a `Prop`-structure `IsMagasin le ref dis` on three relations, with
Mag 1–Mag 4 as fields (p. 7), and `IsMagasin' le intLe dis` for Mag 1′–Mag 4′ (p. 30); the
magasin of an ordered set is `Cell L = L ⊕ {(a, b) // a < b}` with the relations of pp. 89–91
given by explicit formulas. A figure is a part `F : Set M` with `IsFigure le dis F`; a refinement
of figures is `FigRef ref G F`, and morphisms of magasins are a `Prop`-structure `IsMorphism` on
a map. Finite models (`TwoSegments`, `SubSegment`, `Can`, `Anti`,
`ThreeLines`) carry the counterexamples.

## 2. Setting and notation

| His term | Current name | Lean |
|---|---|---|
| magasin, Mag 1–Mag 4 (p. 7) | — | `IsMagasin` |
| incidence intérieure $X \mathring{\ll} Y$ | interior incidence | `IntLe` |
| compatible $X \lessgtr Y$ | — | `Compat` |
| Mag 1′–Mag 4′ (p. 30), $\mathring{\ll}$ primitive | — | `IsMagasin'` |
| figure (p. 8) | subcomplex: closed under faces, pairwise compatible | `IsFigure` |
| $F \lessgtr G$, $G \ll F$ for figures (p. 8) | — | `FigCompat`, `FigRef` |
| $X \parallel Y$, $F \parallel G$ (pp. 7, 11) | — | `Par`, `FigPar` |
| $G \vert F'$, $G_{F'}$, $\mathrm{Inf}^{\ll}(F', G)$ (p. 11) | restriction of a refinement | `restr` |
| $\mathrm{Raff}(F)$ (p. 12) | the refinements of $F$ | `Raff` |
| figure indexed by $I$ (p. 33) | — | `IsIndexedFigure` |
| morphism of magasins, a)–d) (pp. 35–36) | — | `IsMorphism` |
| the relation (*) of p. 39 | no common interior minorant | `disOf` |
| lieu (pp. 14, 31) | minimal element for $\ll$ | `IsLieu` |
| Mag L 1, Mag L 2 (pp. 14–15) | divisible, strictly divisible | `MagL1`, `MagL2` |
| fidèle (p. 93) | faithful | `IsFidele` |
| the magasin of an ordered set $L$ (p. 89): $P_x$, $S_{a,b}$ | cells of $L$ | `Cell`, `pt`, `iv` |
| $\le$, $\mathring{\ll}$, $\ll$, $\mathbin{\vert\circ\vert}$ on cells (pp. 89–91) | — | `cle`, `cintLe`, `cref`, `dis` |
| $\vert X \vert$, $\vert X \vert^\circ$ (pp. 89–90) | closed / open interval | `cellSet`, `cellInt` |
| divisible (p. 89) | densely ordered | `Divisible` |
| $\delta X$, $\delta F$, interstitiel (pp. 95–96) | vertices; cells between consecutive vertices | `verts`, `deltaF`, `Interstitial` |
| figure canonique $F_T$ of a flag $T$ (p. 97) | — | `canonFig`, `FlagLt` |
| $\mathrm{cosupp}^\circ$, $\mathrm{supp}^\circ$ | polar, double polar | `cosupp`, `supp` |
| $\tilde X$, $\mathrm{Omb}(X)$, $\mathrm{Omb}^\circ(X)$ (pp. 91, 99) | faces; cells inside $\vert X \vert$ | `tilde`, `ombSet`, `ombInt` |
| hypothèse H (p. 99) | no isolated end | `HypH` |
| préfigure, « profigure » (pp. 102–112) | set of mutually compatible cells | `IsPrefig` |
| connexe (p. 107) | connected by incidence paths | `IsConn` |
| ordre de position $X <_{\mathrm{pos}} Y$, $\Phi <_{\mathrm{pos}} \Psi$, $\Phi <^1 \Psi$ (pp. 105–107) | — | `posLt`, `PosLtSet`, `Lt1` |
| $F_D \smallsetminus \alpha$ (p. 108) | — | `prefigConn`, `bord` |
| $F_\mathcal{T}$ for a flag of flags $\mathcal{T}$ (p. 98) | — | `figOf`, `IsFlagOfFlags` |
| sommet redondant, irredondante (pp. 115–116) | — | `IsRedundantVertex`, `Irredundant` |
| $\mathrm{Omb}^\circ \Phi$ (p. 116) | union of the $\mathrm{Omb}^\circ X$ | `ombIntSet` |

## 3. Results, in the order of the pages

*Unlabelled, p. 7 (not in the count).* The axioms Mag 1–Mag 4; $\mathring{\ll}$ is reflexive and
$X \ll Y$ gives a face $Y' \le Y$ with $X \mathring{\ll} Y'$.
**Lean:** `IsMagasin`, `intLe_refl`, `exists_intLe` in `Grothendieck/Order/Folder156_8.lean`.

*Unlabelled, p. 8 (not in the count).* Figures; compatibility, refinement and parallelism of
figures; for two figures, $F \lessgtr G$ iff $F \cup G$ is a figure.
**Lean:** `IsFigure`, `FigCompat`, `FigRef`, `Par`, `FigPar`, `figCompat_iff_isFigure_union` in
`Grothendieck/Order/Folder156_8Figures.lean`.

**8.1 — Proposition 1₀ (p. 9).** Compatibility is reflexive, symmetric and passes to faces.
**Lean:** `compat_refl`, `compat_symm`, `compat_mono` in `Grothendieck/Order/Folder156_8.lean`.
Status: *proved*. The page's proof (Mag 3, Mag 4).

**8.2 — Proposition 2 (p. 9, margin).** For $X \lessgtr Y$, $X \mathbin{\vert\circ\vert} Y \iff X
\neq Y$ (Book V's reading; ours: for $X \neq Y$, $X \mathbin{\vert\circ\vert} Y \iff X \lessgtr Y$).
**Lean:** `prop2_p9` in `Grothendieck/Order/Folder156_8Answers.lean`; `dis_of_compat`, `twoSegments_isMagasin`,
`twoSegments_not_compat` in `Grothendieck/Order/Folder156_8.lean`. Status: *proved*, as Book V
reads it. The two transcriptions disagree (our « $X \neq Y$ » is uncertain); the margin's own
proof (« ⇒ par Mag 3 a) », antireflexivity; « Inv. », `dis_of_compat`) fits only Book V's
reading, which is therefore formalised, by rule 2 of #203. Our reading is false: the converse
$X \mathbin{\vert\circ\vert} Y \Rightarrow X \lessgtr Y$ fails on two segments of the plane, the
end of one inside the other (`twoSegments_not_compat`).

**8.3 — Corollaire 1 (p. 9).** If $X \lessgtr Y$ and $Z \mathring{\ll} X$, then $Z \ll Y \iff X
\le Y$.
**Lean:** `le_of_compat_of_intLe`, `ref_iff_of_compat_of_intLe` in
`Grothendieck/Order/Folder156_8.lean`. Status: *proved*. The right-hand side is read $X \le Y$
(the overwritten sign, now read $\le$ in both transcriptions); with $X \ll Y$ the two forms agree
by Corollaire 3. The page's proof (Mag 2, Proposition 1₀, Proposition 2, Mag 3).

**8.4 — Corollaire 2 (p. 9).** If $Z \mathring{\ll} X$, $Z \mathring{\ll} Y$ and $X \lessgtr Y$,
then $X = Y$.
**Lean:** `eq_of_compat_of_intLe` in `Grothendieck/Order/Folder156_8.lean`. Status: *proved*.

**8.5 — Corollaire 3 (p. 10).** If $X \lessgtr Y$ then $X \ll Y \iff X \le Y$.
**Lean:** `ref_iff_le_of_compat`, `twoSegments_cor3_as_transcribed` in
`Grothendieck/Order/Folder156_8.lean`. Status: *proved*. Read with $\ll$ (Corollaire 1 with
$Z = X$). With $\mathring{\ll}$, a reading the ink does not exclude, it fails as soon as $X < Y$.

**8.6 — Proposition 3 (p. 10).** $\mathring{\ll}$ is transitive.
**Lean:** `intLe_trans`, `intLe_of_ref_of_ref`, `subSegment_isMagasin`, `subSegment_nb` in
`Grothendieck/Order/Folder156_8.lean`. Status: *proved*. The page's proof (Mag 2, Mag 4, Mag 3).
The NB ($X \ll Y \ll Z$ and $X \mathring{\ll} Z$ give $Y \mathring{\ll} Z$) is
`intLe_of_ref_of_ref`; the drawing of p. 10 shows that $X \mathring{\ll} Y$ need not follow.

*Unlabelled, p. 10 (not in the count).* Proposition $2_F$: between compatible figures, $F \ll
G$ iff $F \subset G$ (only $G$ closed is needed).
**Lean:** `figRef_iff_subset_of_figCompat` in `Grothendieck/Order/Folder156_8Figures.lean`.

*Unlabelled, p. 11 (not in the count).* Proposition 2 b): $G$ is compatible with $\bigcup F_i$ iff
it is with each $F_i$; for closed parts, $F \parallel G$ iff $F \lessgtr G$ and $F \cap G =
\emptyset$. Proposition 1 of the same page (formal properties of $\mathrm{Fig}(\mathcal{M})$) is
not formalised: it is mostly illegible.
**Lean:** `figCompat_iUnion_iff`, `figPar_iff` in `Grothendieck/Order/Folder156_8Figures.lean`.

**8.7 — Proposition 3 (second) (p. 11).** Let $F$ be a figure, $G \ll F$ a refinement and $F'
\subset F$ a sub-figure. The restriction $G \vert F'$, the elements of $G$ that refine some
element of $F'$, is a figure refining $F'$, the largest part of $G$ that does, and it is the
infimum of $F'$ and $G$ for $\ll$; $F' \mapsto G \vert F'$ is increasing and commutes with
unions and intersections. Corollaire 1 (p. 12): when $G \subset F$, $G \vert F' = G \cap F'$.
**Lean:** `restr`, `isFigure_restr`, `figRef_restr`, `subset_restr`, `figRef_restr_of_figRef`,
`figRef_antisymm`, `restr_mono`, `restr_iUnion`, `restr_iInter`, `restr_of_subset` in
`Grothendieck/Order/Folder156_8Figures.lean`. Status: *proved*. Stronger than the reading: `figRef_restr_of_figRef` shows
that $G \vert F'$ lies above every figure $H$ with $H \ll F'$ and $H \ll G$, among all figures,
and `figRef_antisymm` makes $\ll$ an order on figures, so the page's name
$\mathrm{Inf}^{\ll}(F', G)$ is literally an infimum. The commutation with intersections is stated
for non-empty families of sub-figures of $F$ (for the empty family the infimum is $F$, not
$\bigcap \emptyset$); with unions it holds for any family and any $G$. The hypothesis $F
\lessgtr G$ of the page (« Soient $F, G$, $F \lessgtr G$ », not struck) is dropped, being not used. The page gives no proof; the reading's footnote is
completed: closedness because a face of a refinement of $X$ still refines $X$; the infimum
property and the commutation with intersections by Mag 2 and the uniqueness of the element in
which a piece is interior (Corollaire 2 of p. 9, with Proposition 3 of p. 10). For the
intersections the reading invokes $G \ll F$; only that uniqueness is needed. Corollaire 1
follows from Corollaire 3 of p. 10.

**8.8 — Proposition 4 (p. 12).** If a figure $F$ is the union of sub-figures $F_i$, the
restrictions $\mathrm{Raff}(F) \to \prod \mathrm{Raff}(F_i) \rightrightarrows \prod
\mathrm{Raff}(F_i \cap F_j)$ form an exact diagram: a refinement of $F$ is determined by its
restrictions to the $F_i$, and refinements $G_i \ll F_i$ that agree on the $F_i \cap F_j$ glue to
a refinement $G = \bigcup G_i$ of $F$ with $G \vert F_i = G_i$. Corollaire 1:
$\mathrm{Raff}(F)$ is the limit of the $\mathrm{Raff}(\tilde X)$, $X \in F$, $\tilde X$ the
faces of $X$.
**Lean:** `Raff`, `restr_mem_raff`, `eq_of_restr_eq`, `raff_glue`, `raff_eq_of_restr_tilde`,
`raff_glue_tilde` in `Grothendieck/Order/Folder156_8Figures.lean`. Status: *proved* (was *suspect*). Injectivity
(`eq_of_restr_eq`) needs no axiom. Gluing (`raff_glue`) needs only Mag 1–Mag 4, with each $F_i$
closed and $\bigcup F_i$ a figure. The page gives no proof. Ours: a refinement is the union of
its restrictions, whence injectivity. For gluing, the only point is that $\bigcup G_i$ is a
figure. Take faces $Y_1 \in G_i$, $Y_2 \in G_j$, interior (Mag 2) to $X_1 \in F_i$, $X_2 \in
F_j$. If $X_1 \neq X_2$, they are distinct compatible elements of $F$, hence interiorly
disjoint (Proposition 2), and Mag 3 separates $Y_1$, $Y_2$. If $X_1 = X_2 \in F_i \cap F_j$, the
agreement on $F_i \cap F_j$ puts $Y_2$ in $G_i$, a figure. Then $G \vert F_i = G_i$ by the same
uniqueness. Corollaire 1 is Proposition 4 for the cover $F = \bigcup_{X \in F} \tilde X$, the
agreement on $\tilde X \cap \tilde Y$ coming from $G_W = G_X \vert \tilde W$. The further axiom
that p. 19 asks for concerns ateliers, families of figures stable only under finite unions,
not $\mathrm{Fig}(\mathcal{M})$.

**8.9 — Proposition 5 (p. 12).** Let $F \lessgtr G$ be figures, $L = F \cap G$, $F' \ll F$ and
$G' \ll G$ refinements, and $F'_L$, $G'_L$ their restrictions to $L$. a) $F' \lessgtr G'$ iff
$F'_L \lessgtr G'_L$; b) $F' \parallel G'$ iff $F'_L \parallel G'_L$. Corollary: if $F'_L =
\emptyset$, then $F' \parallel G'$ for every $G'$; for $L = \emptyset$, i.e. $F \parallel G$,
refinements of $F$ and $G$ are parallel.
**Lean:** `figCompat_iff_restr`, `figPar_iff_restr`, `figPar_of_restr_eq_empty`, `figPar_raff` in
`Grothendieck/Order/Folder156_8Figures.lean`. Status: *proved* (was *gap*). The page gives no proof. The corollary is stated
for every refinement $G' \ll G$, which contains the page's « $G' \le G$ »; `figPar_raff` needs
only $F$, $G$, $F'$, $G'$ closed. Ours: a) by the case split of 8.8 inside the figure $F \cup
G$ — if the elements in which two faces are interior are distinct, Proposition 2 and Mag 3
conclude; if they are equal, they lie in $L$ and the hypothesis on $F'_L$, $G'_L$ concludes. b)
is a) plus disjointness, again by Corollaire 2 of p. 9. For $L = \emptyset$ the reading's
footnote works as written (Mag 2, then Mag 3).

**8.31 — Corollaire 2 (p. 13).** For $G \ll F = \bigcup F_i$: $G \le F$ iff $G \vert F_i \le F_i$
for all $i$; for $G, G' \ll F$, $G \lessgtr G'$ iff $G_{F_i} \lessgtr G'_{F_i}$ for all $i$, « idem
pour $\parallel$, $\le$, $\ll$ ».
**Lean:** `cor2_p13` in `Grothendieck/Order/Folder156_8Answers.lean`; `cor2_p13_compat`,
`cor2_p13_par`, `cor2_p13_le`, `cor2_p13_ref` in `Grothendieck/Order/Folder156_8Finish.lean`. Status: *proved*, under Mag 1–Mag 4 ($F$ a
figure, closed $F_i$). The first assertion by Corollaire 3 of p. 10 and `eq_iUnion_restr`. The
tests on the $G_{F_i}$, which the page states without proof: for faces interior to two distinct
elements of $F$, Mag 3 and Proposition 2 give disjointness (the case split of 8.8); otherwise both
lie over one $F_i$. For $\ll$, the element of $F$ in which a face is interior is unique (Cor. 2
of p. 9). The margin: « devrait venir après prop. 3 ».

*Scholies (pp. 15, 17, 20; not in the count).* *Unlabelled, pp. 14–29 and 61 (not in the
count).* The section on lieux, M-ateliers and polyidéal magasins carries labelled statements left
out of the count: the Propositions–Scholies of pp. 15, 16 and 17, the « Prop. » of p. 22, the
« Prop. » of p. 26 (four equivalent conditions for $\mathrm{Figpol}$), and the « Définition-prop. »
of p. 61 (sub-magasins). Reason: they belong to an earlier axiomatics (At M, Figpol,
$\mathbin{\vert\circ\vert}$ defined from the lieux) that the fourth mouture replaces on p. 30 by
Mag 1′–Mag 4′; the Proposition–Scholie of p. 15 is moreover false as stated (errata, 156-8 p. 15,
checked by hand). Not formalised.

*Unlabelled, p. 30 (not in the count).* The axioms Mag 1′–Mag 4′ with interior incidence as
primitive. **Lean:** `IsMagasin'` in `Grothendieck/Order/Folder156_8Magasin.lean`.

*Unlabelled, p. 33 (not in the count).* The trivial magasins: an ordered set with $\ll$ equal
to $\le$ and $\mathbin{\vert\circ\vert}$ equal to $\neq$ is a magasin (Mag 1–Mag 4, and Mag
1′–Mag 4′ with $\mathring{\ll}$ the equality); there $X \mathring{\ll} Y$ iff $X = Y$, any two
elements are compatible, and $X \parallel Y$ iff they have no common lower bound.
**Lean:** `trivial_isMagasin`, `trivial_isMagasin'`, `trivial_intLe_iff`, `trivial_compat`,
`trivial_par_iff` in `Grothendieck/Order/Folder156_8Figures.lean`.

**8.10 — Proposition (pp. 33–35).** For an ordered set $I$, a map $\varphi : I \to \mathcal{M}$,
$X_i = \varphi(i)$, is an indexed figure (its image is a figure and $\varphi$ is an isomorphism
of ordered sets onto it, p. 33) iff a) $\varphi$ is increasing and injective, b) $\varphi$ maps
$I_{\le i}$ bijectively onto the faces of $X_i$, c) $i \neq j$ implies $X_i
\mathbin{\vert\circ\vert} X_j$.
**Lean:** `IsIndexedFigure`, `isIndexedFigure_iff` in `Grothendieck/Order/Folder156_8Figures.lean`. Status: *proved*. Both
directions, under Mag 1–Mag 4 with $I$ partially ordered. His proof (p. 35) is followed: b)
gives closedness, a), b), c) give compatibility, and the isomorphism onto the image follows the
reading's footnote. The necessity of c) uses Proposition 2 (Mag 4).

**8.11 — Corollaires 1–6 (pp. 36–37).** A morphism of magasins $\varphi : \mathcal{M} \to
\mathcal{M}'$ (pp. 35–36) preserves a) $\le$, b) $\mathring{\ll}$, c) $\mathbin{\vert\circ\vert}$,
and d) maps the faces of $X$ bijectively onto those of $\varphi X$; a) and b) give that it
preserves $\ll$. Under a), c), d): (1) the image of a figure is a figure, on which $\varphi$ is
injective and an isomorphism of ordered sets; (2) $\varphi$ preserves $\lessgtr$ and
$\parallel$; (3) on a figure it reflects $\le$ and $\parallel$; (4) for compatible figures
$F$, $G$, $\varphi F \lessgtr \varphi G$ and $\varphi$ commutes with $F \cup G$ and $F \cap G$.
With b) as well: (5) $\varphi$ preserves refinements of figures, and if $X$ is interior to $Y
\in G$, then $\varphi Y$ is the only element of $\varphi(G)$ to which $\varphi X$ is interior;
(6) $\varphi(G \vert F') = \varphi G \vert \varphi F'$. NB (p. 35): if $\mathcal{M}$ is trivial,
c) makes $\varphi$ injective.
**Lean:** `IsMorphism`, `morphism_map_ref`, `morphism_cor1`, `morphism_cor2_compat`,
`morphism_cor2_par`, `morphism_cor3`, `morphism_cor4`, `morphism_cor5`, `morphism_cor6`,
`injective_of_trivial` in `Grothendieck/Order/Folder156_8Figures.lean`. Status: *proved*. Corollaires 1–4 take a), c), d) as
separate hypotheses, as the page says; Corollaire 2 needs no axiom at all (not even Mag 1–Mag
4). Corollaires 5 and 6 are our readings (divergence 11): the horizontal arrows of the square
of Corollaire 5 are read as « the element of $\tilde G$ in which $X$ is interior » (Mag 2), and
« compatibility with the induced refinement » in Corollaire 6 as the formula above, for $G \ll
F$ and a closed $F' \subset F$. His argument for Corollaire 1 is followed (injectivity on $F$
from c), closedness and compatibility from d)), written out directly instead of through the
Proposition with $I = F$. Corollaire 2 is direct from a), c), d), not through the figure
$\tilde X \cup \tilde Y$. Corollaire 3 is his argument (reflection by Corollaire 1), plus the
irreflexivity of $\mathbin{\vert\circ\vert}$ in $\mathcal{M}'$ for $\parallel$. Corollaire 4 is
his proof (Corollaire 1 applied to $F \cup G$). Corollaires 5 and 6 use b) and Corollaire 2 of
p. 9 in $\mathcal{M}'$. The margin of p. 37 on the converse of c) is not formalised.

*Unlabelled, p. 38 (not in the count).* Interiorly disjoint pieces have no common interior
minorant. The remark that two distinct lieux need not be disjoint: in the magasin of a divisible
ordered set that is not totally ordered, Mag L 1 holds, the lieux are the points, and two
incomparable points are distinct lieux that are not interiorly disjoint.
**Lean:** `not_exists_intLe_of_dis` in `Grothendieck/Order/Folder156_8Figures.lean`;
`lieux_not_dis` in `Grothendieck/Order/Folder156_8Answers.lean`.

**8.12 — Proposition (p. 39).** Define $X \mathbin{\vert\circ\vert} Y$ as « $X$ and $Y$ have no
common interior minorant » (relation (*)). Then $(\mathcal{M}, \le, \mathring{\ll})$ with this
relation satisfies Mag 1′–Mag 4′ iff it satisfies Mag 1′ ($\le$ and $\mathring{\ll}$ are orders)
and Mag 2′; these magasins are faithful, and in a faithful magasin $\mathbin{\vert\circ\vert}$ is
the relation (*).
**Lean:** `disOf`, `isMagasin'_disOf_iff`, `isFidele_disOf`, `dis_iff_disOf` in `Grothendieck/Order/Folder156_8Figures.lean`.
Status: *proved*. Stated with `IsMagasin'` (Mag 1′–Mag 4′ of p. 30), $\le$ and $\mathring{\ll}$
primitive. His remark is followed: Mag 3′ comes from the transitivity of $\mathring{\ll}$, and
Mag 4′ from Mag 2′ a), as in the line that our transcription strikes and Book V keeps.

**8.13 — Proposition (pp. 45–50).** For a family $(X_i)_{i \in I}$ of parts of a set, indexed by
an ordered set, with $i \le j \Rightarrow X_i \subset X_j$, four equivalent forms of « an indexed
figure of sets »: (i) every point has a least index; (ii), (iii) (with 1′)–3′)), (iv) = (i) and
γ).
**Lean:** `famBd`, `famInt`, `famSupp`, `famIdx`, `mem_famInt_iff`, `FamCondI`, `FamCondII`,
`FamCondIII`, `FamCondIV`, `FamAlpha`, `FamBeta`, `FamGamma`, `famCondI_iff_condII`,
`famCondI_iff_condIII`, `famCondI_iff_condIV`, `monotone_of_condII`,
`famCondI_not_condIII_without_mono`, `famCondIII_b_of_finite`, `famCondIV_of_alpha_of_finite`,
`ex52_spec`, `ex53_spec` in `Grothendieck/Order/Folder156_8Supports.lean`. Status: *proved*. The monotonicity hypothesis is
needed: our transcription has it in the margin, Book V in the body, and without it (i) does not
give (iii) b) (`famCondI_not_condIII_without_mono`). His proof (pp. 46–50), including his Lemma
$X_j^\circ \cap X_i \subset \bigcup_{k \le i, j} X_k$ for (ii) ⇒ (i). The counterexamples of
pp. 52–53 ($A_n = \{-1\} \cup [n, \infty[$, $A_\infty = \{-1, -2\}$, $A = \{-2\}$ in
$\mathbb{Z}$) are proved, the family ordered by inclusion, and so are the margins « automat. si I
fini » and « Oui si I fini ».

**8.14 — Corollaire 1 (p. 47).** Under (i), if $X_j^\circ \cap X_i \neq \emptyset$ then $j \le i$.
**Lean:** `fam_cor1` in `Grothendieck/Order/Folder156_8Supports.lean`. Status: *proved*. His proof: $j$ is minimal, hence least,
in $I^x$, which contains $i$.

**8.15 — Corollaire 2 (p. 48).** Under (i), if all interiors are non-empty, $X_i \subset X_j$ iff
$i \le j$: $i \mapsto X_i$ is an embedding.
**Lean:** `fam_cor2`, `famEmbedding` in `Grothendieck/Order/Folder156_8Supports.lean`. Status: *proved*. The page's last sentence
refers to chapter V's notion of indexed set figure, not defined in this file.

**8.32 — Corollaire 3 (p. 50).** $(X_i)_{i \in I}$ is a set figure indexed by $I$ (Cor. 2) iff
a) $i \le j \Rightarrow X_i \subset X_j$, b) $i \neq j \iff X_i^\circ \cap X_j^\circ = \emptyset$
(the margin: $X_i^\circ \neq \emptyset$ and pairwise disjoint), c) each $\Phi_i = \{X_j \mid j
\le i\}$ is a set figure.
**Lean:** `IsSetFigure`, `IsIndexedSetFigure`, `cor3_p50` in `Grothendieck/Order/Folder156_8Finish.lean`. Status: *proved*, in Book V's
reading (scan 051: a) $i \le j \Rightarrow X_i \subset X_j$, b) $i \neq j \iff X_i^\circ \cap
X_j^\circ = \emptyset$; ours reads a) as « $X_i^\circ \cap X_j^\circ = \emptyset$ » and b) as
illegible). « Indexed set figure » is the setting of Cor. 2 of p. 48: monotone, condition (i) of
p. 45, every $X_i^\circ \neq \emptyset$; « set figure » for $\Phi_i$: every point lies in a
least member. His proof (p. 51, struck, with the margin's « cqfd »): $j' < j \Rightarrow X_{j'}
\subsetneq X_j$, so the open cell of $X_j$ in $\Phi_i$ lies in $X_j^\circ$, and the cells cover
$X_i$; that is (iii) of p. 45 (8.13).

**8.16 — Théorème (pp. 66–69).** The homomorphisms $\mathcal{M} \to \mathrm{Fig\acute el}(P)$ are
the exact support functions $X \mapsto \vert X \vert$ (conditions (i)–(iv) of p. 66).
**Lean:** `suppBd`, `suppInt`, `IsExactSupport`, `IsFigElHom`, `suppInt_subset_of_intLe`,
`theoreme_p69`, `figElHom_faces`, `IsNormalisedSupport`, `IsFaithfulSupport`,
`trivial_exactSupport` in `Grothendieck/Order/Folder156_8Supports.lean`. Status: *proved*. $\mathrm{Fig\acute el}(P)$ is not
defined on these pages; a homomorphism is encoded through $X \mapsto \vert X \vert$ (formula (α) of
p. 66), with the relations of $\mathrm{Fig\acute el}(P)$ as the page translates them (p. 68).
Condition (i), written $\vert X \vert \le \vert Y \vert$, is read as inclusion. His proof
(pp. 67–69).

**8.17 — Proposition (pp. 76–77).** For $\mathcal{M}$ strictly divisible (Mag L 2), the supports
of $\mathcal{M}$ and of its lieux correspond: $\Sigma_\mathcal{M} \simeq \Sigma_\mathcal{L}$,
through $\mathrm{Omb}^\circ$.
**Lean:** `cosuppM`, `suppM`, `IsSupportM`, `ombO`, `phiO`, `cosuppM_ombO`, `preimage_cosuppM`,
`suppM_image_eq_phiO`, `sigmaIsoO`, `phiO_cosuppM`, `sigmaIsoLieux`, `prop_p76` in `Grothendieck/Order/Folder156_8Supports.lean`.
Status: *proved*. The page leaves the verification (« Il faudra bien que je me tape la
vérification ! ») and points to a « formel » statement (p. 77); that statement is proved
(`sigmaIsoO`, any symmetric $\parallel$ on $\mathcal{L}$, any $o$ with $o(x) = \{x\}$) along the
reading's footnote, and the magasin is an instance by Mag 3 and Mag L 2. Both transcriptions
write $\mathrm{Omb}(A)$ where $\mathrm{Omb}^\circ(A)$ is meant (divergence 18).

**8.18 — Corollaire (p. 77).** In the quasi-set case, $\Sigma_\mathcal{M} \simeq
\mathfrak{P}(\mathcal{L})$.
**Lean:** `sigmaIsoQuasi`, `preimage_suppM_quasi` in `Grothendieck/Order/Folder156_8Supports.lean`. Status: *proved*.

**8.19 — Proposition (p. 85).** For an exact support function, fully faithful for a figure $F$, and
$\Phi \subset F$: $\vert \mathrm{supp}^\circ \Phi \vert^\circ = \vert \Phi \vert^\circ$.
**Lean:** `suppIntSet`, `IsFullyFaithfulFor`, `prop_p85`, `mem_iff_suppInt_subset` in `Grothendieck/Order/Folder156_8Supports.lean`.
Status: *proved*. Full faithfulness with $P$ for the page's $X$, as the margin corrects; only (ii)
and (iv) of the support function are used. His proof (p. 85): two cases, $x \in \vert F \vert
\smallsetminus \vert \Phi \vert^\circ$ and $x \notin \vert F \vert$.

**8.20 — Corollaires (p. 86).** Under the same hypotheses, $\Phi \mapsto \mathrm{supp}^\circ \Phi$
($\Phi \subset F$) commutes with suprema, infima and difference.
**Lean:** `suppM_iInter`, `suppM_iUnion`, `suppM_sdiff`, `cor2_p86_sup`, `cor2_p86_inf`,
`cor2_p86_sdiff` in `Grothendieck/Order/Folder156_8Supports.lean`. Status: *proved*. Corollaires 1 and 2.
Not under exactly the hypotheses of 8.19: for infima and difference (`suppM_iInter`,
`suppM_sdiff`, `cor2_p86_inf`, `cor2_p86_sdiff`) the support function is also assumed faithful
(`IsFaithfulSupport`, $X \mathbin{\vert\circ\vert} Y \iff \vert X \vert^\circ \cap \vert Y
\vert^\circ = \emptyset$ for all $X$, $Y$), which the page writes « [fidèle] » in its definition
(p. 84). The margin of p. 85 says full faithfulness « implique la fidélité »; as a global
condition on all $X$, $Y$ this cannot follow from a condition on one figure $F$, and whether the
proofs can do with faithfulness on $F$ only is left open. The difference formula
holds for any $\Phi, \Psi \subset F$, not only $\Phi \subset \Psi$. The page gives no proof; ours
uses the remark of p. 79 ($X \in S$ iff $\vert X \vert^\circ \subset \vert S \vert^\circ$ for a
support $S$), 8.19, and the disjointness of the open cells of distinct elements of $F$.

*Scholie (pp. 86–87, not in the count).*

*Unlabelled, pp. 89–91 (not in the count).* For every ordered set $L$, the magasin of $L$
satisfies Mag 1′–Mag 4′ (p. 91), and Mag 1–Mag 4 with the $\ll$ that p. 91 finds; $X \ll Y \iff
\vert X \vert \subset \vert Y \vert$; interior disjointness implies disjoint interiors, not
conversely (p. 91, three cases) and $\vert X \vert^\circ \subset \vert Y \vert^\circ$ does not
give $X \mathring{\ll} Y$ (p. 90); the margin's NB $X \lessgtr Y \iff X = Y$ or $X
\mathbin{\vert\circ\vert} Y$; the lieux are the points.
**Lean:** `isMagasin'_cell`, `isMagasin_cell`, `intLe_cle_cref_iff`, `cref_iff_exists`,
`cref_iff_subset`, `disjoint_cellInt_of_dis`, `can_disjoint_not_dis`,
`can_cellInt_subset_not_cintLe`, `compat_iff`, `isMin_cref_iff`, `isMin_cle_iff`,
`isMin_cintLe_iff` in `Grothendieck/Order/Folder156_8Magasin.lean`.

**8.20a — Lemme (p. 92).** Mag L 2 holds iff (i) $L$ is divisible and (ii) a point comparable
with, and distinct from, every point of $]a, b[$ is $\le a$ or $\ge b$; « ou encore » (iii), a
condition on the $L_{\le c}$.
**Lean:** `magL2_iff`, `magL1_iff`, `iv_of_condII`, `anti_magL2_not_condIII`,
`condIII'_of_condII`, `threeLines_condIII'_not_magL2`, `fin2_condII_not_magL2` in
`Grothendieck/Order/Folder156_8Magasin.lean`. Status: *corrected*. The (i)+(ii) form holds
(`magL2_iff`), and Mag L 1 is divisibility (`magL1_iff`); part b) follows from a), as the second
transcription reads (`iv_of_condII`). (iii) as written fails on a two-element antichain, where
the intersection is over the empty set; corrected to « $a$ has a strict majorant » it follows from
(i)+(ii) but does not imply (ii) (an infinite model on three copies of $\mathbb{Q}$). The reading's
form without (i) is false on the two-element chain. Mag L 1, Mag L 2 are stated after the reading
and not checked against the transcription of pp. 14–15. Row added to the inventory by #207.

**8.20b — Lemme (p. 93).** The magasin of $L$ is faithful iff $L$ is totally ordered.
**Lean:** `isFidele_iff` in `Grothendieck/Order/Folder156_8Magasin.lean`. Status: *proved*. The
page's four cases. Row added by #207.

**8.20c — Corollaire (p. 93).** The magasin is « parfait » (second transcription: « ponctuel »)
iff $L$ is totally ordered and divisible.
**Lean:** `magL2_lieux_iff` in `Grothendieck/Order/Folder156_8Magasin.lean`. Status: *proved*.
The word is doubtful; formalised as quasi-ensembliste: Mag L 2 with pairwise disjoint lieux. Row
added by #207.

**8.21 — Proposition (p. 96).** A finite set $F$ of cells is pairwise compatible iff its vertices
$\delta F$ form a flag and its elements are interstitial for $\delta F$.
**Lean:** `compat_pairwise_iff` in `Grothendieck/Order/Folder156_8Magasin.lean`. Status:
*proved*. Proved directly for any part $F$, finite or not, empty or not; the page argues by
induction on the cardinal. Uses `compat_iff`. The maximality of $F_T$ stated after the
proposition ($F_T$ is the largest compatible part with vertices $T$) is `canonFig_maximal` in
`Grothendieck/Order/Folder156_8Prefigures.lean`, read off the proposition.

**8.22 — Lemme et théorème (pp. 97–98).** For finite flags, $F_T \parallel F_{T'}$ iff $T < T'$
or $T' < T$; corollary on families of flags; theorem: $\mathcal{T} \mapsto F_\mathcal{T}$ is a
bijection from flags of non-empty flags onto the finite figures.
**Lean:** `canonFig_dis_iff`, `canonFig_pairwise_dis_iff` in
`Grothendieck/Order/Folder156_8Magasin.lean`; `figOf`, `IsFlagOfFlags`, `figOf_isFigure`,
`figOf_injective`, `exists_figOf` in `Grothendieck/Order/Folder156_8Prefigures.lean`. Status: *proved*. The lemma (p. 97; needs only
$T$, $T'$ finite) and the corollary (p. 98) were proved by #207; the theorem by #220: $F_\mathcal{T}$
is a closed préfigure (finite when $\mathcal{T}$ is), $\mathcal{T} \mapsto F_\mathcal{T}$ is
injective, and every finite closed préfigure is some $F_\mathcal{T}$ with $\mathcal{T}$ finite. By
the page's indication: a finite figure splits into its connected components (8.25 3)), each a
closed connected préfigure, hence an $F_D$ by 8.25 1)–2); the components being comparable for
$<^1$ gives $D < D'$; injectivity from $\delta F_T = T$.

**8.23 — Lemme 1 (p. 99).** Under H, $\mathrm{supp}\,X = \mathrm{supp}^\circ \tilde X =
\mathrm{Omb}\,X$; Corollaires 1–4 (pp. 100–101).
**Lean:** `supp_tilde`, `supp_pt`, `supp_iv`, `ombInt_iv`, `supp_iv_left`, `supp_iv_right`,
`ombSet_subset_supp_tilde`, `supp_subset_ombSet` in `Grothendieck/Order/Folder156_8Magasin.lean`
and `Grothendieck/Order/Folder156_8.lean`. Status: *proved*. The page's proof: $S_{x,a}$ and
$S_{b,y}$, given by H, are in the cosupport. $\mathrm{Omb}\,X \subset \mathrm{supp}^\circ \tilde X$
needs no hypothesis. Without H it fails (`can_supp_segment`, `anti_supp_pa`).

*Unlabelled, p. 102 (not in the count).* The page's computation $\mathrm{supp}^\circ \{P_a\} =
\{P_a, P_b\}$ on $a < b > c$ (margin « Canular ») is wrong: it is $\{P_a\}$. What the example
shows is that the interval case of Lemme 1 fails without H:
$\mathrm{supp}^\circ(\tilde S_{a,b}) = \mathcal{M} \neq \mathrm{Omb}(S_{a,b})$.
**Lean:** `can_cosupp_pa`, `can_supp_pa`, `can_cosupp_pb`, `can_supp_segment`, `can_not_hypH`
in `Grothendieck/Order/Folder156_8.lean`.

*Unlabelled, pp. 105–106 (not in the count).* The order of position $X <_{\mathrm{pos}} Y$ on
cells (the last vertex of $X$ is at most the first of $Y$, $X \neq Y$) is a strict order, and two
cells are interiorly disjoint iff they are comparable for it.
**Lean:** `posLt`, `posLt_iff_dis`, `posLt_trans`, `posLt_irrefl`, `dis_iff_posLt`, `PosLtSet`,
`Lt1` in `Grothendieck/Order/Folder156_8Prefigures.lean`.

**8.24 — Lemme (pp. 107–108).** For connected préfigures $\Phi$, $\Psi$: $\Phi \cap \Psi =
\emptyset$ and $\Phi \cup \Psi$ is a préfigure iff $\Phi <_{\mathrm{pos}} \Psi$ or $\Psi
<_{\mathrm{pos}} \Phi$; and, when so, $\Phi$ and $\Psi$ are the components of $\Phi \cup \Psi$
iff $\Phi <^1 \Psi$ or $\Psi <^1 \Phi$.
**Lean:** `posLt`, `posLt_iff_dis`, `dis_iff_posLt`, `PosLtSet`, `Lt1`, `IsPrefig`, `IsConn`,
`union_isPrefig_iff`, `components_iff`, `union_isPrefig_one_sided_false` in `Grothendieck/Order/Folder156_8Prefigures.lean`.
Status: *proved*. Both transcriptions write one side only (« $\Phi \le_{\mathrm{pos}} \Psi$ »
in ours, « $\Phi <_{\mathrm{pos}} \Psi$ » in Book V); the hypothesis being symmetric in $\Phi$,
$\Psi$, this reads as « up to exchange » (the sign could also be his $\lessgtr$, made of $\le$ and
$\ge$ superposed, p. 7; not checked on the facsimile). Read literally one-sided it is false
(`union_isPrefig_one_sided_false`, on $\mathbb{N}$). With the
alternative, the reading's form, both halves are proved, for any partial order $L$ and without
finiteness. The page gives no argument; ours: a cell and its face that are both interiorly
disjoint from $Y$ lie on the same side of $Y$, so the side is constant along incidence paths in a
connected part; the second half because $\Phi <^1 \Psi$ iff no element of $\Phi$ is incident to
one of $\Psi$.

**8.25 — Théorème (pp. 108–110).** 1) $(D, \alpha) \mapsto F_D \smallsetminus \alpha$, $D$ a
non-empty finite flag and $\alpha$ a set of its end vertices, is a bijection onto the connected
préfigures; 2) it is closed iff $\alpha = \emptyset$, open iff …; 3) every préfigure is, in a
unique way, the union of a family of connected préfigures pairwise comparable for $<^1$, its
components; 4) it is closed (open) iff its components are.
**Lean:** `bord`, `prefigConn`, `isPrefig_prefigConn`, `isConn_prefigConn`, `deltaF_prefigConn`,
`prefigConn_injective`, `eq_prefigConn_of_isConn`, `IsClosedPart`, `isClosedPart_prefigConn_iff`,
`comp`, `sUnion_components`, `sUnion_injective`, `exists_components`, `isClosedPart_sUnion_iff`
in `Grothendieck/Order/Folder156_8Prefigures.lean`. Status: *partial*. Proved: 1), 3), and the « closed » halves of 2) and 4). Not
formalised: the « open » halves, since « ouverte » is not defined on these pages; nowhere in 156-8
(the other occurrences are the « cellules ouvertes » $X^\circ$). The conditions the page gives
($\mathrm{card}\,D \ge 2$, $\alpha = \partial D$ up to the extremal points of $L$, under H) fit
« the realisation $\bigcup \vert X \vert^\circ$ is open in the order topology », a guess not
formalised (#239). For card $T = 2$ the intended sense is that of p. 103, « segment fermé,
semi-ouvert, ouvert ». No H is needed,
and surjectivity in 1) and existence in 3) need no finiteness. Our proofs, the page giving none:
$F_D \smallsetminus \alpha$ is connected by induction along the flag; conversely in a connected
préfigure every inner vertex $t$ has $P_t \in \Phi$ and every interval between consecutive
vertices is in $\Phi$, since otherwise the cut at the last vertex $\le t$ would split $\Phi$.
Components are the classes of incidence paths; distinct ones are $<^1$-comparable by 8.24.

**8.25a — Lemme (p. 112).** If $\Phi <_{\mathrm{pos}} X <_{\mathrm{pos}} \Psi$ for a cell $X$,
then $\mathrm{supp}^\circ(\Phi \cup \Psi) = \mathrm{supp}^\circ \Phi \cup \mathrm{supp}^\circ
\Psi$: the lemma behind the « énoncé réductif » that computes supports component by component.
**Lean:** `supp_union_of_posLt`, `supp_union_of_posLt'`, `mem_supp_left`, `mem_supp_right` in
`Grothendieck/Order/Folder156_8Prefigures.lean`. Status: *proved*. Row added by #220 (missing from the inventory). Stated on the page
for any two parts (« profigures ? »); the margin asks for préfigures, and that is what is proved
(`supp_union_of_posLt'`, préfigures with finitely many vertices), without H. His proof
(pp. 113–114) is followed for the singular $X$ ($S_{a,b}$ or $P_a$, $a$ the last vertex of $\Phi$,
$b$ the first of $\Psi$: `supp_union_of_posLt`); the general $X$ reduces to it for préfigures, as
the page's NB says.

**8.26 — Lemme (p. 114).** Composition of intervals: $\{S_{a,b}, P_b, S_{b,c}\}$ and $S_{a,c}$
have the same cosupport, hence the same support.
**Lean:** `cosupp_compose`, `supp_compose`, `pt_mem_cosupp_pair` in `Grothendieck/Order/Folder156_8Prefigures.lean`. Status:
*proved*. Without H, as the page says (« Trivial (sans Hyp) »). His proof: by cases on the
element of the cosupport. $P_b$ cannot be left out (`pt_mem_cosupp_pair`).

**8.27 — Théorème (pp. 115–117).** Under H: 1) every constructible support (support of a finite
préfigure) is $\mathrm{supp}^\circ \Phi$ for a unique irredundant préfigure $\Phi$ (no redundant
vertex), and then $\mathrm{supp}^\circ \Phi = \mathrm{Omb}^\circ \Phi$, a disjoint union; 2) a
description of the smallest closed constructible support containing a given one.
**Lean:** `IsRedundantVertex`, `Irredundant`, `ombIntSet`, `supp_eq_ombIntSet`, `ombInt_disjoint`,
`exists_irredundant`, `eq_maximal_ombIntSet`, `eq_of_supp_eq`, `constructible_support` in
`Grothendieck/Order/Folder156_8Prefigures.lean`; `thm_p117_2`, `supp_clos_supp`,
`isClosedPart_supp`, `clos`, `isPrefig_clos` in `Grothendieck/Order/Folder156_8Completions.lean`. Status: *proved*. 1) is proved:
$\Phi$ is the set of $\mathring{\ll}$-maximal elements of its support (`eq_maximal_ombIntSet`),
which gives uniqueness; the page's other description of the points $\Phi_0$ is not formalised.
2), about which the page says « je ne suis pas sûr » and « Vérifier ! », is proved (#239), for
any partial order $L$ and without H: $\mathrm{supp}^\circ \bar\Phi$ ($\bar\Phi$ the closure of
$\Phi$ under faces) is the support of a finite figure, contains $\mathrm{supp}^\circ \Phi$, and
lies in the support of every finite figure whose support contains $\mathrm{supp}^\circ \Phi$; it
equals $\mathrm{supp}^\circ \tilde S$, as the margin says. Ours, the page giving no proof: the
support of a finite figure is closed for $\le$ (`isClosedPart_supp`; if $S_{a,b}$ is in it and
$P_a$ in the cosupport, the first element of the figure after $a$ gives an interval of the
cosupport meeting $S_{a,b}$). The formula $\mathrm{supp}^\circ \Phi =
\mathrm{Omb}^\circ \Phi$ is proved directly, not by his route (components, the lemma of p. 112,
the composition lemma): each vertex of an irredundant $\Phi$ is cut off by an element of
$\mathrm{cosupp}^\circ \Phi$ ($P_t$ itself, or an interval on its free side, given by H at the
ends). The existence of an irredundant representative is his route (gluing by 8.26, induction on
the cardinal), and needs no H.

**8.28 — Proposition (pp. 121–124).** A préfigure is described by data ($\Psi$ given by a flag of
intervals, and the sets of vertices $\Delta$, $\partial_0$, $\Delta_{\mathrm{lac}}$, …), and every
valid datum comes from a unique préfigure; the vertex classes of pp. 118–119 (isolated, border,
interior, redundant, lacunary) are read off the data.
**Lean:** `IncBelow`, `IncAbove`, `ordV`, `ordV_eq`, `isolV`, `bordV`, `bord0V`, `intV`, `redV`,
`lacV`, `pt_mem_of_mem_isolV`, `PrefigData`, `PrefigData.Valid`, `PrefigData.toPrefig`,
`deltaF_toPrefig`, `bordV_toPrefig`, `bord0V_toPrefig`, `bordImp_toPrefig`, `intV_toPrefig`,
`isolV_toPrefig`, `redV_toPrefig`, `lacV_toPrefig`, `toPrefig_injective`, `dataOf`,
`valid_dataOf`, `toPrefig_dataOf`, `prefigEquiv` in `Grothendieck/Order/Folder156_8Data.lean`. Status: *proved*. For non-empty
préfigures with finitely many vertices ($\mathrm{Drap}^*(\mathcal{L})$ read as non-empty finite
flags), any ordered set, no Hypothesis H; `prefigEquiv` is the bijection. The page gives the
construction and the identities, no proof; ours follows runs of intervals to the vertices of the
finite flag.

**8.29 — Corollaire 1 (p. 124).** $\Phi$ is irredundant iff $\Delta_{\mathrm{lac}} =
\Delta_{\mathrm{int}}$.
**Lean:** `irredundant_toPrefig_iff`, `irredundant_iff_lacV_eq_intV`, `isRedundantVertex_iff` in
`Grothendieck/Order/Folder156_8Data.lean`. Status: *proved*. Both on the data and intrinsically: a redundant vertex is an
interior vertex in $\Phi$ (`isRedundantVertex_iff`).

*Unlabelled, pp. 71–72, 81–87, 125–126 (not in the count).* Not formalised: pp. 81–84 under the
hypothesis of p. 82; the Scholie, the Question and the Axiom supp 1 of pp. 86–87; Examples 1–2 of
pp. 71–72; the « présentation plus simple » of pp. 125–126. (Corollaire 3 of p. 50, formerly
listed here as struck, is not struck: it is 8.32.)

**8.30 — Corollaire 2 (p. 125).** Under H, $\mathrm{supp}^\circ \Phi = \mathrm{Omb}^\circ \Phi_1
\sqcup \Phi_0$ for $\Phi$ irredundant, $\Phi_1$ its intervals and $\Phi_0$ its points.
**Lean:** `supp_eq_ombIntSet_union` in `Grothendieck/Order/Folder156_8Prefigures.lean`. Status: *proved*. For $\Phi$ with finitely
many vertices; 8.27 with $\mathrm{Omb}^\circ(P_t) = \{P_t\}$. « Pour mémoire » on the page.

*Unlabelled, pp. 121–126 (not in the count).* The « présentation plus simple » and the
Corollaire 3 of p. 125 (the complementary préfigure), labelled on the page but « pour mémoire »
like 8.30 and left out of the count, case b) of pp. 111–112 and the « autre présentation » in
the margin of p. 99: not formalised.

## 4. Status table

| No. | Page | Label | Axioms | Lean | Status | Notes |
|---|---|---|---|---|---|---|
| 8.1 | 9 | Proposition 1₀ | Mag 1–4 | `compat_refl`, `compat_symm`, `compat_mono` | proved |  |
| 8.2 | 9 | Proposition 2 | Mag 3, Mag 4 | `prop2_p9`, `dis_of_compat`, `twoSegments_not_compat` | proved | As Book V reads the margin (the reading its proof fits). Our reading is refuted (`twoSegments_not_compat`). |
| 8.3 | 9 | Corollaire 1 | Mag 2–4 | `ref_iff_of_compat_of_intLe`, `le_of_compat_of_intLe` | proved | Both transcriptions read `X ≤ Y` on the right; with `≪` the two forms agree by Corollaire 3. |
| 8.4 | 9 | Corollaire 2 | Mag 2–4 | `eq_of_compat_of_intLe` | proved |  |
| 8.5 | 10 | Corollaire 3 | Mag 2–4 | `ref_iff_le_of_compat` | proved | With `≪̊`, a reading the ink allows, it fails: `twoSegments_cor3_as_transcribed`. |
| 8.6 | 10 | Proposition 3 | Mag 2–4 | `intLe_trans` | proved | The NB is `intLe_of_ref_of_ref`, with `subSegment_nb`. |
| 8.7 | 11 | Proposition 3 (second) | Mag 1–4 | `restr`, `isFigure_restr`, `figRef_restr`, `subset_restr`, `figRef_restr_of_figRef`, `figRef_antisymm`, `restr_mono`, `restr_iUnion`, `restr_iInter`, `restr_of_subset` | proved | With Cor. 1 of p. 12. `G∣F'` is the infimum for `≪` among all figures. Inf: non-empty families. The struck hypothesis `F ≶ G` is not used. |
| 8.8 | 12 | Proposition 4 | Mag 1–4 | `Raff`, `restr_mem_raff`, `eq_of_restr_eq`, `raff_glue`, `raff_eq_of_restr_tilde`, `raff_glue_tilde` | proved | Was suspect: no further axiom is needed in `Fig(𝓜)`; the axiom of p. 19 concerns ateliers. With Cor. 1. |
| 8.9 | 12 | Proposition 5 | Mag 1–4 | `figCompat_iff_restr`, `figPar_iff_restr`, `figPar_of_restr_eq_empty`, `figPar_raff` | proved | Was gap: no proof on the page. The corollary is proved for every `G' ≪ G`, which covers the page's `G' ≤ G`. |
| 8.31 | 13 | Corollaire 2 | Mag 1–4 | `cor2_p13`, `cor2_p13_compat`, `cor2_p13_par`, `cor2_p13_le`, `cor2_p13_ref` | proved | All the tests (`≶`, `∥`, `≤`, `≪`) on the `G∣Fᵢ`; the page gives no proof. |
| 8.10 | 33–35 | Proposition | Mag 1–4 | `IsIndexedFigure`, `isIndexedFigure_iff` | proved | Both directions; necessity of c) uses Prop. 2. Trivial magasins of p. 33: not in the count. |
| 8.11 | 36–37 | Corollaires 1–6 | Mag 1–4 | `IsMorphism`, `morphism_map_ref`, `morphism_cor1`, `morphism_cor2_compat`, `morphism_cor2_par`, `morphism_cor3`, `morphism_cor4`, `morphism_cor5`, `morphism_cor6`, `injective_of_trivial` | proved | Cor. 1–4 use a), c), d) only; Cor. 5–6 also b), and are our readings of the page. NB of p. 35: `injective_of_trivial`. |
| 8.12 | 39 | Proposition | Mag 1′, Mag 2′ | `disOf`, `isMagasin'_disOf_iff`, `isFidele_disOf`, `dis_iff_disOf` | proved | Stated with `IsMagasin'` (Mag 1′–4′). |
| 8.13 | 45–50 | Proposition | sets, `X_i` increasing | `famCondI_iff_condII`, `famCondI_iff_condIII`, `famCondI_iff_condIV`, `famCondI_not_condIII_without_mono`, `ex52_spec`, `ex53_spec` | proved | Needs `i ≤ j ⇒ X_i ⊂ X_j` (margin in ours, body in Book V). Counterexamples of pp. 52–53 proved. |
| 8.14 | 47 | Corollaire 1 | (i), `X_j° ≠ ∅` | `fam_cor1` | proved |  |
| 8.15 | 48 | Corollaire 2 | (i) | `fam_cor2`, `famEmbedding` | proved |  |
| 8.32 | 50 | Corollaire 3 | sets | `cor3_p50` | proved | Book V's reading of a), b); his proof of p. 51 (struck, margin « cqfd »). |
| 8.16 | 66–69 | Théorème | Mag 1–4, (i)–(iv) | `theoreme_p69`, `IsExactSupport`, `IsFigElHom` | proved | `Figél(P)` encoded by (α) of p. 66 and p. 68. |
| 8.17 | 76–77 | Proposition | Mag L 2, Mag 3 | `prop_p76`, `sigmaIsoO`, `sigmaIsoLieux` | proved | The « formel » statement of p. 77, along the reading's footnote. |
| 8.18 | 77 | Corollaire | Mag L | `sigmaIsoQuasi` | proved |  |
| 8.19 | 85 | Proposition | Mag 1–4 | `prop_p85` | proved | Full faithfulness with `P` (margin). |
| 8.20 | 86 | Corollaires | as above, and faithful | `suppM_iInter`, `suppM_iUnion`, `suppM_sdiff` | proved | Difference for any `Φ, Ψ ⊂ F`. Infima and difference also assume `IsFaithfulSupport` (« [fidèle] », p. 84). |
| 8.20a | 92 | Lemme | magasin of `L` | `magL2_iff`, `magL1_iff`, `iv_of_condII`, `anti_magL2_not_condIII`, `condIII'_of_condII`, `threeLines_condIII'_not_magL2` | corrected | Row added by #207. The (i)+(ii) form holds. (iii) as written fails; corrected, it follows from (i)+(ii) but does not imply (ii). The reading's form without (i) is false: `fin2_condII_not_magL2`. |
| 8.20b | 93 | Lemme | magasin of `L` | `isFidele_iff` | proved | Row added by #207. The page's four cases. |
| 8.20c | 93 | Corollaire | magasin of `L` | `magL2_lieux_iff` | proved | Row added by #207. « parfait » (second transcription: « ponctuel »), formalised as quasi-ensembliste. |
| 8.21 | 96 | Proposition | magasin of `L` | `compat_pairwise_iff`, `canonFig_maximal` | proved | Direct proof, for any part `F`. Maximality of `F_T`: `canonFig_maximal` (#220). |
| 8.22 | 97–98 | Lemme et théorème | magasin of `L` | `canonFig_dis_iff`, `canonFig_pairwise_dis_iff`, `figOf_isFigure`, `figOf_injective`, `exists_figOf` | proved | The theorem, `𝒯 ↦ F_𝒯` bijective onto the finite figures, by the page's indication (#220). |
| 8.23 | 99 | Lemme 1 | magasin of `L`, H | `supp_tilde`, `supp_pt`, `supp_iv`, `ombInt_iv`, `supp_iv_left`, `supp_iv_right` | proved | With Cor. 1–4 of p. 100. `Omb X ⊂ supp X` without H: `ombSet_subset_supp_tilde`. Fails without H: `can_supp_segment`. |
| 8.24 | 107–108 | Lemme | magasin of `L` | `union_isPrefig_iff`, `components_iff`, `union_isPrefig_one_sided_false` | proved | Read « up to exchange », the hypothesis being symmetric. Taken literally one-sided it is false. |
| 8.25 | 108–110 | Théorème | magasin of `L` | `isPrefig_prefigConn`, `isConn_prefigConn`, `prefigConn_injective`, `eq_prefigConn_of_isConn`, `isClosedPart_prefigConn_iff`, `sUnion_components`, `sUnion_injective`, `exists_components`, `isClosedPart_sUnion_iff` | partial | 1), 3) and the « closed » halves of 2), 4) proved, without H. « Ouverte » is defined nowhere in 156-8: not formalised. |
| 8.25a | 112 | Lemme | magasin of `L` | `supp_union_of_posLt`, `supp_union_of_posLt'` | proved | Row added by #220. For préfigures with finitely many vertices, without H; his proof for the singular `X`. |
| 8.26 | 114 | Lemme | magasin of `L` | `cosupp_compose`, `supp_compose`, `pt_mem_cosupp_pair` | proved | « Trivial (sans Hyp) »: without H. `P_b` is needed. |
| 8.27 | 115–117 | Théorème | magasin of `L`, H for 1) | `supp_eq_ombIntSet`, `ombInt_disjoint`, `exists_irredundant`, `eq_maximal_ombIntSet`, `eq_of_supp_eq`, `constructible_support`, `thm_p117_2`, `isClosedPart_supp` | proved | 1) directly, not by his route. 2) (« Vérifier ! ») proved without H (#239). The page's other description of `Φ₀` not formalised. |
| 8.28 | 121–124 | Proposition | magasin of `L` | `prefigEquiv`, `toPrefig_injective`, `toPrefig_dataOf` | proved | Non-empty préfigures with finitely many vertices; no H. |
| 8.29 | 124 | Corollaire 1 | magasin of `L` | `irredundant_toPrefig_iff`, `irredundant_iff_lacV_eq_intV` | proved |  |
| 8.30 | 125 | Corollaire 2 | magasin of `L`, H | `supp_eq_ombIntSet_union` | proved | « Pour mémoire ». Finitely many vertices. |

Rows 8.31 and 8.32 were added after the review of 20 December; they are numbered after the
existing rows and placed at their page.

## 5. Divergences and doubts

1. **Misprint** (8.2, margin of p. 9). Our reading, $X \mathbin{\vert\circ\vert} Y \iff X
   \lessgtr Y$ for $X \neq Y$, is only an implication (`twoSegments_not_compat`); the second
   transcription's « si $X \lessgtr Y$, $X \mathbin{\vert\circ\vert} Y \iff X \neq Y$ », which
   the margin's proof fits, holds (`prop2_p9`).
2. **Misprint** (8.3, p. 9). The sign on the right of Corollaire 1 is overwritten ($\ll$ corrected
   into $\le$); the proof concludes « d'où $X \le Y$ » and Corollaire 3 uses $\le$. Both forms are
   proved (`le_of_compat_of_intLe`, `ref_iff_of_compat_of_intLe`).
3. **Misprint** (8.5, p. 10). The ink does not decide between $\ll$ and $\mathring{\ll}$; with
   $\mathring{\ll}$ the corollary is false (`twoSegments_cor3_as_transcribed`).
4. **False** (8.20a, p. 92). Condition (iii) as written is not equivalent to Mag L 2
   (`anti_magL2_not_condIII`), and corrected it does not imply (ii)
   (`threeLines_condIII'_not_magL2`). The reading's form without divisibility is false
   (`fin2_condII_not_magL2`).
5. **Misprint** (p. 89, b) of $\mathring{\ll}$). Both transcriptions read $x \in \vert X
   \vert^\circ$ where $\vert Y \vert^\circ$ is meant. Checked by hand.
6. **False** (p. 102, « Canular »). The page's $\mathrm{supp}^\circ \{P_a\} = \{P_a, P_b\}$ is
   wrong (`can_supp_pa`); the interval case of Lemme 1 does fail without H
   (`can_supp_segment`).
7. **Gap** (8.9, p. 12). No proof on the page; the statement holds (`figCompat_iff_restr`,
   `figPar_iff_restr`), by the case split of 8.8.
8. **Gap** (8.8, p. 12). No proof on the page. It was marked suspect: gluing needs the union of
   compatible refinements to be a figure, and p. 19 says ateliers need a further axiom. In
   $\mathrm{Fig}(\mathcal{M})$ the statement holds under Mag 1–Mag 4 alone (`raff_glue`); the
   axiom of p. 19 concerns ateliers, families of figures stable only under finite unions.
9. **Gap** (8.22, p. 98). The bijection theorem is only indicated; the indication works
   (`figOf_injective`, `exists_figOf`).
10. **Gap** (8.20c, p. 93). The name of the property is doubtful (« parfait » or « ponctuel »);
    the formalisation chooses quasi-ensembliste. Checked by hand.
11. **Gap** (8.11, p. 37). Corollaires 5 and 6 are not precise on the page: a commutative square
    whose arrows are not defined, and « compatibility with the induced refinement ». Both are
    our readings (`morphism_cor5`, `morphism_cor6`); another reading could need another proof.
12. **Misprint** (8.9, p. 12). In the corollary of Proposition 5, Book V reads « $G \le G$ » for
    « $G' \le G$ ». The Lean statement covers every refinement $G' \ll G$
    (`figPar_of_restr_eq_empty`).
13. **Gap** (8.7, p. 11). No proof on the page; the commutation with infima only makes sense for
    non-empty families (`restr_iInter`). Checked in Lean.
14. **Misprint** (8.24, p. 107). Written one-sided in both transcriptions, with a symmetric
    hypothesis: « up to exchange ». Literally it is false (`union_isPrefig_one_sided_false`);
    with « $\Phi <_{\mathrm{pos}} \Psi$ or $\Psi <_{\mathrm{pos}} \Phi$ » it holds
    (`union_isPrefig_iff`).
15. **Gap** (8.25, pp. 108, 110). « Ouverte » is not defined on these pages, so the open halves of
    2) and 4) are not formalised. Checked by hand.
16. **Gap** (8.25a, p. 112). Stated for arbitrary parts (« profigures ? »); the margin asks for
    préfigures, and the proof of pp. 113–114 treats only the singular $X$. Proved for préfigures
    (`supp_union_of_posLt'`). The row is not in the inventory; added by #220.
17. **Gap** (8.27, pp. 116–117). Part 2) is doubted on the page (« je ne suis pas sûr »,
    « Vérifier ! »); it holds, without H (`thm_p117_2`).
18. **Misprint** (8.13, p. 53; 8.17, p. 76). Both transcriptions read $A_i - A_{i-1}$ where $A_i
    \smallsetminus A_{i+1}$ is meant (p. 53), and $\mathrm{Omb}(A)$ where $\mathrm{Omb}^\circ(A)$
    is meant (p. 76). Checked by hand (`ex53_spec`, `prop_p76`).
19. **Gap** (8.13, p. 45). Without the monotonicity of the family, (i) does not give (iii) b)
    (`famCondI_not_condIII_without_mono`); the hypothesis is a margin in our transcription.
20. **Gap** (8.16, p. 66). $\mathrm{Fig\acute el}(P)$ is never defined; it is encoded by (α) of
    p. 66 and the relations of p. 68 (`IsFigElHom`). Checked by hand.
21. **Gap** (8.20, p. 86). Infima and difference use the faithfulness of the support function
    (`IsFaithfulSupport`), which 8.19 does not; the margin of p. 85 derives it from full
    faithfulness, which cannot give it for all $X$, $Y$. Left open.

## References

- G. Birkhoff, *Lattice Theory*, 3rd ed., AMS Colloquium Publications 25, 1967, ch. V
  (polarities and Galois connections): the closure $\mathrm{supp}^\circ$ of the polarity
  $\mathrm{cosupp}^\circ$.
