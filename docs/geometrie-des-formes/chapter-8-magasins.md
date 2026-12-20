# Chapter VIII — Analysis situs, fourth mouture: magasins (folder 156-8)

*Analysis situs (quatrième mouture)*, chapter VIII, handwritten notes of 26 June – 4 July 1986,
folder 156-8 (126 pages). Lean: `Grothendieck/Order/Folder156_8.lean` (the axioms Mag 1–Mag 4,
pp. 7–10, and the supports of pp. 89–102), `Grothendieck/Order/Folder156_8Magasin.lean` (p. 30
and the magasin of an ordered set, pp. 89–101).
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
given by explicit formulas. Finite models (`TwoSegments`, `SubSegment`, `Can`, `Anti`,
`ThreeLines`) carry the counterexamples.

## 2. Setting and notation

| His term | Current name | Lean |
|---|---|---|
| magasin, Mag 1–Mag 4 (p. 7) | — | `IsMagasin` |
| incidence intérieure $X \mathring{\ll} Y$ | interior incidence | `IntLe` |
| compatible $X \lessgtr Y$ | — | `Compat` |
| Mag 1′–Mag 4′ (p. 30), $\mathring{\ll}$ primitive | — | `IsMagasin'` |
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

## 3. Results, in the order of the pages

*Unlabelled, p. 7 (not in the count).* The axioms Mag 1–Mag 4; $\mathring{\ll}$ is reflexive and
$X \ll Y$ gives a face $Y' \le Y$ with $X \mathring{\ll} Y'$.
**Lean:** `IsMagasin`, `intLe_refl`, `exists_intLe` in `Grothendieck/Order/Folder156_8.lean`.

**8.1 — Proposition 1₀ (p. 9).** Compatibility is reflexive, symmetric and passes to faces.
**Lean:** `compat_refl`, `compat_symm`, `compat_mono` in `Grothendieck/Order/Folder156_8.lean`.
Status: *proved*. The page's proof (Mag 3, Mag 4).

**8.2 — Proposition 2 (p. 9, margin).** For $X \neq Y$, $X \mathbin{\vert\circ\vert} Y \iff X
\lessgtr Y$.
**Lean:** `dis_of_compat`, `twoSegments_isMagasin`, `twoSegments_not_compat` in
`Grothendieck/Order/Folder156_8.lean`. Status: *corrected*. Only $\Leftarrow$ holds: two distinct
compatible elements are interiorly disjoint. The converse fails on two segments of the plane, the
end of one inside the other (footnote of the reading).

**8.3 — Corollaire 1 (p. 9).** If $X \lessgtr Y$ and $Z \mathring{\ll} X$, then $Z \ll Y \iff X
\le Y$.
**Lean:** `le_of_compat_of_intLe`, `ref_iff_of_compat_of_intLe` in
`Grothendieck/Order/Folder156_8.lean`. Status: *proved*. The right-hand side is read $X \le Y$
(the overwritten sign; the second transcription has $\le$); with $X \ll Y$ the two forms agree by
Corollaire 3. The page's proof (Mag 2, Proposition 1₀, Proposition 2, Mag 3).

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

**8.7 — Proposition 3 (second) (p. 11).** The restriction $G \vert F'$ of a refinement; it
commutes with suprema and infima.
**Lean:** none. Status: *ready*.

**8.8 — Proposition 4 (p. 12).** $\mathrm{Raff}(F) \to \prod \mathrm{Raff}(F_i) \rightrightarrows
\prod \mathrm{Raff}(F_i \cap F_j)$ is exact.
**Lean:** none. Status: *suspect*. Injectivity is clear. Gluing needs the union of compatible
refinements to be a figure; p. 19 says ateliers need a further axiom.

**8.9 — Proposition 5 (p. 12).** $F' \lessgtr G'$ iff $F'_L \lessgtr G'_L$.
**Lean:** none. Status: *gap*. No proof on the page. The case $L = \emptyset$ is elementary
(Mag 2, Mag 3).

*Scholies (pp. 15, 17, 20; not in the count).*

*Unlabelled, p. 30 (not in the count).* The axioms Mag 1′–Mag 4′ with interior incidence as
primitive. **Lean:** `IsMagasin'` in `Grothendieck/Order/Folder156_8Magasin.lean`.

**8.10 — Proposition (pp. 33–34).** When a map $\varphi : I \to \mathcal{M}$ is an indexed
figure.
**Lean:** none. Status: *ready*.

**8.11 — Corollaires 1–6 (pp. 36–37).** What morphisms a), c), d) of magasins preserve and
reflect.
**Lean:** none. Status: *ready*.

**8.12 — Proposition (p. 39).** The faithful magasins are the $(\mathcal{M}, \le,
\mathring{\ll})$ with Mag 1′, Mag 2′.
**Lean:** none. Status: *ready*.

**8.13 — Proposition (pp. 45–50).** Four forms of « indexed figure of sets ».
**Lean:** none. Status: *ready*. The counterexamples of pp. 52–53 should be formalised too.

**8.14 — Corollaire 1 (p. 47).** $j \le i$ read on the $X_i$ (under (i) and $X_j^\circ \neq
\emptyset$).
**Lean:** none. Status: *ready*.

**8.15 — Corollaire 2 (p. 48).** If all interiors are non-empty, $i \mapsto X_i$ is an embedding.
**Lean:** none. Status: *ready*.

**8.16 — Théorème (p. 69).** Homomorphisms $\mathcal{M} \to \mathrm{Fig\acute el}(P)$ are the
exact support functions.
**Lean:** none. Status: *ready*.

**8.17 — Proposition (pp. 76–77).** For $\mathcal{M}$ strictly divisible, $\Sigma_\mathcal{M}
\simeq \Sigma_\mathcal{L}$.
**Lean:** none. Status: *ready*. Verification written out in the reading.

**8.18 — Corollaire (p. 77).** In the quasi-set case, $\Sigma_\mathcal{M} \simeq
\mathfrak{P}(\mathcal{L})$.
**Lean:** none. Status: *ready*.

**8.19 — Proposition (p. 85).** For a fully faithful support function, $\vert
\mathrm{supp}^\circ \Phi \vert^\circ = \vert \Phi \vert^\circ$.
**Lean:** none. Status: *ready*.

**8.20 — Corollaires (p. 86).** $\Phi \mapsto \mathrm{supp}^\circ \Phi$ commutes with suprema,
infima and difference.
**Lean:** none. Status: *ready*.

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
induction on the cardinal. Uses `compat_iff`. The maximality of $F_T$ is not formalised.

**8.22 — Lemme et théorème (pp. 97–98).** For finite flags, $F_T \parallel F_{T'}$ iff $T < T'$
or $T' < T$; corollary on families of flags; theorem: $\mathcal{T} \mapsto F_\mathcal{T}$ is a
bijection from flags of non-empty flags onto the finite figures.
**Lean:** `canonFig_dis_iff`, `canonFig_pairwise_dis_iff` in
`Grothendieck/Order/Folder156_8Magasin.lean`. Status: *partial*. The lemma (p. 97; needs only $T$,
$T'$ finite) and the corollary (p. 98) are proved. Missing: the bijection theorem, for which the
page gives only an indication by connected components.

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

**8.24 — Lemme (pp. 107–108).** When the union of two connected préfigures is a préfigure.
**Lean:** none. Status: *ready*.

**8.25 — Théorème (pp. 108–110).** Connected préfigures are the $F_D \smallsetminus \alpha$;
closed and open ones; components.
**Lean:** none. Status: *ready*. Under H.

**8.26 — Lemme (p. 114).** Composition of intervals: $\mathrm{supp}^\circ \{S_{a,b}, P_b,
S_{b,c}\} = \mathrm{supp}^\circ S_{a,c}$.
**Lean:** none. Status: *ready*. « Trivial (sans Hyp) ».

**8.27 — Théorème (pp. 115–117).** The constructible supports are the $\mathrm{Omb}^\circ \Phi$,
$\Phi$ a préfigure without redundant vertex.
**Lean:** none. Status: *ready*. Under H.

**8.28 — Proposition (pp. 121–124).** Data describing a préfigure, and conversely.
**Lean:** none. Status: *ready*.

**8.29 — Corollaire 1 (p. 124).** $\Phi$ is irredundant iff $\Delta_{\mathrm{lac}} =
\Delta_{\mathrm{int}}$.
**Lean:** none. Status: *ready*.

**8.30 — Corollaire 2 (p. 125).** Under H, $\mathrm{supp}^\circ \Phi = \mathrm{Omb}^\circ \Phi_1
\sqcup \Phi_0$ for $\Phi$ irredundant.
**Lean:** none. Status: *ready*. « Pour mémoire ».

## 4. Status table

| No. | Page | Label | Axioms | Lean | Status | Notes |
|---|---|---|---|---|---|---|
| 8.1 | 9 | Proposition 1₀ | Mag 1–4 | `compat_refl`, `compat_symm`, `compat_mono` | proved |  |
| 8.2 | 9 | Proposition 2 | Mag 4 | `dis_of_compat` | corrected | The margin writes an equivalence; the converse is refuted by `twoSegments_not_compat`. |
| 8.3 | 9 | Corollaire 1 | Mag 2–4 | `ref_iff_of_compat_of_intLe`, `le_of_compat_of_intLe` | proved | The second transcription reads `X ≤ Y` on the right; the two forms agree by Corollaire 3. |
| 8.4 | 9 | Corollaire 2 | Mag 2–4 | `eq_of_compat_of_intLe` | proved |  |
| 8.5 | 10 | Corollaire 3 | Mag 2–4 | `ref_iff_le_of_compat` | proved | With `≪̊`, a reading the ink allows, it fails: `twoSegments_cor3_as_transcribed`. |
| 8.6 | 10 | Proposition 3 | Mag 2–4 | `intLe_trans` | proved | The NB is `intLe_of_ref_of_ref`, with `subSegment_nb`. |
| 8.7 | 11 | Proposition 3 (second) | Mag 1–4 | — | ready |  |
| 8.8 | 12 | Proposition 4 | Mag 1–4 | — | suspect | Injectivity is clear. Gluing needs the union of compatible refinements to be a figure; p. 19 says ateliers need a further axiom. |
| 8.9 | 12 | Proposition 5 | Mag 1–4 | — | gap | No proof on the page. The case `L = ∅` is elementary (Mag 2, Mag 3). |
| 8.10 | 33–34 | Proposition | Mag 1–4 | — | ready |  |
| 8.11 | 36–37 | Corollaires 1–6 | Mag 1–4 | — | ready |  |
| 8.12 | 39 | Proposition | Mag 1′, Mag 2′ | — | ready |  |
| 8.13 | 45–50 | Proposition | sets | — | ready | Formalise also the counterexamples of pp. 52–53. |
| 8.14 | 47 | Corollaire 1 | (i), `X_j° ≠ ∅` | — | ready |  |
| 8.15 | 48 | Corollaire 2 | (i) | — | ready |  |
| 8.16 | 69 | Théorème | Mag 1–4, (i)–(iv) | — | ready |  |
| 8.17 | 76–77 | Proposition | Mag L | — | ready | Verification written out in the reading. |
| 8.18 | 77 | Corollaire | Mag L | — | ready |  |
| 8.19 | 85 | Proposition | Mag 1–4 | — | ready |  |
| 8.20 | 86 | Corollaires | as above | — | ready |  |
| 8.20a | 92 | Lemme | magasin of `L` | `magL2_iff`, `magL1_iff`, `iv_of_condII`, `anti_magL2_not_condIII`, `condIII'_of_condII`, `threeLines_condIII'_not_magL2` | corrected | Row added by #207. The (i)+(ii) form holds. (iii) as written fails; corrected, it follows from (i)+(ii) but does not imply (ii). The reading's form without (i) is false: `fin2_condII_not_magL2`. |
| 8.20b | 93 | Lemme | magasin of `L` | `isFidele_iff` | proved | Row added by #207. The page's four cases. |
| 8.20c | 93 | Corollaire | magasin of `L` | `magL2_lieux_iff` | proved | Row added by #207. « parfait » (second transcription: « ponctuel »), formalised as quasi-ensembliste. |
| 8.21 | 96 | Proposition | magasin of `L` | `compat_pairwise_iff` | proved | Direct proof, for any part `F`. Maximality of `F_T` not formalised. |
| 8.22 | 97–98 | Lemme et théorème | magasin of `L` | `canonFig_dis_iff`, `canonFig_pairwise_dis_iff` | partial | Lemma and corollary proved. Missing: the theorem, `𝒯 ↦ F_𝒯` bijective onto the finite figures. |
| 8.23 | 99 | Lemme 1 | magasin of `L`, H | `supp_tilde`, `supp_pt`, `supp_iv`, `ombInt_iv`, `supp_iv_left`, `supp_iv_right` | proved | With Cor. 1–4 of p. 100. `Omb X ⊂ supp X` without H: `ombSet_subset_supp_tilde`. Fails without H: `can_supp_segment`. |
| 8.24 | 107–108 | Lemme | magasin of `L` | — | ready |  |
| 8.25 | 108–110 | Théorème | magasin of `L`, H | — | ready |  |
| 8.26 | 114 | Lemme | magasin of `L` | — | ready | « Trivial (sans Hyp) ». |
| 8.27 | 115–117 | Théorème | magasin of `L`, H | — | ready |  |
| 8.28 | 121–124 | Proposition | magasin of `L` | — | ready |  |
| 8.29 | 124 | Corollaire 1 | magasin of `L` | — | ready |  |
| 8.30 | 125 | Corollaire 2 | magasin of `L`, H | — | ready | « Pour mémoire ». |

## 5. Divergences and doubts

1. **False** (8.2, margin of p. 9). The equivalence $X \mathbin{\vert\circ\vert} Y \iff X \lessgtr
   Y$ for $X \neq Y$ is only an implication (`twoSegments_not_compat`).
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
7. **Gap** (8.9, p. 12). No proof. Checked by hand.
8. **Gap** (8.8, p. 12, suspect). Exactness needs gluing of compatible refinements, which p. 19
   says requires a further axiom. Not checked in Lean.
9. **Gap** (8.22, p. 98). The bijection theorem is only indicated. Checked by hand.
10. **Gap** (8.20c, p. 93). The name of the property is doubtful (« parfait » or « ponctuel »);
    the formalisation chooses quasi-ensembliste. Checked by hand.
