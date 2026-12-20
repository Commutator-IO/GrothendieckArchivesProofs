# Chapter II — Failles, lieux and rives (folder 156-2)

*Réalisations topologiques des réseaux*, chapter II, handwritten notes of 6–7 June 1986,
folder 156-2 (18 pages). Lean: `Grothendieck/Order/Folder156_2.lean`.
[Back to the register](README.md).

## 1. What the chapter does

The chapter looks for the topological objects behind the segments of chapter I, in arbitrary
spaces, neither manifolds nor triangulated. A *faille* is a space $X$ with two disjoint closed
parts $A$, $B$ (its ends) that behaves like a segment for connectedness: removing an end does
not disconnect it, and near each end the space is conical. A *lieu* of a faille is a part that
cuts it into two failles, one on the side of $A$, one on the side of $B$; the lieux are ordered
from $A$ to $B$, and cutting at several lieux is gluing several failles end to end. The second
notion is the *maille*: near a closed part $A$, the space $X \smallsetminus A$ may have several
« sides », the *rives* of $A$; cutting $X$ along $A$ after splitting the rives in two gives a
space with two copies of $A$ as ends. The folder stops on the compatibility of two mailles.

Mathlib has topological spaces, germs (`Filter.Germ`), clopen sets (`TopologicalSpace.Clopens`)
and ultrafilters, but no conical neighbourhoods, no failles and no cutting along a subspace. Only
the rives of pages 14–15 are formalised: the germ ring $\mathrm{Riv}(A, X)$, the relative Stone
spectrum $\tilde A$, and the map $\mathrm{Riv}(A, X) \to \mathrm{Comp}(\tilde A)$. None of the
four labelled statements is formalised.

## 2. Setting and notation

| His term | Current name | Lean |
|---|---|---|
| faille $(X, \{A, B\})$ | a space with two ends, cobordism-like | — |
| lieu of a faille | separating part, « level set » | — |
| voisinage conique | conelike neighbourhood | — |
| rives $\mathrm{Riv}(A, X)$ | germs along $A$ of locally constant $\mathbb{F}_2$-valued functions off $A$ | `Riv` |
| stalk of $j_* \mathbb{F}_2$ at $x$ | — | `Stalk` |
| $\tilde A$, relative Stone spectrum | — | `Spec` |
| $\mathrm{Comp}(\tilde A)$ | clopen sets | `TopologicalSpace.Clopens` |
| the map $(*)$ $\mathrm{Riv}(A,X) \to \mathrm{Comp}(\tilde A)$ | — | `toComp` |
| maille, nœud | cutting along a two-sided subspace | — |

## 3. Results, in the order of the pages

**2.1 — Proposition (p. 5).** For a faille $(X, \{A, B\})$ cut at a lieu $C$, the two halves
$X_{A,C}$ and $X_{B,C}$ again satisfy conditions a), b), c) of failles.
**Lean:** none. Status: *ready*. The reading gives a proof after reducing to the case where $A$,
$B$, $C$ are points. Not formalised: failles and conical neighbourhoods are not encoded.

**2.2 — Lemme (p. 6).** If $Z$ is the union of two closed parts $Z'$, $Z''$ meeting in a point
$c$, then $c$ has a conical neighbourhood in $Z$ iff it has one in $Z'$ and in $Z''$.
**Lean:** none. Status: *ready*. The hypothesis $Z = Z' \cup Z''$ is not written on the page; the
reading adds it, as the lemma is used that way. Needs a definition of conical neighbourhood.

**2.3 — Lemme (p. 7).** For two lieux $C \neq D$ of a faille, distinct from its ends, $D$ is a
lieu of $F_{B,C}$ iff $C$ is a lieu of $F_{A,D}$ (and symmetrically with $A$, $B$ exchanged).
**Lean:** none. Status: *ready*. Proof in the reading (one implication suffices by symmetry).

**2.4 — Proposition (p. 9).** The lieux of an oriented faille form a poset with distinct least
and greatest elements, dense, locally directed both ways — the structure of a segment of
chapter I.
**Lean:** none. Status: *gap*. Stated without proof; the reading sketches part b) with small
conical neighbourhoods.

*Unlabelled, pp. 14–15 (not in the count).* For any subset $A$ of any space $X$, the canonical
map $\mathrm{Riv}(A, X) \to \mathrm{Comp}(\tilde A)$ is injective, as the reading's footnote says,
with no hypothesis on $A$ or $X$; and $\mathrm{Riv}(A, X) = 0$ iff $A$ is open.
**Lean:** `toComp_injective`, `riv_one_eq_zero_iff` (also `toComp_mul`, `toComp_one`,
`isOpen_toSpecSet`) in `Grothendieck/Order/Folder156_2.lean`. The bijectivity for $X$
paracompact (Godement's theorem) is not formalised. The proof separates distinct germs by an
ultrafilter finer than the punctured neighbourhood filter, so no prime ideal theorem is invoked
separately.

## 4. Status table

| No. | Page | Label | Axioms | Lean | Status | Notes |
|---|---|---|---|---|---|---|
| 2.1 | 5 | Proposition | faille a)–c) | — | ready | Proof in the reading, after reduction to points. Failles not encoded. |
| 2.2 | 6 | Lemme | closed parts meeting in `c` | — | ready | `Z = Z′ ∪ Z″` is missing on the page. Needs a definition of conical neighbourhood. |
| 2.3 | 7 | Lemme | faille, lieu | — | ready | Proof in the reading. |
| 2.4 | 9 | Proposition | faille, lieu | — | gap | Stated without proof; the reading sketches b) with small conical neighbourhoods. |

## 5. Divergences and doubts

1. **Gap** (2.2, p. 6). The hypothesis $Z = Z' \cup Z''$ is missing; without it the statement
   has no content. Checked by hand (the reading adds it).
2. **Gap** (2.4, p. 9). No proof on the page. Checked by hand.
3. **False** (remark on bi-rives, p. 15). The page says that the two elements of a bi-rive are
   distinct « if $A$ is not empty »; the right condition is « $A$ not open », since
   $\mathrm{Riv}(A, X) = 0$ exactly when $A$ is open (`riv_one_eq_zero_iff`). For $A$ open,
   closed and non-empty the page's condition holds and the conclusion fails. The reading makes
   the correction.
