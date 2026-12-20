# Chapter II — Failles, lieux and rives (folder 156-2)

*Réalisations topologiques des réseaux*, chapter II, handwritten notes of 6–7 June 1986,
folder 156-2 (18 pages). Lean: `Grothendieck/Order/Folder156_2Failles.lean` (failles, lieux and
their order, pp. 1–9), `Grothendieck/Order/Folder156_2.lean` (the rives, pp. 14–15).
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

Mathlib has topological spaces, quotients, germs (`Filter.Germ`), clopen sets
(`TopologicalSpace.Clopens`) and ultrafilters, but no conical neighbourhoods, no failles and no
cutting along a subspace. The setting chosen: spaces are parts of an ambient topological space,
« open (closed) in $X$ » is `RelOpen X` (`RelClosed X`), and « $Y/B$ connected » is `ConnMod Y B`
(a part of $Y$ open and closed in $Y$ containing $B$ is all of $Y$). The cone $\mathrm{C\hat one}(S)$
is the quotient `Cone S` of $S \times [0, 1]$ (with an extra vertex, so that the cone on
$\emptyset$ is a point, p. 2, NB (2)); the base is compact, as both transcriptions read p. 1
(ours with doubt). A faille is `FailleABC` (conditions a)–c)) or `Faille` (a)–d)), a lieu
`IsLieu`, `IsLieuInt` (p. 4) or `IsLieuReg` (with the condition of p. 6). The rives of
pp. 14–15 are formalised separately: the germ ring $\mathrm{Riv}(A, X)$, the relative Stone
spectrum $\tilde A$, and the map $\mathrm{Riv}(A, X) \to \mathrm{Comp}(\tilde A)$.

## 2. Setting and notation

| His term | Current name | Lean |
|---|---|---|
| ouvert (fermé) dans $X$; $Y/B$ connexe | relatively open (closed); connected modulo $B$ | `RelOpen`, `RelClosed`, `ConnMod` |
| $\mathrm{C\hat one}(S)$, $V_t = tV$ (pp. 1–2) | cone, its levels | `Cone`, `Cone.level` |
| voisinage conique | conelike neighbourhood | `IsConeNbhd`, `HasConeNbhd` |
| $X/A$, régulièrement immergé (pp. 1–2) | quotient; the point $a$ has a conical neighbourhood | `Contract`, `RegImm` |
| faille $(X, \{A, B\})$, conditions a)–c), a)–d) (pp. 2–3) | a space with two ends, cobordism-like | `FailleABC`, `Faille` |
| lieu of a faille (p. 4), with the condition of p. 6 | separating part, « level set » | `IsLieu`, `IsLieuInt`, `IsSplit`, `IsLieuReg` |
| $U_{A,C}$, $X_{A,C}$ (pp. 4–5) | the sides of a lieu | `side`, `xSide` |
| $\mathcal{F}_C$, $C \le D$, lieux disjoints (pp. 8–9) | — | `lieuxF`, `LieuLe`, `LieuxDisj` |
| rives $\mathrm{Riv}(A, X)$ | germs along $A$ of locally constant $\mathbb{F}_2$-valued functions off $A$ | `Riv` |
| stalk of $j_* \mathbb{F}_2$ at $x$ | — | `Stalk` |
| $\tilde A$, relative Stone spectrum | — | `Spec` |
| $\mathrm{Comp}(\tilde A)$ | clopen sets | `TopologicalSpace.Clopens` |
| the map $(*)$ $\mathrm{Riv}(A,X) \to \mathrm{Comp}(\tilde A)$ | — | `toComp` |
| maille, nœud | cutting along a two-sided subspace | — |

## 3. Results, in the order of the pages

**2.1 — Proposition (p. 5).** For a faille $(X, \{A, B\})$ cut at a lieu $C$ distinct from the
ends, the two halves $(X_{A,C}, \{A, C\})$ and $(X_{B,C}, \{B, C\})$ again satisfy conditions a),
b), c) of failles.
**Lean:** `prop_p5`, `prop_p5_left`, `IsLieuInt.xSide_eq` in `Grothendieck/Order/Folder156_2Failles.lean`. Status: *proved*.
Condition d) of the faille is not used. $X_{A,C} = U_{A,C} \cup C$ (`xSide_eq`). His proof
(step a): $c$ not isolated; step b): both halves of condition c)), transposed from the reduced
faille to $X$ by saturated open and closed parts instead of contracting. For $c$ not isolated
the page uses « $X$ connexe »: right on the page, which has just reduced to $A$, $B$, $C$ points,
and a reduced faille is connected (NB of p. 3). What Lean avoids is the reduction itself (p. 3),
which is not formalised; without it the contradiction is with $(X \smallsetminus B)/A$
connected. In c) the page concludes « $X \smallsetminus \{c\}$ ne serait pas connexe » (both
transcriptions); the contradiction is with $(X \smallsetminus A)/B$ connected, as the reading
corrects.

**2.2 — Lemme (p. 6).** If $Z = Z' \cup Z''$ with $Z'$, $Z''$ closed meeting in a point $c$, then
$c$ has a conical neighbourhood in $Z$ iff it has one in $Z'$ and in $Z''$.
**Lean:** `LemmeP6Page`, `lemmeP6Page_false`, `lemme_p6`, `hasConeNbhd_glue`,
`hasConeNbhd_restrict`, `not_hasConeNbhd_rat` in `Grothendieck/Order/Folder156_2Failles.lean`. Status: *corrected*, for an
omitted hypothesis, not a mathematical error. Both transcriptions omit $Z = Z' \cup Z''$, which
the use on the same page ($X/C = X_{A,C}/C \cup X_{B,C}/C$) supplies. Without it the lemma fails
formally, through the degenerate $Z = \mathbb{Q}$, $Z' = Z'' = \{0\}$ (`lemmeP6Page_false`). With
it, true in both directions (`lemme_p6`), for cones with compact base; compactness is part of the
definition of p. 1, not an added hypothesis.
No proof on the page; the reading's footnote is followed: sufficiency glues the cones,
$\mathrm{C}(S') \vee \mathrm{C}(S'') = \mathrm{C}(S' \sqcup S'')$; necessity cuts the cone, the
segments $\{s\} \times {]0,1]}$ staying on one side, and the cone of a closed embedding is a closed
embedding (`Cone.isClosedEmbedding_map`).

**2.3 — Lemme (p. 7).** For two lieux $C \neq D$ of a faille, distinct from its ends, $D$ is a
lieu of $F_{B,C}$ iff $C$ is a lieu of $F_{A,D}$ (and symmetrically with $A$, $B$ exchanged).
**Lean:** `lemme_p7`, `lieuInt_xSide_iff`, `swap_aux` in `Grothendieck/Order/Folder156_2Failles.lean`. Status: *partial*. Proved
for the lieux of p. 4. For the lieux of p. 6 the regular immersion of $C$ in $X_{A,D}$ would follow
from the locality of regular immersion (p. 2, NB (1)), not formalised. His decomposition $X =
X_{a,c} \sqcup_c X_{c,d} \sqcup_d X_{d,b}$, in the form: $C$ is a lieu of $F_{A,D}$ iff $C \subset
U_{A,D}$ and $U_{A,C} \subset U_{A,D}$ (`lieuInt_xSide_iff`); the two sides of the lemma are then
complementary inclusions of sides (`swap_aux`). The same locality NB (1) makes our reading of
the condition of p. 6 (« immergé dans $X$ », `IsLieuReg`) and Book V's (« dans $U$ ») equivalent,
$U$ being an open neighbourhood of $C$ (`review/transcriptions.md`).

*Unlabelled, p. 7 (not in the count).* « Tout lieu d'une des failles composantes est un lieu de
$F$ »: false (`LieuComposantePage`, `lieuComposantePage_false`). In the « T » $[0,5] \times \{0\}
\cup \{1\} \times [0,2]$ with ends $(0,0)$, $(5,0)$ (`teeX`, a faille: `tee_faille`), $D =
\{(1,2), (3,0)\}$ is a lieu, $C = \{(2,0), (1,1)\}$ is a lieu of $F_{A,D}$, but in $X
\smallsetminus C$ the piece $\{1\} \times {]1,2]}$ reaches neither end. Lemme 2.3 survives because
it assumes $C$ a lieu of $F$. The ends and lieux of the « T » have neighbourhoods that are cones
on finitely many points, so d) and the condition of p. 6 hold too (checked by hand).
**Lean:** `tee_faille`, `tee_D_lieu`, `tee_E_lieu`, `tee_C_lieu_D` in `Grothendieck/Order/Folder156_2Failles.lean`.

*Unlabelled, p. 8 (not in the count).* « $C \le D$ ssi $\mathcal{F}_C \subset \mathcal{F}_D$. Cela
signifie simplement que $C \in \mathcal{F}_D$ »: the two definitions differ (`OrdreP8Page`,
`ordreP8Page_false`: in the « T », $D \le E$ with $E = \{(4,0)\}$, but $C \in \mathcal{F}_D
\smallsetminus \mathcal{F}_E$). They agree once $\mathcal{F}$ is cut down to lieux of $F$
(`lieuLe_iff_subset`), and the second definition is a partial order on the lieux. This is the
fault of p. 7 again: if every lieu of $F_{A,D}$ were a lieu of $F$, the two definitions would
agree (divergence 4).

**2.4 — Proposition (p. 9).** The lieux of an oriented faille, ordered by $C \le D$, form a poset
with least element $A$ and greatest element $B$ (a); b), b′), c): dense, locally directed both
ways (b), b′)), and c) dense — the structure of a segment of chapter I. NB (1): two lieux are
disjoint iff $x < y$ or $y < x$, and then the lieux between them are those of $F_{x,y}$; NB (2):
reversing the orientation reverses the order.
**Lean:** `PropP9`, `PropP9Page`, `prop_p9_refl_antisymm_a`, `lieuLe_iff`, `lieuLe_refl`,
`lieuLe_antisymm`, `lieuLe_trans`, `prop_p9_a`, `nb1_p9`, `Cone.exists_level_subset`,
`Cone.not_exists_level_subset_nat` in `Grothendieck/Order/Folder156_2Failles.lean`. Status: *partial*. `PropP9` is the
page's statement with its hypothesis, `∀ X A B, Faille X A B → PropP9Page X A B`; `PropP9Page`
has the three order axioms (transitivity included) and a), b), b′), c). Proved: $\le$ is
reflexive and antisymmetric and a) holds (`prop_p9_refl_antisymm_a`); for the lieux of p. 4 also
transitivity, the explicit form ($C \le D$ iff $C = A$, $D = B$, $C = D$, or $C \subset U_{A,D}$
and $U_{A,C} \subset U_{A,D}$, `lieuLe_iff`) and NB (1) (`nb1_p9`); NB (2) is the second conjunct of
`lemme_p7` for interior lieux, so it holds for the lieux of p. 4. Not proved: b), b′), c), and
transitivity for the lieux of p. 6. No
proof on the page; the reading derives them from the Example of p. 6 (the boundaries of small
conical neighbourhoods are lieux). What is missing (divergence 6): (1) the $V_t$ must form a
fundamental system of neighbourhoods of the vertex — true for a compact base
(`Cone.exists_level_subset`), false without it (`Cone.not_exists_level_subset_nat`, the cone on
$\mathbb{N}$), so « compact » on p. 1 is needed; (2) the boundary $S_t$ must be a lieu, regularly
immersed; (3) the locality of regular immersion (p. 2, NB (1)), for c) inside $F_{x,y}$ and for
transitivity on the lieux of p. 6. (2) and (3) are not formalised; no counterexample.

*Unlabelled, pp. 2–13 (not in the count).* Not formalised, with the reason:
- p. 2, NB (1), locality of regular immersion: the missing tool of 2.3 and 2.4 (divergence 6).
  NB (2), the case $A = \emptyset$: note that `RegImm X ∅` is false in Lean (it asks for a point of
  $A$), while NB (2) says the hypothesis holds for $A = \emptyset$; harmless, since p. 1 adds
  « non vide ». NB (3): see `review/transcriptions.md` (Book V's reading, « sous-espace modéré
  compact », is the true one). Margin NB (4), « $A$ ouvert ⇔ $a$ isolé ⇔ $S = \emptyset$ »
  (Book V).
- p. 3: c′) ⇒ c), and the converse for finitely many components (the modern reading gives both
  proofs; easy); « faille iff the contracted faille is one »; NB « faille réduite est connexe »;
  the margin of p. 4, $X' \smallsetminus \{a\}$, $X' \smallsetminus \{b\}$ connected and dense,
  not necessarily $X' \smallsetminus \{a, b\}$. The reduction to reduced failles itself.
- p. 4: the decomposition Li a) is unique — proved, `IsSplit.side_eq_left`. Margin NB: $A$, $B$
  connected ⇒ $U_{A,C}$, $U_{B,C}$ connected.
- p. 6: Exemple (the $S_{A,t}$ are lieux for small $t$); margin NB (reduction of a lieu to a point
  lieu); d) for the halves of 2.1.
- pp. 7–9: equivalences of categories for one, two and $n$ lieux (« pour mémoire »). p. 9 NB (2)
  is proved for the lieux of p. 4 (`lemme_p7`, second conjunct).
- p. 10: NB « compact triangulé admet une structure de faille ssi connexe et non réduit à un
  point »; the segment carries a unique reduced structure; margin, the structures $A = [0,\alpha]$,
  $B = [\beta,1]$ on $[0,1]$; two claims struck « Faux ! » by the author.
- pp. 11–13: Exemples 1)–3) and the product condition $C \times {]-1,1[}$.

*Unlabelled, pp. 16–18 (not in the count).* Mailles. Not formalised: the claim that $\tilde A$ is
then regularly immersed in $\tilde X$, with his own marginal « vérifier »; the construction
$\mathrm{Dec}_\beta(A, X)$; orientation; the compatibility (« comparables » in Book V) of two
mailles and its claimed symmetry (p. 18), where the text stops.

*Unlabelled, pp. 14–15 (not in the count).* For any subset $A$ of any space $X$, the canonical
map $\mathrm{Riv}(A, X) \to \mathrm{Comp}(\tilde A)$ is injective, as the reading's footnote says,
with no hypothesis on $A$ or $X$; and $\mathrm{Riv}(A, X) = 0$ iff $A$ is open, which is the
margin NB of p. 15 as Book V reads it, and makes the remark on bi-rives right as written:
« si $A$ n'est pas ouvert, $\rho \neq \rho'$ » (« vide » in our transcription, « ouvert » on the
facsimile; divergence 3).
**Lean:** `toComp_injective`, `riv_one_eq_zero_iff` (also `toComp_mul`, `toComp_one`,
`isOpen_toSpecSet`) in `Grothendieck/Order/Folder156_2.lean`. The bijectivity for $X$
paracompact (Godement's theorem: R. Godement, *Topologie algébrique et théorie des faisceaux*,
II, Théorème 3.3.1; G. Bredon, *Sheaf Theory*, 2nd ed., Theorem II.9.5; both for $A$ closed in
$X$ paracompact, and the page's $A$ is closed, heading of p. 14) is not formalised. Nor are
p. 14, NB 1) $\mathrm{Riv}(A, X) \simeq \mathrm{Comp}(S_{A,X})$ for $A$ regularly immersed, and
$\mathrm{Comp}(\tilde A) \simeq \Gamma(A, i_*\mathbb{F}_2)$. The proof separates distinct germs by an
ultrafilter finer than the punctured neighbourhood filter, so no prime ideal theorem is invoked
separately.

## 4. Status table

| No. | Page | Label | Axioms | Lean | Status | Notes |
|---|---|---|---|---|---|---|
| 2.1 | 5 | Proposition | faille a)–c) | `prop_p5` | proved | His proof, without contracting. d) not used. |
| 2.2 | 6 | Lemme | closed parts meeting in `c` | `lemmeP6Page_false`, `lemme_p6` | corrected | False without `Z = Z′ ∪ Z″` (`Z = ℚ`); true with it, cones with compact base. |
| 2.3 | 7 | Lemme | faille, lieu | `lemme_p7`, `lieuInt_xSide_iff` | partial | Proved for the lieux of p. 4; those of p. 6 need the locality NB (1) of p. 2. |
| 2.4 | 9 | Proposition | faille, lieu | `PropP9`, `prop_p9_refl_antisymm_a`, `lieuLe_iff`, `lieuLe_trans`, `prop_p9_a`, `nb1_p9`, `Cone.not_exists_level_subset_nat` | partial | Stated with its hypothesis (`PropP9`). Reflexivity, antisymmetry, a), NB (1) proved; transitivity for the lieux of p. 4. b), b′), c) not: they need « compact » (p. 1), boundaries of cones as lieux, and locality of regular immersion. |

## 5. Divergences and doubts

1. **False** (2.2, p. 6). Without the hypothesis $Z = Z' \cup Z''$ the lemma fails
   (`lemmeP6Page_false`); with it, it holds (`lemme_p6`).
2. **Gap** (2.4, p. 9). No proof on the page; order, a) and NB (1) are proved, b), b′), c) are not
   (divergence 6).
3. **Reading** (remark on bi-rives, p. 15). Our transcription reads that the two elements of a
   bi-rive are distinct « si $A$ n'est pas vide », which would be false ($A$ open, closed and
   non-empty). Book V reads « si $A$ n'est pas ouvert », and the facsimile has « ouvert » (a
   detached « o » and a word longer than « vide », checked on 20 December). With that reading the
   page is right: $\mathrm{Riv}(A, X) = 0$ exactly when $A$ is open (`riv_one_eq_zero_iff`),
   which is also the margin NB of p. 15 as Book V reads it (Riv is zero iff $A$ is open, as well
   as closed). Recorded in `review/transcriptions.md`.
4. **False** (pp. 7–8, unlabelled; one fault). « Tout lieu d'une des failles composantes est un
   lieu de $F$ » fails in the « T » (`lieuComposantePage_false`); as a consequence the two
   definitions of p. 8, « $\mathcal{F}_C \subset \mathcal{F}_D$ » and « $C \in \mathcal{F}_D$ »,
   differ (`ordreP8Page_false`); they agree on lieux of $F$ (`lieuLe_iff_subset`). The failure
   needs a disconnected lieu $D$ (here $\{(1,2), (3,0)\}$): in a reduced faille with $D$ a point
   the claim holds (hand check: write $X_{a,d} \smallsetminus C = W_a \sqcup W_d$; $W_a$ is open and
   closed in $X \smallsetminus C$, and its complement $W_d \cup U_{b,d}$ is connected, $U_{b,d}$
   having $d$ in its closure). What fails is his reduction « OPS réduits à des points », which
   does not preserve lieux: contracting $D$ closes the « T » into a loop in which $C$ is a lieu.
   His own quick remark, not a theorem; Lemme 2.3 is unaffected.
5. (Merged into 4.)
6. **Gap** (2.4 b), b′), c), p. 9). The fundamental system of cone neighbourhoods needs the base
   compact (« compact » on p. 1, doubtful in our transcription): `Cone.exists_level_subset`, and
   without it `Cone.not_exists_level_subset_nat`. That $S_t$ is a lieu regularly immersed, and the
   locality of regular immersion (p. 2, NB (1)), are not formalised. With `IsConeNbhd` asking the
   neighbourhood closed in $X/A$, the locality needs a small level $V_t$ closed in $X/A$: clear if
   $X/A$ is Hausdorff, not clear in general, so it may need a separation hypothesis and not only
   effort. Not settled.
7. **Misprint** (2.1, p. 5). Both transcriptions conclude « $X \smallsetminus \{c\}$ ne serait pas
   connexe »; the contradiction is with $(X \smallsetminus A)/B$ connected (`prop_p5`). Checked by
   hand.
