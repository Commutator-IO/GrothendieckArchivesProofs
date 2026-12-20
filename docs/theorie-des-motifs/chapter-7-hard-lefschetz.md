# Chapter 7 — Hard Lefschetz and the standard conjectures (folder 16)

*Formalisme algébrique des correspondances et algèbres de Poincaré-Hodge (cf conjectures
standard)*: handwritten notes, an annotated typescript and two carbon copies of letters, dated by
the archive 1966–1967, folder 16 (55 leaves; 41 of them in his hand or typed by him). Lean:
`Grothendieck/AlgebraicGeometry/Folder16.lean`, `Grothendieck/AlgebraicGeometry/Folder16Primitive.lean`,
`Grothendieck/AlgebraicGeometry/Folder16Problem5.lean`, `Grothendieck/AlgebraicGeometry/Folder16Graduation.lean`,
`Grothendieck/AlgebraicGeometry/Folder16Formulaire.lean`.
[Back to the register](README.md).

## 1. What the chapter does

The folder asks one question three times: given the operator $L$ that raises cohomological degree
by $2$ (cup product with a hyperplane class), when is the inverse of the hard Lefschetz
isomorphism $L^{n-i} : H^i \to H^{2n-i}$ « algebraic », that is, inside a given ring of operators?
Pages 2–17 (« Sur certains anneaux gradués », his §§1–8) forget the geometry: $\mathcal{E}$ is a
graded ring of endomorphisms of a graded module, the grading is carried by idempotents $\pi_i$, and
the question is when the grading projectors, the pseudo-inverse $\Lambda$ of degree $-2$ and the
projectors $\pi_{i,\alpha}$ of the primitive decomposition lie in $\mathcal{E}$ (Théorème of
p. 9), with a universal ring $\Phi_0$ (n° 7) and a negative answer to « does $L$ alone suffice? »
(p. 16). Page 21 gives a six-dimensional algebra where $L'^3 = L^3 \neq 0$ and $L'$ is not
Lefschetz. Pages 24–28 axiomatise « algèbres de Hodge d'ordre 2 ». Pages 32–41 (an annotated
typescript, « Formulaire de $L$, $\Lambda$ », then manuscript) compare $X$ with a smooth
hyperplane section $Y$ and reduce the Lefschetz-type conjecture $C(X)$ to $C(Y)$ plus a condition
in the critical dimension. Two letters to Coates (pp. 43–49, dated « 4.1.67 » and « 6.1.1966 »)
state these reductions as Propositions, give the Cayley–Hamilton argument (an arbitrary algebraic
isomorphism $H^{2n-i} \to H^i$ suffices under rationality of characteristic polynomials), and
introduce weak variants $A'$, $A''$. Pages 50–54 prove a Lemme on a ring of endomorphisms that
contains the Lefschetz inverses.

Mathlib has graded rings, idempotents, exterior algebras, `IsSl2Triple`, characteristic
polynomials and Cayley–Hamilton; it has no Weil cohomology with hyperplane sections, no algebraic
correspondences and no standard conjectures. The setting chosen in Lean: a ring $E$ graded by
orthogonal idempotents $\pi_a$, $a \in [0, 2n]$ (`Graduation`, `Homogene`), a subring
$\mathcal{E}$, and the primitive decomposition read inside $E$ (`DecompositionPrimitive`); all
over $\mathbb{Z}$, with no module. Page 49 is treated inside a classical Weil cohomology theory of
an external Stacks library (Stacks 0FGV), with hard and weak Lefschetz, $L = \varphi_*\varphi^*$
and the projection formula as explicit hypotheses. For pages 32–48 only the algebra is
formalised (`Folder16Formulaire.lean`): $H^*(X)$ as above, $H^*(Y)$ a second module, $\varphi^*$,
$\varphi_*$ linear maps, and the formulas of the page that rest on weak Lefschetz for $Y$ taken
as hypotheses, named after their page.

The letters of the conjectures are those of the pages (January 1967), not Kleiman's: $A(T)$ is
the Lefschetz statement on algebraic classes of $T$ (Kleiman's $A$), $A^0(T)$ its
critical-dimension case, $B(X)$ homological = numerical equivalence (Kleiman's $D$), $C(X)$ the
Lefschetz-type conjecture, the inverse of $L^{n-i}$ is algebraic (Kleiman's $B$), $D(X)$ the
Künneth conjecture, the Künneth projectors are algebraic (Kleiman's $C$), and $I$ the index
(Hodge-type) condition. Two pages fix the reading of $D$: p. 45 says that for $\dim X = 3$ it is
not known « even in car 0 » whether $D(X)$ holds, while in characteristic $0$ and dimension $3$
the pages know $A$ (p. 46), which with the index gives homological = numerical; and on p. 47,
$D_\chi(X)$ makes characteristic polynomials of algebraic endomorphisms rational, which is the
trace formula applied to the Künneth projectors. On p. 43–44, « A + index implies B » and
$C(X) = (A(X\times X) + A(Y\times Y) + \dots)$ fix $B$ and $C$. On p. 39, $D(Y)$ stands rather
for the algebraicity of the primitive projectors of $Y$. Versions of this register before
20 December 2026 read $D$ as homological = numerical, which pp. 45 and 47 exclude. The index $\chi$ (Book II reads
$\ell$) is the cohomology theory.

## 2. Setting and notation

| His term | Current name | Lean |
|---|---|---|
| $\mathcal{E}^*$, graded ring of endomorphisms of $M^*$ | graded subring of $\operatorname{End}(M)$ | `Subring`, inside a ring `E` |
| $\pi_i$, projection on $M^i$; relations (1.1) | orthogonal idempotents of sum $1$ | `Graduation` |
| $\mathcal{E}^{(\nu)}$, (1.3), (1.4) | homogeneous part of degree $\nu$ | `Homogene` |
| $L \in \mathcal{E}^{(2)}$, condition $(6.1)_i$ | hard Lefschetz operator | an element of degree 2 |
| $w_i$ of $(4.4)_i$, $(6.3)_i$ | one-sided inverses of $L^{n-i}$ | hypotheses `h₁`, `h₂` |
| $P^i$, $\pi_{i,\alpha}$ (6.4) | primitive decomposition | `DecompositionPrimitive`, `blocPrimitif` |
| $\Lambda$ of degree $-2$, (6.7), (6.15) | pseudo-inverse of $L$ (not the $\mathfrak{sl}_2$ adjoint) | `pseudoInverse` |
| $M_0$, $\xi_0$, $L_0$, $\Lambda_0$, $\Phi_0$ (n° 7) | exterior algebra model | `M₀`, `xi₀`, `L₀`, `Λ₀` |
| algèbre de Hodge d'ordre 2, $(\varphi, \psi, Q)$ | graded algebra $k, V, k\xi \oplus W, \check V, k\xi^2$ | `DonneesHodge`, `AlgHodge` |
| $\chi$ (p. 26), $(\tilde W, \tilde Q, \alpha, \xi)$ | quadrilinear form, reformulation | `DonneesHodge.chi`, `reformulation` |
| $\varphi : Y \to X$, $\varphi^*$, $\varphi_*$ | hyperplane section, restriction, Gysin map | `sectionPushforward`, `pullback` of the Weil theory |
| $p^X_i$ (p. 32) | projection on $P^i(X)$ ($i \le n$), on the top $L^{n-i'}P^{i'}$ ($i = 2n - i' > n$) | — |
| $E^{n-1}$ (p. 33) | evanescent part, $\operatorname{Ker}(\varphi_* : H^{n-1}(Y) \to H^{n+1}(X))$ | — |
| $A^0$, $A'$, $A''$, $A'^0$, $A''^0$ (p. 49) | Lefschetz conditions on algebraic classes | `AZero`, `APrime`, `APrimeZero`, `ADoublePrime`, `ADoublePrimeZero` |
| « algébrique » (pp. 47–48) | induced by an algebraic correspondence | membership in given sets of maps |

## 3. Results, in the order of the pages

Page numbers are the archive's; « his p. » is his own pagination of pp. 2–17. Our transcription is
`transcripts/16/batch-0{1,2,3}.fr.tex`; the second transcription is Book II (scan = page + 1,
checked on pp. 2 and 12). The modernised reading is `transcripts/16/16.modern.tex`.

**16.1 — §§1–2 (pp. 2–3).** If the $\pi_i$ (almost all zero) satisfy (1.1) — orthogonal
idempotents of sum $1$ — then (1.3) defines a grading of the ring $\mathcal{E}$:
$\mathrm{pr}_\nu$ are orthogonal projectors of sum $1$, $\mathcal{E}^{(\nu)}\mathcal{E}^{(\nu')}
\subset \mathcal{E}^{(\nu+\nu')}$, $u \in \mathcal{E}^{(\nu)} \iff u\pi_i = \pi_{i+\nu}u$ (1.4),
and $\mathcal{E} = \bigoplus \pi_j \mathcal{E} \pi_i$.
**Lean:** `Graduation.homogene_mul`, `composante`, `composante_homogene`, `composante_of_homogene`,
`composante_composante`, `sum_composante`, `homogene_iff_comm`, `eq_sum_blocs` in
`Grothendieck/AlgebraicGeometry/Folder16.lean` and `Grothendieck/AlgebraicGeometry/Folder16Graduation.lean`. Status: *proved*. $\mathrm{pr}_\nu$ is
`composante`; it is homogeneous of degree $\nu$, the identity on $\mathcal{E}^{(\nu)}$, the
$\mathrm{pr}_\nu$ are orthogonal and sum to $1$ over $\nu \in [-2n, 2n]$; (1.4) is an
equivalence. Lean assumes the $\pi_a$ vanish outside $[0, 2n]$, which the page only adds at
(3.0); « almost all zero » is the same up to a shift.

**16.2 — §3, uniqueness (pp. 4–5).** Under (3.0) ($\pi_i = 0$ outside $[0, 2n]$),
$\mathcal{E}^{(0)}$ is the commutant of the $\pi_i$, so the $\pi_i$ are orthogonal idempotents of
the commutative ring $\mathfrak{z}\mathcal{E}^{(0)}$; knowing the $\pi_\alpha$ for $\alpha \notin
[i, 2n-i]$ gives $\mathcal{E}^{2n-i}_i$; conditions $(3.1)_i$, $(3.2)_i$ on annihilators then
determine $\pi_i$, $\pi_{2n-i}$, hence the whole family by descending induction.
**Lean:** `Condition31`, `Condition32`, `bloc_eq`, `unicite_projecteurs` in `Grothendieck/AlgebraicGeometry/Folder16Graduation.lean`. Status:
*proved*. His proof is followed: two gradings with the same homogeneous elements, both satisfying
$(3.1)_i$, $(3.2)_i$, are equal (`bloc_eq` is « la connaissance des $\pi_\alpha$ … implique la
connaissance de $\mathcal{E}^{2n-i}_i$ »). The leaves write $u_i$, $u_{2n-i}$ where $\pi_i$,
$\pi_{2n-i}$ are meant. The conditions are needed for both families: see 16.8.

**16.3 — §4 (pp. 5–6).** For $\mathcal{E} \subset \operatorname{End}(M^*)$: $(4.1)_i$ and
$(4.2)_i$ give $(3.1)_i$, $(3.2)_i$; both follow from $(4.3)_i$ (some $v \in
\mathcal{E}^{2n-i}_i$ is an isomorphism $M^i \to M^{2n-i}$); $(4.4)_i$ (one-sided inverses
$v_i$, $w_i$) implies $(3.1)_i$ and $(3.2)_i$ inside $\mathcal{E}$ alone, with no module.
**Lean:** `condition_quatre_quatre`, `unicite_projecteurs_of_quatre_quatre` in `Grothendieck/AlgebraicGeometry/Folder16Graduation.lean`. Status:
*partial*. $(4.4)_i \Rightarrow (3.1)_i, (3.2)_i$ is proved by his argument of p. 6, and with it
uniqueness when (4.4) holds for both families. The module statements $(4.1)$–$(4.3)$ are not
stated (a line each, checked by hand: for $u$ central of degree $0$, $u$ commutes with $\pi_i$, so
$(4.1)$ gives $\pi_iu = 0$ and $(4.2)$ gives $u\pi_{2n-i} = 0$).

**16.4 — §5, existence (p. 7, « 5 bis »).** If $\mathcal{E}$ lies in a graded over-ring
$\mathcal{F}$ where the $\pi_i$ satisfy (1.1), (1.3), (3.0), and $(4.4)_i$ holds for all $i$ with
$v_i, w_i \in \mathcal{E}$, then $\pi_i \in \mathcal{E}$ for all $i$ (5.1).
**Lean:** `projecteurs_mem` in `Grothendieck/AlgebraicGeometry/Folder16.lean`. Status: *proved*.
His proof is followed: $v'_i = \pi_{2n-i}v_i\pi_i$, $w'_i = \pi_i w_i \pi_{2n-i}$, $w'_iv'_i =
\pi_i$, descending induction. Over $\mathbb{Z}$; no hypothesis beyond the page.

**16.5 — n° 6, $(6.1)$–$(6.3)$ (p. 8).** $(6.1)_i$ ($L^{n-i} : M^i \to M^{2n-i}$ an isomorphism)
gives $(4.1)_i$, $(4.2)_i$, hence uniqueness of the $\pi_i$; $(6.1)_i$ and $(6.2)_i$ (the inverse
is induced by an element of $\mathcal{E}^{-(2n-2i)}$) together are equivalent to the internal
condition $(6.3)_i$, which is a case of $(4.4)_i$ and so gives $\pi_i \in \mathcal{E}$.
**Lean:** `lefschetz_module_iff`, `Condition61`, `Condition62` in `Grothendieck/AlgebraicGeometry/Folder16Graduation.lean`;
`projecteurs_mem_lefschetz` in `Grothendieck/AlgebraicGeometry/Folder16.lean`;
`seule_famille_fausse`, `unicite_lefschetz` in `Grothendieck/AlgebraicGeometry/Folder16Graduation.lean`. Status: *corrected*. The equivalence
$(6.1)_i \wedge (6.2)_i \iff (6.3)_i$ is proved for $\mathcal{E} \subset \operatorname{End}(M)$, and
$(6.3) \Rightarrow \pi_i \in \mathcal{E}$. « Donc l'unicité des $\pi_i$ en termes de la structure
graduée de $\mathcal{E}^*$ » is false as stated (16.8, `seule_famille_fausse`); what holds is
uniqueness among the gradings for which $L$ is Lefschetz (`unicite_lefschetz`).

**16.6 — (6.4), the primitive decomposition (p. 8).** $(6.1)$ gives $M^i \simeq P^i + LP^{i-2} +
\cdots$ ($i \le n$) and $M^{2n-i} \simeq L^{n-i}P^i + \cdots$; $\pi_{i,\alpha}$ is the projection
on $L^\alpha P^{i-2\alpha}$. The page says « Nous avons vu » and gives no proof.
**Lean:** `decomposition_primitive_existe`, `decomposition_primitive_unique` in
`Grothendieck/AlgebraicGeometry/Folder16Primitive.lean`. Status: *proved*, in the ring form:
from $(6.3)_i$ in $E$ (which is $(6.1)$ when $E = \operatorname{End}(M)$) the blocks
$p_{j,\beta} = L^\beta p_j w_j L^{n-j-\beta}\pi_{j+2\beta}$ form a primitive decomposition, unique.
The formulas for $p_j$ and $p_{j,\beta}$ are the edition's, not his.

**16.7 — Théorème (p. 9).** Equivalent: (i) $(6.1)_i$, $(6.2)_i$ for all $i$ and $\pi_i \in
\mathcal{E}$; (ii) $(6.3)_i$ for all $i$; (iii) $(6.1)_i$ for all $i$ and $\Lambda \in
\mathcal{E}^{(-2)}$ (6.6). Dém.: (i) ⇔ (ii) is clear, (iii) ⇒ (i) by $w_i = \Lambda^{n-i}$.
**Lean:** `critere_lefschetz`, `critere_lefschetz_decomposition`, `lefschetz_of_pseudoInverse`,
`lefschetz_iff_pseudoInverse` in `Grothendieck/AlgebraicGeometry/Folder16.lean` and
`Grothendieck/AlgebraicGeometry/Folder16Primitive.lean`. Status: *proved*, in the ring form: (ii)
in $\mathcal{E}$ ⇔ some $\Lambda \in \mathcal{E}$ of degree $-2$ satisfies (6.7)
(`lefschetz_iff_pseudoInverse`). Lean reads « $\Lambda$ » as the pseudo-inverse characterised by
(6.7), which the page writes as (vi) and then strikes; (6.5), which should define $\Lambda$ on $M$,
is left as dots on the page. His proof is followed for (iii) ⇒ (i) ($w_i = \Lambda^{n-i}$) and
(i) ⇒ (iii) (formulas (6.11)–(6.13)). The reading restores the theorem with (iv) in place of (iii)
as third equivalent clause; see Divergence 2.

**16.8 — Théorème, « Ces conditions impliquent de plus » (iv), (v) (p. 9).** Under (i)–(iii):
(iv) every $\pi_{i,\alpha} \in \mathcal{E}$; (v) the $\pi_i$ are the only family in $\mathcal{E}$
satisfying (1.1) and (1.3).
**Lean:** `projecteurs_primitifs_mem` in `Grothendieck/AlgebraicGeometry/Folder16.lean`;
`seule_famille_fausse`, `unicite_lefschetz` in `Grothendieck/AlgebraicGeometry/Folder16Graduation.lean`. Status: *corrected*. (iv) is proved by his
double induction (6.7′), (6.8), (6.8′). (v) is false: in $\Phi_0$ for $n = 1$ ($M_2(\mathbb{Z})
\times \mathbb{Z}$, basis $\pi_0, \pi_1, \pi_2, L, \Lambda$; equivalently the subring of
$\operatorname{End}(\mathbb{Z}^3)$ it spans), $L$ satisfies (6.3), and $\pi'_0 = \pi_0 + \pi_1$,
$\pi'_1 = 0$, $\pi'_2 = \pi_2$ satisfy (1.1), (3.0) and have exactly the same homogeneous elements in
every degree, so (1.3) and (1.4) hold for them. Corrected: the $\pi_i$ are the only grading for which
$L$ satisfies (6.3) (`unicite_lefschetz`, from 16.2 and 16.3); $\pi'$ fails $(3.1)_0$.

**16.9 — Formulas (6.9)–(6.13) (pp. 10–12).** $\pi_{i,\alpha} = L^\alpha w_{i-2\alpha}
L^{n-i+\alpha}(1 - \sum_{\alpha'>\alpha}\pi_{i,\alpha'})$ (6.9), $\pi_{2n-i,\alpha} =
L^{n-i}\pi_{i,\alpha}w_i$ (6.10), $\Lambda = \sum \Lambda\pi_{j,\alpha}$ (6.11), $\Lambda\pi_{i,0} =
0$ and $\Lambda\pi_{i,\alpha} = L^{\alpha-1}w_{i-2\alpha}L^{n-i+\alpha}\pi_{i,\alpha}$ (6.12),
$\Lambda\pi_{2n-i,\alpha} = L^{n-i+\alpha-1}w_{i-2\alpha}L^\alpha\pi_{2n-i,\alpha}$ (6.13).
**Lean:** `formule_bas`, `formule_haut`, `pseudoInverse`, `mul_pseudoInverse`,
`pseudoInverse_mul` in `Grothendieck/AlgebraicGeometry/Folder16.lean`. Status: *proved*.
`formule_haut` carries an extra factor $\pi_{2n-i}$ on the right; `pseudoInverse` is (6.11)–(6.13)
summed block by block, and satisfies both relations (6.7). The factor $L^{\alpha-1}$ of (6.12) is
confirmed on the facsimile (our transcription) and read the same in Book II.

**16.10 — « à prouver que (iv) implique (ii) » (p. 12, margin; « Démonstration à fournir »).**
**Lean:** `reciproque_trois_un_fausse`, `projecteurs_mem_of_primitifs` in
`Grothendieck/AlgebraicGeometry/Folder16.lean`. Status: *refuted*. In $E = M_2(R)$ (any nonzero
commutative $R$, $\mathbb{Z}$ included), $n = 1$, $L = e_{21}$, $\mathcal{E}$ the lower-triangular
matrices: $(6.1)$ holds, $L$, the $\pi_a$ and all $\pi_{i,\alpha}$ lie in $\mathcal{E}$, but no $w
\in \mathcal{E}$ satisfies $wL\pi_0 = \pi_0$. The counterexample meets the page's hypotheses (a
graded subring of $\operatorname{End}(R^2)$ graded in degrees $0$, $2$). The part he says suffices,
$\pi_i = \pi'_i$, does hold (`projecteurs_mem_of_primitifs`).

**16.11 — Remarque, (6.14) and (6.15) (pp. 12–13).** The eight formulas (6.14) (with
$\Lambda^{n-i+2\alpha}$ in place of $w_{i-2\alpha}$) determine $\Lambda$ and the $\pi_{i,\alpha}$
uniquely from $L$ and the $\pi_i$; the last four may be replaced by (6.15) $L\Lambda = 1 -
\sum_{i \le n}\pi_{i,0}$, $\Lambda L = 1 - \sum_{j \ge n}\pi_{j,0}$.
**Lean:** `decomposition_primitive_unique` in `Grothendieck/AlgebraicGeometry/Folder16Primitive.lean`;
`inverse_unique_sur_haut`, `pseudoInverse_congr`, `pseudoInverse_unique_of_formules`,
`pseudo_inverse_unique_degre` in `Grothendieck/AlgebraicGeometry/Folder16Graduation.lean`. Status: *proved*. The $\pi_{i,\alpha}$ are unique; formulas
5–8 of (6.14), read block by block, determine $\Lambda$, because the inverse of $L^{n-i}$ on
$M^{2n-i}$ is unique (`inverse_unique_sur_haut`); (6.15) with the degree $-2$ determines
$\Lambda$, with no hypothesis $\Lambda L \Lambda = \Lambda$ (which `pseudo_inverse_unique` of
`Folder16.lean` adds). The page writes $\Lambda \in \mathcal{E}^{(2)}$ (both transcriptions);
degree $-2$ is meant.

**16.12 — Question (p. 13).** Give a synthetic system of relations between $L$, $\Lambda$ alone,
and relations expressing the $\pi_i$ as non-commutative polynomials in $L$, $\Lambda$, that
define $\Lambda$ from $L$ and the $\pi_i$.
**Lean:** none. Status: *not formalised*: a question, left open on the page, with no statement
to prove. The table of $\Phi_0$ (16.14) is an answer in his own terms. The edition's computation
`commutateur_pseudo_inverse` shows that $[L, \Lambda]$ only sees the ends of the chains (not in
the count).

**16.13 — n° 7, the exterior model (p. 13).** For $M_0$ free of rank $2n$ over $\mathbb{Z}$ with a
non-degenerate $\xi_0 \in \Lambda^2 M_0$, $L_0 = \xi_0 \wedge -$ and $\Lambda_0 = \xi_0^*
\lrcorner -$ on $\Lambda M_0$: $\operatorname{End}_\mathbb{Z}(\Lambda M_0)$ with $L_0$ satisfies
(6.1), and $\Lambda_0$ is the associated operator.
**Lean:** `lambda0_L0_un`, `lambda0_L0_un_ne_un`, `not_exists_xi₀_pow_mul_eq_vol`,
`L₀_pow_ne_vol` in `Grothendieck/AlgebraicGeometry/Folder16.lean`. Status: *refuted* for $n \ge 2$.
Over $\mathbb{Z}$, $L_0^n$ does not reach the top class ($\xi_0^n = n!\cdot\mathrm{vol}$), so (6.1)
fails; and $\Lambda_0 L_0(1) = n \neq 1$, so the contraction is not the pseudo-inverse of (6.15)
for $n \neq 1$ (characteristic $0$). The page holds for $n = 1$. The corrected form (over
$\mathbb{Q}$, with $\Lambda_0$ in the sense of (6.15)) is the reading's and is not formalised. The
Lean attributes say « 16, 16 » for `lambda0_L0_un`, `lambda0_L0_un_ne_un`; the statement is on
p. 13 (Divergence 7).

**16.14 — $\Phi_0$ (p. 14).** $\Phi_0 = \mathbb{Z}[L_0, \Lambda_0]$ is a free $\mathbb{Z}$-module
on the $\varphi^{\beta,\alpha}_i$ ($0 \le i \le n$, $0 \le \alpha, \beta \le 2n - i$), with the
multiplication table $\varphi^{\beta',\alpha'}_{i'}\varphi^{\beta,\alpha}_i = \delta_{ii'}
\delta_{\beta\alpha'}\varphi^{\beta',\alpha}_i$, independent of $(M_0, \xi_0)$; « $\mathbb{Z}$ can
be replaced by any ring ».
**Lean:** `HomPhi0`, `HomPhi0.decomposition`, `HomPhi0.L_mul`, `HomPhi0.Λ_mul` in `Grothendieck/AlgebraicGeometry/Folder16Graduation.lean`;
`DecompositionPrimitive.pow_mul_eq_zero` in `Grothendieck/AlgebraicGeometry/Folder16.lean`.
Status: *partial*. The table is taken as the definition of $\Phi_0$: a homomorphism $\Phi_0 \to
E$ is a family satisfying it (`HomPhi0`), and in it $L_0$, $\Lambda_0$ act as on the chains. The index
range is $\alpha, \beta \le n - i$: for $n - i < \beta$, $L^\beta$ kills $P^i$
(`DecompositionPrimitive.pow_mul_eq_zero`), so the page's range $2n - i$ adds zero elements. The
free module itself is not built; over $\mathbb{Z}$ inside $\operatorname{End}(\Lambda M_0)$ the
$\varphi$'s do not exist for $n \ge 2$ (16.13).

**16.15 — Proposition (pp. 14–15).** For $\mathcal{E} \subset \operatorname{End}(M^*)$ graded and
$L \in \mathcal{E}^{(2)}$, equivalent: (i) $L$ satisfies the Lefschetz condition and $\Lambda \in
\mathcal{E}$; (ii) there is a graded ring homomorphism $\varphi : \Phi_0 \to \mathcal{E}$ with
$\varphi(L_0) = L$, $\varphi(\pi_i) = \pi_i$. It is then unique and carries $\Lambda_0$,
$\pi_{i,\alpha}$, $\varphi^{\beta,\alpha}_i$ to their namesakes.
**Lean:** `proposition_page_14`, `lefschetz_of_homPhi0`, `homPhi0_unique`, `Lefschetz.homPhi0`,
`Lefschetz.elem_mul_elem` in `Grothendieck/AlgebraicGeometry/Folder16Graduation.lean`; `pseudo_inverse_unique` in
`Grothendieck/AlgebraicGeometry/Folder16.lean`. Status: *proved*, in the ring form, with
$\Phi_0$ given by its basis and table (16.14). (i) ⇒ (ii): $\varphi^{\beta,\alpha}_j \mapsto
L^\beta p_j w_j L^{n-j-\alpha}\pi_{j+2\alpha}$ (the edition's formula; the table comes from
`descente`). (ii) ⇒ (i): the image of $\Lambda_0$ satisfies (6.7), as his crossed-out proof says;
the images of the $\varphi^{\beta,\beta}_j$ are the primitive decomposition. Uniqueness: by
16.11.

**16.16 — Cor. (p. 16).** If $u : \Phi_0 \to \mathcal{E}$ with $u(L_0) = L$ and $u(\pi_i) =
\pi_i$ defining the grading exists, $u$ and the $\pi_i$ are unique; given the $\pi_i$, $u$ exists
iff for all $0 \le i \le n$ some $w_i \in \mathcal{E}^{-(2n-2i)}$ has $(w_iL^{n-i} - 1)
\pi_{2n-i} = 0$; then $\Lambda$, $\pi_{i,\alpha}$ are characterised by (6.14).
**Lean:** `cor_page_16_tel_quel`, `seule_famille_fausse`, `proposition_page_14`, `homPhi0_unique`,
`unicite_lefschetz` in `Grothendieck/AlgebraicGeometry/Folder16Graduation.lean`. Status:
*corrected*. Two clauses fail. The first sentence (the $\pi_i$ « déterminés de façon unique » by
the graded ring structure through (1.1) and (1.3)) is the false clause (v) of p. 9 again: with
$\mathcal{E} = \Phi_0$, $n = 1$, $u = \mathrm{id}$, the hypotheses of the Cor. hold and the family
$\pi'$ of `seule_famille_fausse` also satisfies (1.1) and (1.3) (Divergence 17). What holds is
uniqueness among the gradings for which $L$ is Lefschetz, i.e. for which some $u$ exists
(`unicite_lefschetz`). Then the criterion: as written (both transcriptions: $\pi_i$ struck, $\pi_{2n-i}$
written) the criterion is false: in $\Phi_0$ for $n = 1$, $L$ is Lefschetz but $L\pi_2 = 0$, so no
$w_0$ has $(w_0L - 1)\pi_2 = 0$. With the two conditions of $(6.3)_i$ it is
`proposition_page_14`; $u$ is unique (`homPhi0_unique`).

**16.17 — Question, « Non » (p. 16).** Without giving the grading, is a homomorphism $\Phi_0 \to
\mathcal{E}$ with $u(L_0) = L$ determined (Book II: « au plus un »)? No: for $n = 1$, $\Phi_0$ has
basis $\pi_0, \pi_1, \pi_2, L, \Lambda$ and $\mathbb{Z}[L] = \mathbb{Z} + \mathbb{Z}L$; $L$ and the
$\pi_i$ must be given together.
**Lean:** `question_non`, `Lefschetz.map` in `Grothendieck/AlgebraicGeometry/Folder16Graduation.lean`. Status: *proved*. In $\Phi_0$ for $n = 1$
($L^2 = 0$), conjugation by the unit $1 + L$ fixes $L$, moves $\pi_0$ to $\pi_0 + L$, and carries the
Lefschetz data to Lefschetz data for another grading.

**16.18 — n° 8, necessary conditions (p. 17).** Names: « anneau de correspondances
lefschetzien », « élément de Lefschetz », « co-élément lefschetzien ». A chain of necessary
conditions for a Lefschetz element: $\mathcal{E}^{(2n)} \neq 0$, $\mathcal{E}^{(-2n)} \neq 0$,
$\pi_0 \neq 0$, $\pi_{2n} \neq 0$, $L^n \neq 0$, $\Lambda^n \neq 0$.
**Lean:** `Lefschetz.conditions_necessaires` in `Grothendieck/AlgebraicGeometry/Folder16Graduation.lean`. Status: *proved*. For a Lefschetz element
the six conditions are all equivalent (with $w_0$ for $\Lambda^n$; $\Lambda^n$ is a $w_0$ by
`lefschetz_of_pseudoInverse`), so every arrow of either transcription holds (ours: $1) \iff 1')
\iff \pi_0 \neq 0 \Rightarrow 2') \iff 3) \iff 3')$; Book II: $1) \iff 1') \iff 2) \iff 2')$, then
$3) \Rightarrow 3')$). The page breaks off (« On a parfois … »).

**16.19 — N.B., duality (p. 17).** $L$ is deduced from $\Lambda$ as $\Lambda$ from $L$, by
symmetry of degrees and passage to the opposite ring (transposition).
**Lean:** `Lefschetz.dual`, `dualite`, `Graduation.reverse` in `Grothendieck/AlgebraicGeometry/Folder16Graduation.lean`. Status: *proved*. $\Lambda$ is
a Lefschetz element for the reversed grading $\pi'_a = \pi_{2n-a}$, with inverses $L^{n-i}$;
reversing the degrees suffices, the opposite ring is not needed.

**16.20 — Normalisation of Lefschetz elements (p. 21).** If $L'^n = \alpha L_0^n$ and
$\Lambda'^n = \beta\Lambda_0^n$, then $\alpha\beta = 1$; so for $L$ Lefschetz $L^n$ is a basis
of $\mathcal{E}^{(2n)}$ and $\Lambda^n$ of $\mathcal{E}^{(-2n)}$ (when $\mathcal{E}^{(2n)}$ is
free of rank one).
**Lean:** `Lefschetz.base_degre_max`, `Lefschetz.coeff_unique`, `Lefschetz.alpha_beta`,
`Lefschetz.alpha_beta_eq_one` in `Grothendieck/AlgebraicGeometry/Folder16Graduation.lean`. Status: *proved*. His computation; $L^n$ is a basis of
$\mathcal{E}^{(2n)}$ over $\pi_0\mathcal{E}\pi_0$, and $\alpha\beta = 1$ when $k\pi_0$ is free. The
next sentence (« On sait prouver une réciproque … $\mathcal{E}$ projectif de type fini ») is not
proved and reads differently in Book II; it is recorded under Divergence 9, not counted.

**16.21 — The algebra of dimension 6 (p. 21).** Generated in degree 2 by $L$, $L'$ with $L^4 =
0$, $L'^2 = LL'$, $L^2L' = L^3$, $L^3L' = 0$, basis $1 \mid L, L' \mid L^2, LL' \mid L^3$: $L$ is
Lefschetz, $L'$ is not, although $L'^3 = L^3$.
**Lean:** `six_relations`, `six_base`, `six_lefschetz`, `six_pas_lefschetz` in `Grothendieck/AlgebraicGeometry/Folder16Graduation.lean`. Status:
*proved*, as the regular representation on $\mathbb{Z}^6$ (by `decide`): the relations hold, the six
monomials are independent and their span is stable under $L$, $L'$; $L$ satisfies (6.3) for the
grading by degree ($n = 3$); $L'$ kills $L - L'$, so no $w$ has $wL'\pi_2 = \pi_2$. That the
relations present this algebra (no further relation) is checked by hand. Its middle pairing is
degenerate (`six_non_gorenstein`, finding `16-page-21-not-gorenstein`, not on the page).

**16.22 — Algèbres de Hodge d'ordre 2, the law (p. 24).** $H^* = k, V, k\xi + W, \check V,
k\xi^2$ is determined by $\varphi$ (alternating on $V$), $\psi : \Lambda^2V \to W$, $Q$ (symmetric
on $W$); the products listed; any choice gives an anticommutative law with unit $1$.
**Lean:** `DonneesHodge`, `DonneesHodge.mul`, `DonneesHodge.produits`,
`DonneesHodge.produit_force`, `DonneesHodge.one_mul`, `DonneesHodge.mul_one`,
`DonneesHodge.mul_comm_of_pair`, `DonneesHodge.mul_anticomm_of_impair`,
`DonneesHodge.mul_self_of_impair` in `Grothendieck/AlgebraicGeometry/Folder16.lean`. Status:
*proved*, over any commutative ring. `produit_force` adds that the $H^1 \times H^2$ product is
the only one compatible with associativity and the pairing $H^1 \times H^3$ (the edition's).

**16.23 — Associativity (p. 24).** The law is associative iff $\varphi(x,y)\varphi(t,z) +
Q(\psi(x,y),\psi(t,z)) = \varphi(t,x)\varphi(y,z) + Q(\psi(t,x),\psi(y,z))$.
**Lean:** `DonneesHodge.assoc_iff`. Status: *proved*. Only the triple $H^1 \times H^1 \times H^1$
is not automatic.

**16.24 — Lefschetz condition (p. 24).** $\xi^2 : H^0 \to H^4$ always an isomorphism; $\xi : H^1
\to H^3$ is one iff $\varphi$ is non-degenerate.
**Lean:** `DonneesHodge.lefschetz_iff`. Status: *proved*. $V$ finite-dimensional, which the page
states on p. 26.

**16.25 — Poincaré condition (p. 24).** $H^0 \times H^4$ and $H^1 \times H^3$ always perfect;
$H^2 \times H^2 \to H^4$ non-degenerate iff $Q$ is.
**Lean:** `DonneesHodge.poincare_iff`. Status: *proved*. No finiteness needed.

**16.26 — Cas particulier (p. 26).** If $(xy)(zt) = 0$ for all $x, y, z, t$ (image of $\alpha$
isotropic): for $Q$ non-degenerate, $W \neq 0$, $k$ algebraically closed, there is an isotropic
line $D \subset k\xi + W$ not in $W$, and $\alpha$ given by a non-degenerate alternating map $V
\times V \to D$; « alors $\varphi$ sera aussi non isotrope … ».
**Lean:** `exists_isotrope`, `donneesIsotropes`, `cas_particulier` in `Grothendieck/AlgebraicGeometry/Folder16Graduation.lean`. Status: *partial*. The
isotropic line exists ($\xi + w_0$, $Q(w_0, w_0) = -1$; characteristic $\neq 2$), and the algebra
with $\psi(x, y) = \varphi(x, y)w_0$ has all products $(xy)(zt)$ zero, is associative, and satisfies
the Lefschetz and Poincaré conditions when $\varphi$, $Q$ are non-degenerate. The trailing clause
is unreadable on both transcriptions (ours marks « non isotrope » doubtful) and is not counted.

**16.27 — The form $\chi$ and the reformulation (p. 26).** $xyzt = \chi(x,y,z,t)\xi^2$ defines an
alternating quadrilinear form; the form induced by $Q \oplus 1$ on $\Lambda^2V$ factors through
$\Lambda^4V$; the data become (a) $V$, (b) $\chi$, (c) $(\tilde W, \tilde Q, \alpha)$ extending
$\chi'$, (d) $\xi$ with $Q(\xi,\xi) = 1$; non-degeneracy: $Q$ and $\varphi(x,y) =
Q(\alpha(x\wedge y),\xi)$.
**Lean:** `DonneesHodge.chi_eq`, `DonneesHodge.chi_alt`, `DonneesHodge.identite_iff_chi`,
`reformulation`, `reformulation_spec`. Status: *proved*. The page says $\chi$ alternating without
linking it to associativity; Lean proves associativity ⇔ $\chi$ alternating.

**16.28 — The example $\chi = \varphi^2$, $\alpha = \mathrm{id}$ (p. 28).** $\check\varphi^{(2)}$
defines an endomorphism $u$ of $\Lambda^2V$; « l'orbite sous $u$ des éléments $\xi$ et
$\check\varphi$ … peuvent être infinis, si $\dim V \ge 4$ (ou 6?) », with spans of unbounded
dimension.
**Lean:** none. Status: *not formalised*: an interrupted sketch on both transcriptions, whose
claim cannot be reconstructed (orbits of a linear map on a finite-dimensional space span a
finite-dimensional space; what « infinis » means is not clear).

**16.29 — Formulaire A), (1)–(3) (p. 32).** $\operatorname{Im}L_X = \bigcap_{i \le n}
\operatorname{Ker}p^X_i$, $\operatorname{Ker}L_X = \sum_{i \ge n}\operatorname{Im}p^X_i$, and
transposed for $\Lambda_X$; hence $p^X_iL_X = 0$ ($i \le n$), $L_Xp^X_i = 0$ ($i \ge n$), the
same for $\Lambda_X$, and $p^X_nL_X = L_Xp^X_n = p^X_n\Lambda_X = \Lambda_Xp^X_n = 0$.
**Lean:** `DecompositionPrimitive.bas_mul_L`, `DecompositionPrimitive.L_mul_haut`,
`DecompositionPrimitive.haut_mul_lambda`, `DecompositionPrimitive.lambda_mul_bas`,
`mem_range_L_iff`, `L_apply_eq_zero_iff`, `mem_range_lambda_iff`, `lambda_apply_eq_zero_iff` in
`Grothendieck/AlgebraicGeometry/Folder16Formulaire.lean`. Status: *proved*, from the primitive decomposition and (6.7), with $\Lambda_X$ of degree $-2$
(the degree is used for $\Lambda_Xp^X_i = 0$). $p^X_i$ is the projection on $P^i$ for $i \le n$ and
on the top $L^{i-n}P^{2n-i}$ for $i \ge n$. The kernels are stated as « $x$ is the sum of its
components on the tops (bottoms) ».

**16.30 — Formulaire B), (4) (p. 32).** $\Lambda_XL_X = \mathrm{id} - \sum_{n \le i \le
2n}p^X_i$, $L_X\Lambda_X = \mathrm{id} - \sum_{0 \le i \le n}p^X_i$ (bounds corrected in ink).
**Lean:** `mul_pseudoInverse`, `pseudoInverse_mul` in `Grothendieck/AlgebraicGeometry/Folder16.lean`.
Status: *proved*. This is (6.7) for $H^*(X)$: the pseudo-inverse built from the inverses of
$L^{n-i}$ satisfies it; hard Lefschetz for $X$ is the hypothesis (6.3).

**16.31 — Formulaire C), (5)–(7) (p. 32).** $\varphi_*\Lambda_Y\varphi^* = \mathrm{id}_X -
\sum_{0 \le i \le 2n}p^X_i = (\Lambda_XL_X + L_X\Lambda_X) - \mathrm{id}_X + p^X_n$;
$T_X = \mathrm{id}_X + \varphi_*\Lambda_Y\varphi^*$; $L_X^2\Lambda_X + 2L_X\Lambda_XL_X +
\Lambda_XL_X^2 = L_XT_X + T_XL_X$.
**Lean:** `sommeExtremites`, `formule_cinq`, `formule_sept` in `Grothendieck/AlgebraicGeometry/Folder16Formulaire.lean`. Status: *partial*. The second
equality of (5) and the deduction of (7) from (5) and (3) are proved; the first equality of (5)
is 16.37.

**16.32 — Corollaire (p. 32).** $(A(X \times X)$ and $C(Y))$ implies $C(X)$; margin: $A^0(X
\times X)$ suffices.
**Lean:** none. Status: *not formalised: it needs a smooth hyperplane section, weak Lefschetz and the decomposition of $H^*(Y)$, which Mathlib does not have*, nor algebraic cycles on $X \times X$. The page gives no proof;
the identity (7) it rests on is `formule_sept`.

**16.33 — Prop. (p. 33).** $P^i(X) \xrightarrow{\sim} P^i(Y)$ for $i \le n - 2$,
$P^{n-1}(X) \hookrightarrow P^{n-1}(Y)$, $P^i(X) = \operatorname{Ker}\varphi^i$ for $i \ge n$.
**Lean:** none. Status: *not formalised: it needs a smooth hyperplane section, weak Lefschetz and the decomposition of $H^*(Y)$, which Mathlib does not have*. From weak and hard Lefschetz (his diagrams).

**16.34 — The decomposition of $H^*(Y)$ (pp. 33–35).** $\varphi^*$ is an isomorphism on the
bihomogeneous pieces except $P^{n-1}$; the cokernel is $E^{n-1} = P^{n-1}(Y)/\operatorname{Im}
P^{n-1}(X) \simeq \operatorname{Ker}(\varphi_* : H^{n-1}(Y) \to H^{n+1}(X))$; $H^*(Y) \simeq
\bigoplus_{i+j \le n-1}L^j_XP^i(X) \oplus E^{n-1}$, on which $\varphi_*$ is $L_X$ on the first part
and zero on $E^{n-1}$.
**Lean:** none. Status: *not formalised: it needs a smooth hyperplane section, weak Lefschetz and the decomposition of $H^*(Y)$, which Mathlib does not have*. Book II reads three « Cor » where ours reads « Car »
(Divergence 10).

**16.35 — Corollaire and projection formulas (p. 35).** $\operatorname{Ker}\varphi_* \simeq
E^{n-1}$, $\operatorname{Im}\varphi_* = \operatorname{Im}L_X = \bigcap_{i \le n}
\operatorname{Ker}p^X_i$; $p^X_i\varphi_* = 0$ ($i \le n$), $p^X_j\varphi_* =
\varphi_*p^Y_{j-2}$ ($j \ge n+1$); $\varphi^*L_X = L_Y\varphi^*$, $L_X\varphi_* = \varphi_*L_Y$,
$\varphi_*\varphi^* = L_X$, $\varphi^*\varphi_* = L_Y$.
**Lean:** none. Status: *not formalised: it needs a smooth hyperplane section, weak Lefschetz and the decomposition of $H^*(Y)$, which Mathlib does not have*. The projection formula and $\gamma(Y) = \xi_X$ are hypotheses
in `Folder16Problem5.lean`; $\varphi_*\varphi^* = L_X$, $L_X\varphi_* = \varphi_*L_Y$ and
$p^X_n\varphi_* = 0$ are hypotheses of `formule_encadree_q` and `formule_page_41`.

**16.36 — $L_Y$, $\Lambda_Y$ through the identification (p. 37).** $\Lambda_Y$ vanishes on
$E^{n-1}$ and agrees with $\Lambda_X$ elsewhere; $\varphi_*\Lambda_Y = \Lambda_X\varphi_*$, then
refined to $\varphi_*\Lambda_Y = (\mathrm{id} - \sum_{i \le n-1}p^i_X)\Lambda_X\varphi_*$;
$\Lambda_Y\varphi^* = \varphi^*\Lambda_X(\mathrm{id} - \sum_{j \ge n+1}p^j_X)$.
**Lean:** none. Status: *not formalised: it needs a smooth hyperplane section, weak Lefschetz and the decomposition of $H^*(Y)$, which Mathlib does not have*. The last formula is the hypothesis named h37 in
`formule_encadree_q` and `formule_encadree`. The first line of the list is partly illegible.

**16.37 — The boxed formula (p. 39).** $\varphi_*\Lambda_Y\varphi^* = q = \mathrm{id}_X -
\sum_{j}p^j_X$, $\varphi_*\Lambda^m_Y\varphi^* = q\Lambda^{m-1}_Xq$, $\varphi^*\Lambda_X\varphi_* =
\mathrm{id}_Y - p_E$, hence $\Lambda_Y = \varphi^*\Lambda_X^2\varphi_*$.
**Lean:** `formule_encadree_q`, `formule_encadree` in `Grothendieck/AlgebraicGeometry/Folder16Formulaire.lean`. Status: *partial*. His derivation is
proved: from $\varphi_*\varphi^* = L_X$ and the formula of p. 37, $\varphi_*\Lambda_Y\varphi^* = q$;
from it, $\varphi^*\Lambda_X\varphi_* = \mathrm{id}_Y - p_E$ and $\Lambda_Yp_E = 0$ (hypotheses),
$\Lambda_Y = \varphi^*\Lambda_X^2\varphi_*$, using $p^X_j\Lambda_X = 0$ ($j \ge n$). The formulas
of p. 37 and $\varphi^*\Lambda_X\varphi_* = \mathrm{id}_Y - p_E$ rest on the decomposition of
$H^*(Y)$ (16.34, 16.36); the formula for $\Lambda^m_Y$ is not formalised.

**16.38 — « Donc $C(X)$ implique $C(Y)$ » (p. 39).** « équivaut à » struck, « implique » written.
**Lean:** `C_X_implique_C_Y` in `Grothendieck/AlgebraicGeometry/Folder16Formulaire.lean`. Status: *partial*. With « algebraic » a class of maps stable
under composition containing $\varphi^*$, $\varphi_*$, $\Lambda_X$, the boxed formula gives
$\Lambda_Y$ algebraic; the hypotheses are those of 16.37.

**16.39 — $\varphi_*p^{i,j}_Y\varphi^* = p^{i,j+1}_X$ (p. 39).** Hence $D(Y)$ makes the
$p^{i,j}_X$ with $j \ge 1$ algebraic; only the $p^i_X$ remain; « Mais ».
**Lean:** none. Status: *reading to check*. As written the left side maps $L^j_XP^i$ to
$L^{j+1}_XP^i$ and is not a projector; both transcriptions mark an insertion « $L$ ? » (Book II « $L$ »
or « $\Lambda$ ») between $p^{i,j}_Y$ and $\varphi^*$; Book II reads the range $i + j < n - 1$, ours
$\le n - 1$. With $\Lambda_Y$ inserted, $\varphi_*p^{i,j}_Y\Lambda_Y\varphi^* = p^{i,j+1}_X$ (checked
by hand on the decomposition of 16.34: $\varphi^*$, $\Lambda_Y$, $\varphi_*$ send $L^{j+1}_XP^i$ to
$L^{j+1}_YP^i$, $L^j_YP^i$, $L^{j+1}_XP^i$); with $L_Y$ it is not a projector. The range decides
as much as the letter: $L^{j+1}_YP^i(Y)$ can be non-zero only for $j + 1 \le (n - 1) - i$, so with
$\Lambda_Y$ the identity holds for $i + j < n - 1$ (Book II's range) and fails for $i + j = n - 1$
(ours), where $\varphi^*$ kills the top $L^{n-i}_XP^i(X)$. The reading that makes the identity
true is therefore $\Lambda_Y$ inserted with $i + j < n - 1$; it also fits his conclusion that only
the $p^i_X$ remain. The status stays *reading to check* until the facsimile is read
(`review/transcriptions.md`).

**16.40 — The reduction (p. 41).** Given $C(Y)$, $C(X)$ ⇔ for $i \le n-1$ the left inverse
$\psi^i_\xi = \Lambda_X\varphi_*|H^i(Y)$ of $\varphi^i$ is algebraic ⇔ $\Lambda_X\varphi_*$ is
algebraic; $(\Lambda_X\varphi_*)L_Y + L_X(\Lambda_X\varphi_*) =
(\varphi_*\Lambda_Y\varphi^* + \mathrm{id}_X)\varphi_*$; hence $C(X) \iff [C(Y)$ and $A^0(X \times
Y)]$, and $C(X) \iff (A^0(X\times Y)$ and $A^0(Y \times Z)$ and …$)$ along a chain of smooth
hyperplane sections.
**Lean:** `formule_page_41` in `Grothendieck/AlgebraicGeometry/Folder16Formulaire.lean`. Status: *partial*. The identity is proved from (4), (5),
$L_X\varphi_* = \varphi_*L_Y$ and $p^X_n\varphi_* = 0$. The equivalences need algebraic cycles on
$X \times Y$ and the primitivity of the class of $\Lambda_X\varphi_*$; not formalised. The reading
writes the descent as « ⟹ »; both transcriptions have « ⟺ » (Divergence 12).

**16.41 — Proposition, letter of 4.1.67 (p. 44).** For $X$ polarised, equivalent: (i)
$C_\chi(X)$; (ii) $C_\chi(Y)$ and $A_\chi(X \times X)$; (ii bis) the same with $A^0$; (iii)
$C_\chi(Y)$ and $A_\chi(X \times Y)$; (iii bis) with $A^0$; (iv) $C_\chi(Y)$ and the left inverses
$H^i(Y) \to H^i(X)$ ($i \le n-1$) algebraic; (iv bis) the transposed condition.
**Lean:** none. Status: *not formalised: it needs a smooth hyperplane section, weak Lefschetz and the decomposition of $H^*(Y)$, which Mathlib does not have*, nor algebraic cycles on products. Proof sketched on p. 45; its
algebraic steps are those of 16.31, 16.37, 16.40.

**16.42 — Corollaire, (v), (vi) (pp. 44–45).** The conditions are also equivalent to $A_\chi(X
\times X)^0 + A_\chi(Y \times Y)^0 + \cdots$, and to $A_\chi(X \times Y)^0 + A_\chi(Y \times Z)^0
+ \cdots$.
**Lean:** none. Status: *not formalised*: by induction from 16.41, which is not formalised.

**16.52 — N.B. in the margin (p. 45).** $(\varphi^*\Lambda_X)L_X + L_Y(\varphi^*\Lambda_X) =
\varphi^*(\varphi_*\Lambda_Y\varphi^* + \mathrm{id}_X)$, the transpose of the identity of p. 41
(16.40). Numbered last so that the numbers already cited stay valid.
**Lean:** `formule_marge_page_45` in `Grothendieck/AlgebraicGeometry/Folder16Formulaire.lean`.
Status: *partial*. The identity is proved from (4), the margin of (5), $\varphi^*L_X =
L_Y\varphi^*$ and $\varphi^*p^X_n = 0$ ($P^n(X) = \operatorname{Ker}\varphi^*$, 16.33), the last two
taken as hypotheses, as for 16.37 and 16.40.

**16.43 — Proposition, letter of « 6.1.1966 » (p. 47).** $C(X)$ ⇔ (a) $D_\chi(X)$ and for each
$i < n$ some algebraic isomorphism $H^{2n-i}(X) \to H^i(X)$ ⇔ (b) characteristic polynomials of
algebraic endomorphisms of $H^i(X)$ have rational coefficients, and such isomorphisms exist.
**Lean:** `inverse_mem_of_charpoly`, `inverse_Lefschetz_algebrique` in
`Grothendieck/AlgebraicGeometry/Folder16.lean`. Status: *partial*. (b) ⇒ $C$ is proved by his
Cayley–Hamilton argument, « algebraic » read as membership in sets of linear maps stable under
composition and $F$-scalars, with the inverse of $L^{n-i}$ only required to be algebraic. Lean's
hypothesis `hD` is the rationality of characteristic polynomials (the first clause of (b)); the
docstrings call it $D(X)$, which it is not. (a) ⇒ (b) (« I sketched already ») is not formalised,
and no proof is on these leaves. « Of course $C_\chi(X)$ implies a) » includes $C(X) \Rightarrow
D(X)$, not on these leaves either. With $D$ the Künneth conjecture, this is Kleiman's « $B$
implies $C$ », true in every characteristic (S. Kleiman, *Algebraic cycles and the Weil
conjectures*, in *Dix exposés sur la cohomologie des schémas*, 1968, and *The standard
conjectures*, in *Motives*, Proc. Sympos. Pure Math. 55, 1994). The leaf writes the Cayley–Hamilton relation in $u$
for $w$.

**16.44 — NB, characteristic 0 (p. 48).** In characteristic 0, $C(X)$ ⇔ existence of algebraic
isomorphisms $H^{2n-i}(X) \to H^i(X)$.
**Lean:** `rationalite_car_zero`, `inverse_algebrique_car_zero` in `Grothendieck/AlgebraicGeometry/Folder16Formulaire.lean`. Status: *partial*: the
comparison with rational cohomology, which is the content of the NB, is the hypothesis `h𝒜`;
what is proved is the linear-algebra form of 16.43 after it (as for 16.43 and 16.45): when the
algebraic endomorphisms of $V = K \otimes_F V_0$ come from $F$-linear maps of $V_0$ (in characteristic $0$, algebraic correspondences act on rational Betti
cohomology; this comparison is the hypothesis), their characteristic polynomials have coefficients
in $F$, so any algebraic isomorphism $H^{2n-i} \to H^i$ makes the inverse of $L^{n-i}$
algebraic. The converse is the case $u = \Lambda^{n-i}$.

**16.45 — Corollary (p. 48).** If $X$, $X'$ satisfy $C_\chi$ and $u : H^i(X) \to H^{i+2j}(X')$
is an algebraic isomorphism, $u^{-1}$ is algebraic; consequently $x$ is algebraic when $u(x)$ is
($i$ even).
**Lean:** `inverse_Lefschetz_algebrique` in `Grothendieck/AlgebraicGeometry/Folder16.lean`;
`classe_algebrique_of_image` in `Grothendieck/AlgebraicGeometry/Folder16Formulaire.lean`. Status: *partial*. His argument is
`inverse_Lefschetz_algebrique` with $v := u$ and $u :=$ the transpose $u'$, and the consequence is
`classe_algebrique_of_image`. Two inputs are hypotheses: an algebraic $u' : H^{i+2j}(X') \to
H^i(X)$ that is an isomorphism (he gets it from $C$, identifying both sides with their duals), and
the rationality of characteristic polynomials (« by the previous argument », i.e. condition b) of
16.43, which he draws from $D(X)$, not from $C$).

**16.46 — The « complete yoga » (p. 48).** The category of motives should be semi-simple;
« down on earth », $C(X)$ with the index relation $I(X \times X)$ should make the ring of
correspondence classes semi-simple, giving the left and right inverses sought.
**Lean:** none. Status: *conjecture*: semi-simplicity of motives for homological equivalence,
stated as an expectation. Settled since for numerical equivalence (Jannsen 1992); the step 10 map
of the conjectures gives the references.

**16.47 — $A'$, $A''$ and their critical cases (p. 49).** $A'_\chi(X)$: if $2i \le n - 1$, a class
of $H^i(X)$ whose image in $H^i(Y)$ is algebraic is algebraic; $A''_\chi(X)$: if $2i \ge n - 1$,
every algebraic class of $H^{i+2}(X)$ is the image of an algebraic class of $H^i(Y)$;
$A'^0$, $A''^0$ in the critical dimension; they are trivially implied by $A_\chi(X)$, resp.
$C_\chi(Y)$.
**Lean:** `APrime`, `APrimeZero`, `ADoublePrime`, `ADoublePrimeZero`, `aPrimeZero_of_aPrime`,
`aDoublePrimeZero_odd_of_aDoublePrime`, `aPrimeZero_of_aZero`, `aDoublePrimeZero_odd_of_aZero`
in `Grothendieck/AlgebraicGeometry/Folder16Problem5.lean`. Status: *partial*. Lean indexes by
codimension ($H^{2r}$) where the page writes $H^i$; $A^0 ⇒ A'^0$ is proved under $L =
\varphi_*\varphi^*$ and hard Lefschetz (hypotheses), and $A^0(X) ⇒ A''^0(X)$ for $n$ odd — the page
has $C(Y) ⇒ A''$, which is not formalised. For $n$ even the page's $A''^0$ ($2i = n - 2$) lies
outside the range $2i \ge n - 1$ of $A''$. The page's proof of $C(Y) \Rightarrow A''$ (« we take
$y = \Lambda_Y\varphi^+(x)$ ») has a gap: by (5), $\varphi_*\Lambda_Y\varphi^*x = x -
\sum_ip^X_ix$, which for $x$ in the critical degree $n + 1$ ($n$ odd) misses the top component
$L_XP^{n-1}(X)$ of $x$ (Divergence 19).

**16.48 — The remark: $A^0$ from $A'^0 + A''^0$ (p. 49).** $A_\chi(T)^0$ follows from
$A'_\chi(T)^0$ and $A''_\chi(T)^0$, by factoring the critical operator through $\varphi^*$ and
$\varphi_*$.
**Lean:** `aZero_odd_iff`, `odd_step_fails_without_splitting`,
`lefschetz_surj_of_aPrimeZero_even`, `aZero_even_of`, `aZero_of`, `split_even`, `split_odd`,
`split_odd_circular` in `Grothendieck/AlgebraicGeometry/Folder16Problem5.lean` and
`Grothendieck/AlgebraicGeometry/Folder16.lean`. Status: *partial*. Inside a classical Weil
cohomology theory, with hard and weak Lefschetz, $L = \varphi_*\varphi^*$ and the projection
formula as hypotheses: for $n$ odd the step holds if the algebraic classes of the middle degree of
$Y$ split along $\operatorname{Im}\varphi^* \oplus \operatorname{Ker}\varphi_*$, and this
hypothesis cannot be dropped in linear algebra (`odd_step_fails_without_splitting`, a model, not a
variety, so not a refutation); for $n$ even $A'^0 + A''^0$ give only the first half, and
$A'^0(X)$, the next case of $A''(X)$ and $A^0(Y)$ give $A^0(X)$. Finding
`16-weak-variants-imply-strong`.

**16.49 — Proposition (p. 49).** $C_\chi(X) \iff C_\chi(Y) + A'_\chi(X \times X)^0 + A''_\chi(X
\times X)^0$, hence by induction the conjunction of $A'^0$, $A''^0$ for $X \times X$, $Y \times Y$,
…; the same with $X \times Y$, $Y \times Z$, ….
**Lean:** none. Status: *not formalised*: it rests on 16.48, whose step needs a splitting
hypothesis the page does not give (`odd_step_fails_without_splitting`), on 16.41 (not
formalised), and on algebraic cycles on $X \times X$. Book II hesitates between « $C$ » and « $A$ »
for the first letter.

**16.50 — Lemme (pp. 50–54).** $A$ a ring of endomorphisms of $H^*(X)$ stable under homogeneous
components (total degree) and transposition, $\zeta \in A$, and for $0 \le i < n$ some $u_i \in A$
with $u_i\zeta^{n-i} = \mathrm{id}$ on $H^i(X)$: then $A$ contains « $L$ » and the projections on
the elementary factors $\zeta^jP^i$.
**Lean:** `lefschetz_of_transposition`, `lemme_page_50`, `composante_mul_proj` in `Grothendieck/AlgebraicGeometry/Folder16Graduation.lean`. Status:
*proved*, in the ring form ($\zeta$ of degree 2, a transposition $\tau$ of $E$ with
$\tau(\pi_a) = \pi_{2n-a}$, $\tau(\zeta) = \zeta$): $A$ contains the $\pi_a$, the primitive
projectors and $\Lambda$ (the reading's $\Lambda$ for « $L$ »). His proof has a gap: « $\zeta^{n-k}T_k$
est nul sur $H^j$, $j \neq k$ » does not follow from the definition of $T_k$ (it keeps the band
$[k, 2n-k]$). The Lean proof follows no. 5 instead: the component of degree $-(2n-2i)$ of $u_i$ is
a left inverse on $H^i$, that of $\tau(u_i)$ a right inverse on $H^{2n-i}$, they agree there
(`inverse_unique_sur_haut`), and `projecteurs_mem` applies. Stability of $A$ under $\tau$ is not
needed. Book II inserts « $u_i$ de degré $-2(n-i)$ » and a margin « (et réciproqt) ».

**16.51 — Corollaire (p. 50).** Equivalent: (i) « $L$ » algebraic; (ii) for $1 \le i \le n$ an
algebraic correspondence induces the inverse $H^{2n-i}(X) \to H^i(X)$; then the projections on the
elementary factors and on the $H^i(X)$ are algebraic.
**Lean:** `corollaire_page_50`, `lemme_page_50` in `Grothendieck/AlgebraicGeometry/Folder16Graduation.lean`. Status: *proved*, in the ring form of
16.50, with « algebraic » the subring $A$ (algebraic correspondences are stable under homogeneous
components, by codimension, and under transposition). The operator inverted in (ii) is read
« $\zeta^i$ » (ours, doubtful) and « $J^i$ » (Book II); $\zeta^{n-i}$ is meant, as a left inverse on
$H^i$. Range: the page has $1 \le i \le n$ (Book II: $1 \le i < n$ or $\le n$, doubtful),
`corollaire_page_50` has $i < n$. Both cover the degrees $0, \dots, n - 1$ if $\zeta^i$ is read as
$H^{n-i} \to H^{n+i}$ (index from the middle); read literally as $H^{2n-i} \to H^i$, the page's
range would miss $i = 0$ and its $i = n$ would be trivial. `corollaire_page_50_le` takes $i \le n$
in degrees: the added case $i = n$ ($\zeta^0$ on $H^n$, inverted by $1$) changes nothing.

### Not in the count

- Pp. 18 and 20: two leaves (numbered 45 and 42) of a typescript of another text (Picard scheme,
  Néron–Severi, $\ell$-adic exact sequences), corrected by him. P. 19: a sheet of calculations on
  $L$, $\Lambda$ (« $\Lambda = P(L$ »).
- Foreign leaves: pp. 22, 25, 27, 29, 34, 36, 38, 40 (unrelated typescripts used as paper), 23
  (blank), 42 (galley of EGA IV § 18.11), 51, 53, 55 (Bourbaki « Tribu » n° 65); covers 30, 31.
- The unlabelled lists of known facts in the letters (pp. 43–46: independence of $\chi$ and of the
  polarisation in characteristic 0; $C(X)$ for $\dim X \le 2$; $\pi_0, \pi_1, \pi_{2n-1},
  \pi_{2n}$ algebraic; $A(X)$ for $\dim X \le 4$ in characteristic 0; Hodge 1938). To be taken up
  in step 10.
- Lean declarations of the edition's comparisons, attributed to pages where they are not stated:
  `sl2_normalisation` (« 16, 9 »), `identification_seulement_si` and
  `commutateur_pseudo_inverse` (« 16, 16 »), on the difference between the folder's pseudo-inverse
  and the $\mathfrak{sl}_2$ normalisation.

## 4. Status table

| No. | Page | Label | Content | Assumes | Lean | Status | Notes |
|---|---|---|---|---|---|---|---|
| 16.1 | 2–3 | §§1–2, (1.1)–(1.4) | idempotents define a grading | (1.1) | `composante`, `sum_composante`, `homogene_iff_comm`, `eq_sum_blocs` | proved | Support $[0, 2n]$ assumed. |
| 16.2 | 4–5 | §3, (3.1), (3.2) | uniqueness of the $\pi_i$ | (3.0) | `unicite_projecteurs` | proved | His proof; $u_i$ for $\pi_i$ on the leaf. |
| 16.3 | 5–6 | §4, (4.1)–(4.4) | sufficient conditions for (3.1), (3.2) | — | `condition_quatre_quatre` | partial | $(4.1)$–$(4.3)$ not stated. |
| 16.4 | 7 | §5, (5.1) | $\pi_i \in \mathcal{E}$ from $(4.4)$ | over-ring $\mathcal{F}$ | `projecteurs_mem` | proved | His proof. |
| 16.5 | 8 | (6.1)–(6.3) | Lefschetz condition, internal form | — | `lefschetz_module_iff`, `seule_famille_fausse`, `unicite_lefschetz` | corrected | « Donc l'unicité » false as stated. |
| 16.6 | 8 | (6.4) | primitive decomposition | (6.1) | `decomposition_primitive_existe`, `decomposition_primitive_unique` | proved | Not proved on the page; edition's formulas. |
| 16.7 | 9 | Théorème (i)–(iii) | Lefschetz in $\mathcal{E}$ ⇔ $\Lambda \in \mathcal{E}$ | — | `critere_lefschetz`, `critere_lefschetz_decomposition`, `lefschetz_iff_pseudoInverse` | proved | $\Lambda$ read through (6.7). |
| 16.8 | 9 | Théorème (iv), (v) | consequences | (i)–(iii) | `projecteurs_primitifs_mem`, `seule_famille_fausse`, `unicite_lefschetz` | corrected | (v) false; true among Lefschetz gradings. |
| 16.9 | 10–12 | (6.9)–(6.13) | formulas for $\pi_{i,\alpha}$, $\Lambda$ | (6.3) | `formule_bas`, `formule_haut`, `pseudoInverse`, `mul_pseudoInverse`, `pseudoInverse_mul` | proved | |
| 16.10 | 12 | margin | (iv) ⇒ (ii) | — | `reciproque_trois_un_fausse`, `projecteurs_mem_of_primitifs` | refuted | Lower-triangular $2 \times 2$ matrices. |
| 16.11 | 12–13 | Remarque, (6.14), (6.15) | $L$, $\pi_i$ determine $\Lambda$, $\pi_{i,\alpha}$ | — | `decomposition_primitive_unique`, `pseudoInverse_unique_of_formules`, `pseudo_inverse_unique_degre` | proved | No $\Lambda L \Lambda = \Lambda$ needed. |
| 16.12 | 13 | Question | synthetic relations in $L$, $\Lambda$ | — | — | not formalised | A question; open on the page. |
| 16.13 | 13 | n° 7 | exterior model satisfies (6.1), $\Lambda_0$ associated | — | `lambda0_L0_un_ne_un`, `not_exists_xi₀_pow_mul_eq_vol`, `L₀_pow_ne_vol` | refuted | For $n \ge 2$; attribute says p. 16. |
| 16.14 | 14 | n° 7 | $\Phi_0$ free on $\varphi^{\beta,\alpha}_i$ | — | `HomPhi0`, `DecompositionPrimitive.pow_mul_eq_zero` | partial | Range $n - i$; free module not built. |
| 16.15 | 14–15 | Proposition | Lefschetz ⇔ hom $\Phi_0 \to \mathcal{E}$, unique | — | `proposition_page_14`, `homPhi0_unique` | proved | $\Phi_0$ by its basis and table. |
| 16.16 | 16 | Cor. | $u$ unique; existence criterion | — | `cor_page_16_tel_quel`, `seule_famille_fausse`, `proposition_page_14`, `homPhi0_unique`, `unicite_lefschetz` | corrected | Uniqueness of the $\pi_i$ by (1.1), (1.3) false (as p. 9 (v)); $(w_iL^{n-i} - 1)\pi_{2n-i}$ misprint. |
| 16.17 | 16 | Question, « Non » | $L$ alone does not fix $u$ | — | `question_non` | proved | Conjugation by $1 + L$. |
| 16.18 | 17 | n° 8 | necessary conditions $L^n \neq 0$ … | — | `Lefschetz.conditions_necessaires` | proved | All six equivalent; both readings hold. |
| 16.19 | 17 | N.B. | duality $L \leftrightarrow \Lambda$ | — | `Lefschetz.dual`, `dualite` | proved | Reversed grading, no opposite ring. |
| 16.20 | 21 | — | $\alpha\beta = 1$; $L^n$ a basis | Lefschetz | `Lefschetz.base_degre_max`, `Lefschetz.alpha_beta` | proved | His computation. |
| 16.21 | 21 | — | algebra of dimension 6 | — | `six_relations`, `six_lefschetz`, `six_pas_lefschetz` | proved | Not Gorenstein. |
| 16.22 | 24 | Algèbres de Hodge d'ordre 2 | the law | $\varphi, \psi, Q$ | `DonneesHodge`, `DonneesHodge.mul`, `DonneesHodge.produits`, `DonneesHodge.produit_force`, `DonneesHodge.one_mul`, `DonneesHodge.mul_one`, `DonneesHodge.mul_anticomm_of_impair` | proved | |
| 16.23 | 24 | Condition d'associativité | quadrilinear identity | — | `DonneesHodge.assoc_iff` | proved | |
| 16.24 | 24 | Condition de Lefschetz | ⇔ $\varphi$ non-degenerate | $\dim V < \infty$ | `DonneesHodge.lefschetz_iff` | proved | |
| 16.25 | 24 | Condition de Poincaré | ⇔ $Q$ non-degenerate | — | `DonneesHodge.poincare_iff` | proved | |
| 16.26 | 26 | Cas particulier | $(xy)(zt) = 0$ | $k$ alg. closed | `exists_isotrope`, `cas_particulier` | partial | Conclusion trails off. |
| 16.27 | 26 | — | $\chi$ alternating; reformulation | — | `DonneesHodge.chi_eq`, `DonneesHodge.chi_alt`, `DonneesHodge.identite_iff_chi`, `reformulation`, `reformulation_spec` | proved | |
| 16.28 | 28 | Ex. | orbits under $u$ infinite | $\dim V \ge 4$ | — | not formalised | Interrupted sketch. |
| 16.29 | 32 | Formulaire A) | images, kernels of $L_X$, $\Lambda_X$ | hard Lefschetz | `DecompositionPrimitive.bas_mul_L`, `DecompositionPrimitive.lambda_mul_bas`, `mem_range_L_iff`, `lambda_apply_eq_zero_iff` | proved | From (6.7) and the degree. |
| 16.30 | 32 | Formulaire B) (4) | $\Lambda_XL_X$, $L_X\Lambda_X$ | — | `mul_pseudoInverse`, `pseudoInverse_mul` | proved | = (6.7). |
| 16.31 | 32 | Formulaire C) (5)–(7) | $\varphi_*\Lambda_Y\varphi^*$, $T_X$ | — | `formule_cinq`, `formule_sept` | partial | First equality of (5) is 16.37. |
| 16.32 | 32 | Corollaire | $A(X\times X) \wedge C(Y) ⇒ C(X)$ | — | — | not formalised | Hyperplane sections, cycles on $X \times X$. |
| 16.33 | 33 | Prop. | $P^i(X)$ vs $P^i(Y)$ | weak, hard Lefschetz | — | not formalised | Weak Lefschetz not in Mathlib. |
| 16.34 | 33–35 | (Cor., Book II) | $H^*(Y)$ and $E^{n-1}$ | — | — | not formalised | « Cor » / « Car »; decomposition of $H^*(Y)$. |
| 16.35 | 35 | Corollaire | $\operatorname{Ker}\varphi_*$, $\operatorname{Im}\varphi_*$, projection formulas | — | — | not formalised | Used as hypotheses on pp. 37–41. |
| 16.36 | 37 | A) | $L_Y$, $\Lambda_Y$ via the identification | — | — | not formalised | A hypothesis of 16.37. |
| 16.37 | 39 | boxed | $\Lambda_Y = \varphi^*\Lambda_X^2\varphi_*$ | — | `formule_encadree_q`, `formule_encadree` | partial | From the formulas of p. 37. |
| 16.38 | 39 | — | $C(X) ⇒ C(Y)$ | — | `C_X_implique_C_Y` | partial | « implique » over « équivaut à ». |
| 16.39 | 39 | — | $\varphi_*p^{i,j}_Y\varphi^* = p^{i,j+1}_X$ | $D(Y)$ | — | reading to check | True with $\Lambda_Y$ inserted and $i + j < n - 1$ (Book II); false for $i + j = n - 1$ or with $L_Y$. |
| 16.40 | 41 | — | $C(X) \iff C(Y) \wedge A^0(X \times Y)$; descent | — | `formule_page_41` | partial | Identity proved; equivalences not. |
| 16.41 | 44 | Proposition | (i)–(iv bis) | $X$ polarised | — | not formalised | Cycles on products. |
| 16.42 | 44–45 | Corollaire | (v), (vi) | — | — | not formalised | Rests on 16.41. |
| 16.52 | 45 | margin, N.B. | transpose of the identity of p. 41 | — | `formule_marge_page_45` | partial | $\varphi^*L_X = L_Y\varphi^*$, $\varphi^*p^X_n = 0$ as hypotheses. |
| 16.43 | 47 | Proposition | $C \iff$ a) $\iff$ b) | — | `inverse_mem_of_charpoly`, `inverse_Lefschetz_algebrique` | partial | b) ⇒ $C$ only; `hD` is not $D(X)$. |
| 16.44 | 48 | NB | char. 0 simplification | char. 0 | `rationalite_car_zero`, `inverse_algebrique_car_zero` | partial | Comparison with rational cohomology is the hypothesis `h𝒜`. |
| 16.45 | 48 | Corollary | $u^{-1}$ algebraic | $C(X)$, $C(X')$ | `inverse_Lefschetz_algebrique`, `classe_algebrique_of_image` | partial | Needs rationality (b). |
| 16.46 | 48 | — | motives semi-simple; $C + I ⇒$ semi-simple | — | — | conjecture | Numerical case settled (Jannsen 1992). |
| 16.47 | 49 | definitions | $A'$, $A''$, trivial implications | — | `APrime`, `APrimeZero`, `ADoublePrime`, `ADoublePrimeZero`, `aPrimeZero_of_aZero`, `aDoublePrimeZero_odd_of_aZero` | partial | $C(Y) ⇒ A''$ not formalised. |
| 16.48 | 49 | remark | $A'^0 + A''^0 ⇒ A^0$ | Weil cohomology | `aZero_odd_iff`, `odd_step_fails_without_splitting`, `lefschetz_surj_of_aPrimeZero_even`, `aZero_even_of`, `aZero_of`, `split_even`, `split_odd` | partial | Splitting hypothesis for $n$ odd. |
| 16.49 | 49 | Proposition | $C(X) \iff C(Y) + A'^0 + A''^0$ | — | — | not formalised | Rests on 16.48 and 16.41. |
| 16.50 | 50–54 | Lemme | ring containing the Lefschetz inverses | — | `lefschetz_of_transposition`, `lemme_page_50` | proved | True; his step on $\zeta^{n-k}T_k$ fails. |
| 16.51 | 50 | Corollaire | « $L$ » algebraic ⇔ inverses algebraic | — | `corollaire_page_50`, `corollaire_page_50_le` | proved | $\zeta^{n-i}$ for $\zeta^i$; page $1 \le i \le n$, Lean $i < n$ and $i \le n$. |

## 5. Divergences and doubts

1. **False** (16.10, p. 12). « (iv) implique (ii) » fails: `reciproque_trois_un_fausse`. The page
   marks « Démonstration à fournir ».
2. **Gap in the reading** (16.7, p. 9). The modernised reading restores the Théorème as « (1)
   Lefschetz, (2) $\Lambda$ with (6.7), (3) all $\pi_{i,\alpha} \in \mathcal{E}$ » equivalent; on
   both transcriptions the equivalent clauses are (i)–(iii) with (iii) « $\Lambda \in
   \mathcal{E}^{(-2)}$ », and (iv) is only implied. The reading's (3) ⇒ (1) is 16.10, false.
   Checked against both transcriptions.
3. **Misprint** (16.9, p. 10). Two labels « (6.7) » (pp. 9 and 10). His; no effect.
4. **Misprint** (16.11, p. 12). « $\Lambda \in \mathcal{E}^{(2)}$ » for degree $-2$; both
   transcriptions.
5. **False** (16.13, p. 13). Over $\mathbb{Z}$ the exterior model fails (6.1) for $n \ge 2$, and the
   contraction is not the pseudo-inverse: `L₀_pow_ne_vol`, `lambda0_L0_un_ne_un`.
6. **Gap** (16.14, p. 14). $\Phi_0$ over $\mathbb{Z}$ does not contain the $\pi_{i,\alpha}$ for
   $n \ge 2$; index range $\alpha, \beta \le 2n - i$ doubtful. Checked by hand.
7. **Attribution**. `lambda0_L0_un` and `lambda0_L0_un_ne_un` carry « 16, 16 » for a statement of
   p. 13; the docstring of `lambda0_L0_un_ne_un` no longer quotes, between guillemets, a French
   sentence that is on no page (it is the edition's remark, now paraphrased).
   `sl2_normalisation`, `identification_seulement_si`, `commutateur_pseudo_inverse` carry page
   attributes for statements that are the edition's and not on any page; these five attributes
   are not changed yet. `reciproque_trois_un_fausse` and `projecteurs_mem_of_primitifs` carried
   « 16, 9 » for the step « (iv) implique (ii) » of p. 12 (16.10); their attribute is now
   « 16, 12 ».
8. **False as written** (16.16, p. 16). $(w_iL^{n-i} - 1)\pi_{2n-i} = 0$ asks $L^{n-i}$ to be
   injective on $M^{2n-i}$, which fails as soon as $P^i \neq 0$ (it kills the top
   $L^{n-i}P^i$); in $\Phi_0$ for $n = 1$ no $w_0$ satisfies it (`cor_page_16_tel_quel`). The two
   conditions of $(6.3)_i$ are meant (`proposition_page_14`). The step-0 note « forces
   $\pi_{2n-i} = 0$ » was too strong.
9. **Reading to check** (16.18, p. 17; 16.20, p. 21). The chain of necessary conditions and the
   sentence on a converse for $\mathcal{E}$ projective of finite type read differently in the two
   transcriptions (see `review/transcriptions.md`). For 16.18 the difference no longer matters:
   under the Lefschetz condition all six conditions are equivalent
   (`Lefschetz.conditions_necessaires`).
10. **Labels** (16.34, p. 33). Book II reads three « Cor », ours « Car »: the count keeps one row.
11. **Not a projector** (16.39, p. 39). $\varphi_*p^{i,j}_Y\varphi^*$ maps $L^jP^i$ to
    $L^{j+1}P^i$; an operator is to be inserted (his « $L$ ? »). With $\Lambda_Y$ inserted the
    identity holds for $i + j < n - 1$ (Book II's range) and not for $i + j = n - 1$ (ours).
    Checked by hand.
12. **Reading** (16.40, p. 41). The reading writes the descent « $C(X) ⟹ \ldots$ »; both
    transcriptions write « ⟺ ».
13. **Wrong hypothesis name** (16.43, p. 47). Lean's `hD` (characteristic polynomials over $F$)
    is condition b)'s first clause; $D(X)$ ⇒ it is a) ⇒ b), unproved on these leaves.
14. **Gap** (16.48, p. 49). Factoring the critical operator through the hyperplane section does
    not by itself give $A^0$ from $A'^0 + A''^0$: `odd_step_fails_without_splitting` (linear
    algebra; whether the splitting holds in a real Weil cohomology is open).
15. **Gap in the proof, statement true** (16.50, p. 52). $\zeta^{n-k}T_k$ is not zero on
    $H^\alpha$ for $k < \alpha \le 2k$, as the reading says; the Lemme holds
    (`lemme_page_50`), by the route of no. 5, and the stability of $A$ under transposition is not
    needed.
16. **Dates**. The two letters are dated « 4.1.67 » and « 6.1.1966 », the later-dated one
    answering the earlier (finding `16-letters-and-interrupted-run`).
17. **False** (16.8, p. 9; 16.5, p. 8; 16.16, p. 16). « Les $\pi_i$ … sont la seule famille
    d'éléments de $\mathcal{E}$ satisfaisant (1.1.) et (1.3) »: in $\Phi_0$ for $n = 1$ another family
    has the same homogeneous elements (`seule_famille_fausse`). The first sentence of the Cor. of
    p. 16 makes the same claim (the $\pi_i$ determined by the graded ring through (1.1) and
    (1.3)) and fails on the same witness, with $u = \mathrm{id}_{\Phi_0}$. The annihilator argument of § 3 needs $(3.1)$,
    $(3.2)$ for both families (`unicite_projecteurs`); with $L$ Lefschetz for both it holds
    (`unicite_lefschetz`).
18. **Index range** (16.14, p. 14). $\alpha, \beta \le 2n - i$ (both transcriptions; a struck first
    version has other indices); a chain $P^i, \dots, L^{n-i}P^i$ has $n - i + 1$ terms, and the
    extra $\varphi$'s are zero.
19. **Gap** (16.47, p. 49). « In the second, we take $y = \Lambda_Y\varphi^+(x)$ »: by (5),
    $\varphi_*\Lambda_Y\varphi^*x = x - \sum_ip^X_ix$; in the critical degree $n + 1$ ($n$ odd)
    this misses the component of $x$ on $L_XP^{n-1}(X)$, which $\varphi^*$ kills. $y =
    \varphi^*\Lambda_Xx$ works but uses $C(X)$. Checked by hand from the page's own formulas.
