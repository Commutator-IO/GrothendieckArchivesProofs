# Chapter 5 — Algebraic cycles and Albanese equivalence (folder 14)

*Théorie des cycles algébriques : conjectures de Hodge, Tate, Lefschetz, Weil : notes manuscrites
(s.d.), lettre (1965)*, Montpellier, Grothendieck fonds, folder 14 (131 pages, dated by the
archive 1965 to about 1971). Lean: `Grothendieck/AlgebraicGeometry/Folder14AlbaneseProduct.lean`
(page 29 only). Issue #235, steps 0 and 1. [Back to the register](README.md).

## 1. What the chapter does

The folder is a web of conjectures around one question: do algebraic cycles obey the laws that
the theorems of Lefschetz give to cohomology? It treats in full the one degree where the answer
is a theorem, degree 1, through Albanese and Picard varieties. It holds, in this order: a sketch
of « structures d'effectivité » on motives read on the motivic Galois group (pp. 1–14); a single
computation whose sign depends on a choice (pp. 16–20); a first numbered redaction, « Théorie de
l'équivalence d'Albanese des cycles » (pp. 23–38: the ring of cycles modulo Albanese equivalence,
families parametrised by abelian varieties, the ℓ-adic maps they induce); « l'astuce de Tate »
(pp. 39–41); the typed letter to Serre of 27 August 1965 with the conjectures A, A', A'' and B
(pp. 43–46); a second numbered redaction, « Sorites sur VA, Picard, Albanese » (pp. 47–70:
correspondences acting on Albanese and Picard varieties, the Lefschetz theorem for $H^1$ with an
algebraic inverse, its converse); two loose sheets on integral cohomology (pp. 72–73); an
axiomatics of abelian varieties up to isogeny (pp. 75–88); a table of the rings of cycle classes
(p. 91); Mumford–Nakai and the cones of effective, nef and ample classes (pp. 92–99); Lefschetz
conjectures for Chow groups, local and global, checked in dimensions 2 to 4 (pp. 101–117);
bounded families of cycles (pp. 119–122); a chain of equivalent statements on cycles
algebraically equivalent to zero (pp. 125–127); the Chow groups of the generic member of a
linear system (p. 130).

What Mathlib has: finitely supported functions (0-cycles on a set), exterior algebras and
determinants, bilinear forms, abelian groups and divisibility, number fields. What it lacks, and
what almost every statement of the folder needs: algebraic cycles on varieties and their
intersection product, Chow groups, the adequate equivalence relations (rational, Albanese,
algebraic, homological, numerical), correspondences, abelian varieties with their duals, the
Albanese and Picard varieties, ℓ-adic cohomology with cycle classes, ample cones, motives. The
existing Lean file isolates the bilinear computation of page 29 and takes the identification
$\mathrm{Alb}(T \times T') = \mathrm{Alb}(T) \times \mathrm{Alb}(T')$ as a hypothesis built into a
definition. The statements within reach now are the few whose core is linear algebra or
elementary group theory (14.3, 14.8, 14.10, 14.22, 14.54, 14.55); they are marked *ready*.

## 2. Setting and notation

| His term | Current name | Lean |
|---|---|---|
| $\mathcal{M}$, $\mathcal{M}^{+}$, $G$ (pp. 2–14) | category of motives, effective motives, motivic Galois group (conjectural) | — |
| $\Lambda(-1)$, $\varepsilon$, $\langle i, \varepsilon\rangle$ | Tate motive $\mathbb{Q}(-1)$, its character, the integer $\nu$ with $\varepsilon(i(\lambda)) = \lambda^\nu$ | — |
| $\mathrm{Pl}(i)$, $I(G)$, $\mathrm{Eff}(G)$, $\mathrm{Pol}(G)$ | motives with $i$-grading in degrees $\ge 0$; cocharacters, effectivity structures, polarisations | — |
| $A^*(X)$, $\mathcal{A}^*_r(X)$, « équivalence linéaire » | Chow ring $\mathrm{CH}^*(X)$, rational equivalence | — |
| alb-équivalence, $N^*(X)$, $A'^*(X) = A^*_{\mathrm{alb}}(X)$ | Albanese equivalence and its ring (Def. 1.1, p. 23) | — |
| $\mathfrak{t}$, $S_T$, $S_X$ | 0-cycle, Albanese sum $\mathrm{alb}_T$ | `Folder14.albSum` (for a map to an abelian group) |
| $\deg$ | degree of a 0-cycle | `Folder14.deg` |
| $\mathfrak{t} \times \mathfrak{t}'$ | exterior product of 0-cycles | `Folder14.extProd` |
| $A_X$, $B_X = \underline{\mathrm{Pic}}^{00}_{X/k}$ | Albanese variety, Picard variety | — |
| $P^i(X)$ (pp. 33–36), $J^i$, $N^i$, $\mathcal{A}^i_a$, $\mathcal{A}^i_\tau$ (pp. 102–117) | classes algebraically equivalent to zero; Chow group mod algebraic or $\tau$-equivalence | — |
| $C^i(X)$ (letter) | $A^i_{\mathrm{alg}}(X) \otimes \mathbb{Q}$ | — |
| $\mathcal{VA}$, $A^*$ (pp. 75–88) | abelian varieties up to isogeny, dual abelian variety | — |
| $P^+$, $Q^+$, $R$, $P_i^{+\circ}$ (pp. 95–99) | effective, positive, ample cones, nef cones (duals of effective cones) | — |

Notations of page 116 (his): $H^*$ ℓ-adic cohomology, $P^*$ its primitive part, $N^* =
\mathcal{A}^*_a$, $J^* = \mathcal{A}^*_r(X)^a$ with $0 \to J^* \to \mathcal{A}^* \to N^* \to 0$,
$M^*$, $I^*$ the primitive parts of $N^*$, $J^*$ (and « je ne sais pas » for $\mathcal{A}^*$).
These definitions are not statements and are not counted.

Two numbered redactions reuse the same numbers (Th. 1.6 on pp. 29 and 55, Cor. 2.2 on pp. 33 and
61, Prop. 2.7 on pp. 34 and 67): every statement below carries its page.

## 3. Results, in the order of the pages

The statements are summarised in our words; the exact wording is on the page. « Assumes » names
what the statement presupposes: *motives* means a Tannakian semisimple category of motives with
its Galois group, which the standard conjectures would give.

### Structures d'effectivité (pp. 1–14)

**14.1 — Item 4°), effectivity structure (p. 2).** An effectivity structure on $\mathcal{M}$ is a
strictly full subcategory $\mathcal{M}^+$ stable under $\otimes$, sums and subobjects, with
$\Lambda(-1)$ effective and every $E(-n)$ effective for $n$ large; equivalently a cone
$K^+(G_{\mathbb{C}})$ in the ring of virtual characters, generated by the irreducible classes it
contains; further axioms wished for (positive grading on effective motives; coming from $G^\circ$).
Assumes: motives. Items 1°–3° are not in the folder. Status: *conjecture* (the whole setting is
the conjectural category of motives; Grothendieck's standard conjectures).

**14.2 — Axiome (p. 2, boxed, « (?!) »).** For each weight $i$ only finitely many types of
effective motives of weight $i$. Assumes: motives. False for the category of all motives (the
infinitely many pairwise non-isogenous elliptic curves over $\mathbb{Q}$ give as many simple
effective motives of weight 1); the reading restricts it to a subcategory of finite type. The end
of the box is not read. Status: *suspect*.

**14.3 — Effective cocharacters and $\mathrm{Pl}(i)$ (p. 4).** Conjugates of an effective
cocharacter $i$ (by $G(\mathbb{C})$ and by complex conjugation) are effective; $\mathrm{Pl}(i)$ is
strictly full, stable under $\otimes$, sums, subobjects, contains $\Lambda(-1)$ if $\langle i,
\varepsilon\rangle \ge 0$, and contains a twist of every object if $\langle i,
\varepsilon\rangle > 0$ (boxed); intersections of such categories give effectivity structures.
Assumes: motives. Algebraic core: a cocharacter grading on representations; the twist by
$\Lambda(-1)^{\otimes n}$ shifts the degrees by $n\langle i, \varepsilon\rangle$. Our transcription
writes $E(n)$, the second transcription $E(-n)$, which is what the sentence needs. Status: *ready*.

**14.4 — Cones of cocharacters (p. 6).** With $T$ a maximal torus, $\Gamma = \mathrm{Hom}(\mathbb{G}_m,
T_{\mathbb{C}})$, $W \subset W'$: an effectivity structure gives a $W$-invariant cone $\Gamma^+$ in
the half-space $\varepsilon \ge 0$; $\Gamma/W = [\mathrm{Hom}(\mathbb{G}_m, G)/G](\mathbb{C}) =
S(\mathbb{C})$ for a scheme $S$ over $\mathbb{Q}$ on which $\pi_1(\mathbb{Q}, \mathbb{C})$ acts
through a finite quotient, and the cone is stable under it. Assumes: motives; $G$ reductive and
connected (supplied by the reading). Status: *not formalised* (reductive groups, Weyl groups and
the scheme of conjugacy classes of cocharacters are not in Mathlib).

**14.5 — Structures defined by cocharacters (p. 8).** Effectivity structures that are
intersections of $\mathrm{Pl}(i)$ correspond to $\pi_1$-invariant cones in $\Gamma'$ « strictly »
inside the half-space of $\varepsilon$, containing the class of $i$, with a saturation condition
« que nous ne préciserons pas ». Assumes: motives. Status: *gap* (the saturation condition is never
stated; the reading proposes one).

**14.6 — The maps $I(G) \to \mathrm{Eff}(G)$, $I^*(G) \to \mathrm{Pol}(G) \times \mathrm{Eff}(G)$ and two
questions (pp. 8–10).** Are they injective? Is every motivic effectivity structure of the form
$\mathrm{Pl}(i)$? N.B.: describability by an $i$ is intrinsic to $\mathcal{M}$. Assumes: motives.
The first map factors through Galois orbits, so it is not injective as such; the second question
is, with the Hodge conjecture, the generalised Hodge conjecture in its 1969 form, open. Status:
*conjecture* (questions; generalised Hodge conjecture).

**14.7 — Torus case: the polarisation depends on $T_{\mathbb{R}}$, and $\dim S = 1$ (p. 12).** For
a torus $T$ over $\mathbb{Q}$ with character lattice $M$, $\varepsilon \in M^\pi$, $i \in
\check{M}^\pi$, $\langle i, \varepsilon\rangle = 2$: a polarisation depends only on $T_{\mathbb{R}}$,
which is an extension of a split $S$ by a compact $U$; « J'affirme » that $\dim S = 1$, i.e.
$\operatorname{Ker} \varepsilon$ is compact. His attempted proof is struck. Assumes: motives,
polarisation. The reading proves it under a polarisation (Weil operator in a compact orthogonal
group). Status: *gap* (no proof on the page; real tori are not in Mathlib).

**14.8 — The ring $K(T)$ (p. 14).** $K(T) = \mathbb{Z}[M]^\pi$ is a finitely generated ring, the
affine ring of $D_{\mathbb{Z}}(M)/\pi$. Algebraic core: the invariants of a finite group acting on
a finitely generated commutative $\mathbb{Z}$-algebra form a finitely generated algebra (Noether).
Status: *ready*.

**14.9 — Effective characters, and a finiteness « fausse » (p. 14).** Question: are the effective
characters those $\ge 0$ on $S(\mathbb{R})^\circ$? The standard procedure: fix $i_1$, a character
is effective if $\chi \circ \alpha$ is a polynomial. Then, in a very uncertain paragraph,
finiteness of effective characters of given weight is « fausse » if $\dim T \ge 3$. The reading
finds finiteness holds exactly when the conjugates of $i_1$ span $\check M \otimes \mathbb{Q}$.
Status: *reading to check*.

### Équivalence d'Albanese et de Picard, an example (pp. 16–20)

**14.10 — Example « E » (pp. 18–20).** $A$ an elliptic curve, $Y = A \times P$, $\Theta_0 = \Delta -
A \times 0 - 0 \times A$, $z$ a codimension-2 cycle on $A \times X$ with $X$ the projective closure
of a line bundle on $Y$: $\Theta_0^2 = -2\,(0,0)$ (using $\Delta^2 = 0$ since $\chi(A) = 0$), whence
$\deg s_*(z^2) = -2\,c(0,0)$, and replacing $c$ by $-c$ gives $\pm 2$, « des signes différents !! ».
Algebraic core: the intersection numbers $\Delta^2 = 0$, $\Delta \cdot (A \times 0) = \Delta \cdot
(0 \times A) = (A \times 0)\cdot(0 \times A) = 1$, $(A \times 0)^2 = (0 \times A)^2 = 0$ give
$\Theta_0^2 = -2$ by bilinearity. The letter read $K$ is read « tr » (degree) by the second
transcription. The reading: no ample class is involved, which is what conjecture B will
incorporate. Status: *ready*.

### Théorie de l'équivalence d'Albanese des cycles (pp. 23–38)

**14.11 — Définition 1.1 (p. 23).** $\mathfrak{z}$ on $X$ smooth is Albanese-equivalent to $0$ if
$\mathfrak{z} = Z(\mathfrak{t})$ for a cycle $Z$ on $X \times T$, $T$ smooth connected ([projective]),
$\mathfrak{t}$ of degree $0$ with $S_T(\mathfrak{t}) = 0$. The page writes $S_Y$, an older name of
$T$. Status: *not formalised* (definition; cycles and Albanese varieties are not in Mathlib).

**14.12 — Proposition 1.2 (pp. 23–27).** (i) The Albanese-trivial cycles form a graded subgroup
$N^*(X)$ containing the cycles rationally equivalent to $0$; (ii) its image in $A^*(X)$ is an
ideal, whence the ring $A'^*(X)$; (iii) stable under $f^*$; (iv) under proper $f_*$; (v) Albanese
equivalence implies algebraic equivalence. Proof: (i) by $T \times T'$ (the computation gives
$\mathfrak{z} + \mathfrak{z}'$ where $\mathfrak{z} - \mathfrak{z}'$ was announced); (iii) by moving
cycles, « Nous laissons ici le détail » and « à vérifier »; (iv) « par l'AQT ». Status: *not
formalised* (cycles, intersection theory and Albanese varieties are not in Mathlib; (iii) is a
gap on the page).

**14.13 — « Lemme à dégager » (p. 25).** $S_{T \times T'}(\mathfrak{t} \times a') =
S_T(\mathfrak{t})$ and $S_{T \times T'}(a \times \mathfrak{t}') = S_{T'}(\mathfrak{t}')$. Algebraic
core: the Albanese sum of an exterior product, for the Albanese map of a product taken as the
product of the Albanese maps. **Lean:** `Folder14.albSum_extProd`, `Folder14.deg_extProd` in
`Grothendieck/AlgebraicGeometry/Folder14AlbaneseProduct.lean` (attributed to p. 29). Status:
*partial*: the bilinear formula is proved, with $\mathrm{Alb}(T \times T') = \mathrm{Alb}(T) \times
\mathrm{Alb}(T')$ as a hypothesis built into the definition (no varieties); specialised to $z' =
(a')$ it is this lemma.

**14.14 — Scholie 1.3 (p. 27).** The $A'^*(X)$ have the same functorial properties as the Chow
rings, the projection formula among them; they coincide with $A^*$ where rational and algebraic
equivalence coincide (a point, $\mathbb{P}^n$, flag varieties). Status: *not formalised*.

**14.15 — Théorème 1.4 (p. 28).** $X$ projective smooth connected: (i) a 0-cycle is
Albanese-trivial iff it has degree $0$ and $S_X = 0$; (ii) a divisor is Albanese-trivial iff it is
linearly equivalent to $0$ (via $u: A_T \to \mathrm{Pic}^0_X$, p. 29). The reference « [ , 1.2.] »
is left blank; Cor. 1.2 of p. 51 fills it. Margin: « il semble qu'on utilise le fait que dans 1.1.
on prend $T$ projectif ». Status: *not formalised* (Albanese and Picard varieties); classical.

**14.16 — Remarque 1.5 (p. 28).** Unknown, already for 0-cycles, whether Albanese equivalence is
rational equivalence (« vrai pour tous les cycles ??? »). Answered negatively: over $\mathbb{C}$
the Albanese kernel of a surface with $p_g > 0$ is « infinite-dimensional » (D. Mumford, Rational
equivalence of 0-cycles on surfaces, J. Math. Kyoto Univ. 9, 1969). Status: *not formalised*
(question; answered no).

**14.17 — Théorème 1.6 (p. 29).** On $X$ smooth, the product of two classes of $A'^*(X)$
algebraically equivalent to zero is zero. Bracketed question: for $X$ projective, does it suffice
that one be algebraically and the other numerically trivial? Proof: from the definition of
algebraic equivalence by projective smooth connected parameter varieties, and the fact that
$\mathfrak{t} = ((x) - (y)) \times ((x') - (y')) = (x,x') - (x,y') - (y,x') + (y,y')$ has
$S_{T \times T'}(\mathfrak{t}) = 0$. **Lean:** `Folder14.extProd_sub_single`,
`Folder14.deg_extProd_sub_single`, `Folder14.albSum_extProd_sub_single`,
`Folder14.albSum_extProd_eq_zero`. Status: *partial*: the two facts about $\mathfrak{t}$ are
proved, the second under the hypothesis $\mathrm{Alb}(T \times T') = \mathrm{Alb}(T) \times
\mathrm{Alb}(T')$ built into `albSum`; the theorem itself (cycles, correspondences, the ring
$A'^*$) is not formalised. The bracketed question is not treated.

**14.18 — N.B. of p. 29.** It is unknown whether this $\mathfrak{t}$ is rationally equivalent to
$0$, even for curves. Answered: not in general (for curves of genus $\ge 1$ over $\mathbb{C}$
these cycles generate the Albanese kernel of $T \times T'$, non-zero by Mumford 1969). Status:
*not formalised* (question; answered no).

**14.19 — Théorème 2.1 (pp. 30–33).** $Z \in A^i_{\mathrm{alb}}(X \times Y)$ gives $u_Z : A_Y(k)
\to A^i_{\mathrm{alb}}(X)$ with $Z(\mathfrak{t}) = u_Z(S(\mathfrak{t}))$; (i) $u_Z$ depends only on
the $\tau$-class of $Z$; (ii) up to an isogeny $\varphi : A' \to A_Y$ it is induced by a cycle $Z'$
on $X \times A'$ with $Z'(0) = 0$. Proof via a cycle $U$ on $Y \times A_Y$ with $S_Y(U(a)) = na$ and
the divisibility of $A_Y(k)$; « à priori on ne sait pas si on peut trouver $U$ » (this is Question
1 of p. 70). (i) uses Th. 1.6 and divisibility: if $mu = 0$ on a divisible group then $u = 0$.
Status: *not formalised* (abelian varieties).

**14.20 — Corollaire 2.2 (p. 33; numbered 1.7 in the second transcription).** A cycle is
algebraically trivial iff it is Albanese-equivalent to $Z(a_0)$ for $Z$ on $A \times X$, $A$ an
abelian variety, with $a \mapsto Z(a)$ a homomorphism. The page writes « diviseur » for cycle.
Status: *not formalised*.

**14.21 — Corollaire 2.3 (p. 33).** $P^i(X)$ is divisible. Algebraic core: the image of a
divisible group by a homomorphism is divisible, and by 14.20 $P^i(X)$ is a sum of such images.
Status: *not formalised* (rests on 14.20).

**14.22 — Corollaire 2.4 (p. 33).** If one of $Z, Z'$ is algebraically and the other
$\tau$-trivial, $ZZ' = 0$. Algebraic core: in a commutative ring, if the product of two elements
of an ideal $P$ vanishes, $P$ is divisible, and $mZ' \in P$, then $ZZ' = 0$ (write $Z = mZ_1$).
Status: *ready* (the reading supplies this proof).

**14.23 — Définition 2.5 and Propositions 2.6, 2.7 (p. 34).** Algebraic maps $Y(k) \to
A^i_{\mathrm{alb}}(X)$; a map defined by a cycle is algebraic (« C'est 2.1 »); they form a group,
$N\varphi$ algebraic implies $\varphi$ algebraic; functoriality in $Y$ and in $X$ by integral
correspondences. Status: *not formalised*.

**14.24 — N.B. and algebraic homomorphisms (pp. 35–36).** Families $Y(k) \to
A^i_{\mathrm{alb}}(X)$ split as $A^i_{\mathrm{alb}}(X) \times \mathrm{Homalg}(A_Y, \cdot)$ (fixing a base
point); algebraic homomorphisms $P^j(X') \to P^i(X)$ compose; « une question plus subtile » whether
inverses of isomorphisms are algebraic. Status: *not formalised* (the invertibility is a
question).

**14.25 — Dualité (p. 36).** For $i + j = n + 1$ and dual abelian varieties $A$, $B$,
$\mathrm{Homalg}(A, P^i(X)) \leftrightarrow \mathrm{Homalg}(P^j(X), B)$ by transposition; « il faut
vérifier » that the result depends only on the map, not on the cycle; transposition in general
« cf. plus bas ». Status: *gap* (the needed independence is what Th. 3.1 would give).

**14.26 — Théorème 3.1 (p. 37).** $u_Z = 0 \Rightarrow a({}^tZ) : H^{2(n-i)+1}(X)(n-i) \to H^1(A)$
is zero mod torsion; « dém. pas faite »; « A-t-on une réciproque ? ». Sketch: reduce to an ample
curve $C \subset A$, assume the Künneth decomposition of $H^{2i}(X \times C)$ algebraic (« comme on
vérifie aisément »), reduce to the middle factor; stops on p. 38. Status: *gap*.

### Astuce de Tate (pp. 39–41)

**14.27 — Tate's trick (pp. 40–41).** For an abelian variety $A$ over $k$ algebraically closed,
under a) the Tate conjecture for divisors and b) Frobenius eigenvalues on $T_K(A)$ are $q^{1/2}$
up to roots of unity, or $T_K(A)$ splits into two eigen-pieces for almost all Frobenius:
$D^{2i}(A, \mathbb{Q}_\ell(i)) = H^{2i}(A,\mathbb{Q}_\ell(i))^{\mathrm{alg}} =
H^{2i}(A,\mathbb{Q}_\ell(i))^{\mathfrak{g}}$ (decomposable = algebraic = Tate classes). The
conditions hold for a power of an elliptic curve over $\mathbb{F}_q$, a) « vérifié par Mumford ».
Our transcription reads « Alors on a peut-être », the second « Alors on a pour tt $i$ »; ours
reads the last exponent $U$, the second $\mathfrak{g}$; margin « Par Tate » (ours, doubtful) or
« Pr. Tits ». Assumes: the Tate conjecture for divisors (a theorem over finite fields: J. Tate,
Invent. Math. 2, 1966); the Tate conjecture for products of elliptic curves over finite fields is
a theorem (M. Spiess, Math. Ann. 314, 1999). Algebraic core (Tate classes in $\bigwedge^{2i}$ of a
module with two Frobenius eigenvalues are generated by $H^2$): linear algebra. Status: *reading to
check*.

### The letter to Serre, 27 August 1965 (pp. 43–46)

**14.28 — Conjecture A (p. 43).** For $2i \le n$, cup product with $\xi^{n-2i}$ is an isomorphism
$C^i(X) \to C^{n-i}(X)$ ($C^i$ = cycles mod algebraic equivalence $\otimes \mathbb{Q}$). Status:
*conjecture* (A; in this form false: P. Griffiths, Ann. of Math. 90, 1969, the general quintic
threefold, $i = 1$, $n = 3$, the « premier cas » the letter names; reformulated for homological
equivalence it is the Lefschetz standard conjecture, open in general, known for curves, surfaces,
abelian varieties).

**14.29 — Conjecture A' and A' ⇒ A (p. 44).** For $2i \ge n-1$, $C^i(Y) \to C^{i+1}(X)$ is
surjective; « sauf erreur » A' implies A. Status: *conjecture* (A'; false in this form: H.
Clemens, Publ. Math. IHÉS 58, 1983).

**14.30 — Conjecture B (p. 44).** For $n = 2m$, $(-1)^m \deg(xx')$ is positive definite on the
primitive part of $C^m(X)$. Status: *conjecture* (the Hodge standard conjecture in its
homological form; known in characteristic 0 by Hodge theory, for surfaces by the index theorem,
open in characteristic $p$ in general).

**14.31 — Consequences claimed in the letter (pp. 44–46).** A implies the Künneth formula for
cycles, integrality, the Weil conjectures except the absolute values; the definite form of B
implies $\tau$-equivalence = numerical equivalence and finite generation; A and B imply
semisimplicity of motives and of the algebra of correspondences; on smooth varieties
cohomologically trivial cycles would be $\tau$-trivial. Status: *conjecture* (implications from A
and B; the conclusion « $\tau$ = numerical » is false, Griffiths 1969; semisimplicity of
numerical motives holds unconditionally: U. Jannsen, Invent. Math. 107, 1992; the Weil
conjectures: P. Deligne, Publ. Math. IHÉS 43, 1974, without them).

**14.32 — Conjecture A'' (p. 45).** For $U = X - Y$ affine, $C^i(U) = 0$ for $2i > n$; « peut-être
vrai pour toute variété affine lisse ». Given in the letter as an equivalent form of A'. Status:
*conjecture* (falls with A' if the equivalence holds; not checked here).

### Sorites sur VA, Picard, Albanese (pp. 47–70)

**14.33 — Résumé (pp. 48–49).** A cycle $Z$ on $X \times Y$ gives, in four cases, a map between
Albanese and Picard varieties induced by a homomorphism $u_Z$ depending only on the numerical
class of $Z$; with rational coefficients every homomorphism arises so; the ℓ-adic map is an
isomorphism iff $u_Z$ is an isogeny, and then has an algebraic inverse; this happens for cup
product with ample $\xi_1 \cdots \xi_{n-1}$. Status: *not formalised* (summary of 14.35–14.50).

**14.34 — The table of the four cases (p. 50).** Cases I–IV, where denominators enter, which
« théorème de Lefschetz » inverts $\psi_X$ and $\varphi_X$. The page writes $\varphi_X$ in case II
for $\psi_X$. Status: *not formalised*.

**14.35 — Théorème 1.1 (p. 51).** For $Z$ of codimension $n$ on $X \times Y$ there is a unique
homomorphism $u_Z : A_Y \to A_X$ with $S_X(Z(\mathfrak{A})) = u_Z(S_Y(\mathfrak{A}))$ for 0-cycles
of degree 0; it depends only on the numerical class of $Z$. Uniqueness proved on the page.
Status: *not formalised* (abelian varieties); classical.

**14.36 — Corollaire 1.2 (p. 51).** $S_Y(\mathfrak{A}) = 0 \Rightarrow S_X(Z(\mathfrak{A})) = 0$
(the « 0 » is a doubtful reading in ours, clear in the second). Fills the blank reference of
14.15. Status: *not formalised* (immediate from 14.35).

**14.37 — Corollaire 1.3, Lemme 1.4 (pp. 52–54).** The homomorphism built from the Poincaré class
via Cartier biduality satisfies 1.1; Lemme 1.4: $\Theta(S_X(Z(\mathfrak{A}))) = c'(\mathfrak{A})$ in
$\mathrm{Pic}^0(A_X)$. The page writes « diviseur » for the 0-cycle. Status: *not formalised*.

**14.38 — Lemme 1.5 (pp. 54–55).** A divisor $D$ in the class of $\Theta$ with
$D(\varphi_{X*}({}^tZ(\mathfrak{A}))) = C(\mathfrak{A})$; « théorie d'intersections standard, que
nous nous dispensons ici d'expliciter ». Status: *gap*.

**14.39 — Théorème 1.6 (p. 55).** The square $\varphi_Y^* \circ u_Z^{(1)} = a(\gamma^n(Z)) \circ
\varphi_X^*$ in $\mathbb{Z}_\ell$-cohomology commutes; « on vérifie sans difficulté ». Status: *not
formalised* (ℓ-adic cohomology).

**14.40 — Corollaire 1.7 (p. 56).** For abelian varieties $X$, $Y$, a map $H^1(X) \to H^1(Y)$ is
induced by an algebraic cycle iff it is $u^{(1)}$ for a homomorphism $u : Y \to X$; $u$ is unique
and independent of $\ell$. Status: *not formalised*.

**14.41 — Remarques 1.8 (pp. 56–57).** Relative version over any base $S$, from a cocycle in
$\mathrm{CK}^n(X \times_S Y)$. Status: *not formalised*.

**14.42 — Proposition 2.1 (pp. 57–60).** A 1-cycle $Z_1$ on $X \times Y$ gives a unique $u : B_X
\to A_Y$ with $u(\mathrm{cl}(D)) = S_Y({}^tZ(D))$, characterised by an ℓ-adic square, depending
only on the numerical class; two proofs (via 1.7, and directly via 1.1 applied to a cycle on $Y
\times B_X$); « Variante » via $\Theta_Y \circ Z \circ {}^t\Theta_X$. A Corollaire 2.2 (every $B_X
\to A_Y$ comes from a 1-cycle) is struck at the foot of p. 60 and not counted. Status: *not
formalised*.

**14.43 — Corollaire 2.2, second (p. 61).** ${}^t(u_Z) = u_{{}^tZ}$; « vérification par voie
cohomologique », « Attention aux signes éventuels ! ». Status: *gap* (sign not settled).

**14.44 — Proposition 2.3, bracketed (p. 61).** $\sigma_Z = {}^t(u_Z) : B_X \to B_Y$ computes
${}^tZ(D)$; « devrait remonter au n° 1 »; « Vérification de 2.3 par AQT ». Status: *gap*.

**14.45 — Proposition 2.4 (pp. 61–63).** $a(\gamma(Z)) : H^1(Y) \to H^{2n-1}(X)(n-1)$ is an
isomorphism iff $u_Z$ is an isogeny; then the inverse is given by a $\mathbb{Q}$-divisor $D$ on $X
\times Y$, integral iff $u_Z$ is an isomorphism, with denominators controlled by $\operatorname{Ker}
u$. The denominator passage is partly illegible. Status: *not formalised* (the first two
assertions); the denominator claim is a *gap* on the page.

**14.46 — Corollaire 2.5 (pp. 63–64).** Integral version: $u$ an isogeny of degree prime to $\ell$
iff $H^1(Y, \mathbb{Z}_\ell) \to H^{2n-1}(X, \mathbb{Z}_\ell)(n-1)/\text{torsion}$ is bijective. A
clause « pour que de plus $H^{2n-1}$ soit sans torsion » is struck in ours, kept in the second
transcription. Status: *reading to check*.

**14.47 — Corollaire 2.6 (pp. 64–67).** Hard Lefschetz for $H^1$: for $n \ge 2$ and ample
$\xi_1, \dots, \xi_{n-1}$, cup product with $\eta = \xi_1 \cdots \xi_{n-1}$ is an isomorphism
$H^1(X, \mathbb{Q}_\ell) \to H^{2n-1}(X, \mathbb{Q}_\ell)(n-1)$, with inverse given by a unique
element of $A^1(X \times X) \otimes \mathbb{Q}$ independent of $\ell$ (margin: « Lefschetz
vachement »). Proof: $B_X \to A_X$ is a polarisation; equivalent conditions (i)–(iv) for a curve
$v : C \to X$ (p. 66); reduced to the « fait bien connu » that $A_C \to A_X$ is surjective for a
general complete intersection curve. Status: *not formalised* (the Lefschetz standard conjecture
in degree 1, known; cf. S. Kleiman, Algebraic cycles and the Weil conjectures, in Dix exposés,
1968).

**14.48 — Proposition 2.7, second (pp. 67–69).** For $D \in A^1(X \times Y)$: $a(\gamma(D))$ is an
isomorphism iff $u_D : A_Y \to B_X$ is an isogeny, and then a $Z \in A_1(X \times Y) \otimes
\mathbb{Q}$ gives the inverse, with $u_Z = u_D^{-1}$. Proof via the algebraicity of
$\Psi_X^{-1}$, $\Phi_Y^{-1}$ (polarisation $\xi$). Status: *not formalised*.

**14.49 — Questions (p. 70).** 1) Is there an integral cycle inverting $H^1(A_X) \to H^1(X)$? (It
would suffice that the generic fibre of $\mathrm{Sym}^n X \to A_X$ have a rational point.) 2) The
same for $H^{2n-1}(X)(n-1) \to H^1(B_X)$. Status: *not formalised* (questions).

### Two loose sheets (pp. 72–73)

**14.50 — Kummer sequences (p. 72).** $H^1(X, \mu_N) = {}_N\mathrm{Pic}(X)$, $0 \to
{}_N\mathrm{Pic}^0 \to H^1(X, \mu_N) \to {}_N\mathrm{NS} \to 0$, $T_\ell(\mathrm{Pic}^0) \simeq
H^1(X, \mathbb{Z}_\ell(1))$, and $0 \to (\mathrm{NS}(X)[\ell])^\vee \to H^{2n-1}(X,
\mathbb{Z}_\ell)(n-1) \to H^1(B_X, \mathbb{Z}_\ell) \to 0$. Status: *not formalised* (étale
cohomology).

**14.51 — Relations between $\mathrm{Alb}$, $\mathrm{Pic}^{00}$, $H^1$, $H^{2n-1}$ (p. 73).**
Isomorphisms up to torsion, with questions « c'est toujours surjectif ? » and remarks « toujours
injectif ». Status: *not formalised*.

### An axiomatics of abelian varieties up to isogeny (pp. 75–88)

**14.52 — I (1)–(3) (p. 75).** Data: $\mathcal{VA}$, duality, Chow rings mod algebraic
equivalence, degree, covariance, projection formula; the « application fondamentale » $C^1(A) \to
\mathrm{Hom}(A, A^*)^{\mathrm{alt}}$ and $C^1(A \times B)/C^1(A) \times C^1(B) \simeq \mathrm{Hom}(A,
B^*)$ (N.B.: one could define $A^*$ by this). Status: *not formalised* (abelian varieties);
classical (divisorial correspondences).

**14.53 — ℓ-adic realisation (p. 77).** $T_{\mathbb{Q}_\ell}$, $H^1$ faithful additive, $H^* =
\bigwedge^* H^1$, compatibility with duality up to isomorphism, cycle map a ring homomorphism; 2:
the trace isomorphisms $\eta_A$, $\eta_{A^*}$ correspond, « vérifier s'il n'y a pas un signe ! ».
Status: *gap* (sign question left open; the answer depends on conventions).

**14.54 — 3) Degree of an isogeny (p. 79).** For $u : A' \to A$ of equal dimension $n$,
$u^{2n} : H^{2n}(A) \to H^{2n}(A')$ is multiplication by $\deg u$, zero iff $u$ is not an isogeny;
$u_*(1_A) = d \cdot 1_{A'}$. Algebraic core: on $\bigwedge^{\mathrm{top}}$ a linear map acts by its
determinant, and $\det(u^{(1)}) = \deg u$. Status: *ready*.

**14.55 — Image cycle and the multivector (pp. 80–84).** For dimensions $n \le n'$, $u_*(1_A)$ is
the class of the image cycle, $d \cdot \gamma(B)$; it is the image of the fundamental class under
$\bigwedge^{2n} u_1$; $d$ is the index of $T_{\mathbb{Z}_\ell}(A)$ in $T_{\mathbb{Z}_\ell}(A')$; and
$u_*(1)$ determines the image of $u_1$ when $u_1$ is injective. The page writes
$\bigwedge^{2n-1}$ for $\bigwedge^{2n-i}$ and $\mathcal{C}(A)$ for $\mathcal{C}(A')$. Algebraic
core: a non-zero decomposable vector determines its subspace (Plücker). Status: *ready*.

**14.56 — Néron–Severi and homomorphisms (pp. 86–88).** The square $C^1(A) \to H^2(A)(1)$,
$\mathrm{Hom}(A, A^*) \to \mathrm{Hom}(H^1(A^*), H^1(A))$, the graph map (« pas additive ! »); a
homomorphism is known from the class of its graph, an abelian subvariety from its class; the
cohomological reading $\bigwedge^2(H^1(A) \oplus H^1(B))/(\bigwedge^2 \oplus \bigwedge^2) \simeq
H^1(A) \otimes H^1(B)$. Status: *not formalised* (the linear-algebra identity is elementary; the
rest needs abelian varieties).

**14.57 — Question (p. 88).** Prove that (some, partly illegible) elements of $(H^1(A) \otimes
H^1(B))(1) \subset H^2(A \times B)(1)$ are algebraic. A Tate-type question; read as « the Tate
classes are algebraic » it is the Tate conjecture for divisors on $A \times B$, a theorem over
finite fields (Tate 1966) and number fields (G. Faltings, Invent. Math. 73, 1983). Status:
*reading to check*.

### The table of rings of cycle classes (pp. 90–91)

**14.58 — Tableau (p. 91).** The rings $A_{\mathrm{num}}$, $A_\tau$, $A_{\mathrm{alg}}$,
$A_{\mathbb{Q}_\ell\text{-hom}}$, $A_{\mathbb{Z}_\ell\text{-hom}}$, $A_{\mathrm{pic}}$, $A_{\mathrm{alb}}$,
$A_{\mathrm{lin}}$ and the graded $K$-groups, with conjectural isomorphisms marked « ? » and
braces « groupe libre de type fini ? », « groupe fini ? », « V.A. ? »; margin: equivalences of
Lieberman. Status: *conjecture* (several: $A_{\mathrm{num}}$ is free of finite type, true; $A_\tau
\simeq A_{\mathrm{num}}$ and $A_\tau \simeq A_{\mathrm{hom}}$ false, Griffiths 1969; $A_\tau$ not of
finite type even $\otimes \mathbb{Q}$, Clemens 1983; $\mathrm{CH} \to A_{\mathrm{alb}}$ not injective,
Mumford 1969; homological = numerical with $\mathbb{Q}$ coefficients is the standard conjecture D,
open).

### Mumford–Nakai, ample cycles (pp. 92–99)

**14.59 — Théorème de Mumford–Nakai (pp. 93–94).** $X$ projective over a field, $L$ invertible:
a) $L$ ample; b), b'), b'') growth of $\chi(F \otimes L^n)$, of $\chi(\mathcal{O}_Z \otimes L^n)$, or
$\chi \ge 2$ (resp. $\ge 1$) for some $n$ on integral $Z$ of dimension 1 (resp. $\ge 2$); c), c'),
c'') the same with $\dim H^0$ — are equivalent. d), d') struck. Proof plan: a) ⇒ b) + c) known;
trivial implications; induction on $\dim X$; Lemme 1, Lemme 2 « cf. lettre de Mumford »; c'') ⇒
a) begun. N.B.: implies Weil's ampleness criterion. Status: *not formalised* (ampleness on
projective schemes is only partly available; the equivalence is not proved in full on the page).

**14.60 — Lemme 1, Lemme 2 (p. 94).** If $L$ restricted to every integral proper closed subscheme
is ample, $H^i(X, L^n) = 0$ for $i \ge 2$, $n \gg 0$ (« il faut supposer $X$ projectif »); with a
section of some $L^n$, $|L^n|$ is base-point free and non-constant for $n \gg 0$. Status: *gap*
(referred to a letter of Mumford).

**14.61 — Critère numérique, margin (p. 93).** $D \cdot C > 0$ for every irreducible curve and
$D^d > 0$ (intersections in $GK(X)$). As a criterion of ampleness this omits the intermediate
conditions $D^{\dim V} \cdot V > 0$ of the Nakai–Moishezon criterion. Status: *suspect* (as
written, for $\dim X \ge 3$).

**14.62 — Questions (p. 94).** Can one drop, in d) and d'), the existence of a non-zero section?
Can one drop « $X$ projectif »? Status: *not formalised* (questions).

**14.63 — Cones on a surface (p. 95).** With $P^+$ effective, $Q^+$ positive ($x^2 \ge 0$, $x \cdot
a \ge 0$), $R$ ample: $\mathring{Q}^+ \subset P^+$ (boxed; « Prop. de Castel.? » in the second
transcription); by polarity $\overline{P^+}^{\circ} \subset Q^+$; « $x \in R \iff x \cdot P > 0$ et
$x^2 > 0$ » (th. de Nakai); $R = \mathrm{int}(P^\circ)$, $\overline{R} = P^\circ$ (boxed). Status:
*not formalised* (Riemann–Roch on surfaces; the boxed statements are classical: S. Kleiman, Ann.
of Math. 84, 1966). The page writes $\ell(nx) \ge 2$ for effectivity where $\ge 1$ is meant.

**14.64 — Question (p. 95).** Does $x \cdot P > 0$ imply $x \in R$? Reduced to $x^2 \ne 0$, then to
a divisor with $D^2 = 0$, unfinished. Answered no: Mumford's example of a divisor positive on
every curve with $D^2 = 0$ (R. Hartshorne, Ample subvarieties of algebraic varieties, LNM 156,
1970, ch. I, §10). Status: *not formalised* (question; answered no).

**14.65 — Higher dimension (p. 97).** $\{D^d > 0, D \cdot C > 0\} \iff \{D \in P_1^{+\circ},
\alpha_{d-1} D^{d-1} \in P_1^+\}$; Question $\alpha_{d-1}(P_{d-1}^{+\circ}) \subset P_1^+$; the maps
$\alpha_i$ between cones and their polars. Status: *gap* (the equivalence is stated, not proved;
the question is open on the page).

**14.66 — Positivity of products (p. 99).** Does $D \cdot C \ge 0$ for curves imply $D^i \cdot X_i
\ge 0$? (« ?? »); equivalent forms with the cones, implied by $P_i^{+\circ} P_j^{+\circ} \subset
P_{i+j}^{+\circ}$; the threefold case, boxed « $D^3 \ge 0 $ » via $(D' + nD)^3$. For divisors the
answer is yes (Kleiman 1966: a nef divisor meets every subvariety non-negatively); the inclusion
$P_i^{+\circ} P_j^{+\circ} \subset P_{i+j}^{+\circ}$ for higher codimension is false in general
(O. Debarre, L. Ein, R. Lazarsfeld, C. Voisin, Compos. Math. 147, 2011). Status: *not
formalised* (questions; the divisor case is a theorem, the cone inclusion false).

### Lefschetz conjectures for algebraic cycles (pp. 101–122)

**14.67 — A surface and a hyperplane section (p. 102).** $N^1(X) \to N^1(Y)$ surjective mod
finite groups with kernel of rank $\rho - 1$; $J^1(X) \to J^1(Y)$ injective except $p$; the kernel
$K$ of $\mathcal{A}^1(X) \to \mathcal{A}^1(Y)$ meets $J^1$ in a finite group, so is of finite type;
« en général » $K$ is finite (presumably when the members of good pencils through $Y$ are
irreducible). Status: *not formalised*; the first three are classical, the last a guess (*gap*).
Counted once.

**14.68 — Local Lefschetz conjectures (1)–(3) (pp. 105–106).** $S = \operatorname{Spec} A$ local,
$X$ the punctured spectrum, $Y = X \cap V(f)$, $U = X - Y$, regular, $N = \dim A$: vanishing of
$N^i$, $J^i$, $\mathcal{A}^i$ mod finite groups above the middle; bijectivity and injectivity of
$J^i$, $N^i$, $\mathcal{A}^i$ restrictions below it; critical cases; (3) as a consequence.
Status: *conjecture* (local Lefschetz conjectures for Chow groups; for $i = 1$ the domain of
SGA 2, exp. XI, Samuel's conjecture proved there).

**14.69 — Problem (4) (p. 106).** Define intersection forms on $N^i(X)$ and the critical maps by
vanishing cycles. Status: *not formalised* (problem).

**14.70 — Example $N = 2$ (p. 106).** $N^1(X)$ finite, « th. de Mumford–Hodge » (boxed). A
theorem (D. Mumford, Publ. Math. IHÉS 9, 1961: negative definite intersection matrix of the
exceptional curves). Status: *not formalised*.

**14.71 — Example $N = 3$ (p. 107).** $\mathcal{A}^2(X)$ finite, $J^1(X) \to J^1(Y)$ injective
(both boxed); problems: a natural complement of $J^1(X)$ in $J^1(Y)$, $J^1(X) \simeq
J^1(Y)^\pi$, the Hodge index theorem as negativity. Status: *conjecture* (instances of 14.68).

**14.72 — Example $N = 4$ (pp. 107–108).** $N^2(X)$, $\mathcal{A}^3(X)$ finite; $J^1$ bijective,
$N^1$ injective, « $\Rightarrow \mathcal{A}^1(X) \to \mathcal{A}^1(Y)$ bij. exc. $p$ ». The last
conclusion does not follow and is false: for $A = k[[x,y,z,w]]$, $f = xy - zw$, $\mathrm{Pic}(X)
= 0$ and $\mathrm{Pic}(Y) = \mathbb{Z}$. Status: *suspect*.

**14.73 — Cases $N = 2m+1$, $N = 2m$ (p. 108).** $\mathcal{A}^i(X) \equiv 0$ for $i \ge m+1$;
$N^m(X) \equiv 0$ for $N = 2m$. Status: *conjecture* (consequences of 14.68).

**14.74 — Global Lefschetz conjectures (1): restriction (p. 110).** $X^n$ projective smooth, $Y$
a smooth hyperplane section: $\mathcal{A}^i_r(X) \to \mathcal{A}^i_r(Y)$ bijective (exc. $p$) for
$2i \le n-2$; for $2i = n-1$ injective, bijective on $\tau$-trivial classes, whence « $\mathcal{A}^i_a$
bijectif »; for $2i = n$ injective on $\tau$-trivial classes. Status: *conjecture* (as written the
conclusion for $\mathcal{A}^i_a$ is false: $X = \mathbb{P}^3$, $Y$ a quadric; for $i = 1$ the
statement on $\mathrm{Pic}$ is the Grothendieck–Lefschetz theorem, SGA 2, exp. XII; the parts on
0-cycles fail over $\mathbb{C}$ by Mumford 1969).

**14.75 — Global Lefschetz conjectures (2): Gysin (pp. 110–111).** $\mathcal{A}^r_i(Y) \to
\mathcal{A}^r_i(X)$ bijective for $2i \le n-3$, surjective with $\tau$- and $a$-variants for $2i =
n-2$, surjective on $\tau$-trivial classes for $2i = n-1$. Status: *conjecture* (for $2i = n-1$
this is A' of the letter, false by Clemens; for $X = \mathbb{P}^3$, $Y$ a K3 surface the
bijectivity on 0-cycles fails).

**14.76 — Global Lefschetz conjectures (3): hard Lefschetz (p. 111).** $E^{n-2i} :
\mathcal{A}^i_a \to \mathcal{A}^{n-i}_a$ and $E^{n-2i+1}$ on $\tau$-trivial classes bijective mod
finite groups, whence $E^p$ injective for $p \le n-2i$, surjective for $p \ge n-2i+1$. Status:
*conjecture* (A of the letter; false for the quintic threefold, Griffiths 1969).

**14.77 — (2') and (3') (p. 112).** For the affine $U = X - Y$: $\mathcal{A}^r_i(U) = 0$ for $2i \le
n-2$, $\mathcal{A}^a_i(U) = 0$ for $2i = n-1$; for the affine cone $E$: finiteness statements and
the N.B. identifying $\mathcal{A}_a(E)$, $\mathcal{A}_r(E)^a$ with primitive parts mod finite
groups. Both transcriptions write $\dim E = 2n+1$ for $n+1$. Status: *conjecture*.

**14.78 — Théorème 4 (p. 113).** $A$ local noetherian complete, equidimensional, $f \in
\mathfrak{m}$, $U = S_f$: $\mathrm{cd}\, U \le \dim A$. Proof begun (reduction to $H^i(U,
\mathbb{Z}/\ell) = 0$ for $i > n$, finite over a power-series ring), unfinished. A statement of
this type is Gabber's local affine Lefschetz theorem (reference to check). Status: *gap*.

**14.79 — Checks in dimensions 2, 3, 4 (pp. 114–115).** Instances of 14.74–14.77 marked « ok »,
« ? », « question continue », « question numérique », several « si équiv. num. = équiv. Alb. ».
The « ok » for 0-cycles hold only under Albanese = rational equivalence, false by Mumford 1969;
the « question numérique » cases fail by Griffiths 1969 and Clemens 1983. Status: *conjecture*.

**14.80 — Hypotheses 1) and 2) (p. 117).** 1) numerically trivial cycles mod rational
equivalence are described by finitely many algebraic families ⇒ numerical = $\tau$-equivalence
and $\mathcal{A}^i_a$ finitely generated; 2) $(x,y) - (x,b) - (a,y) + (a,b) \sim 0$. Status:
*conjecture* (both false over $\mathbb{C}$: 1) by Griffiths and Clemens, 2) by Mumford).

**14.81 — Consequences of 1) and 2) (p. 117).** The $\mathcal{A}^i_r(X)^a$ are abelian varieties;
the products $\mathcal{A}^i_r(X)^a \times \mathcal{A}^j_r(Y)^a \to \mathcal{A}^{i+j}_r(X \times
Y)^a$ « est une [illegible] » (ours) or « est nul » (second transcription); $\mathcal{A}_0(X)^a \simeq
\mathrm{Alb}(X)$; 2) ⟺ $\mathcal{A}_0(X \times Y)^a \simeq \mathcal{A}_0(X)^a \times \mathcal{A}_0(Y)^a$
(this equivalence is correct). Status: *reading to check*.

**14.82 — Limited families in $K(X)$ (p. 119).** For $M \subset K(X)$, three equivalent conditions
(bounded families of locally free sheaves; finitely many Hilbert polynomials and quotients of
$\mathcal{O}(-n)^N$; …); (iii) ⇒ (ii) trivial, (ii) ⟺ (i) by the characterisation of bounded
families, (ii) ⇒ (iii) broken off. Status: *gap*.

**14.83 — Limited families of cycles (pp. 120, 122).** For $M' \subset Z^i(X)$, five conditions
(i)–(v); « Ceci prouve » (ii) ⇒ (i) ⟺ (iv) ⇒ (iii) ⇒ (v) (by bounded families, the definition
of $K$-equivalence, Riemann–Roch without denominators). The converse (v) ⇒ (i) is not claimed
and is false (Griffiths). Status: *not formalised* (Hilbert schemes, $K$-theory of varieties).

### A chain of statements (pp. 125–127)

**14.84 — Statements 1°–6° bis (p. 125).** Products of algebraically trivial classes vanish (on
$X$, on $X \times Y$, for 0-cycles); $(x,y) - (x,b) - (a,y) + (a,b) \sim 0$; on an abelian variety
$x \mapsto (x) - (0)$ is a homomorphism, $A_0(A)^a \to A$ an isomorphism; $A_0(X)^a \to
\mathrm{Alb}$ an isomorphism for every $X$; $A_0(X \times Y)^a \simeq A_0(X)^a \times A_0(Y)^a$.
All false over $\mathbb{C}$ for rational equivalence (Mumford 1969: products of curves of genus
$\ge 1$, abelian surfaces). Status: *suspect*.

**14.85 — The implications between them (pp. 125, 127).** The double arrows of p. 125 and the
scheme $[2, 2\text{ bis}, 3, 3\text{ bis}] \Leftrightarrow [4, 4\text{ bis}] \Rightarrow [5]$, $5^\circ
\Rightarrow [6, 6\text{ bis}] \Rightarrow [2, \dots]$ of p. 127, with a struck « th. de Weil ». The
reading verifies 2° ⟺ 3°, 3° bis ⇒ 4°, 4° ⇒ 4° bis, 3° ⟺ 6°. Status: *not formalised* (Chow
groups); the others are *gap* on the page. Counted once.

### The generic member of a linear system (pp. 130–131)

**14.86 — $A(Y(y)) = \mathrm{Im}\,A(X) + \mathrm{Im}\,A(C)$ (p. 130).** For the generic member
$Y(y)$ of a family parametrised by a rational variety $S$, with base locus $C$ of codimension $j+1$
and blow-up $X'$: by $f^* f_* y' = y' + \alpha_*(u)$, boxed $A(Y(y)) = \mathrm{Im}\,A(X) +
\mathrm{Im}\,A(C)$, and $A^i(Y(y)) = \mathrm{Im}\,A^i(X) + \mathrm{Im}\,A^{i-j}(C)$. The page writes
$y'$ for $y_y$. Status: *not formalised* (Chow groups, blow-up formula); the page gives the
argument.

Page 131 (pencil jottings on the back of an IHÉS letterhead: $x^2 - y^3$, $k[t]$, $t^2, t^3$,
$k[x,y]/xy$, sketches) carries no statement.

## 4. Status table

| No. | Page | Label | Assumes | Lean | Status | Notes |
|---|---|---|---|---|---|---|
| 14.1 | 2 | 4°), structure d'effectivité | motives | — | conjecture | Conjectural category of motives (standard conjectures); items 1°–3° absent. |
| 14.2 | 2 | Axiome (finiteness) | motives | — | suspect | False for all motives (infinitely many non-isogenous elliptic curves); end of the box unread. |
| 14.3 | 4 | effective cocharacters, $\mathrm{Pl}(i)$ | motives | — | ready | Linear algebra of gradings; $E(n)$ (ours) vs $E(-n)$ (second transcription). |
| 14.4 | 6 | cones of cocharacters | motives | — | not formalised | Reductive groups, Weyl groups not in Mathlib. |
| 14.5 | 8 | structures from cocharacters | motives | — | gap | Saturation condition never stated. |
| 14.6 | 8–10 | $I(G) \to \mathrm{Eff}(G)$; Questions | motives | — | conjecture | Generalised Hodge conjecture (open); first map not injective as such. |
| 14.7 | 12 | torus: $\dim S = 1$ | motives, polarisation | — | gap | His proof struck; the reading proves it. |
| 14.8 | 14 | $K(T) = \mathbb{Z}[M]^\pi$ of finite type | — | — | ready | Noether's theorem on invariants of a finite group. |
| 14.9 | 14 | effective characters, finiteness « fausse » | motives | — | reading to check | Last paragraph very uncertain. |
| 14.10 | 18–20 | Example E, $\Theta_0^2 = -2$ | — | — | ready | Bilinear algebra on four intersection numbers; « K » read « tr » (degree) by the second transcription. |
| 14.11 | 23 | Définition 1.1 | — | — | not formalised | Albanese equivalence; « [projectif] » bracketed (ours) or struck (second transcription). |
| 14.12 | 23–27 | Proposition 1.2 (i)–(v) | — | — | not formalised | No cycles or intersection theory in Mathlib; (iii) « à vérifier »; (i) gives $\mathfrak{z} + \mathfrak{z}'$. |
| 14.13 | 25 | « Lemme à dégager » | — | `Folder14.albSum_extProd`, `Folder14.deg_extProd` | partial | Bilinear formula proved, with $\mathrm{Alb}(T \times T') = \mathrm{Alb}(T) \times \mathrm{Alb}(T')$ built into `albSum`; attributed to p. 29 in Lean. |
| 14.14 | 27 | Scholie 1.3 | — | — | not formalised | Functoriality of $A^*_{\mathrm{alb}}$. |
| 14.15 | 28–29 | Théorème 1.4 | — | — | not formalised | Classical; blank reference filled by 14.36. |
| 14.16 | 28 | Remarque 1.5 | — | — | not formalised | Question; answered no (Mumford 1969). |
| 14.17 | 29 | Théorème 1.6 | — | `Folder14.extProd_sub_single`, `Folder14.deg_extProd_sub_single`, `Folder14.albSum_extProd_sub_single`, `Folder14.albSum_extProd_eq_zero` | partial | Only the 0-cycle computation; Albanese of a product is a hypothesis; « lisse » (ours, checked by a reader) vs « qu. pr. » (second transcription). |
| 14.18 | 29 | N.B. (is $\mathfrak{t}$ rationally trivial?) | — | — | not formalised | Question; answered no (Mumford 1969). |
| 14.19 | 30–33 | Théorème 2.1 | — | — | not formalised | Abelian varieties; the cycle $U$ is Question 1 of p. 70. |
| 14.20 | 33 | Corollaire 2.2 | — | — | not formalised | Numbered 1.7 in the second transcription; « diviseur » for cycle. |
| 14.21 | 33 | Corollaire 2.3 | — | — | not formalised | Rests on 14.20. |
| 14.22 | 33 | Corollaire 2.4 | — | — | ready | Ring-theoretic core with divisibility. |
| 14.23 | 34 | Déf. 2.5, Prop. 2.6, 2.7 | — | — | not formalised | Algebraic maps to $A^i_{\mathrm{alb}}$. |
| 14.24 | 35–36 | N.B., algebraic homomorphisms | — | — | not formalised | Invertibility left as a question. |
| 14.25 | 36 | Dualité | — | — | gap | « il faut vérifier » independence of the cycle. |
| 14.26 | 37–38 | Théorème 3.1 | — | — | gap | « dém. pas faite »; sketch stops p. 38. |
| 14.27 | 40–41 | Astuce de Tate | Tate conj. for divisors | — | reading to check | « peut-être » (ours) vs « pour tt $i$ » (second); $U$ vs $\mathfrak{g}$; « Par Tate » vs « Pr. Tits ». |
| 14.28 | 43 | Conjecture A | — | — | conjecture | Lefschetz type; false for algebraic equivalence (Griffiths 1969); homological form open. |
| 14.29 | 44 | Conjecture A', A' ⇒ A | — | — | conjecture | False for algebraic equivalence (Clemens 1983). |
| 14.30 | 44 | Conjecture B | — | — | conjecture | Hodge standard conjecture; known in char. 0, open in char. $p$. |
| 14.31 | 44–46 | consequences of A, B | A, B | — | conjecture | « $\tau$ = num » false (Griffiths); numerical motives semisimple (Jannsen 1992). |
| 14.32 | 45 | Conjecture A'' | — | — | conjecture | Stated equivalent to A'. |
| 14.33 | 48–49 | Résumé | — | — | not formalised | Summary of 14.35–14.48. |
| 14.34 | 50 | table of four cases | — | — | not formalised | $\varphi_X$ written for $\psi_X$ in case II. |
| 14.35 | 51 | Théorème 1.1 | — | — | not formalised | Classical functoriality of Albanese. |
| 14.36 | 51 | Corollaire 1.2 | — | — | not formalised | Immediate from 14.35; fills the reference of 14.15. |
| 14.37 | 52–54 | Corollaire 1.3, Lemme 1.4 | — | — | not formalised | « diviseur » for 0-cycle in 1.4. |
| 14.38 | 54–55 | Lemme 1.5 | — | — | gap | « nous nous dispensons ici d'expliciter ». |
| 14.39 | 55 | Théorème 1.6 (ℓ-adic square) | — | — | not formalised | ℓ-adic cohomology. |
| 14.40 | 56 | Corollaire 1.7 | — | — | not formalised | Classical. |
| 14.41 | 56–57 | Remarques 1.8 | — | — | not formalised | Relative version. |
| 14.42 | 57–60 | Proposition 2.1 | — | — | not formalised | Struck Cor. 2.2 of p. 60 not counted. |
| 14.43 | 61 | Corollaire 2.2 (second) | — | — | gap | Sign question. |
| 14.44 | 61 | Proposition 2.3 | — | — | gap | « Vérification … par AQT ». |
| 14.45 | 61–63 | Proposition 2.4 | — | — | not formalised | Denominator claim partly illegible, a gap. |
| 14.46 | 63–64 | Corollaire 2.5 | — | — | reading to check | Torsion clause struck (ours) or kept (second transcription). |
| 14.47 | 64–67 | Corollaire 2.6 (Lefschetz for $H^1$) | — | — | not formalised | Known (cf. Kleiman 1968). |
| 14.48 | 67–69 | Proposition 2.7 (second) | — | — | not formalised | Converse of 2.4. |
| 14.49 | 70 | Questions 1), 2) | — | — | not formalised | Questions on integral cycles. |
| 14.50 | 72 | Kummer sequences | — | — | not formalised | Étale cohomology. |
| 14.51 | 73 | Alb, Pic and $H^1$, $H^{2n-1}$ | — | — | not formalised | Up to torsion; questions in brackets. |
| 14.52 | 75 | I (1)–(3) | — | — | not formalised | Abelian varieties up to isogeny. |
| 14.53 | 77 | ℓ-adic realisation, trace isomorphisms | — | — | gap | « vérifier s'il n'y a pas un signe ! ». |
| 14.54 | 79 | 3) degree of an isogeny | — | — | ready | Top exterior power acts by the determinant. |
| 14.55 | 80–84 | image cycle, multivector | — | — | ready | Plücker; slips $\bigwedge^{2n-1}$, $\mathcal{C}(A)$. |
| 14.56 | 86–88 | NS and homomorphisms | — | — | not formalised | The $\bigwedge^2$ identity is elementary. |
| 14.57 | 88 | Question (algebraic classes) | — | — | reading to check | Start of the sentence illegible; Tate conjecture for divisors on $A \times B$ (Tate 1966, Faltings 1983). |
| 14.58 | 91 | Tableau des anneaux | — | — | conjecture | Several « ? »; mostly settled (Griffiths, Clemens, Mumford); conjecture D open. |
| 14.59 | 93–94 | Théorème de Mumford–Nakai | — | — | not formalised | Proof plan incomplete on the page; finding « 14-nakai-euler-characteristic-criterion ». |
| 14.60 | 94 | Lemmes 1, 2 | — | — | gap | « cf. lettre de Mumford ». |
| 14.61 | 93 | critère numérique (margin) | — | — | suspect | Omits the intermediate conditions of Nakai–Moishezon. |
| 14.62 | 94 | Questions | — | — | not formalised | Questions. |
| 14.63 | 95 | cones on a surface | — | — | not formalised | Classical (Kleiman 1966); $\ell(nx) \ge 2$ for $\ge 1$. |
| 14.64 | 95 | Question $x \cdot P > 0 \Rightarrow x \in R$ | — | — | not formalised | Answered no (Mumford's example). |
| 14.65 | 97 | higher dimension, Question | — | — | gap | Stated, not proved. |
| 14.66 | 99 | positivity of products | — | — | not formalised | Divisors: yes (Kleiman 1966); cone inclusion false (Debarre–Ein–Lazarsfeld–Voisin 2011). |
| 14.67 | 102 | surface and hyperplane section | — | — | not formalised | Classical except the guess « en général $K$ fini ». |
| 14.68 | 105–106 | local Lefschetz conjectures (1)–(3) | — | — | conjecture | $i = 1$: SGA 2, exp. XI. |
| 14.69 | 106 | Problem (4) | — | — | not formalised | Problem. |
| 14.70 | 106 | $N = 2$, « th. de Mumford–Hodge » | — | — | not formalised | Theorem (Mumford 1961). |
| 14.71 | 107 | $N = 3$ | — | — | conjecture | Instances of 14.68. |
| 14.72 | 107–108 | $N = 4$ | — | — | suspect | « $\mathcal{A}^1$ bij. » false: 3-dimensional node. |
| 14.73 | 108 | $N = 2m+1$, $N = 2m$ | — | — | conjecture | Consequences of 14.68. |
| 14.74 | 110 | global (1) restriction | — | — | conjecture | $2i = n-1$ as written false (quadric in $\mathbb{P}^3$); $i = 1$: SGA 2, exp. XII. |
| 14.75 | 110–111 | global (2) Gysin | — | — | conjecture | $2i = n-1$ is A' (Clemens); 0-cycles fail (K3 in $\mathbb{P}^3$). |
| 14.76 | 111 | global (3) hard Lefschetz | — | — | conjecture | A of the letter (Griffiths). |
| 14.77 | 112 | (2'), (3') | — | — | conjecture | $\dim E = 2n+1$ in both transcriptions, for $n+1$. |
| 14.78 | 113 | Théorème 4 ($\mathrm{cd}\,U \le \dim A$) | — | — | gap | Proof unfinished; Gabber's local affine Lefschetz (reference to check). |
| 14.79 | 114–115 | checks $n = 2, 3, 4$ | — | — | conjecture | « ok » for 0-cycles rest on alb = rat (false); « question numérique » cases fail. |
| 14.80 | 117 | hypotheses 1), 2) | — | — | conjecture | Both false over $\mathbb{C}$. |
| 14.81 | 117 | consequences of 1), 2) | 1), 2) | — | reading to check | « est une [illegible] » (ours) vs « est nul » (second transcription). |
| 14.82 | 119 | limited families in $K(X)$ | — | — | gap | (ii) ⇒ (iii) broken off. |
| 14.83 | 120, 122 | limited families of cycles | — | — | not formalised | Hilbert schemes; (v) ⇒ (i) false and not claimed. |
| 14.84 | 125 | statements 1°–6° bis | — | — | suspect | False over $\mathbb{C}$ (Mumford 1969). |
| 14.85 | 125, 127 | implications between them | — | — | not formalised | Some verified by the reading. |
| 14.86 | 130 | $A(Y(y)) = \mathrm{Im}\,A(X) + \mathrm{Im}\,A(C)$ | — | — | not formalised | Argument on the page (blow-up formula). |

Totals (86 statements): proved 0, corrected 0, refuted 0, partial 2, not formalised 40, ready 6,
gap 12, suspect 4, conjecture 17, reading to check 5.

### Leaves outside the count

| Pages | What | Note |
|---|---|---|
| 3, 5, 7, 9, 11, 13, 15 | English typescript on the Brauer group of a ringed space (pages III.4–IV.2 and II.9), upside down | Named in issue #235; consistent with the Brauer typescript backing the last run of folder 12 (finding « 14-brauer-typescript-shared-with-12 »). |
| 19 | French typescript in blue ink | Verso of p. 18. |
| 21 | Bourbaki draft « n° 391 », p. 14 (pseudo-reflections) | Upside down. |
| 42 | faint duplicate of the letter's first leaf | — |
| 74 | English typescript on Hopf algebras | Upside down. |
| 76, 78 | French typescript on topos cohomology (Cor. 2.6, Déf. 3.5) | — |
| 81, 83, 85, 87, 89 | typescript on sites and $C$-acyclic sheaves | Upside down. |
| 96, 98, 100 | typed comments on complete local rings; « § IV Différentielles et dérivations » | Hand of that typescript. |
| 103 | EGA typescript, p. « 115 » | His corrections concern the typescript. |
| 121, 123, 126, 128 | SGA 3 typescripts (stabilisers; Cartan subgroups) | Cancelled by strokes. |
| 17, 22, 71, 104, 109, 118, 124, 129 | blank | — |
| 1, 16, 39, 47, 90, 92, 101 | covers in his hand | Their words head the sections; no statement. |
| 131 | pencil jottings on an IHÉS letterhead | No statement. |

## 5. Divergences and doubts

1. **Partial** (14.13, 14.17, pp. 25, 29). The Lean file proves the 0-cycle computation only. Its
   hypothesis $\mathrm{Alb}(T \times T') = \mathrm{Alb}(T) \times \mathrm{Alb}(T')$ is not on page
   29 (the page uses it silently) and is built into the definition of `albSum`; the varieties are
   arbitrary types. Of the four theorems attributed to p. 29, `extProd_sub_single` and
   `albSum_extProd_sub_single` are literally on the page; `albSum_extProd` and `deg_extProd` are
   the « Lemme à dégager » of p. 25 in general form; `albSum_extProd_eq_zero` is a generalisation
   used for p. 29. The docstring describes Th. 1.6 as about « the quotient ring of
   correspondences »; on the page it is the ring $A'^*(X)$ of cycles modulo Albanese
   equivalence.
2. **Suspect** (14.2, 14.61, 14.72, 14.84). The finiteness axiom fails for all motives; the
   numerical criterion of the margin of p. 93 is weaker than Nakai–Moishezon; the conclusion
   « bijectif » for $N = 4$ contradicts the page's own table (node in dimension 3); the chain of
   p. 125 is false over $\mathbb{C}$. Checked against the literature cited, not in Lean.
3. **Conjecture** (14.28–14.32, 14.58, 14.68–14.80). The letter's conjectures are for algebraic
   equivalence; in that form A, A' and the claim « $\tau$ = numerical » are false (Griffiths 1969,
   Clemens 1983). The standard conjectures are their homological reformulation. The local and
   global Lefschetz tables of pp. 105–115 are conjectures he tests; their « ? » are where the
   counterexamples fall. A Lean treatment states each as a `Prop` and proves only the implications
   he draws (e.g. 14.73 from 14.68).
4. **Reading to check** (14.9, 14.27, 14.46, 14.57, 14.81). In each case a word that decides
   the strength or the sense of the statement differs between the transcriptions or is
   illegible: « peut-être » or « pour tt $i$ » (p. 41), a struck or kept clause (p. 64), « est une
   [illegible] » or « est nul » (p. 117), the start of the question of p. 88, the paragraph « fausse »
   of p. 14. See [review/transcriptions.md](review/transcriptions.md).
5. **Gaps announced by him.** « à vérifier » (p. 27), « il faut vérifier » (p. 36), « dém. pas
   faite » (p. 37), « nous nous dispensons » (p. 54), the AQT of p. 61, signs (pp. 61, 77), the
   denominators of p. 63, the letter of Mumford (p. 94), the unfinished Th. 4 (p. 113) and (ii) ⇒
   (iii) of p. 119.
6. **Within reach of Lean now** (*ready*): 14.3 (gradings and twists), 14.8 (invariants of a
   finite group), 14.10 ($\Theta_0^2 = -2$), 14.22 (Cor. 2.4, ring core), 14.54 (degree of an
   isogeny on $\bigwedge^{\mathrm{top}}$), 14.55 (Plücker). Each states the algebraic core with the
   geometric input as a hypothesis, as the existing file does.
