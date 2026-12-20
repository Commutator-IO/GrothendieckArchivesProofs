# Chapter 1 — Tensor categories and Tannaka duality (folder 10)

Montpellier, Grothendieck fonds, folder 10, 197 pages, group « Théorie des motifs » (dated by the
archive 1958 – c. 1977, not dated on the leaves). Lean: `Grothendieck/RepresentationTheory/Folder10.lean`
(pages 65 and 191–197), `Folder10TensorCategories.lean` (pp. 117–139), `Folder10Dictionary.lean`
(pp. 120–168), `Folder10RepresentationRings.lean` (pp. 142–188), `Folder10Polarisations.lean`
(pp. 3–25), `Folder10Filtrations.lean` (pp. 63–97). Work tracked in issue #235, steps 0
and 1, then step 4 for this folder; the fresh-reader review is
[review/chapter-1.md](review/chapter-1.md), with its answers at the end.
[Back to the register](README.md).

## 1. What the chapter does

The folder is a workshop, not a text. In the order of the leaves: an axiomatics of polarisations
on graded ⊗-categories (pp. 3–16) and an older draft of the same subject in terms of the algebra
$\mathrm{End}(M)$ with its adjoint involution and cones of positive forms (pp. 18–30); a
typescript of SGA 3 that is not his text (pp. 32–57, outside the count); a tannakian category with
diagonalisable band (pp. 59–60); the « numerical characters » of a tannakian category and the fact
that they do not determine it (pp. 61–65); the gerbe of $F$-isocrystals, its band, the slope torus
and Dieudonné–Manin rewritten (pp. 66–83); another foreign leaf (pp. 85–86, outside the count);
filtrations of a fibre functor, parabolics and their splitting (pp. 88–98); six examples addressed
to Saavedra — gradings, De Rham filtration, pre-Hodge structures, profiniteness (pp. 101–108);
recovering an affine group from its module category (pp. 110–112); the plan of a treatise in nine
chapters and the table of contents of its chapter 1 (pp. 114–116); the typescript
« ⊗-catégories »: axioms, ⊗-functors, the dictionary category ↔ bialgebra, twisted fibre
functors, symmetry data, base change, instructive examples, a freeness theorem (pp. 117–136);
motives with coefficients (pp. 138–139); representation rings $A^G$, induction, $T^n$ and Chern
rings (pp. 142–154); the dictionary built a second time by hand (pp. 156–179); the hypergroup of
indecomposable classes and three representation rings computed: $\mathbb{G}_a$, $\mathbb{G}_m$,
$\mathbb{G}_a \rtimes \mathbb{G}_m$ (pp. 180–197).

**Placed against his plan (p. 114, chapter 1 contents pp. 115–116).** The plan has nine chapters:
1 operations ⊗ on a category, 2 ⊗-categories with fibre functor and Tannaka duality, 3 examples
and detailed dictionary, 4 filtrations of a fibre functor, 5 structure theorem in terms of gerbes,
6 polarisation, Hodge groups, 7 reductive band, classification over ℝ, 8 Hodge structures and
Mumford–Tate groups, 9 effectivity. No leaf carries the number of a chapter; the statements fall
under them as follows (column « Plan » of the table): pp. 117–119 (axioms, ⊗-functors, dissociation
of constraints, $\mathrm{End}(\mathbf{1})$) are chapter 1, Par. 1–4 of pp. 115–116; pp. 120–128,
156–179 (dictionary, twisted fibre functors, base change and torsors) are chapter 1 Par. 5–6 and
chapter 2; pp. 59–65, 101–108, 129–136, 138–139, 142–154, 180–197 are chapter 3; pp. 88–98 and
the filtration items of pp. 102–105 are chapter 4; pp. 66–83 and p. 124 (11) are chapter 5;
pp. 3–30 and p. 108 (6) are chapter 6; pp. 13–15 (maximal compacts) touch chapter 7; pp. 105–107
(pre-Hodge structures) chapter 8; the effectivity of $F$-isocrystals (pp. 67–68, 74) chapter 9.

**What Mathlib has** (checked for step 4 of #235, Mathlib of the repository's pin). Monoidal,
braided and symmetric categories (`Mathlib/CategoryTheory/Monoidal/`, `Monoidal/Braided/`), with
the coherence lemmas (`unitors_equal`, `braiding_tensorUnit_left`); rigid categories
(`Monoidal/Rigid/Basic.lean`, `Braided.lean`, `Functor.lean`); lax and strong monoidal functors
(`Functor.LaxMonoidal`, `Functor.Monoidal`) and monoidal natural transformations
(`NatTrans.IsMonoidal`); preadditive and linear monoidal categories (`MonoidalPreadditive`,
`MonoidalLinear`); internal monoids, comonoids, bimonoids and Hopf monoids in a monoidal category
(`Mon`, `Comon_`, `Bimon_`, `Hopf_`); graded objects with their monoidal structure and braiding
(`CategoryTheory/GradedObject/`). Coalgebras, bialgebras and Hopf algebras over a commutative ring
(`RingTheory/Coalgebra/`, `RingTheory/Bialgebra/`, `RingTheory/HopfAlgebra/`), with the counit and
comultiplication as algebra maps (`Bialgebra.counitAlgHom`, `comulAlgHom`), group-like elements
(`IsGroupLikeElem`, $S(g)\,g = g\,S(g) = 1$, linear independence of group-likes, the group-likes of a
monoid algebra are the monomials: `MonoidAlgebra.isGroupLikeElem_iff_mem_range_of`), primitive
elements and their commutator (`IsPrimitiveElem.commutator`), the antipode as an
anti-homomorphism (`HopfAlgebra.antipode_mul_antidistrib`); the algebra map
$\mathrm{End}\,M \otimes \mathrm{End}\,N \to \mathrm{End}(M \otimes N)$
(`Module.endTensorEndAlgHom`). Representations (`Representation`, `Rep`, `FDRep`), Maschke's theorem,
characters of finite groups, induced and coinduced representations
(`RepresentationTheory/Induced.lean`, `Coinduced.lean`), group cohomology with Hilbert 90. Tannaka
duality in two special forms: `RepresentationTheory/Tannaka.lean` recovers a *finite* group $G$
from `FDRep k G` and its monoidal forgetful functor ($G \simeq \mathrm{Aut}(\mathrm{forget})$, $k$ a
domain), and `Algebra/Category/ModuleCat/Tannaka.lean` recovers a ring $R$ as the endomorphisms of
the forgetful functor `ModuleCat R ⥤ AddCommGrp` (`ModuleCat.ringEquivEndForget₂`). Fibre functors
exist only for Galois categories (`CategoryTheory/Galois/`: finite sets with a profinite group
action, Grothendieck's SGA 1 setting). The one-dimensional case of Dieudonné–Manin is
`WittVector.isocrystal_classification`.

**What Mathlib lacks.** Comodules over a coalgebra (the word appears only in a docstring) and
their categories, hence the dictionary category ↔ bialgebra itself; tannakian categories and
fibre functors over a base; the reconstruction theorem for affine group schemes; gerbes and
bands; affine group schemes as functors with their representation categories, algebraic tori,
reductive groups, parabolics and unipotent radicals; super vector spaces and the Koszul rule;
the Krull–Schmidt theorem; the split Grothendieck ring of representations; Mackey's formula;
λ-rings with Chern classes; crystals and isocrystals beyond rank one; Hodge structures; motives.
Most statements of the folder therefore have an algebraic core that can be stated now (linear
algebra on forms, Hopf algebra identities at the level of an algebra $U$ and its modules,
representations of $\mathbb{G}_a$, $\mathbb{G}_m$ through their Lie algebra or explicit matrices,
finite groups) and a frame that cannot. In step 4 the dictionary of pp. 120 and 156–168 is proved
at the level of an algebra $U$ with an arbitrary diagonal (`Folder10Dictionary`).

**Step 4 of #235 (20 December).** Every row now has a final status or *reading to check*. Proved
in Lean, at the level of their algebraic core: the linear algebra of Weil forms (pp. 3–25), the
grading of $\mathfrak g$ and the filtration (pp. 96–97), the axioms of ⊗-categories and the
dictionary ⊗ ↔ diagonal for an algebra $U$ (pp. 117–168). False on the page and refuted: the
formulas (5), (26), (29), (iii) of pp. 143–149 (Mackey), the Lemme of p. 151 for genuine forms
(every $n \ge 2$), « hypergroupe discret » (p. 181) and the classification by nilpotent operators
(p. 183) in characteristic $p$, the table entry $E_5$ (p. 188, corrected), the question of p. 128
(answered no by his own p. 130), and the semisimplicity of pre-Hodge structures (p. 107). Not
false on the page (review, M1–M2): on p. 118 his hand correction already says that b) is « sans
doute pas » a formal consequence of a), which Lean confirms (10.107); on p. 166 « $= 1$ » is the
unit $\etaarepsilon$ of the convolution algebra, as p. 168 uses it (10.162); on p. 131 the
verdict on « foncteurs fibres gradués » depends on the grading group (10.129, *reading to check*).
The thirteen *reading to check* rows need the facsimile.

## 2. Setting and notation

| His term | Current name | Lean |
|---|---|---|
| $\otimes$-catégorie (p. 117: additive, $\varphi$ pentagon, $\psi$ with $\psi\psi = \mathrm{id}$, hexagon, unit, biadditive) | additive symmetric monoidal category | `MonoidalCategory`, `SymmetricCategory`, `MonoidalPreadditive` (Mathlib) |
| contraintes $\varphi$, $\psi$, $\underline{1}, u, v$ | associator, symmetry, unit, unitors | `α_`, `β_`, `𝟙_`, `λ_`, `ρ_` |
| $\otimes$-foncteur, $c$, $i$ | (strong) monoidal functor | `Functor.Monoidal` |
| rigidité, $\check X$ | rigid category, dual | `RigidCategory`, `ExactPairing` |
| foncteur fibre | fibre functor | none |
| foncteur fibre tordu (p. 121) | super fibre functor, $\mathbb{Z}$- or $\mathbb{Z}/2$-graded | none |
| règle de Koszul, « Koko » | Koszul sign rule | none |
| $U = \mathrm{End}(F)$, $A$ its topological dual (pp. 120, 156) | profinite algebra, coalgebra of coefficients | `Coalgebra`, `Bialgebra` (finite level) |
| permis (U-module) | continuous finite-dimensional module | none |
| éléments de type groupe $\Delta g = g \otimes g$ | group-like elements | `IsGroupLikeElem` |
| antipodisme, $\vee$ | antipode | `HopfAlgebra.antipode` |
| gerbe, lien | gerbe, band | none |
| forme de Weil (p. 3) | form with positive trace form $\mathrm{Tr}\, u^*u > 0$ | none |
| prépolarisation, polarisation (pp. 5–6) | — | none |
| $C$ with $C^2 = \eta$, hodgien (p. 12) | Weil element / Cartan involution | none |
| $A^G$, $A^u$, $I^u$, $\boxtimes$, $*$, $T^n$ (pp. 142–149) | representations, restriction, induction, exterior product, induction product, tensor powers | `Rep`, `Rep.ind` (partly) |
| anneau de Chern | λ-ring with Chern classes | none |
| $A(G)$ (pp. 146, 182–197) | split Grothendieck ring (classes of all f.d. representations) | none |
| $e_{n,k}$, $\sigma_n$, $\xi = e_{0,2}$ (pp. 194–197) | string $k[Z]/Z^k$ with weights $n, n+p, \dots$ | `sX`, `sY`, `IsoRep` |

Pages: the archive's numbering, which is ours. In the second transcription (Book II of an
independent edition) the scan number is our page + 1 (checked on pp. 3, 114 and 188); pp. 32–57
are in its Book I, scans 033–058.

**Outside the count.** Pp. 32–57: typescript of SGA 3, n°s 10 (projective limits of group
preschemes) and 11 (affine group preschemes, Chevalley's theorems 11.16–11.17), corrected in his
hand; it is not his text for this folder and is not registered. Pp. 85–86: one leaf of a typescript
« Topos classifiant d'un pro-groupe » (2.7.1–2.7.3) and, on its back, in his hand, a census of the
simple types (« 21 cas à examiner ») — foreign to the folder. Blank or cover leaves: pp. 1–2, 17,
19, 21, 31, 58, 84, 87, 91, 93, 99, 100, 109, 113, 137, 140, 141, 155. Struck passages (Exemple 2
of p. 65, the boxed block of p. 97, the end of p. 98, the NB of p. 104, the hope of p. 123, the
last third of p. 135) are not registered. The empty « Cor. » that ends p. 83 is not a statement.

## 3. Results, in the order of the pages

Status words are those of issue #235 (no row is *ready*, *gap* or *suspect* since step 4).
« Not formalised » says what is missing.

### Polarisations sur les ⊗-catégories graduées (pp. 3–16)

**10.1 — §1 (p. 3).** A non-degenerate symmetric or alternating $\varphi : M \otimes M \to L$ gives
an anti-involution $u \mapsto u^*$ of $\mathrm{End}(M)$ and a bijection $\mathrm{Hom}(M \otimes M,
L) \simeq \mathrm{End}(M)$ carrying the transpose to $u \mapsto \varepsilon u^*$. **Lean:**
`adj_adj`, `adj_mul`, `adj_add`, `adj_one`, `transpose_form_eq`. Status: *proved* in the matrix
model ($M = \mathbb{R}^n$, $\varphi(x, y) = x^{\mathsf T} F y$, $F^{\mathsf T} = \varepsilon F$,
$u^* = F^{-1} u^{\mathsf T} F$): $u \mapsto u^*$ is an involutive anti-automorphism, and under $\psi
= \varphi(\cdot, a\,\cdot)$ the transpose of $\psi$ corresponds to $\varepsilon a^*$ — the factor
$\varepsilon$, doubtful in our transcription, is right. The target $L$ and the category are not
modelled.

**10.2 — §2 (p. 3).** Weil condition $\mathrm{Tr}\, u^*u > 0$ for $u \ne 0$; it implies
$\mathrm{End}(M)$ semisimple (finite dimension) and that $\varphi$ restricted to a subobject is
Weil. Status: *not formalised*: in the category $\mathrm{End}(M)$ is a $*$-stable subalgebra of
$\mathrm{End}_k(M)$, and the semisimplicity of a finite-dimensional real algebra with positive
involution, and the restriction to subobjects, are not set up. True (a nilpotent ideal $I$ gives
$\mathrm{Tr}\, u^*u = 0$ for $u \in I$).

**10.3 — §3 (p. 3).** $\varphi \oplus \psi$ is Weil iff $\varphi$, $\psi$ are and $\mathrm{Tr}\,
u^*u > 0$ for all $u : M \to N$, $u \ne 0$ (« compatibles »). **Lean:** `trace_sum_form`,
`isWeil_sum_iff`, `cross_cross`, `crossPos_comm`, `isWeil_sum_iff_same_parity`. Status: *proved* in
the matrix model (as 10.1): $\mathrm{Tr}(u^*u)$ for $\varphi \oplus \psi$ splits along the four
blocks of $u$, so $\varphi \oplus \psi$ is a Weil form iff $\varphi$, $\psi$ are and
$\mathrm{Tr}(c^\dagger c) > 0$ for all non-zero $c : M \to N$ and $c : N \to M$. With $\varphi$,
$\psi$ both $\varepsilon$-symmetric, as on the page, $(c^\dagger)^\dagger = c$ and
$\mathrm{Tr}(c\,c^\dagger) = \mathrm{Tr}(c^\dagger c)$, so the two halves are equivalent and the
condition for $u : M \to N$ alone suffices, as the page states (`isWeil_sum_iff_same_parity`).
For opposite parities the two halves exclude each other, which is why the hypothesis matters. The
category (morphisms a $*$-stable subspace, subobjects) is not modelled.

**10.4 — §4 (p. 4).** Compatibility is reflexive and symmetric, not transitive (margin: when
$\mathrm{Hom}(M,N) = \mathrm{Hom}(N,M) = 0$). **Lean:** `not_compatible_neg`. Status: *partial*:
$x^2$ and $-x^2$ on $\mathbb{R}$ are Weil forms and are not compatible. With an object $N$ having no
maps to or from $M$ (his margin), any Weil form on $N$ is compatible with both, so compatibility is
not transitive; that step needs the category and is not modelled. Reflexivity and symmetry are
immediate from the definition.

**10.5 — §4 (p. 4).** If $\varphi \sim \varphi'$ and $\psi \sim \psi'$ then $\varphi \sim \psi$ iff
$\varphi' \sim \psi'$ (« il faut expliciter »). Status: *not formalised*: no proof on the page (« il
faut expliciter »); it rests on compatibility being an equivalence relation on a fixed object
(10.6), not formalised. True, as a consequence of 10.6 and 10.3.

**10.6 — §5 (pp. 4–5).** For $\psi = \varphi(\cdot, \alpha\,\cdot)$: compatible with $\varphi$ iff
$\mathrm{Tr}\, u^* \alpha u > 0$ for $u \ne 0$; on a fixed $M$ compatibility of Weil forms is an
equivalence relation; $\varphi \oplus \psi$ is then Weil and compatible with both. **Lean:**
`compatible_self_iff`. Status: *partial*: for $\psi = \varphi(\cdot, \alpha\,\cdot)$ on the same
$M$, compatibility is the condition $\mathrm{Tr}(u^*\alpha u) > 0$ for $u \ne 0$ (one of the two
halves of 10.3). Not formalised: that compatibility of Weil forms on a fixed $M$ is an equivalence
relation (positivity of $\alpha$ for the positive involution), and that $\varphi \oplus \psi$ is
then compatible with both.

**10.7 — §6 (pp. 4–5).** A family of pairwise compatible Weil forms stays so under direct sums and
induced forms on subobjects. Status: *not formalised*: stability under direct sums follows from
10.3; the induced forms on subobjects need the category. True.

**10.8 — Proposition (p. 5).** Every prepolarisation lies in a unique maximal one $\widehat P$,
$\widehat P(M)$ = Weil forms compatible with $P(M)$. NB: a prepolarisation forces $\mathcal{M}$
semisimple. Status: *not formalised*: prepolarisations (families of forms on all objects) are not
set up; the statement is formal from 10.6. The NB (a prepolarisation forces $\mathcal{M}$
semisimple) is 10.2 object by object.

**10.9 — Cor. a)–c) (p. 5).** $\widehat P$ is stable under $\oplus$, restriction, and duality.
Status: *reading to check* (in c) ours reads $\check\varphi \in \widehat P(\check M(-i))$, the
second transcription $\check\varphi(-i) \in \widehat P(\check M(-i))$).

**10.10 — §8 (p. 6).** (P2) + (P3) ⟺ (P2) + (P′3); $P$ admissible iff $\widehat P$ is a
polarisation; key lemma: compatibility is preserved by $\otimes$ (margin « vérifier »). Status: *not
formalised*: the key lemma that compatibility is preserved by $\otimes$ (his margin « vérifier »)
needs tensor products of forms and of their adjoints, $\mathrm{Tr}((u \otimes v)^*(u \otimes v)) =
\mathrm{Tr}(u^*u)\,\mathrm{Tr}(v^*v)$ on decomposable maps only, so the argument is not immediate;
not attempted.

**10.11 — §9 (p. 6).** A polarisation is stable under $\oplus$, $+$, restriction, $\otimes$,
duality, twists, contains $\lambda\cdot$can for $\lambda > 0$; b), c), e), f) characterise the
maximal prepolarisations with (P2). Status: *not formalised*: stability of a polarisation under
$\oplus$, $\otimes$, duality, twists rests on 10.3, 10.10 and the graded ⊗-category.

**10.12 — §10 (p. 7).** A polarisation is determined by one polarisation form on each member of a
⊗-generating system with $K(\pm1)$; one may take degrees 0 and 1. Status: *reading to check*
(ours loses most of the prose; the second transcription reads it in full).

**10.13 — §11 Remarques 1–2 (p. 7).** Weil forms and maximal prepolarisations of $\mathcal{M}$ and
$\mathcal{M}_{\mathbb{R}}$ correspond; $P$ is a polarisation iff $P_{\mathbb{R}}$ is; compatibility
classes are components of the open set of non-degenerate forms, hence finite in number; for finite
generation the set of polarisations is finite (second transcription). Status: *reading to check*.

**10.14 — Remarque 3 (pp. 7–8).** $\mathrm{Pol}(\varinjlim \mathcal{M}_\alpha) = \varprojlim
\mathrm{Pol}(\mathcal{M}_\alpha)$, so a polarisation exists iff each finitely generated piece has
one. Status: *not formalised*: $\mathrm{Pol}(\varinjlim \mathcal{M}_\alpha) = \varprojlim
\mathrm{Pol}(\mathcal{M}_\alpha)$ is formal, and a limit of non-empty finite sets is non-empty
(König), but the finiteness of 10.13 is itself a reading to check.

**10.15 — §12 (pp. 8–9).** On a $\mathbb{C}$-object, hermitian forms; a $J$-invariant polarisation
exists (average $\psi_0(x,y) + \psi_0(Jx, Jy)$), hence $\check M \simeq \overline M(-i)$. Status:
*not formalised*: hermitian forms on $\mathbb{C}$-objects of the category are not set up. The
averaging argument $\psi_0(x,y) + \psi_0(Jx, Jy)$ is correct.

**10.16 — §13 (p. 9).** $\alpha$) polarisation ⇒ $\beta$) $\check M \simeq \overline M(-i)$ on
$\mathcal{M}_{\mathbb{C}}$, semisimple ⇒ $\gamma$) $\check M \simeq M(-i)$ on
$\mathcal{M}_{\mathbb{R}}$; Lemma: $M_{\mathbb{C}} \simeq N_{\mathbb{C}}$ ⇒ $M \simeq N$. Status:
*not formalised*: the implications need 10.15; the Lemma ($M_{\mathbb{C}} \simeq N_{\mathbb{C}}
\Rightarrow M \simeq N$) is the Noether–Deuring theorem, not in Mathlib.

**10.17 — §13 (p. 9).** The implications do not reverse: $\beta$ without $\alpha$ for
$SO(\varphi)/\text{centre}$, $\varphi$ in an even number of variables with an odd number of
negative squares; $\gamma$ without $\beta$ (example lost). Status: *reading to check*.

**10.18 — §14 (pp. 10–11).** Criterion: for generators $M_i$ with Weil forms $\varphi_i$, a
polarisation containing them exists iff $\mathrm{Tr}\, u^*u \ge 0$ on every
$\mathrm{Hom}(M_{\underline m}, M_{\underline m'})$. Status: *reading to check* (the sign
$\ge$/$>$; the twist $(m_{r+1})$ in ours, $(-m_{r+1})$ in the second transcription).

**10.19 — §15 a) (p. 11).** $\mathcal{M} = \mathrm{Rep}(G)$, $C^2 = \eta = i(-1)$: if $\varphi(x,
Cy)$ is symmetric positive definite then $\varphi$ is Weil, and two such are compatible. Status:
*not formalised*: the trace computation reduces, for $u$ commuting with $C$ and $P = FC$, $Q = GC$
symmetric positive definite, to $\mathrm{Tr}(P^{-1}u^{\mathsf T}Qu) > 0$ for $u \ne 0$, true (write
$P^{-1}$, $Q$ as $L^{\mathsf T}L$); not done in Lean, and $\mathrm{Rep}(G)$ with $C \in
G(\mathbb{R})$ is not set up.

**10.20 — §15 b)–c) (pp. 11–12).** $C$-polarisations are stable by $\otimes$ if $\varepsilon(C) =
1$, by twist, contain the standard form; those on $M$ are exactly the forms compatible with one of
them; so $M \mapsto P(M)$ is a polarisation, except that the $P(M)$ may be empty. Status: *not
formalised*: $C$-polarisations need $\mathrm{Rep}(G)$ for a real algebraic group with its Tate
structure. Correct as read (« = ∅ » confirmed, #263).

**10.21 — Questions §16 (p. 12).** Is every polarisation of $\mathrm{Rep}(G)$ given by such a $C$?
For $G$ connected? For $G' = \mathrm{Ker}\,\varepsilon$ compact? Status: *conjecture* (question);
answered in the framework of Deligne–Milne 1982 §4 « Polarizations » (Weil forms, polarisations
described by elements of Hodge type whose inner automorphism is a Cartan involution); §5 « Graded
Tannakian categories » is the graded setting with Tate triples, the frame of pp. 3–16. Only the
section titles were checked, on the table of contents of the 2022 revision.

**10.22 — NB §16 (p. 12).** $C$ is unique mod centre and conjugation for $G$ connected; the
indeterminacy is ${}_2Z(\mathbb{R})$ and conjugation. Status: *not formalised*: uniqueness of $C$
modulo centre and conjugation is the content of 10.26 (maximal compact subgroups); known
(Deligne–Milne 1982 §4; §5 for the graded setting).

**10.23 — Re NB §16 (p. 12).** A $C$ giving a polarisation exists iff some $C \in G'(\mathbb{R})$
makes every representation of $G'$ with $\eta = \pm 1$ $C$-polarisable; definition of a hodgian
group. Status: *reading to check* (ours « f. et suffit », the second transcription « suffit »).

**10.24 — §17 (pp. 13–14).** $C$ defining a polarisation ⇒ $G$ reductive, and
$\mathrm{Centr}_{G'}(C)(\mathbb{R})$ is a maximal compact subgroup of $G'(\mathbb{R})$; in the
compact case $C$ is central, via $C^\pm$ orthogonal involutions with $\varphi^\pm(x, C^\pm y)$
positive definite ⇒ $C^\pm = \pm\mathrm{id}$. Status: *not formalised* (real algebraic groups,
maximal compacts); the linear-algebra core (orthogonal involutions with positive definite
$\varphi^\pm(x, C^\pm y)$ are $\pm\mathrm{id}$) is within reach. Reading « réductif » confirmed
(#265).

**10.25 — §17, case $\eta \ne 1$ (p. 14).** $gCg^{-1} \in \{C, \eta C\}$ and the sign character $G
\to \mu_2$ is trivial by positivity. Status: *not formalised*: the sign character $G \to \mu_2$
needs real algebraic groups and their representations. The positivity argument on the page is
correct.

**10.26 — §18 (p. 15).** Two hodgian $C$, $C'$ with $C^2 = C'^2$ define the same polarisation iff
conjugate by $G'(\mathbb{R})^\circ$ ($G'$ connected); the hodgian polarisations form a torsor
under ${}_2Z(\mathbb{R})$. Status: *not formalised* (conjugacy of maximal compacts); known
(Deligne–Milne 1982 §4; §5 for the graded setting). Transcriptions differ on « avec » / « sans avoir même » $C^2 = C'^2$.

**10.27 — §19 (p. 16).** For $z \in {}_2Z(K)$, $\varphi \mapsto \varphi^z$ preserves Weil forms and
compatibility; for $z$ trivial on $K(1)$, ${}^zP$ is a polarisation, and ${}_2Z(\mathbb{R})$ acts
freely on $\mathrm{Pol}(\mathcal{M})$. Status: *not formalised*: the action of ${}_2Z(K)$ on forms
needs the category with its centre (band). True.

**10.28 — Question §19 (p. 16).** Is $\mathrm{Pol}(\mathcal{M})$ a pseudo-torsor under
${}_2Z(\mathbb{R})$? Status: *conjecture* (question; not settled here; compare Deligne–Milne 1982
§4, and §5 for the graded setting).

### Notes anciennes (pp. 18–30)

**10.29 — pp. 18–20.** $\Theta_\varphi : \mathrm{End}(M) \simeq \mathcal{Q}(M)$, and the symmetry of
forms becomes the adjoint $u \mapsto u^\varphi$, $\varphi(ux, y) = \varphi(x, u^\varphi y)$.
**Lean:** `transpose_form_eq`, `adj_adj`. Status: *proved* in the matrix model: $\Theta_\varphi : a
\mapsto \varphi(\cdot, a\,\cdot)$ identifies $\mathrm{End}(M)$ with the forms, and the symmetry of
forms becomes $u \mapsto \varepsilon u^\varphi$. The exponent $\delta$ is undefined on the page.

**10.30 — p. 22.** $u \mapsto u^\varphi$ is additive, $\mathbb{Q}$-linear, involutive,
anti-multiplicative; for $\psi = \varphi a$ with $a^\varphi = a$, $u^\psi = a^{-1} u^\varphi a$; the
involution is determined modulo inner automorphisms. **Lean:** `adj_add`, `adj_mul`, `adj_adj`,
`adj_mul_form`. Status: *proved* in the matrix model: $u \mapsto u^\varphi$ is additive (hence
$\mathbb{Q}$-linear), involutive, anti-multiplicative, and $u^{\varphi a} = a^{-1} u^\varphi a$, so
the involution is determined modulo inner automorphisms.

**10.31 — p. 23.** The form is finer than the involution ($\mathrm{End}(M)$ commutative, or
$\lambda\varphi$); $\mathrm{Tr}\, v^\varphi u$ is $\check\varphi \otimes \varphi$; positive ⇒ $A$ is
a « Riemann algebra ». **Lean:** `adj_smul_form`. Status: *partial*: $\lambda\varphi$ has the same
involution as $\varphi$, so the form is finer than the involution. Not formalised: $\mathrm{Tr}\,
v^\varphi u$ as $\check\varphi \otimes \varphi$, Riemann algebras.

**10.32 — pp. 24–25.** The cone $A^+$ of the $u^\varphi u$ and the cone $\Phi^+$ of the $\varphi^u$;
interior points are units and non-degenerate forms with the same positivity and the same cone; the
cone, not the form, is the intrinsic datum; $-\varphi$ gives $-\Phi^+$. Status: *not formalised*:
the cones $A^+$, $\Phi^+$ and their interiors in a general semisimple algebra with involution are
not set up; for $M_n(\mathbb{R})$ with the transpose see 10.33.

**10.33 — p. 25.** $v, w \in A^+$ ⇒ $\mathrm{Tr}\, vw \ge 0$, and $A^+$ is its own polar in the
hermitian part. **Lean:** `trace_mul_nonneg_of_posSemidef`, `posSemidef_of_trace_mul_nonneg`.
Status: *partial*: for $A = M_n(\mathbb{R})$ with the transpose, $A^+$ is the cone of positive
semidefinite matrices, $\mathrm{Tr}\, vw \ge 0$ on it, and it is its own polar among symmetric
matrices. Not formalised: a general real semisimple algebra with positive involution.

**10.34 — p. 26.** $\mathrm{Tr}\, vw$ is the contraction $\Phi(M) \times \Phi(M^*)$; the admissible
cones $\Phi^+(M)$, $\Phi^+(M^*)$ are polar to each other. Status: *reading to check* (the argument
of the definition is doubtful).

**10.35 — p. 27.** Two cones $P$, $P^*$ with a) stability, b) $(P, P^*) \ge 0$, c) containing polar
admissible forms are admissible and determine each other. Status: *not formalised*: admissible cones
in $\Phi(M)$, $\Phi(M^*)$ are not set up.

**10.36 — « Abstraitement » (pp. 27–28).** $A$ semisimple with trace, a bimodule $\Phi$ of rank 1
on each side, the involution of a symmetric $\varphi$ defined mod inner automorphisms by
$a^\varphi = a$; $(uv)^\psi = v^\psi u^\psi$. Status: *reading to check* (two thirds of p. 28
lost).

**10.37 — p. 29.** Definition of a riemannian $\varphi$; NB: $\mathrm{Tr}\, u^\varphi u$ is the
canonical pairing, hence non-degenerate. Status: *not formalised*: riemannian forms are not set up;
the NB ($\mathrm{Tr}\, u^\varphi u$ is the canonical pairing, hence non-degenerate) is the trace
form $\mathrm{Tr}(F^{-1}u^{\mathsf T}Fv)$, non-degenerate, true.

**10.38 — pp. 29–30.** $\Phi^+(\varphi)$ and $\Phi^{*+}$ are polar (theory of Hilbert algebras);
interiors are the riemannian forms; $\Phi^+(\psi) = \Phi^+(\varphi)$ for interior $\psi$; $\Phi$
holds cones $P_\alpha$ with disjoint interiors covering the riemannian forms; $\varphi$, $-\varphi$
lie in different ones. Status: *not formalised*: the polarity of $\Phi^+(\varphi)$ and $\Phi^{*+}$
(« théorie des algèbres de Hilbert ») and the decomposition into cones $P_\alpha$ are not set up.

**10.39 — Question (p. 30).** Meaning of the invariant « number of riemannian cones in $\Phi$ ».
Status: *conjecture* (question, open as far as checked).

### Tannakian category with diagonalisable band (pp. 59–60)

**10.40 — p. 59.** Band $D(\Gamma)$ ⟸ semisimple with $\mathrm{End}(S)$ of rank $d(S)^2$; class
$\xi \in H^2(k, G) \simeq \mathrm{Hom}(\Gamma, \mathrm{Br}\,k)$; $\Gamma$-graded, one simple per
degree, of rank $d(i) = \mathrm{ord}\,u(i)$; $K(\mathcal{M}) = \{\sum n_i e^i : d(i) \mid n_i\}$;
$\mathrm{End}(M_i)$ the division algebra of invariant $u(i)$. Status: *not formalised* (gerbes,
non-neutral tannakian categories).

**10.41 — p. 60.** Reconstruction from the Azumaya algebras $A_i$: subcategory on
$\mathbb{N}^{(I)}$, Karoubi envelope, inverting $L_i = \det E_i$; general $\Gamma$ analogous.
Status: *not formalised*: the reconstruction from Azumaya algebras is left by him to be made
explicit (« attention à contrainte de commutativité », « A expliciter ! »); gerbes and non-neutral
tannakian categories are not in Mathlib. Known for diagonalisable bands (Saavedra Rivano 1972 III;
Deligne–Milne 1982 §3).

### Étude numérique des catégories tannakiennes (pp. 61–65)

**10.42 — a) (p. 61).** For $M$ simple the generated subcategory is $\mathrm{Vect}_f(K)$, $K =
\mathrm{End}(M)$; $M_{k'}$ semisimple iff $K \otimes k'$ is; for all $k'$ iff the centre is
separable. Status: *not formalised*: the generated subcategory $\mathrm{Vect}_f(K)$ and the
semisimplicity of $K \otimes k'$ (iff the centre is separable) need base change of division
algebras; true (Bourbaki, Algèbre VIII).

**10.43 — a) (p. 61).** $K(\mathcal{M})$ free on $\Sigma$; decomposition of $M_{k'}$ read on
$K \otimes k' = \prod M_{n_i}(K_i')$; $\Sigma(\mathcal{M}) \simeq \Sigma(\mathcal{M}')/\pi$ for
$k'/k$ Galois. Status: *not formalised* (Krull–Schmidt, Galois action on simples).

**10.44 — a) (pp. 61–62).** A semisimple $\mathcal{M}$ is determined by
$\sigma \mapsto (Z_\sigma, \xi_\sigma \in \mathrm{Br}\,Z_\sigma)$; transition
$K(\mathcal{M}) \to K(\mathcal{M}_{k'})$ with $n_i = d/d_i$. Status: *not formalised* (Brauer
groups under extension).

**10.45 — b) (pp. 62–63).** The four numerical characters; 1)–2) amount to the ring $K$ with
$K^{\mathrm{eff}} = \mathbb{N}^{(\Sigma)}$, and $\Sigma$ is the set of minimal non-zero elements of
$K^{\mathrm{eff}}$. **Lean:** `minimal_iff_single`. Status: *partial*: in $K^{\mathrm{eff}} =
\mathbb{N}^{(\Sigma)}$ the minimal non-zero elements are the basis elements, so $\Sigma$ is
recovered from $(K, K^{\mathrm{eff}})$. The four numerical characters themselves are not set up.

**10.46 — p. 63.** $\det_M f = N_{Z/k}(\mathrm{Nrd}_{K/Z} f)^{n'/d}$ and the analogues for trace
and characteristic polynomial. Status: *not formalised* (reduced norm and trace).

**10.47 — pp. 63–64.** The numerical characters do not determine the category, even over an
algebraically closed field of characteristic 0, even for finite groups (« à vérifier dans
littérature »). **Lean:** `dihedral_not_iso_quaternion`. Status: *partial*. True: $D_4$ and $Q_8$
have the same character table and the same tensor-product multiplicities, and are not isomorphic
(proved: 6 against 2 elements of square 1), hence their categories of representations are not
⊗-equivalent. That last step needs more than Mathlib's finite-group Tannaka duality, which
recovers $G$ from `FDRep k G` *with* its forgetful functor: an abstract ⊗-equivalence also needs
the uniqueness of the fibre functor over an algebraically closed field (Deligne 1990). Not
formalised: that step, and the equality of the numerical characters (character tables).

**10.48 — p. 64.** Exception: diagonalisable band — $\Sigma$ is a subgroup of $K^*$ and the map
$\Sigma \to \mathrm{Br}\,k$ determines everything. Status: *not formalised* (gerbes).

**10.49 — c) (pp. 64–65).** Band of multiplicative type: numerical character ⟺ $G = D(\Gamma)$
with $\pi$-action plus the classes $u(\xi)$ for $u : G \to \prod_{Z/k}\mathbb{G}_m$;
$n(\sigma) = \mathrm{card}\,\sigma \cdot \mathrm{ord}\,\xi_\sigma$. Status: *not formalised*.
Ours reads $u(\xi)$ (confirmed, #263), the second transcription $u_\sigma(\xi)$.

**10.50 — Question (p. 65).** Is $\xi \in H^2(k, G)$ determined by the $u(\xi)$? Yes for $G$
diagonalisable. Status: *conjecture* (question; answered on the page for diagonalisable $G$ and
in Exemple 1).

**10.51 — Exemple 1 (p. 65).** One-dimensional torus split by a quadratic $Z$:
$\mathrm{Ker}(H^2(k,G) \to H^2(k, Z^*)) = 0$ by Hilbert 90, so the numerical character determines
$\mathcal{M}$. **Lean:** `NormOneTorus.torus_H2_injective`, `NormOneTorus.norm_one_torus_H2_injective`,
`NormOneTorus.norm_one_torus_H2_injective_quadratic`. Status: *partial*. Proved at a finite Galois
level $L/K$: the long exact sequence for $0 \to G \to Z^* \to \mathbb{G}_m \to 0$ with
$H^1 = 0$ (Hilbert 90) gives injectivity on $H^2$, and Shapiro identifies the target with
$H^2(\mathrm{Gal}(L/Z), L^\times)$. Hypotheses not on the page: a finite Galois level
($L \supseteq Z$) instead of $k_{\mathrm{pl}}$. Not formalised: the limit over $L$, $H^2 = \mathrm{Br}$,
and the tannakian conclusion. Faithful to the page's argument.

### Catégories tannakiennes définies par des cristaux (pp. 66–83)

**10.52 — 1 (p. 66).** Crystals on the absolute crystalline site of $k$ = $W$-modules with flat
connections; for $k$ perfect, $W$-modules; isocrystals ≃ $\mathrm{Modf}(K)$. Status: *not
formalised* (crystalline site).

**10.53 — 2 (pp. 66–67).** $F$-crystals form a $\mathbb{Z}_p$-linear category with f.g. Hom over
$\mathbb{Z}_p$, not tannakian (no internal Hom); effective $F$-isocrystals; $K(-1)$ weakly
invertible; inverting it gives the tannakian $\mathrm{FCriso}(k)$ over $\mathbb{Q}_p$. Status:
*not formalised*.

**10.54 — 3 (pp. 67–68).** $k$ perfect: $F$-isocrystal = $(E, F_E)$, $F_E$ $\sigma$-linear
automorphism; effective iff a lattice is stable iff the iterates $F_E^n$, $n \ge 0$, are bounded.
Status: *not formalised*: $F$-isocrystals over $W(k)[1/p]$ with a $\sigma$-linear automorphism are
not set up (Mathlib has Witt vectors and the rank-one classification only). True: a bounded
$F$-stable $W$-span of a basis is a lattice.

**10.55 — 4 (pp. 68–70).** $H^*_{\mathrm{cris}}$: proper smooth schemes → graded $F$-crystals,
compatible with ⊗ with the Koszul rule; modulo Berthelot, non-degenerate ($FV_i = V_iF = p^i$),
$H^2(\mathbb{P}^1) = W(-1)$, $H^{2d}(X) \simeq W(-d)$; « en admettant le yoga des motifs » a
gerbe homomorphism $\Pi(k)_{\mathbb{Q}_p} \leftarrow G(k)$; $\zeta_X$ from $H^*$ for $k$ finite.
Status: *conjecture* (motives); the crystalline points are known since (Berthelot 1974;
Katz–Messing 1974 for $\zeta$).

**10.56 — Proposition 5.1 (p. 70).** $V \mapsto V \otimes_{\mathbb{Z}_p} W$ is an equivalence
from $p$-adic sheaves on $k$ onto $F$-crystals with $F_M$ an isomorphism. Status: *not formalised*
(Galois representations over $W$); known (unit-root $F$-crystals, Katz 1973).

**10.57 — Corollaire 5.1 (pp. 70–71).** Fully faithful ⊗-functor into $\mathrm{FCriso}(k)$; for $k$
perfect a) essential image ⟺ b) a lattice stable by $F_E^{\pm1}$ ⟺ c) $\{F^n\}_{n \in \mathbb{Z}}$
bounded ⟺ d) $E$, $\check E$ effective (« pente nulle »); epimorphisms of gerbes onto $\Pi_p(k)$ and
$\Pi_p(k) \times [\mathbb{G}_m]$. Status: *not formalised*: as 10.54; b) ⟺ c) ⟺ d) are true (slope
0, Dieudonné–Manin); the gerbe statements need gerbes.

**10.58 — Proposition 6.1 (p. 72, « A prouver »).** $k'/k$ finite étale: $G(k') \to G(k)$ is a
monomorphism onto the open sub-gerbe; Galois: $0 \to G(k') \to G(k) \to [g] \to 0$; equivalent to
effective descent along $k \to k'$ (« ± triviale »). Status: *not formalised*: stated « A prouver »
and not proved on the page; true by Galois descent for $k'/k$ finite étale (gerbes, not in Mathlib).

**10.59 — Question 6.2 (p. 72).** The same for $k'/k$ Galois infinite, e.g. (6.2.1)
$0 \to G(\bar k) \to G(k) \to \Pi_p(k) \to 0$. Status: *conjecture* (question); answered on the
page for $k$ finite (8.5, p. 81).

**10.60 — 7 (pp. 73–74).** Given 6.2 for $\mathbb{F}_p$: $G(k) \simeq G(\mathbb{F}_p)
\times_{\Pi_p(\mathbb{F}_p)} \Pi_p(k)$, an equivalence iff 6.2 holds for perfect $k$; the
canonical section is determined. Status: *conjecture* (conditional on 6.2).

**10.61 — p. 74.** Effectivity is invariant under base change; effective = slopes ≥ 0. Status:
*not formalised*; the page writes « $\ge 0$ » then « $> 0$ » (errata).

**10.62 — 8.1 (pp. 74–76).** The band of $G(\mathbb{F}_p)$ is the $\mathbb{Q}_p$-pro-algebraic
envelope of $\mathbb{Z}$, $G_u \times G_r$ with $X(G_r) = \bar{\mathbb{Q}}_p^*$; $F_E$ extends to
a $\hat{\mathbb{Z}}$-action iff its eigenvalues are units; $0 \to H \to G \to G' \to 0$ with
$H = D(\mathbb{Q})$ by $v_p$; Tate augmentation $\mathbb{Z} \hookrightarrow \mathbb{Q}$. Status:
*not formalised* (pro-algebraic envelopes); the eigenvalue criterion is within reach.

**10.63 — 8.2 (pp. 76–77).** $i : G(\mathbb{F}_p) \to \Pi_p(\mathbb{F}_p)$ is the identity on
bands and is given by the image of the unramified torsor $P_o$ under $\hat{\mathbb{Z}} \to G'$.
Status: *not formalised*.

**10.64 — 8.3 (pp. 77–78).** The kernel gerbe has class $\xi = \partial(\eta)$, which under
$\mathrm{Br}(\mathbb{Q}_p) \simeq \mathbb{Q}/\mathbb{Z}$ is the projection $\mathbb{Q} \to
\mathbb{Q}/\mathbb{Z}$, « sauf erreur de signe ». Status: *not formalised*: the class of the kernel
gerbe is $\pm$ the projection $\mathbb{Q} \to \mathbb{Q}/\mathbb{Z}$, the sign depending on the
convention for the invariant of $\mathrm{End}(E_\lambda)$ ($\pm\lambda$ in the literature); his «
sauf erreur de signe » is that convention. No error beyond the sign.

**10.65 — 8.4 (p. 78).** $G(\bar{\mathbb{F}}_p) \to G(\mathbb{F}_p)$ factors through $H$ and is an
equivalence onto it, by Dieudonné–Manin. Status: *not formalised*; known (Manin 1963); Mathlib has
the rank-one case (`WittVector.isocrystal_classification`).

**10.66 — 8.5 (pp. 78–79).** 6.2 holds for $k = \mathbb{F}_p$; $G(\gamma) \simeq
G(\bar{\mathbb{F}}_p) \simeq H$ for every algebraically closed $\gamma$ of characteristic $p$.
Status: *not formalised*; known.

**10.67 — 8.6 (p. 79).** Simple objects of $\mathrm{Rep}(H)$: $E_{r,s} = \mathbb{Q}_p[T]/(T^r -
p^s)$ of slope $s/r$, rank $r$, $\mathrm{End} = K_{r,s}$ of class $s/r$; $\mathrm{Rep}(H) =
\varinjlim \mathrm{Rep}(H, r)$, $(H,r)$ of band $\mathbb{G}_m$ and class $1/r$. Margin:
$E_\lambda \otimes E_{\lambda'} \simeq E_{?}^{n(\lambda,\lambda')}$. Status: *not formalised*;
known; the margin is *reading to check* (ours $\lambda\lambda'$, the second transcription
$\lambda,\lambda'$; slope $\lambda + \lambda'$ is what holds).

**10.68 — 9 (p. 80).** For any $k$, $\mathrm{FCriso}(k) \to \mathrm{Rep}(H)$; slope; slope 0 ⟺
trivial; effective ⟺ slopes ≥ 0; $k$ perfect: $H \to G(k)$ central, isopentic decomposition,
$E = \sum E_i(-i)$ with slopes in $[0,1)$; $K(1)$ has slope $-1$. Status: *not formalised*; known
(Dieudonné–Manin, slope decomposition).

**10.69 — 9 (p. 80).** « On devine » that $H \to H(k)$ is an equivalence for $k$ perfect. Status:
*conjecture* (his guess); true (Dieudonné–Manin over $\bar k$ and Galois descent).

**10.70 — p. 81.** Slopes in $(0,1]$ = Dieudonné modules of $p$-divisible formal groups; amplitude
$[0,1]$ ⟺ Barsotti–Tate groups (anti-equivalence up to isogeny); for $k$ perfect, effective with
$FV_i = V_iF = p^i$ ⟺ amplitude in $[0, i]$. Status: *not formalised*; known (Manin 1963).

**10.71 — Proposition 10.1 (pp. 81–82).** $f_q = f^a$; $a\cdot\mathrm{Id}_G$ is a monomorphism
($x \mapsto x^a$ onto in $\bar{\mathbb{Q}}_p^*$), so $G_{K_a} \simeq G_a \simeq G(\mathbb{F}_q)$;
$\mathrm{FCriso}(\mathbb{F}_q) \otimes K_a \simeq \mathrm{FCriso}(\mathbb{F}_p) \otimes K_a$, base
change being $(E, F_E) \mapsto (E, F_E^a)$. Status: *not formalised*.

**10.72 — 10.2 (pp. 82–83).** $G(\mathbb{F}_q)$ is the sub-gerbe $G_a \supset H$, and
$u_a^*(\lambda) = v_p(\lambda)/a$. Status: *not formalised*.

**10.73 — Proposition 10.3 (p. 83).** (Manin) The slopes of $(E, F_E)$ over $\mathbb{F}_q$ are the
$v_p(\lambda_i)/a$, $\lambda_i$ the roots of the characteristic polynomial of $F_E^a$; $r_i \mid
d_i$; the image over $\bar{\mathbb{F}}_p$ is $\sum E_{p_i}^{d_i'}$. Status: *not formalised*;
known (Manin 1963; Katz 1979).

### Filtrations d'un foncteur fibre (pp. 88–98)

**10.74 — Definition (p. 88).** Admissible filtration (0)–(iv); $\mathrm{gr}\,F$ is additive,
multiplicative, commutes with duality, $\mathrm{gr}\,F(\mathbf{1}) = \mathbf{1}$ in degree 0; exact
when $\mathcal{M}$ is semisimple. Status: *not formalised*: admissible filtrations of a fibre
functor are not set up; the properties of $\mathrm{gr}\,F$ are standard filtered linear algebra
(exactness for $\mathcal{M}$ semisimple). True (Saavedra Rivano 1972 IV).

**10.75 — p. 89.** $\mathrm{gr}\,F = F^P$ for the $G$-torsor $P = \mathrm{Isom}(F, \mathrm{gr}\,F)$,
grading $i : \mathbb{G}_m \to G'$; $Q \subset P$ is a quasi-torsor under $H'$; « il faut démontrer
que loc. $Q$ admet une section ». Status: *not formalised*: « il faut démontrer que loc. $Q$ admet
une section » is left open on the page; settled since (Saavedra Rivano 1972 IV; Ziegler 2015).
Torsors under group schemes are not in Mathlib.

**10.76 — p. 90.** $\mathfrak{h}' = \sum_{n \ge 1} \mathfrak{g}'_n$ is nilpotent, $H'$ unipotent;
$\mathfrak{b}' = \sum_{n \ge 0} \mathfrak{g}'_n$ parabolic; the centraliser of $i$ is a Levi.
**Lean:** `bracket_mem_weight`. Status: *partial*: inside $\mathrm{End}\, V$ graded by $\xi$,
$[\mathfrak{g}_a, \mathfrak{g}_b] \subset \mathfrak{g}_{a+b}$, which is what makes $\mathfrak{h}' =
\sum_{n \ge 1}\mathfrak{g}'_n$ a subalgebra and nilpotent when the grading is bounded. Not
formalised: the nilpotency itself, parabolic and Levi subgroups.

**10.77 — Résumé (p. 92).** ($\mathcal{M}$ semisimple) filtered admissible fibre functor ⟺ graded
one $(F', i)$ + right torsor $Q'$ under the unipotent radical defined by $i$; $F = F'^{Q'}$. Status:
*not formalised*: rests on 10.75; true (Saavedra Rivano 1972 IV; Ziegler 2015).

**10.78 — p. 92.** Complementary $i_1$, $i_2$ ($i_1(\lambda) i_2(\lambda) = f(\lambda)$ central):
opposite parabolics with common Levi their intersection. Status: *not formalised*: opposite
parabolics with common Levi need reductive groups; known (Springer, *Linear algebraic groups*,
13.4).

**10.79 — p. 94.** With a Tate structure $\xi : G' \to \mathbb{G}_m$, $\xi i_1(\lambda) =
\lambda^n$, and $= \lambda$ in the case of interest. Status: *reading to check*.

**10.80 — Exemple (pp. 94–95).** Motives over connected $S/\mathbb{Q}$: De Rham is admissible with
$F'$ the Hodge functor; over a point $Q$ is trivial, so filtered De Rham splits, not canonically.
Status: *conjecture* (motives).

**10.81 — p. 95.** $S = \mathrm{Spec}\,K$, $K \to \mathbb{C}$: $F''_{\mathbb{C}} \simeq
F_{\mathbb{C}} \simeq F'_{\mathbb{C}}$ (GAGA, harmonic integrals), real structure $\sigma$,
$F^{p,q} = F^p \cap \sigma(F^q)$. Status: *not formalised*; known (Hodge theory).

**10.82 — p. 96.** $U \subset P \subset G$ for $i : \mathbb{G}_m \to G$; $G$ reductive in
characteristic 0 with faithful $V$: $P$ stabilises $\mathrm{Fil}^p V$, $U$ = kernel to $\prod
\mathrm{Aut}\,\mathrm{Gr}^i$; $[\mathfrak{g}^\alpha, \mathfrak{g}^\beta] \subset
\mathfrak{g}^{\alpha+\beta}$, $\mathfrak{g}^\alpha V^\beta \subset V^{\alpha+\beta}$. **Lean:**
`bracket_mem_weight`, `mapsTo_eigenspace`. Status: *partial*: for the grading operator $\xi$ acting
on $V$ and on $\mathfrak{g} \subset \mathrm{End}\, V$, $[\mathfrak{g}^\alpha, \mathfrak{g}^\beta]
\subset \mathfrak{g}^{\alpha+\beta}$ and $\mathfrak{g}^\alpha V^\beta \subset V^{\alpha+\beta}$, as
on the page. Not formalised: $U \subset P \subset G$ as group schemes and their description through
a faithful $V$.

**10.83 — p. 97.** $\mathfrak{p} = \sum_{\alpha \ge 0} \mathfrak{g}^\alpha$, $\mathfrak{u} =
\sum_{\alpha > 0} \mathfrak{g}^\alpha$. **Lean:** `fil_stable`, `fil_shift`. Status: *partial*: an
$x \in \mathfrak{g}^\alpha$ with $\alpha \ge 0$ preserves $\mathrm{Fil}^p V = \sum_{\beta \ge p}
V^\beta$, and with $\alpha > 0$ it maps $\mathrm{Fil}^p$ into $\mathrm{Fil}^{p+1}$ — the « il suffit
» for $\mathfrak{p}$ and $\mathfrak{u}$. Not formalised: the necessity for faithful $V$, where both
transcriptions write « $\nu + \mu \le \alpha$ i.e. $\mu \le 0$ » with the inequality reversed
(errata), and the passage to the limit.

**10.84 — Proposition (p. 98).** $G$ connected of finite type reductive: $P$ parabolic, $U$ its
unipotent radical (formation compatible with base change, second transcription); « en car. $p$ il
faut sans doute travailler un peu ». Status: *not formalised* (reductive groups); known in every
characteristic (Conrad–Gabber–Prasad, *Pseudo-reductive groups*, §2.1).

**10.85 — Corollaire (p. 98).** Every ⊗-filtration of a fibre functor over a perfect field (or
more generally) splits, since $H^1(k, U) = 0$ (Rosenlicht). Status: *not formalised*; known
(Saavedra Rivano 1972; Ziegler 2015). The extension in brackets is *reading to check* (ours « ou
même sur un quelc. », the second transcription « ou sur un anneau quelc. »).

**10.86 — Remarque (p. 98).** The $uTu^{-1}$ generate $T \cdot U$; $V^{T\cdot U} = \bigcap
V^{uTu^{-1}}$; $V^G = V^P$ for $P$ parabolic. Status: *not formalised*; known.

### Quelques exemples de catégories tensorielles, « Notes Saavedra » (pp. 101–108)

**10.87 — 1) (p. 101).** $\underline{C}_M$ ($M$-graded spaces) has group $D_k(M)$; functorial
⊗-compatible $M$-gradings of $F$ ↔ homomorphisms $D_k(M) \to G$. Status: *not formalised*:
$k[M]$-comodules ↔ $M$-graded spaces and gradings ↔ $D_k(M) \to G$ need comodules and affine group
schemes. True.

**10.88 — p. 101.** Such a grading comes from a grading of the objects iff $D_k(M) \to G$ is
central; motives: central $i$, Tate $j$, $j i(\lambda) = \lambda^2$. Status: *not formalised*: the
central criterion needs the group $G$ of the category; true. The motivic part is a conjecture
(motives). « Rang 2 » for the Tate motive is a slip for weight 2 (errata).

**10.89 — p. 102.** The Hodge functor gives commuting $i_1$, $i_2$ with $i = i_1 i_2$, not
central. Status: *conjecture* (motives).

**10.90 — 2) (p. 102).** De Rham is filtered; degeneration gives $\mathrm{Gr}\,H_{DR} \simeq
H_{Hdg}$. Status: *not formalised*; known (Hodge theory).

**10.91 — pp. 103–104.** Filtered fibre functor ↔ $(F', i_1, Q')$ « moyennant la vérification
laissée en suspens » ($Q$ a torsor). Status: *not formalised*: « moyennant la vérification laissée
en suspens » — the gap of 10.75, settled since (Saavedra Rivano 1972 IV; Ziegler 2015).

**10.92 — pp. 104–105.** $H'$ is pro-unipotent; for countably generated $\underline{C}$ every
$H'$-torsor is trivial, so every filtered fibre functor splits, the splitting not canonical.
Status: *not formalised*; known (Saavedra Rivano 1972).

**10.93 — 3) (p. 105).** Pre-Hodge structures; a) ⟺ $i = i_1 i_2$ defined over $\mathbb{Q}$ and
central, b) ⟺ $i_2 = \bar i_1$. Status: *not formalised*: pre-Hodge structures and the homomorphisms
$i_1, i_2$ are not set up; the translation of a) and b) is correct (Deligne's description of Hodge
structures by the Deligne torus).

**10.94 — p. 106.** The Hodge conjecture ⟺ Betti–Hodge is fully faithful ⟺ $G \to G_0$ is an
epimorphism. Status: *conjecture* (Hodge conjecture, open); the last equivalence also needs the
essential image closed under subobjects (Deligne–Milne 1982, 2.21).

**10.95 — p. 106.** Polarisation of a weight-$n$ pre-Hodge structure; Hodge structures (= polarisable)
form a ⊗-subcategory, and Betti–Hodge lands in it. Status: *not formalised*; known.

**10.96 — Question (p. 107).** Essential image of Betti–Hodge: « on n'a aucune idée ». Status:
*conjecture* (question, open).

**10.97 — p. 107.** « La catégorie des pré-structures de Hodge est semi-simple. » Status: *refuted*
as written, by an explicit example (not in Lean): the weight-0 pre-Hodge structure on $\mathbb{Q}^3$
with $V^{0,0} = \mathbb{C}e_0$, $V^{1,-1} = \mathbb{C}(\sqrt2, 1, i)$, $V^{-1,1}$ its conjugate has
the sub-object $\mathbb{Q}e_0$ and no complement, since a complement would have real points the
plane $x_0 = \sqrt2\, x_1$, which is not rational. In context (« de façon que … soient en fait des
structures de Hodge », « $G$ réductif ») he probably means polarisable Hodge structures, for which
the category is semisimple (the polarisation gives orthogonal complements).

**10.98 — p. 107.** Exercise: write in terms of $(G, i_1)$ the condition that the objects be Hodge
structures; « restrictions très sérieuses ». Status: *not formalised*; known (Deligne's Cartan
involution criterion).

**10.99 — 4) (p. 107).** Real Hodge structures, $f_\infty \in G(\mathbb{Q})$ of order 2; relations
with $i_1$, $i_2$ left to Saavedra. Status: *conjecture* (question).

**10.100 — 5) (p. 108, « A prouver »).** Characteristic 0: $G$ profinite iff each object generates a
semisimple ⊗-category with finitely many simples; $\underline{C}_0$ corresponds to $\varprojlim
G_i/G_i^\circ$. Status: *not formalised*: « A prouver », not proved on the page; known
(Deligne–Milne 1982, 2.20), and it needs affine group schemes and their component groups.

### Modules over an affine group scheme (pp. 110–112)

**10.101 — p. 110.** $\underline{C}(G) \simeq \mathrm{Ind}\,\underline{C}_f(G)$ (SGA 3 VI$_B$ 11.2).
Status: *not formalised*: comodules over a coalgebra are not in Mathlib; true over a field (every
comodule is the union of its finite-dimensional subcomodules; SGA 3 VI$_B$ 11.2).

**10.102 — pp. 110–111.** $\underline{C}(G_T)$ = objects of $\underline{C}(G)$ with a
$\mathcal{B}$-action, determined by $(\underline{C}_f(G), \varphi^f_G)$. Status: *not
formalised*.

**10.103 — p. 112.** $G(A) \to \mathrm{Aut}_\otimes(\varphi^f_G)$ is injective; « sans doute aussi
surjectif » (« à détailler »). Status: *partial*: for a finite constant group over a domain Mathlib
proves the bijection (`TannakaDuality.FiniteGroup.equiv`). The general case (injectivity on the
page, surjectivity « sans doute », « à détailler ») is not formalised; known over a field
(Deligne–Milne 1982, 2.8).

**10.104 — Question (p. 112).** Which ⊗-categories with ⊗-functor to $\mathrm{Mod}_f(A)$ come from
an affine group scheme? Status: *conjecture* (question); settled over a field (Saavedra Rivano;
Deligne–Milne 1982, 2.11).

### ⊗-catégories (pp. 117–136)

**10.105 — 1) (p. 117).** Definition (pentagon, $\psi\psi = \mathrm{id}$, hexagon, unit with
$u(\mathbf 1) = v(\mathbf 1)$ ⟺ $\psi(\mathbf 1, \mathbf 1) = \mathrm{id}$, biadditive); a) is
independent of $\psi$, b) of $\varphi$. **Lean:** `rightUnitor_eq_leftUnitor_iff`,
`braiding_unit_unit`. Status: *proved*. The definition is Mathlib's additive symmetric monoidal
category; with $v(X) = u(X)\,\psi(X, \mathbf 1)$ as on the page, $u(\mathbf 1) = v(\mathbf 1)$ iff
$\psi(\mathbf 1, \mathbf 1) = \mathrm{id}$, and this holds in every braided category. The N.B. (a)
independent of $\psi$, b) of $\varphi$) is true by inspection of the axioms. *Proved* is for
Mathlib's axioms, which include the triangle; on the page the compatibility of $(\mathbf 1, u,
v)$ with $\varphi$ is only a margin of d), and p. 119 asks whether it is a consequence (10.108).

**10.106 — p. 117.** The unit is unique up to a unique isomorphism compatible with $u, v$, without
$\varphi$, $\psi$; hence an axiom of existence, not a datum. **Lean:**
`UnitData.hom_eq_of_compatible`, `UnitData.compatible_unique`. Status: *partial*. For a bare
bifunctor, without $\varphi$ or $\psi$ as on the page, an isomorphism $w : \mathbf 1 \simeq \mathbf
1'$ compatible with $u$, $u'$ is his composite $u(\mathbf 1') \circ v'(\mathbf 1)^{-1}$, hence
unique (the proof uses $u'(\mathbf 1') = v'(\mathbf 1')$ and the naturality of $v'$). Not proved:
that this composite is compatible with all of $u, v, u', v'$, his « A vérifier ».

**10.107 — 2)–3) (p. 118).** ⊗-functor; $i : F(\mathbf 1) \simeq \mathbf 1'$ unique if it exists;
morphisms of ⊗-functors; b) not a formal consequence of a) (his corrected remark). **Lean:**
`TensorCompatible`, `UnitCompatible`, `not_unit_of_tensor`, `unit_of_tensor_of_isIso`. Status:
*partial*. Reading: the typescript's « peut-être conséquence formelle de a) » is corrected by hand,
« peut-être » struck and « sans doute pas une » written in (both transcriptions, Book II scan 119;
see `review/transcriptions.md`); on p. 119 he adds « (mais bien de b)) ». So the page guesses that
b) does not follow from a), and Lean confirms the guess: the zero endomorphism of the identity
⊗-functor of $\mathbb{Q}$-vector spaces satisfies a) and not b) (`not_unit_of_tensor`). His « cf
plus bas » points to p. 168, the invertible case (`unit_of_tensor_of_isIso`): if the unit maps of
both functors and the component of $\eta$ at $\mathbf 1$ are invertible, a) implies b) — with $a =
\varepsilon_F \eta_{\mathbf 1} \varepsilon_G^{-1} \in \mathrm{End}(\mathbf 1)$, a) at $(\mathbf 1,
\mathbf 1)$ gives $a^2 = a$, his argument for $\varepsilon(s)$. Not formalised: the N.B. that $i$
is then uniquely determined.

**10.108 — 4) (pp. 118–119).** Dissociation into a) associativity, b) unit, c) symmetry; the
compatibility a)–b) is not a consequence and must be added; morphisms of ⊗-functors depend only on
$c$ (and b)). Status: *not formalised*. The dissociation is a description. His « je pense que non »
(the compatibility between associativity and unit is not a consequence of the other axioms) would
need a category with pentagon and unit isomorphisms in which the triangle fails; none is constructed
here (compare Kelly 1964 on which coherence axioms are redundant). The statement on morphisms of
⊗-functors is 10.107.

**10.109 — 5) (p. 119).** $u \otimes v = uv = vu$ on $\mathrm{End}(\mathbf 1)$, so it is a
commutative monoid (ring if additive), and $\underline{C}$ is $k$-linear with $\otimes$ bilinear.
**Lean:** `endUnit_tensor_eq_comp`, `endUnit_tensor_eq_comp'`, `endUnit_comm`. Status: *partial*.
Proved in any monoidal category, without the symmetry: $u \otimes v = uv = vu$ for $u, v \in
\mathrm{End}(\mathbf 1)$ (Eckmann–Hilton). Not formalised: the action of $\mathrm{End}(\mathbf 1)$
on every object making $\underline{C}$ $k$-linear with $\otimes$ bilinear (Mathlib has
`MonoidalLinear` as a structure, not this construction).

**10.110 — 6) (p. 120).** $\underline{C}$ abelian $k$-linear with $F$ exact faithful ≃ continuous
modules over profinite $U$ ≃ comodules over $A$; ⊗ compatible with $F$ ⟺ diagonal $U \to U
\hat\otimes U$ ⟺ multiplication on $A$; a)/b)/c) unique if they exist, exist iff $A$ associative /
unital / commutative; functors ↔ $U' \to U$; ⊗-functors ↔ compatible with diagonals; margin: the
⊗-endomorphisms of $F$ are the $g$ with $\Delta g = g \otimes g$. **Lean:** `tens`,
`assoc_intertwines_iff`, `unit_intertwines_iff`, `counit_unique`, `comm_intertwines_iff`,
`acts_monoidally_iff`, `unitAct_eq_one_iff`. Status: *partial*. Proved at the level of an algebra
$U$ acting on modules (no topology, so the case $U$ finite-dimensional): any algebra map $\Delta : U
\to U \otimes U$ gives a ⊗ with $c = \mathrm{id}$ (`tens`); the associator, the unitors (for an
augmentation $e$) and the flip of vector spaces are $U$-linear for all modules iff $\Delta$ is
coassociative, resp. $e$ is a counit, resp. $\Delta$ is cocommutative, and the counit is unique; the
margin: $g$ acts on all $V \otimes W$ as $g \otimes g$ iff $\Delta g = g \otimes g$, and respects
the unit iff $e(g) = 1$. Not formalised: the identification of $\underline{C}$ with modules over a
profinite $U$, functors ↔ $U' \to U$ (see 10.162 for the ⊗-compatibility), the affine monoid scheme.
Known (Saavedra Rivano 1972 II; Deligne–Milne 1982 §2).

**10.111 — 7) (pp. 120–121).** Graded modules with the usual symmetry: group $\mathbb{G}_m$,
recovered from $\mathrm{Rep}(\mathbb{G}_m)$ over any $k$. Status: *not formalised*: graded modules
as comodules over $k[T, T^{-1}]$ and the recovery of $\mathbb{G}_m$ need comodule categories and
affine group schemes, which Mathlib lacks (it has the bialgebra $k[\mathbb{Z}]$ and its group-likes,
`MonoidAlgebra.isGroupLikeElem_iff_mem_range_of`). True (graded vector spaces = representations of
$\mathbb{G}_m$).

**10.112 — p. 121.** $H^\bullet(X, k)$ on compact spaces with Künneth is compatible with a)–c)
iff $\psi$ is the Koszul one. Status: *not formalised*; known (sign in Künneth).

**10.113 — « A prouver » (p. 121, « ??? »).** With the Koszul symmetry, $\mathrm{Gradf}(k)$ has no
fibre functor over any extension. **Lean:** `comm_eq_id_of_finrank_one`,
`two_eq_zero_of_koszul_line`. Status: *partial*. False as stated in characteristic 2 (the Koszul
rule changes nothing, as he notes p. 123). In characteristic $\ne 2$ the core is proved: on a line
$L$ the flip of $L \otimes L$ is the identity, so a ⊗-functor compatible with the symmetries cannot
send an odd line (Koszul sign $-1$) to a line unless $2 = 0$. Not formalised: that a fibre functor
must send an odd line to a line. Known (Deligne 2002).

**10.114 — 8) (pp. 121–122).** Twisted fibre functors; $F$ through $\mathrm{Gradf}(k)$ ↔ $A \to
k[T^{\pm1}]$ ↔ projectors $\pi_i$; ⊗ with a), b) ⟺ algebra on $A$ with $A \to k[T^{\pm1}]$
multiplicative; $\Delta(\pi_i) = \sum_{j+k=i} \pi_j \otimes \pi_k$; symmetry ⟺ $A$ anticommutative
for the operator grading. Status: *not formalised*: the factorisation through $\mathrm{Gradf}(k)$ as
projectors $\pi_i$ and the anticommutativity condition need comodules over $k[T, T^{-1}]$ and super
(co)algebras; the parenthesis « il y aurait lieu de prouver » is left open on the page. Known in the
language of super-tannakian categories (Deligne 2002).

**10.115 — 9) (p. 122).** The ⊗-automorphisms of the forgetful functor are the $g \in U$ with
$\Delta g = g \otimes g$, $\varepsilon(g) = 1$, independently of a)–c); an affine monoid scheme that
does not in general reconstruct. **Lean:** `acts_monoidally_iff`, `unitAct_eq_one_iff`. Status:
*partial*. Proved for an arbitrary diagonal, so « indépendamment » of a)–c): $g \in U$ is a
⊗-endomorphism of the forgetful functor with $c = \mathrm{id}$ iff $\Delta g = g \otimes g$, and
respects the unit iff $\varepsilon(g) = 1$. Not formalised: that every endomorphism of the forgetful
functor is an element of $U$ (Lemme I, 10.157), and the remark on the affine monoid scheme.

**10.116 — p. 123.** $\underline{C} \simeq \mathrm{Rep}_k(G)$ described by $G$, the grading
$\mathbb{G}_m \to G$ and Koszul compatible with $G$; car. 2 no restriction; sufficient: $\mu_2 \to
G$ central. Status: *not formalised*; known (Deligne 2002, super-tannakian categories with parity
element).

**10.117 — 10) (p. 123).** For semisimple motives the gradings come from the category (algebraic
Künneth components) — « On respire ! »; the $H^\bullet$ are twisted fibre functors. Status:
*conjecture* (standard conjecture C, open in general; known over finite fields, Katz–Messing 1974).

**10.118 — p. 124.** Non-semisimple motives are filtered; cohomology should factor through
$\mathrm{Grad}(\underline{M})$ with Koszul as true fibre functors, or modify the symmetry by
$(-1)^{ij}$. Status: *conjecture* (motives).

**10.119 — 11) (p. 124).** Structure theorems by gerbes; hope that a twisted fibre functor always
exists over some extension. Status: *conjecture*; settled in characteristic 0 under a growth
condition (Deligne 1990, 2002); false in characteristic $p$ without more (Verlinde categories).

**10.120 — p. 125.** Symmetry data ↔ $\sigma \in (U \hat\otimes U)^*$ with $\sigma'\sigma = 1$,
$\sigma(\Delta u)\sigma^{-1} = (\Delta u)'$; unit: $(\mathrm{id} \otimes \varepsilon)(\sigma) =
(\varepsilon \otimes \mathrm{id})(\sigma) = 1$; hexagon « du style » $(\mathrm{id} \hat\otimes
\Delta)(\sigma) = \sigma^{12}\sigma^{13}$; graded case $\sigma = \pi^+\otimes\pi^+ +
\pi^+\otimes\pi^- + \pi^-\otimes\pi^+ - \pi^-\otimes\pi^-$. Status: *not formalised*: $\sigma \in (U
\hat\otimes U)^*$ lives in the topological setting; the order of the factors in the hexagon is a
convention (quasi-triangular structures, Drinfeld), which is why he does not guarantee it. The
graded case is the Koszul sign $(-1)^{ij}$. The unit condition as typed, « $\varepsilon \in 1 + U^+
\hat\otimes U^+$ », is a slip for $\sigma$ (errata).

**10.121 — pp. 126–127.** Exact $k$-linear $G : \underline{C} \to \mathrm{Projf}(k')$ ↔ pro-modules
$L$ flat over the $U_\alpha$ and projective over $k'$; $c$ ↔ $L \hat\otimes L \simeq L \hat\otimes
U'$; $B = \mathrm{Homcont}(L, k')$ with $(*)$ ⟺ $(**)$ $B \otimes B \to B$ (« sauf erreur »);
unit ⟺ unital ($B$ faithfully flat), associativity ⟺ associative, symmetry ⟺ commutative; a
torsor under $H_{k'}$. Status: *not formalised*; known (fibre functors are torsors,
Deligne–Milne 1982, 3.2).

**10.122 — Question (p. 128).** $A$ commutative, $B$ associative unital: is $B$ commutative? Is the
symmetry compatibility superfluous? **Lean:** `twisted_group_algebra_not_comm`,
`pauli_not_coboundary`. Status: *refuted* (the answer to his question is no). By his own p. 130: for
$G = (\mathbb{Z}/2)^2$ a non-trivial class of $H^2(G, k^*)$ (`pauli_not_coboundary`) gives a fibre
functor whose algebra $B$ is the twisted group algebra, $\simeq M_2(k)$, not commutative
(`twisted_group_algebra_not_comm`, $\mathrm{char}\, k \ne 2$). The identification of $B$ with the
twisted group algebra is not formalised.

**10.123 — p. 128.** Hope: a $\tau \in V \hat\otimes V$ built from $\sigma$, invariant
($U^+ \cdot \tau = 0$); then symmetry could be dropped in the study of fibre functors. Status:
*conjecture*; contradicted by his own conclusion on p. 130 (« on ne peut négliger la contrainte de
commutativité »).

**10.124 — pp. 128–129.** Intrinsic description of $\underline{C}$ without $F$; a fibre functor on
some extension exists « peut-être toujours ». Status: *conjecture*; false in general (Deligne's
$\mathrm{Rep}(S_t)$); in characteristic 0 true iff dimensions are natural numbers (Deligne 1990).

**10.125 — 12) a) (p. 129).** $G$ finite monoid, $U = k(G)$, $\underline{C}$ = $G$-graded families,
fibre functors ↔ $(M_g)$ with $M_{gg'} \simeq M_g \otimes M_{g'}$ (rank 0 or 1); for $G = \{e, p\}$,
$p^2 = p$, $M_e = k$, $M_p = 0$: an exact ⊗-functor compatible with $\varphi, \psi, \mathbf 1$, not
faithful. Status: *not formalised*: $G$-graded families with the convolution ⊗ are not set up. The
example is correct: in $\{e, p\}$ with $p^2 = p$, $g'g'' = e$ iff $g' = g'' = e$, so $X \mapsto X_e$
is an exact ⊗-functor compatible with $\varphi, \psi, \mathbf 1$ that kills $X_p$.

**10.126 — Question (p. 129).** Between ⊗-categories with all axioms, rigidity included, is a
⊗-functor compatible with everything faithful and exact? Status: *conjecture* (question); settled:
exact ⇒ faithful (Deligne–Milne 1982, 1.19); exactness can fail (semisimplification functors,
Etingof–Ostrik 2018).

**10.127 — 12) b) (p. 130).** $G$ a group: fibre functors compatible with $\mathbf 1, \varphi, \vee$
↔ extensions of $G$ by $k^*$, classes ↔ $H^2(G, k^*)$; non-zero for $(\mathbb{Z}/\ell)^2$ over $k$
algebraically closed, killed by no extension; those compatible with $\psi$ ($G$ commutative) are
trivial. **Lean:** `pauli_not_coboundary`. Status: *partial*. Proved: for $G = (\mathbb{Z}/2)^2$ and
any field $K$ of characteristic $\ne 2$ — algebraically closed or not, hence after any extension —
the class of an explicit cocycle in $H^2(G, K^*)$ is non-zero (it is not symmetric, every coboundary
of a commutative group is). Not formalised: fibre functors compatible with $\mathbf 1, \varphi,
\vee$ ↔ extensions of $G$ by $k^*$; commutative extensions split when $k$ is algebraically closed.

**10.128 — p. 131.** Symmetry constraints on this $\underline{C}$ ↔ bilinear antisymmetric $G \times
G \to k^*$ (exist iff $G$ commutative); when $H^2(G, k^*) = 0$, every $\sigma \ne 1$ admits no
compatible fibre functor over any extension. Status: *not formalised*: symmetry constraints on the
category of $G$-graded spaces ↔ antisymmetric bicharacters $G \times G \to k^*$ needs that category
with its constraints. Known (symmetric categories of graded vector spaces, braided by a
bicharacter).

**10.129 — p. 131.** Graded fibre functors cannot help in characteristic 2, « et sans doute … même
résultat négatif en toute caractéristique ». **Lean:** `int_degree_eq_zero`,
`two_eq_zero_of_int_graded`. Status: *reading to check*: the verdict depends on what « foncteurs
fibres gradués » means. (a) With n° 8 (pp. 121–122), twisted fibre functors take values in
$\mathbb{Z}$-graded spaces with the Koszul rule. For $G$ finite, a ⊗-functor to $\mathbb{Z}$-graded
spaces sends each invertible $L_g$ to a line of degree $d(g)$ with $d : G \to \mathbb{Z}$ additive,
so $d = 0$ (`int_degree_eq_zero`); it is then an ordinary fibre functor, which the page has just
excluded for $\sigma \ne 1$ when $H^2(G, k^*) = 0$. For $\sigma(g, g) = -1$ the line $F(L_g)$
gives $2 = 0$ (`two_eq_zero_of_int_graded`). Under this reading his guess holds. (b) With
$\mathbb{Z}/2$-gradings, which his margin of p. 130 considers (« gradués mod 2 »), $G =
\mathbb{Z}/2$ and $\sigma(1,1) = -1$ give the category of super vector spaces, whose identity
functor is a graded fibre functor with the Koszul rule compatible with $\sigma$ (Deligne 2002; not
in Lean); under this reading the guess fails in every characteristic $\ne 2$. Not formalised: the
category of $G$-graded spaces with its constraints, and the step « degree 0 ⇒ ordinary fibre
functor ⇒ none » for $\sigma \ne 1$ in general.

**10.130 — c) (p. 132).** $\mathrm{Coh}(X)$, $X$ proper with $H^0 = k$: ⊗, $\varphi$, $\psi$,
$\mathbf 1$, internal Hom, not rigid; fibre functors at points are neither exact nor faithful
(« sans doute pas d'autres »); stratified sheaves on $U = X$ are rigid; no fibre functor on
$\mathrm{Coh}(X)$. Status: *not formalised*; known (Tannaka duality for schemes, Lurie; Brandenburg–Chirvasitu).

**10.131 — « A prouver » (p. 132).** Rigid abelian ⊗-category: a) $\mathrm{End}(\mathbf 1)$
absolutely flat; b) Hom of finite presentation; c) inductive limit of subcategories over products of
fields; d) reduction to a field. Status: *not formalised*: « A prouver », left unproved on the page;
it concerns rigid abelian ⊗-categories with biadditive ⊗, for which Mathlib has rigid monoidal
categories but no study of $\mathrm{End}(\mathbf 1)$. Compare Deligne 1990 (Catégories
tannakiennes), reference to check.

**10.132 — 13) (p. 133).** Any $\underline{C}$, any $F$: $U = \mathrm{End}_k(F)$, factorisation
through $\mathrm{Comodf}(A)$; a ⊗ with $c$ gives a diagonal ($\mathrm{End}$ of the bifunctor is $U
\hat\otimes U$); converses wanted; example: Steenrod algebra. Status: *not formalised*: the passage
from a ⊗ with $c$ on an arbitrary $\underline{C}$ to a diagonal needs $\mathrm{End}(F \otimes F) = U
\hat\otimes U$, a statement about profinite algebras; the converse direction (a diagonal gives a ⊗,
unique) is 10.110 and 10.161.

**10.133 — Théorème « de ——— (rapporté par Husemöller) » (p. 134).** $A$ cocomplete bialgebra, $M$
an $A$-module with $A$-linear unital diagonal, group-like unit $e$ with $u \mapsto u.e$ injective,
$M$ cocomplete ⇒ $M \simeq A \otimes_k \overline M$ free. Status: *not formalised*; known (compare
Milnor–Moore 1965, Thm 4.4; the modern reading names the fundamental theorem of Hopf modules).
The name is blank in both transcriptions.

**10.134 — Exemple 1 (pp. 134–135).** Formal groups acting on formal varieties: free action by
Nakayama, quotient a torsor, perfect splitting if $G$ formally smooth (characteristic 0). Status:
*not formalised*; known (SGA 3 VII$_B$).

**10.135 — Exemple 2 (p. 135).** $A$ commutative: cocompleteness means $f(g_1 \cdots g_n)$ is a sum
of functions of $n-1$ variables; « on peut conjecturer » that for $G$ of finite type it is
equivalent to $G$ finite unipotent, in general pro-unipotent. Status: *conjecture* — with
« fini » it is false ($\mathbb{G}_a$: $x(g_1 + g_2) = x(g_1) + x(g_2)$); « unipotent », added
in the margin, is the true statement (coconnected coordinate ring, Waterhouse 8.3). *Reading to
check* whether the margin replaces « fini unipotent ».

**10.136 — Corollaire (p. 136).** If $M \otimes_{(A,\Delta)} (A \otimes A) \simeq M \otimes M$ then
$u \mapsto u.e$ is an isomorphism; hence the local triviality conjecture of his notes holds for $A$
finite with cocomplete dual, provided $B$ has an algebra map to an extension of $k$. Status: *not
formalised*: it rests on the freeness theorem 10.133, not in Mathlib (Hopf modules); the rank step
$n = n^2 \Rightarrow n = 1$ is elementary.

### Motifs à coefficients dans un corps de nombres (pp. 138–139)

**10.137 — p. 138.** $\underline{C}^{K'}$ (objects with $K'$-action) is a ⊗-category with
$\otimes_{K'}$, $\underline{\mathrm{Hom}}_{K'}$; for $\mathrm{Rep}(G)$ it is $\mathrm{Rep}(G_{K'})$.
Status: *not formalised*: the base change $G_{K'}$ of representations and the quotient $X \otimes_K
Y \to X \otimes_{K'} Y$ are not set up. True (standard).

**10.138 — p. 139.** With a polarisation, $(E_\varphi)^\vee = E_{\varphi'}(\rho)$, and not in
general $\simeq E_\varphi(\rho)$. Status: *conjecture* (motives).

**10.139 — p. 139.** Level 0, weight 0: rank-one $L_\chi$, $L_\chi^\vee = L_{\check\chi}$, and
$L_\chi^\vee \simeq L_\chi$ iff $\chi$ takes values in $\pm1$. **Lean:** `line_iso_iff`,
`line_dual_iso_iff`. Status: *proved*: rank-one objects given by characters $\chi : \pi \to K'^*$
are isomorphic iff the characters agree, and $L_\chi^\vee = L_{\check\chi} \simeq L_\chi$ iff $\chi$
takes its values in $\pm 1$. The identification of rank-one $K'$-motives of level 0 and weight 0
with characters is the page's own; continuity is not formalised.

### Anneaux des représentations (pp. 142–154)

**10.140 — (1)–(3) (p. 142).** $A^G$, contravariant $A^u$ with $A^{uv} = A^v A^u$, $\boxtimes$, $M
\otimes M' = A^{\Delta}(M \boxtimes M')$. **Lean:** `res_comp`, `tensor_eq_res_diag`. Status:
*proved*: restriction is contravariant, $A^{uv} = A^v A^u$, and the internal tensor product is the
restriction of the exterior one along the diagonal, $M \otimes M' = A^{\Delta}(M \boxtimes M')$
(both definitional with Mathlib's `Representation.tprod`).

**10.141 — (4)–(10) (p. 143).** Induction $I^u$ with $I^{uv} = I^u I^v$; (5) $A^u I^u(M) =
M^{[G':G]}$ for $G \subset G'$; (8) $I^u = A^{u^{-1}}$ for $u$ an isomorphism; (9) $I^s(M \boxtimes
M') = M' \boxtimes M$; $M \simeq I^{\sigma_g}M \simeq A^{\sigma_g}M$. **Lean:** `res_ind_sgn_ne`.
Status: *refuted* for (5): for $G = \langle(0\,1)\rangle \subset \mathfrak S_3$ and $M =
\mathrm{sgn}$, $A^u I^u(M)$ has a non-zero $G$-fixed vector, so it is not $M^3$, on which $(0\,1)$
acts by $-1$ (by Mackey, $1 + 2\,\mathrm{sgn}$). Induction is modelled as the functions $f :
\mathfrak S_3 \to \mathbb{Q}$ with $f(hy) = \mathrm{sgn}(h) f(y)$. The other items — (4′)
transitivity, (8) $I^u = A^{u^{-1}}$, (9), the marginal (10) — are not formalised; they are true.
Not in the count (second transcription only, scan 144): a struck second line of (5), $I^u A^u(M') =
M'^{[G':G]}$ (struck passages are not registered), and a margin (*), $A^{u_{p,q}}(M * M') = (M
\boxtimes M')^{(p+q)!/p!\,q!}$, the module form of (29) — false by the same witness
`res_ind_sgn_ne` (10.148). The equation numbers differ: (11)–(14) in the second transcription
against (10)–(13) in ours.

**10.142 — (11)–(13) (p. 143).** $M * M' = I^{u_{p,q}}(M \boxtimes M')$, commutative and
associative. Status: *not formalised*: the induction product $M * M'$ and its commutativity and
associativity need transitivity of induction and its compatibility with $\boxtimes$, which Mathlib's
`Representation.ind` does not provide. True (standard).

**10.143 — (15)–(20) (p. 144).** $T^n$ non-additive; (16) $T^n(M + M') \simeq \sum_{p+q=n} T^p(M) *
T^q(M')$; compatibility with $A^u$; $T^m(T^n M) \simeq A^{u_{m,n}}(T^{mn} M)$. Status: *not
formalised*: $T^n(M) = M^{\otimes n}$ with its $\mathfrak S_n \times G$ action and the formula (16)
need 10.142. True (the exponential property of tensor powers).

**10.144 — (21) (p. 145).** $T^n(M \otimes M') \simeq T^n(M) \otimes T^n(M')$. Status: *not
formalised*: the reordering isomorphism $T^n(M \otimes M') \simeq T^n M \otimes T^n M'$ of
$\mathfrak S_n \times G$-modules is not set up. True.

**10.145 — (22)–(24) (p. 146).** $*$ bi-additive with unit $K \in A^{\mathfrak S_0}$; $A(G) =
K(A^G)$ a commutative augmented Chern ring, contravariant; $\alpha \boxdot \beta$. Status: *not
formalised*: $A(G) = K(A^G)$ as a ring and Chern rings (λ-rings with Chern classes) are not in
Mathlib. Not in the count (second transcription only, scan 147): the word « involutif », and a
margin « $A(u)$ injectif si $u$ surjectif (Jordan–Hölder) » — true: restriction along a surjection
(inflation) is fully faithful and keeps composition series, so it is injective on classes.

**10.146 — (25)–(26) (p. 146).** $I(u)$ additive, not multiplicative; $A(u)I(u) = I(u)A(u)$ =
multiplication by $[G':G]$. **Lean:** `ind_res_one_ne`. Status: *refuted*: for $u : \{e\} \to
\mathfrak S_2$, $I(u) A(u)(1)$ is the regular representation, on which the generator acts
non-trivially, so it is not $2 \cdot 1$; $A(u) I(u)$ fails by Mackey as in 10.141. Both
transcriptions read (26) as written. Correct forms: $I(u)A(u)(\beta) = \beta \cdot I(u)(1)$
(projection formula) and Mackey's formula. The classes differ in $A(G)$ (characters, characteristic
0); the Lean statement is at the level of modules.

**10.147 — (27) (p. 147).** $A(\sigma_g) = I(\sigma_g) = \mathrm{id}$. **Lean:** `res_inner_iso`.
Status: *partial*: restriction along an inner automorphism $\sigma_g$ is isomorphic to the identity,
through $\rho(g^{-1})$, so $A(\sigma_g) = \mathrm{id}$. Not formalised: $I(\sigma_g) = \mathrm{id}$,
which needs (8).

**10.148 — (28)–(30) (p. 147).** $A^\bullet = \coprod A(\mathfrak S_n)$ graded commutative ring;
(29) $A(u_{p,q})(\alpha * \beta) = \binom{p+q}{p}\,\alpha \boxdot \beta$; (30) its diagonal form.
**Lean:** `res_ind_sgn_ne`. Status: *refuted*: for $p = 2$, $q = 1$, $\alpha = \mathrm{sgn}$, $\beta
= 1$, $\alpha * \beta = \mathrm{Ind}_{\mathfrak S_2 \times \mathfrak S_1}^{\mathfrak
S_3}\mathrm{sgn}$ and $A(u_{2,1})(\alpha * \beta)$ is the module of 10.141, with a non-zero fixed
vector, not $3\,\mathrm{sgn}$. (30) also has $(2p)!/p!\,q!$ for $(2p)!/(p!)^2$, and is false in the
same way (10.150). `res_ind_sgn_ne` carries « 10, 143, 147 »; the module form of (29) in a margin
of p. 143 (second transcription only, 10.141) is refuted by the same witness.

**10.149 — (31)–(34) (pp. 147–148).** $T : A(G) \to 1 + \widehat{A(G)^{\bullet +}}$ with $T^n(\alpha
+ \beta) = \sum T^p(\alpha) * T^q(\beta)$, $T^n(\alpha\beta) = T^n(\alpha) T^n(\beta)$, functorial.
Status: *not formalised*: $T$ into $1 + \widehat{A(G)^{\bullet +}}$ rests on 10.142–10.145. (33)
$T^n(\alpha + \beta) = \sum T^p(\alpha) * T^q(\beta)$ is true; (33) bis $T^n(\alpha\beta) =
T^n(\alpha)T^n(\beta)$ is 10.144 on classes.

**10.150 — Récapitulation (p. 149).** (i)–(iv), with $\frac{(2p)!}{(p!)^2}\alpha\beta =
A(u_p)(\alpha * \beta)$. **Lean:** `res_ind_diag_ne`. Status: *refuted*: for $p = 2$, $\alpha =
\beta = 1$, the restriction of $\mathrm{Ind}_{\mathfrak S_2 \times \mathfrak S_2}^{\mathfrak S_4} 1$
to the diagonal $\mathfrak S_2$ is not the trivial module $6 \cdot 1$: $(0\,1)(2\,3)$ moves the
indicator of a coset (it is $4 + 2\,\mathrm{sgn}$). (iv) writes $T^q(\alpha)$ for $T^q(\beta)$
(errata).

**10.151 — pp. 150–151.** $A(T) = \mathbb{Z}(\hat T) \to \mathbb{Z} \times (1 + \mathbb{Z}[[\hat
T]]^+)$, $\chi \mapsto (1, 1 + \chi)$, is injective with dense image. Status: *not formalised*: the
completion $1 + \mathbb{Z}[[\hat T]]^+$ and density are not set up. True as stated (independence of
the $e^\chi$; products of $(1 + \ell)^{\pm 1}$, i.e. virtual families, reach every integral form —
compare 10.152).

**10.152 — Lemme (p. 151).** Linear forms $\alpha^1, \dots, \alpha^N$ with $\sigma^1 = \dots =
\sigma^{n-1} = 0$ and $\sigma^n$ a given integral form. **Lean:** `sigma_two_nonpos`,
`lemme_151_false`. Status: *refuted* with genuine families of forms: if $\sigma^1 = \sum \alpha^i =
0$ then $\sigma^2 = -\tfrac12 \sum (\alpha^i)^2 \le 0$, so $\sigma^2$ is never the square of a
non-zero form (real forms, a fortiori integral ones). With virtual families (signs allowed), which
is what the density of 10.151 needs, the statement holds. The failure holds for every $n \ge 2$
($C^n$ is an index, not a power; `lemme_151_false` takes the case $C^2 = C \cdot C$): for $n \ge 3$
the hypotheses include $\sigma^1 = \sigma^2 = 0$, so $\sum (\alpha^i)^2 = 0$, every $\alpha^i$
vanishes and $\sigma^n = 0$ is never $C^n$ with $C \ne 0$ (`lemme_151_false_of_three_le`, with
Mathlib's `Multiset.esymm`).

**10.153 — p. 151.** « Il faudrait prouver » $\mathbb{Z}[\hat T] \to$ the Chern ring of $A(T)$ is an
isomorphism; diagram with $H^*(B_T, \mathbb{Z})$. Status: *not formalised*: « Il faudrait prouver »
is left open on the page; Chern rings and $H^*(B_T, \mathbb{Z})$ are not in Mathlib. The comparison
$\mathbb{Z}[\hat T] \simeq H^*(B_T, \mathbb{Z})$ is classical (reference to check).

**10.154 — p. 152.** $K(G)$, $CK(G)$, $c_G$, trivial action of inner automorphisms, characteristic
homomorphism $CK(G) \to A(X)$ of a principal bundle, (3)–(4). Status: *not formalised* (algebraic
groups, vector bundles).

**10.155 — Proposition (p. 153).** Torus of dimension $r$: $K(T) \simeq \mathbb{Z}(\hat T)$, $CK(T)
\simeq \mathbb{Z}[\hat T]$, $c_T(\chi) = 1 + \chi$. Status: *not formalised*: $K(T)$, $CK(T)$ for an
algebraic torus need λ-rings and algebraic tori. Reading settled: both transcriptions have $\lambda
x^i = 1 - x^i t$ in the brace and $\lambda(\chi) = 1 + \chi t$ below; the second is the right one
($\lambda_t$ of a line), the first a slip (errata). Ours has $c_T^i(\chi) = 0$ for $i > 1$, the
second transcription « $i > 0$ »; ours is right.

**10.156 — (5), (5 bis) (p. 154).** $CK(G) \to \mathbb{Z}[\hat T]^W$, not bijective in general,
« sans doute » bijective without torsion; over $k$ bijective when $\mathrm{char}\,k$ is prime to
the torsion. Status: *conjecture*; compare Borel's theorem $H^*(BG; \mathbb{Z}) \simeq
H^*(BT; \mathbb{Z})^W$ for torsion-free $H^*(G; \mathbb{Z})$ (reference to check).

### The dictionary built by hand (pp. 156–179)

**10.157 — Lemme I (p. 156).** The endomorphisms of the forgetful functor of an abelian class are
the coherent families $(u_i)$, a closed subring $U$ of $\prod L(A_i)$, complete linearly
topologised; objects are continuous $U$-modules. Status: *partial*: for $\underline{C} =
\mathrm{Mod}(R)$ Mathlib proves $\mathrm{End}(\mathrm{forget}) \simeq R$
(`ModuleCat.ringEquivEndForget₂`). Not formalised: an arbitrary abelian class with a set of
representatives $A_i$, the coherent families and the linear topology on $U$.

**10.158 — pp. 157–158.** The functor $I$ into permitted $U$-modules, 1°) bijective on structures,
2°) Hom = $U$-Hom; boxed: permitted modules = unital comodules over $A$ (second transcription).
Status: *reading to check* (heavily struck; ours leaves the box incomplete).

**10.159 — pp. 159–160.** Continuous $V \to U$ ↔ permitted functors over $\underline{C}^k$;
augmentation-compatible ↔ preserving the trivial module. Status: *not formalised*: continuous $V \to
U$ ↔ functors over $\underline{C}^k$; one direction is restriction, the other needs the
reconstruction of 10.157 for arbitrary permitted modules. Known (Saavedra Rivano 1972 II).

**10.160 — pp. 160–161.** Duality $F^\vee$ with $F^\vee F^\vee = \mathrm{id}$ ↔ continuous
involutive anti-automorphism $x \mapsto \check x$; $\varepsilon(\check x) = \varepsilon(x)$;
compatibility of $\varphi$ with duals. **Lean:** `dualAct`. Status: *partial*: an anti-automorphism
$S$ (his $\vee$) makes the dual $V'$ a module ($u$ acts by the transpose of $S u$), and this is an
algebra map. Not formalised: the converse (a duality functor gives $S$), involutivity,
$\varepsilon(\check x) = \varepsilon(x)$, the compatibility of $\varphi$ with duals.

**10.161 — pp. 162–164.** ⊗ over $\otimes_k$ ↔ continuous diagonal $U \to U \hat\otimes U$, via $U_V
= U/J_V$ artinian and Krull–Schmidt. **Lean:** `tens`, `diagonal_unique`. Status: *partial*.
Reading: ours is mostly illegible; the second transcription reads it whole — a bifunctor $T$ over
$\otimes_k$ determines a unique diagonal, under his supposition that the $U$-homotheties of $V
\otimes V$ are sums $\sum u_i \otimes v_i$ (automatic, his margin says, when $k^U$ is semisimple);
kept. Proved: a diagonal gives the ⊗ (`tens`, 10.110), and the module structures on $U \otimes U$
determine the diagonal (`diagonal_unique`, attributed to p. 164, where the sentence is; the
earlier « 10, 165 » was a scan number). Not formalised: the existence of the diagonal from a ⊗,
through the artinian quotients $U_V$.

**10.162 — pp. 165–166.** $\Delta$ associative, commutative, augmented; $(V \otimes W)' \simeq V'
\otimes W'$ ⟺ $\vee$ a coalgebra isomorphism; $P(\vee \otimes 1)\Delta = P(1 \otimes \vee)\Delta =
1$; $\bar\varphi$ ⊗-compatible iff $\varphi$ commutes with $\Delta$. **Lean:**
`assoc_intertwines_iff`, `comm_intertwines_iff`, `unit_intertwines_iff`, `contract_intertwines_iff`,
`restrict_tens_iff`. Status: *partial*. Proved at the algebra level: $\Delta$ associative,
commutative, augmented ↔ the constraints (as in 10.110); the evaluation $V' \otimes V \to k$ is
$U$-linear for all $V$ iff $\mu(\vee \otimes 1)\Delta = \eta\varepsilon$, the antipode axiom.
The page's « $P(\vee \otimes 1)\Delta = 1$ » (both transcriptions) is that axiom in convolution
notation: « 1 » is the unit $\eta\varepsilon$ of the convolution algebra, which is how p. 168 uses
it to get $\check s s = 1$ for $s \in G$ (with $1 = \mathrm{id}_U$ it would give $\check s s = s$).
And (p. 166) $\varphi : V \to U$ is compatible with ⊗ iff it is compatible with $\Delta$. Not
formalised: $\vee$ a coalgebra isomorphism (p. 165), the right-hand evaluation.

**10.163 — p. 167.** Summary: $U$ a topological Hopf algebra (continuous coassociative $\Delta$,
augmentation, involutive antipode, $\varepsilon \circ \vee = \varepsilon$); dually a commutative
$A$. Status: *partial* (Lean: the theorems of 10.110 and 10.162): at the algebra level the summary
is the conjunction of 10.110 and 10.162; Mathlib's `HopfAlgebra` is the finite-level structure. Not
formalised: the topology and $\varepsilon \circ \vee = \varepsilon$, involutivity of $\vee$.

**10.164 — p. 168.** $G$ = invertible $s$ with $\Delta s = s \otimes s$, $\varepsilon(s) = 1$;
$\varepsilon(s)^2 = \varepsilon(s)$ and invertibility give $\varepsilon(s) = 1$; $\check s =
s^{-1}$; $A = U'$. **Lean:** `counit_eq_one_of_isUnit`. Status: *proved*: for invertible $s$ with
$\Delta s = s \otimes s$, $\varepsilon(s) = 1$ by the page's argument ($\varepsilon(s)^2 =
\varepsilon(s)$ and $\varepsilon(s)$ invertible), for an arbitrary diagonal with counit; $\check s =
s^{-1}$ for a group-like element of a Hopf algebra is Mathlib's
(`IsGroupLikeElem.antipode_mul_cancel`, `IsGroupLikeElem.mul_antipode_cancel`). $A = U'$ is a
definition. The boxed « Conclusion » of the same page is 10.189.

**10.165 — p. 169.** Elements of $A$ are the coefficients $u \mapsto \langle u\cdot a, b\rangle$;
$U^*$ ↔ automorphisms of the forgetful functor; primitive elements form a Lie algebra. Status:
*partial*: the primitive elements are closed under the commutator, hence form a Lie algebra
(Mathlib's `IsPrimitiveElem.commutator`). Not formalised: the coefficients $u \mapsto \langle u
\cdot a, b\rangle$ and $U^*$ ↔ automorphisms of the forgetful functor.

**10.166 — pp. 170–171.** $A \to$ functions on $G$, compatible with $\Delta$, $\varepsilon$,
$\vee$; injective iff « $G$ est total dans $U$ » iff (A f.g., $k$ algebraically closed) $A$
reduced; counterexample $k[X]/X^p$ in characteristic $p$; « y a-t-il un contre-exemple en
car. 0 ??? »; if $G$ is total, $k^U$ = $G$-modules with coefficients in $A$. Status: *reading to
check* (second transcription only for most of it); the question is settled: none in
characteristic 0 (Cartier's theorem).

**10.167 — pp. 171–178.** Reversed problem: $G$ with an algebra $A_0$ of functions separating
points, $\vee$-stable, $f(xy) \in A_0 \otimes A_0$, $1 \in A_0$, gives a bigebra; for an algebra
$\Omega$, f.d. modules = $\hat\Omega$-modules; modules with coefficients in $A_0$ ≃
$A_0$-comodules; $G \to G'(A_0)$ bijective; algebraic iff $A_0$ finitely generated. Status:
*reading to check* (pp. 172–178 largely illegible in ours); known (representative functions,
Hochschild–Mostow).

**10.168 — Schéma (p. 179).** $K$-catégorie ⟺ $K$-bigèbre $U$ ⟺ commutative hyperalgebra $A$;
pseudo-algebraic group ($G$ total), algebraic group ($A$ f.g.). Status: *not formalised*; known
(Tannaka duality over a field); Mathlib has only the finite-group case.

### Indecomposable classes and three rings (pp. 180–197)

**10.169 — p. 180.** Krull–Schmidt makes $\mathbb{Z}(I)$ an ordered group with $I^+$ the isomorphism
classes; distinguished $e$, involution with $\check e = e$, additive $n(i) = \dim M_i$. Status: *not
formalised*: the Krull–Schmidt theorem for finite-length modules is not in Mathlib. True.

**10.170 — p. 181.** ⊗ makes $\Gamma$ a commutative algebra with unit $e$, $n$ multiplicative,
$\vee$ an automorphism; $i * \check\imath$ always has a component along $e$ — « hypergroupe discret
». **Lean:** `no_trivial_summand`. Status: *refuted*: in characteristic 2, for $V = k[\mathbb{Z}/2]$
(indecomposable), $\mathrm{End}\, V \simeq V \otimes V^*$ has no direct summand isomorphic to the
trivial representation — every invariant linear form kills every invariant endomorphism — so $i *
\check\imath$ has no component along $e$ (Benson–Carlson 1986: it has one iff $p \nmid \dim V$).
Reading: ours « a toujours pour composante une unité suivant $e$ », the second transcription
(scan 182) « composante non nulle »; the refutation holds for both. In characteristic 0, Book II's
« non nulle » is true (the trace splits $k \to V \otimes V^*$). Ours, « une unité » (multiplicity
exactly 1), is true for absolutely indecomposable $V$ over an algebraically closed field of
characteristic 0, and fails over a non-closed field: the rotation of order 4 on $\mathbb{R}^2$ is
irreducible with $\dim \mathrm{End}_G = 2$, so $e$ occurs twice in $V \otimes V^\vee$. The rest of the page (commutative
algebra with unit $e$, $n$ multiplicative, $\vee$ an automorphism) is not formalised.

**10.171 — p. 182.** Completely reducible case: $\Gamma$ ≃ class functions, $n \mapsto f(e)$; $G$
semisimple: functions on $T/W$; question of an intrinsic characterisation of the irreducibles;
$\Gamma(k^*) \simeq \mathbb{Z}[\mathbb{Z}]$. Status: *not formalised*; known (characters, Weyl).

**10.172 — p. 183.** $G = k$: rational representations are unipotent, classified by nilpotent
operators, $I \simeq \mathbb{N}^+$ via $k[X]/X^i$; « Quelle est la multiplication ? »; margin «
Caractéristique 0 ? ». **Lean:** `frobRep_not_exp`. Status: *refuted* outside characteristic 0, as
his margin anticipates: over an infinite field of characteristic $p$, $E_1(y) = \begin{psmallmatrix}
1 & y^p \\ 0 & 1 \end{psmallmatrix}$ is isomorphic to no $y \mapsto 1 + yN$, so rational
representations of $k$ are not classified by nilpotent operators. True in characteristic 0 (10.176,
not formalised).

**10.173 — Prop. (pp. 184–185).** An irreducible rational representation of $k$ is of dimension 1:
$P(x+y) = P(x)P(y)$ with $\deg P = n > 0$ gives degree $n$ against $2n$. **Lean:**
`poly_char_eq_one`. Status: *partial*: the page's key step — a non-zero polynomial with $P(x+y) =
P(x)P(y)$ is $1$ — is proved over an infinite field (comparing leading coefficients of $P(X + y) =
P(y)P(X)$, a variant of his « degree $n$ against $2n$ »). Not formalised: the reduction of an
irreducible rational representation to a polynomial character with values in the commutant $Z$. Ours
reads « indécomposables », which would be false ($k[X]/X^n$); the second transcription «
irréductible » (kept).

**10.174 — Corollaire (p. 185).** Every rational representation of $k$ is triangulable with 1's on
the diagonal. Status: *not formalised*: triangulation with 1's on the diagonal follows from 10.173
by a composition series, not set up for rational representations. True (Lie–Kolchin for unipotent
groups).

**10.175 — p. 185.** Characteristic $p$: $E_h(y) = \begin{psmallmatrix} 1 & y^{p^h} \\ 0 & 1
\end{psmallmatrix}$, pairwise inequivalent: infinitely many classes in dimension 2, against two in
characteristic 0. **Lean:** `frobRep_add`, `frobRep_inequiv`. Status: *partial*: in characteristic
$p$, over an infinite field, each $E_h(y) = \begin{psmallmatrix} 1 & y^{p^h} \\ 0 & 1
\end{psmallmatrix}$ is a representation of $(k, +)$ and the $E_h$ are pairwise inequivalent —
infinitely many classes in dimension 2. Not formalised: « deux » classes in characteristic 0
(10.176).

**10.176 — Prop. 2, Corollaire (p. 186).** Characteristic 0: representations of $k$ = nilpotent
representations of its Lie algebra, classified by $X$-primary $k[X]$-modules; indecomposables
$k[X]/X^n$; $A(k)$ has basis the $E_n$. Status: *not formalised*: the Jordan normal form of a
nilpotent operator and the passage from rational representations of $k$ to its Lie algebra are not
in Mathlib. True in characteristic 0. Ours « des groupes abéliens », the second transcription « du
groupe abélien $k$ » (kept: the first is false for $\mathbb{G}_m$).

**10.177 — p. 187.** $d(E_n) = n$, $E_1$ unit, $\vee = \mathrm{id}$; $\xi^n$ = class of $F_n =
k[X_1..X_n]/(X_i^2)$ with $T$ = multiplication by $\dot S$, $T^k = k!\sum \dot X_{i_1}\cdots \dot
X_{i_k}$; $T^n F_n$ of dimension 1, $T^{n+1} = 0$. Status: *partial*: the Clebsch–Gordan step $\xi
\cdot E_k = E_{k+1} + E_{k-1}$ is `xi_tensor_string` at $p = 0$, $n = 0$ (not attributed to this
page). Not formalised: the algebra $F_n = k[X_1..X_n]/(X_i^2)$ with $T^k = k!\sum \dot X_{i_1}
\cdots \dot X_{i_k}$, and the passage to classes (Krull–Schmidt). The conclusion's index (« celui de
$E_n$ ») should be $E_{n+1}$ (errata).

**10.178 — Proposition 3 (p. 188).** $A(k) = \mathbb{Z}[\xi]$, $d(\xi) = 2$, with a table of $\xi^n$
and $E_n$ for $n \le 4$. **Lean:** `table_188`. Status: *corrected*: with $E_1 = 1$, $E_2 = \xi$ and
$\xi E_k = E_{k+1} + E_{k-1}$, the left column of the table is right ($\xi^4 = 2E_1 + 3E_3 + E_5$)
and the right column gives $E_5 = \xi^4 - 3\xi^2 + 1$, not $+5$ (both transcriptions read 5); the
sum $\xi^n = \sum_{i=1}^{n} c_{ni}E_i$, $c_{nn} = 1$ should run to $n+1$. Not formalised: $A(k) =
\mathbb{Z}[\xi]$ itself (Krull–Schmidt and 10.176).

**10.179 — II, Proposition and Corollaire (p. 189).** Irreducible rational representations of $k^*$
go through $P(\lambda) = \sum \lambda^i c_i$ with $P(\lambda\lambda') = P(\lambda)P(\lambda')$,
whence orthogonal idempotents, one $c_n = 1$: the $\sigma_n$; $\sigma_n\sigma_m = \sigma_{n+m}$,
$\check\sigma_n = \sigma_{-n}$. Status: *not formalised*: the orthogonal idempotents $c_i$ from
$P(\lambda\mu) = P(\lambda)P(\mu)$ need the independence of the characters $(\lambda, \mu) \mapsto
\lambda^i\mu^j$ with operator coefficients, or comodules over $k[T, T^{-1}]$; neither is set up.
True (as $k[T^{\pm1}]$-comodules for any $k$; as functions on $k^*$ for $k$ infinite — the second
transcription has « corps infini »).

**10.180 — Proposition, Corollaire (p. 190).** Every rational representation of $k^*$ is completely
reducible; $A(k^*) \simeq \mathbb{Z}(\mathbb{Z})$; tori: $A(G) \simeq \mathbb{Z}(\Gamma)$. Status:
*not formalised*: complete reducibility and $A(k^*) \simeq \mathbb{Z}(\mathbb{Z})$ rest on 10.179
and Krull–Schmidt. True. Ours « $C^*$ », « $k$ corps \ill{} quelconque »; the second transcription «
$k$ corps infini quelconque ».

**10.181 — III (p. 191).** $G = k \rtimes k^*$ ($\lambda \cdot t = \lambda^p t$), characteristic
0, $[Y, X] = pX$; $V = \sum V_n$ with $Y = n$ on $V_n$; $(j - i)X_{ji} = pX_{ji}$, so $X_{ji} = 0$
unless $j - i = p$. **Lean:** `sY_sX` (the relation on strings), `Y_X_pow` (not attributed).
Status: *partial*. `sY_sX` checks $[Y, X] = pX$ on the model $e_{n,k}$; `Y_X_pow`
($YX^a = X^aY + apX^a$) gives $X^a V_n \subset V_{n+ap}$ but is not stated as the page's claim.
The passage from rational representations of $G$ to the pair $(X, Y)$ is not formalised.

**10.182 — Lemme 1 (pp. 192–193).** In an indecomposable $V$ with some $X_{ji} \ne 0$, the weights
are $n, n+p, \dots, n+pk$ and the $u_i : E_i \to E_{i+1}$ are injective. Status: *partial* — the
conclusion follows from `indecomposable_is_string` (10.184), proved by another route (an
idempotent built from a weight functional); the chain argument and the lemma as stated are not
formalised.

**10.183 — Lemme 2 (p. 193).** The $u_i$ are bijective, the $E_i$ of dimension 1. Status:
*partial* (as 10.182).

**10.184 — Proposition (p. 194).** The indecomposable representations of $G$ are the $e_{n,k}$
($n \in \mathbb{Z}$, $k \ge 1$), $e_{n,k} = \sigma_n \otimes e_{0,k}$ on $k[Z]/Z^k$, $X$ =
multiplication by $Z$, $Y Z^\alpha = \alpha p Z^\alpha$. **Lean:** `indecomposable_is_string`,
`indecomposable_is_string'`, `string_indecomposable`, `string_end_scalar`. Status: *partial*.
Proved at the level of the Lie algebra: every finite-dimensional $(V, X, Y)$ with $[Y,X] = pX$,
$Y$ diagonalisable with integer eigenvalues and only $0, 1$ as idempotent endomorphisms is
isomorphic to a string, and the strings are indecomposable (endomorphisms are scalars).
Hypotheses not on the page: $p \in \mathbb{N}$, $p \ne 0$ (the page's $p$ is an integer exponent,
sign unrestricted); the diagonalisability of $Y$ with integer weights, which the page gets from the
rational $\mathbb{G}_m$-action; $K$ a field of characteristic 0 (as on the page). Not formalised:
rational representations of $G$ and their reduction to $(X, Y)$. The proof does not follow the
page's chain $E_0 \to \cdots \to E_k$.

**10.185 — p. 194.** The $e_{n,k}$ are pairwise inequivalent (lowest and highest weights $n$,
$n + p(k-1)$), and $\check e_{n,k} = e_{-n-p(k-1),k}$. **Lean:** `string_iso_imp`, `string_dual`.
Status: *proved*. `string_iso_imp` uses dimension and the trace of $Y$ rather than the extreme
weights (characteristic 0, $k \ge 1$); `string_dual` holds over any field, the dual taken as
$(-X^{\mathsf T}, -Y^{\mathsf T})$. `string_iso_imp`, `string_end_scalar` and
`string_indecomposable` now carry « 10, 194 », where the statements are.

**10.186 — p. 195.** $A(H) \xrightarrow{j^*} A(G) \xrightarrow{i^*} A(F)$, $j^*(\sigma_n) =
e_{n,1}$, $i^*(e_{n,k}) = e_k$, $A(F) = \mathbb{Z}[e_2]$; $A(G) = \Lambda[\xi]$ reduces to (1)
$\xi^n = \sum_{i=1}^{n+1} c_{ni} e_{0i}$, $c_{ni} \in \Lambda$, $c_{n,n+1} = 1$. Status: *not
formalised*: the maps $j^*$, $i^*$ on classes need the rings $A(H)$, $A(G)$, $A(F)$ (Krull–Schmidt
and the classification of 10.184). The reduction to (1) is correct given 10.187.

**10.187 — pp. 196–197.** $c_{ni} = 0$ for $i > n+1$, $c_{n,n+1} = \sigma_\alpha$, and $\alpha = 0$ by
weights. **Lean:** `xi_tensor_string`. Status: *partial*. Proved:
$\xi \otimes e_{n,k} \simeq e_{n,k+1} \oplus e_{n+p,k-1}$ for $k \ge 2$ invertible in $K$, any
$p$ — the step that makes $\xi^n$ triangular with leading coefficient 1; the induction on $n$ and
the passage to classes are not formalised. The proof is a direct basis computation, not the
page's weight argument. In the weight argument, ours reads « $p\alpha \le pn$ », the second
transcription « $pn + \alpha \le pn$ » (correct).

**10.188 — Proposition (p. 197).** $A(G) = \Lambda[\xi]$, $\Lambda = \mathbb{Z}(\mathbb{Z})$,
usual augmentation, $d(\xi) = 2$, usual involution on $\Lambda$, $\check\xi = e_{-p,2} =
\sigma_{-p}\,\xi$. **Lean:** `string_dual` ($n = 0$, $k = 2$ gives $\check\xi$), `xi_tensor_string`.
Status: *partial*. Not formalised: the ring $A(G)$ itself, which needs the classification for
rational representations and Krull–Schmidt.

### Statements registered after the review (numbered after 10.188)

Added in answer to the review (M4), numbered after the last row so that the numbers already cited
stay valid.

**10.189 — Conclusion (p. 168, boxed).** If $G$ is total in $U$, there is at most one continuous
linear $\vee$ with $P(\vee \otimes 1)\Delta = 1$; it is automatically an algebra
anti-automorphism, $\varepsilon$-invariant, a coalgebra automorphism, and characterised by
$s^\vee = s^{-1}$ on $G$. Read in the second transcription (scan 169); ours is mostly illegible
there. **Lean:** `antipode_unique_of_total`. Status: *partial*. Proved at the level of an algebra
$U$ whose invertible group-like elements span $U$ (« total » taken as « span everything », no
topology): a linear $S$ with $\mu(S \otimes 1)\Delta = \eta\varepsilon$ is unique, since on $G$ it
gives $S(s)\,s = \varepsilon(s) = 1$ (`counit_eq_one_of_isUnit`), so $S(s) = s^{-1}$. For a Hopf
algebra, $S$ anti-multiplicative and $\varepsilon \circ S = \varepsilon$ are Mathlib's
(`HopfAlgebra.antipode_mul_antidistrib`, `HopfAlgebra.counit_antipode`). Not formalised: that the
unique $\vee$ is an anti-automorphism and a coalgebra automorphism for a bialgebra with $G$ total
(on $G$, $s \mapsto s^{-1}$ is both, so by totality this is true), and the topological setting.

**10.190 — Question (p. 131, end).** Give an example of a ⊗-category definable by a bialgebra that
admits a commutativity constraint compatible with the rest, but no commutativity constraint for
which a fibre functor (graded if need be) exists over any extension of $k$. His margin adds that
$A$ must then be non-commutative and $U$ non-commutative. Status: *conjecture* (question, no row
before the review). Partly settled: in characteristic 0, for a rigid category of moderate growth
(comodules over a Hopf algebra with finite-dimensional comodules), Deligne 2002 gives a
$\mathbb{Z}/2$-graded fibre functor for the given constraint itself, so no such example exists
there; for bialgebras without antipode and in characteristic $p$, not settled here (reference to
check).

## 4. Status table

Plan: chapter of his plan (p. 114) the statement belongs to (1 = chapter 1 with its paragraph,
pp. 115–116).

| No. | Page | Plan | Label | Assumes | Lean | Status | Notes |
|---|---|---|---|---|---|---|---|
| 10.1 | 3 | 6 | §1 | non-degenerate form | `adj_adj`, `adj_mul`, `transpose_form_eq` | proved | matrix model; $\varepsilon$ confirmed |
| 10.2 | 3 | 6 | §2 Weil condition | — | — | not formalised | $*$-stable subalgebra, subobjects |
| 10.3 | 3 | 6 | §3 | same parity | `isWeil_sum_iff_same_parity`, `isWeil_sum_iff`, `crossPos_comm`, `trace_sum_form` | proved | matrix model; one direction suffices for the same parity, as on the page |
| 10.4 | 4 | 6 | §4 non-transitivity | — | `not_compatible_neg` | partial | category with $\mathrm{Hom} = 0$ not modelled |
| 10.5 | 4 | 6 | §4 | — | — | not formalised | no proof on the page |
| 10.6 | 4–5 | 6 | §5 | — | `compatible_self_iff` | partial | criterion only |
| 10.7 | 4–5 | 6 | §6 | — | — | not formalised | subobjects of the category |
| 10.8 | 5 | 6 | Proposition | — | — | not formalised | prepolarisations |
| 10.9 | 5 | 6 | Cor. a)–c) | — | — | reading to check | c) |
| 10.10 | 6 | 6 | §8 | — | — | not formalised | ⊗ of forms |
| 10.11 | 6 | 6 | §9 | — | — | not formalised | needs 10.10 |
| 10.12 | 7 | 6 | §10 | — | — | reading to check | |
| 10.13 | 7 | 6 | §11 Rem. 1–2 | — | — | reading to check | |
| 10.14 | 7–8 | 6 | Rem. 3 | finiteness (10.13) | — | not formalised | needs 10.13 |
| 10.15 | 8–9 | 6 | §12 | — | — | not formalised | hermitian forms on $\mathbb{C}$-objects |
| 10.16 | 9 | 6 | §13, Lemme | — | — | not formalised | Noether–Deuring |
| 10.17 | 9 | 6/7 | §13 examples | — | — | reading to check | second example lost |
| 10.18 | 10–11 | 6 | §14 criterion | — | — | reading to check | $\ge$; twist sign |
| 10.19 | 11 | 6 | §15 a) | — | — | not formalised | core: $\mathrm{Tr}(P^{-1}c^{\mathsf T}Qc) > 0$ |
| 10.20 | 11–12 | 6 | §15 b)–c) | $\varepsilon(C) = 1$ | — | not formalised | real algebraic groups |
| 10.21 | 12 | 6/7 | Questions §16 | — | — | conjecture | Deligne–Milne §4 (§5 graded) |
| 10.22 | 12 | 6 | NB §16 | $G$ connected | — | not formalised | see 10.26 |
| 10.23 | 12 | 6 | Re NB, hodgien | — | — | reading to check | iff / if |
| 10.24 | 13–14 | 7 | §17 | — | — | not formalised | real groups; core within reach |
| 10.25 | 14 | 7 | §17, $\eta \ne 1$ | — | — | not formalised | real algebraic groups |
| 10.26 | 15 | 7 | §18 torsor | $G'$ connected | — | not formalised | maximal compacts |
| 10.27 | 16 | 6 | §19 free action | — | — | not formalised | centre ${}_2Z$ |
| 10.28 | 16 | 6 | Question §19 | — | — | conjecture | |
| 10.29 | 18–20 | 6 | Notes anciennes | — | `transpose_form_eq`, `adj_adj` | proved | $\delta$ undefined on the page |
| 10.30 | 22 | 6 | rules of $u^\varphi$ | — | `adj_add`, `adj_mul`, `adj_adj`, `adj_mul_form` | proved |  |
| 10.31 | 23 | 6 | Riemann algebra | — | `adj_smul_form` | partial | form finer than involution |
| 10.32 | 24–25 | 6 | cones | — | — | not formalised | cones of forms |
| 10.33 | 25 | 6 | self-polar | — | `trace_mul_nonneg_of_posSemidef`, `posSemidef_of_trace_mul_nonneg` | partial | case $M_n(\mathbb{R})$, transpose |
| 10.34 | 26 | 6 | polarity | — | — | reading to check | |
| 10.35 | 27 | 6 | criterion a)–c) | — | — | not formalised | cones |
| 10.36 | 27–28 | 6 | Abstraitement | — | — | reading to check | |
| 10.37 | 29 | 6 | riemannien | — | — | not formalised |  |
| 10.38 | 29–30 | 6 | cones $P_\alpha$ | — | — | not formalised | Hilbert algebras |
| 10.39 | 30 | 6 | Question | — | — | conjecture | open |
| 10.40 | 59 | 3/5 | band $D(\Gamma)$ | — | — | not formalised | gerbes |
| 10.41 | 60 | 3/5 | reconstruction | — | — | not formalised | his « A expliciter ! » |
| 10.42 | 61 | 3 | a) | — | — | not formalised | Bourbaki, Algèbre VIII |
| 10.43 | 61 | 3 | a) $\Sigma$ | — | — | not formalised | Krull–Schmidt |
| 10.44 | 61–62 | 3 | a) $(Z_\sigma, \xi_\sigma)$ | semisimple | — | not formalised | Brauer groups |
| 10.45 | 62–63 | 3 | b) numerical characters | — | `minimal_iff_single` | partial | last point proved |
| 10.46 | 63 | 3 | reduced norms | — | — | not formalised | |
| 10.47 | 63–64 | 3 | not determined | — | `dihedral_not_iso_quaternion` | partial | $D_4 \not\simeq Q_8$; character tables not formalised |
| 10.48 | 64 | 3/5 | diagonalisable band | — | — | not formalised | |
| 10.49 | 64–65 | 3/5 | c) | mult. type | — | not formalised | $u(\xi)$ / $u_\sigma(\xi)$ |
| 10.50 | 65 | 3/5 | Question | — | — | conjecture | |
| 10.51 | 65 | 3/5 | Exemple 1 | finite Galois level | `NormOneTorus.torus_H2_injective`, `NormOneTorus.norm_one_torus_H2_injective`, `NormOneTorus.norm_one_torus_H2_injective_quadratic` | partial | limit, Br, tannakian conclusion missing |
| 10.52 | 66 | 5/9 | 1 crystals | — | — | not formalised | crystalline site |
| 10.53 | 66–67 | 5/9 | 2 $F$-crystals | — | — | not formalised | |
| 10.54 | 67–68 | 9 | 3 effective | $k$ perfect | — | not formalised | $F$-isocrystals |
| 10.55 | 68–70 | 5 | 4 $H_{\mathrm{cris}}$ | motives | — | conjecture | |
| 10.56 | 70 | 5 | Prop. 5.1 | — | — | not formalised | Katz 1973 |
| 10.57 | 70–71 | 5 | Cor. 5.1 | $k$ perfect | — | not formalised | $F$-isocrystals |
| 10.58 | 72 | 5 | Prop. 6.1 | — | — | not formalised | « A prouver »; Galois descent |
| 10.59 | 72 | 5 | Question 6.2 | — | — | conjecture | answered for $k$ finite |
| 10.60 | 73–74 | 5 | 7 | 6.2 | — | conjecture | conditional |
| 10.61 | 74 | 9 | effectivity | — | — | not formalised | $\ge$ / $>$ |
| 10.62 | 74–76 | 5 | 8.1 | — | — | not formalised | eigenvalue criterion within reach |
| 10.63 | 76–77 | 5 | 8.2 | — | — | not formalised | |
| 10.64 | 77–78 | 5 | 8.3 | — | — | not formalised | sign convention |
| 10.65 | 78 | 5 | 8.4 | — | — | not formalised | Dieudonné–Manin |
| 10.66 | 78–79 | 5 | 8.5 | — | — | not formalised | |
| 10.67 | 79 | 5 | 8.6 | — | — | not formalised | margin to check |
| 10.68 | 80 | 5 | 9 slopes | — | — | not formalised | |
| 10.69 | 80 | 5 | 9 « on devine » | $k$ perfect | — | conjecture | true |
| 10.70 | 81 | 5 | p-divisible groups | — | — | not formalised | |
| 10.71 | 81–82 | 5 | Prop. 10.1 | — | — | not formalised | |
| 10.72 | 82–83 | 5 | 10.2 | — | — | not formalised | |
| 10.73 | 83 | 5 | Prop. 10.3 (Manin) | — | — | not formalised | |
| 10.74 | 88 | 4 | admissible filtration | — | — | not formalised | filtered fibre functors |
| 10.75 | 89 | 4 | $Q$ quasi-torsor | — | — | not formalised | his gap; settled since |
| 10.76 | 90 | 4 | $\mathfrak{h}'$ | — | `bracket_mem_weight` | partial | grading of $\mathfrak{g}$ only |
| 10.77 | 92 | 4 | Résumé | $\mathcal{M}$ semisimple | — | not formalised | rests on 10.75 |
| 10.78 | 92 | 4 | complementary | — | — | not formalised | opposite parabolics |
| 10.79 | 94 | 4 | Tate structure | — | — | reading to check | |
| 10.80 | 94–95 | 4 | Exemple De Rham | motives | — | conjecture | |
| 10.81 | 95 | 4/8 | Betti, Hodge | — | — | not formalised | |
| 10.82 | 96 | 4 | $U \subset P \subset G$ | — | `bracket_mem_weight`, `mapsTo_eigenspace` | partial | Lie-algebra part |
| 10.83 | 97 | 4 | $\mathfrak p$, $\mathfrak u$ | faithful $V$ | `fil_stable`, `fil_shift` | partial | sufficiency; sign slip |
| 10.84 | 98 | 4/7 | Proposition | $G$ reductive | — | not formalised | CGP §2.1 |
| 10.85 | 98 | 4 | Corollaire | $k$ perfect | — | not formalised | bracket to check |
| 10.86 | 98 | 4 | Remarque | — | — | not formalised | |
| 10.87 | 101 | 3 | 1) $\underline{C}_M$ | — | — | not formalised | comodules |
| 10.88 | 101 | 3 | central criterion | — | — | not formalised | « rang 2 » slip |
| 10.89 | 102 | 3/8 | Hodge functor | motives | — | conjecture | |
| 10.90 | 102 | 3/8 | 2) De Rham | — | — | not formalised | |
| 10.91 | 103–104 | 4 | filtered dictionary | 10.75 | — | not formalised | same gap as 10.75 |
| 10.92 | 104–105 | 4 | pro-unipotent $H'$ | countable | — | not formalised | |
| 10.93 | 105 | 8 | 3) pré-Hodge | — | — | not formalised | bigradings |
| 10.94 | 106 | 8 | Hodge conjecture | — | — | conjecture | open |
| 10.95 | 106 | 8 | polarisation | — | — | not formalised | |
| 10.96 | 107 | 8 | Question | — | — | conjecture | open |
| 10.97 | 107 | 8 | semisimple | — | — | refuted | as written; true for polarisable ones (not in Lean) |
| 10.98 | 107 | 8 | exercise | — | — | not formalised | |
| 10.99 | 107 | 8 | 4) $f_\infty$ | — | — | conjecture | question |
| 10.100 | 108 | 2/3 | 5) profinite | char. 0 | — | not formalised | « A prouver »; known |
| 10.101 | 110 | 2 | Ind | — | — | not formalised | comodules |
| 10.102 | 110–111 | 2 | $\underline{C}(G_T)$ | — | — | not formalised | |
| 10.103 | 112 | 2 | $G(A) \to \mathrm{Aut}_\otimes$ | — | `TannakaDuality.FiniteGroup.equiv` (Mathlib, finite groups) | partial | surjectivity « à détailler »; finite groups in Mathlib |
| 10.104 | 112 | 2 | Question | — | — | conjecture | settled over a field |
| 10.105 | 117 | 1 §1–2 | Définition | — | `rightUnitor_eq_leftUnitor_iff`, `braiding_unit_unit` | proved | Mathlib's symmetric monoidal preadditive categories |
| 10.106 | 117 | 1 §1.3 | unit unique | — | `UnitData.hom_eq_of_compatible`, `UnitData.compatible_unique` | partial | uniqueness only |
| 10.107 | 118 | 1 §4 | ⊗-functors, b) not from a) | — | `not_unit_of_tensor`, `unit_of_tensor_of_isIso` | partial | his corrected guess confirmed; invertible case proved; N.B. on $i$ not formalised |
| 10.108 | 118–119 | 1 §2, §4 | dissociation | — | — | not formalised | needs a model without the triangle axiom |
| 10.109 | 119 | 1 §1.3 | $\mathrm{End}(\mathbf 1)$ | — | `endUnit_tensor_eq_comp`, `endUnit_comm` | partial | Eckmann–Hilton; $k$-linear structure not formalised |
| 10.110 | 120 | 1 §5–6, 2 | 6) dictionary | — | `assoc_intertwines_iff`, `unit_intertwines_iff`, `counit_unique`, `comm_intertwines_iff`, `acts_monoidally_iff`, `unitAct_eq_one_iff` | partial | algebra level, no topology |
| 10.111 | 120–121 | 3 | 7) graded modules | — | — | not formalised | comodules over $k[T,T^{-1}]$ |
| 10.112 | 121 | 3 | Künneth, Koszul | — | — | not formalised | |
| 10.113 | 121 | 3 | « A prouver » ??? | — | `two_eq_zero_of_koszul_line`, `comm_eq_id_of_finrank_one` | partial | false in char. 2; core in char. $\ne 2$ |
| 10.114 | 121–122 | 1 §5.7, 2 | 8) twisted | — | — | not formalised | comodules, super algebras; his gap stays |
| 10.115 | 122 | 2 | 9) group-likes | — | `acts_monoidally_iff`, `unitAct_eq_one_iff` | partial | elementwise criterion |
| 10.116 | 123 | 2 | $\mu_2$ central | — | — | not formalised | Deligne 2002 |
| 10.117 | 123 | 3 | 10) motives | standard conj. C | — | conjecture | |
| 10.118 | 124 | 3 | Koko on motives | motives | — | conjecture | |
| 10.119 | 124 | 5 | 11) gerbes | — | — | conjecture | char. 0 settled |
| 10.120 | 125 | 2 | symmetry data $\sigma$ | — | — | not formalised | topological $U \hat\otimes U$; factor order a convention |
| 10.121 | 126–127 | 2 | base change | — | — | not formalised | torsors |
| 10.122 | 128 | 2 | Question | — | `twisted_group_algebra_not_comm`, `pauli_not_coboundary` | refuted | answered no on p. 130 |
| 10.123 | 128 | 2 | $\tau$ invariant | — | — | conjecture | contradicted p. 130 |
| 10.124 | 128–129 | 5 | intrinsic $F$ | — | — | conjecture | false in general |
| 10.125 | 129 | 3 | 12) a) | — | — | not formalised | $G$-graded categories not set up; the example is correct |
| 10.126 | 129 | 2 | Question | rigidity | — | conjecture | settled |
| 10.127 | 130 | 3 | 12) b) | — | `pauli_not_coboundary` | partial | $H^2 \ne 0$ for $(\mathbb{Z}/2)^2$ |
| 10.128 | 131 | 3 | constraints | — | — | not formalised | needs the category of $k(G)$-modules |
| 10.129 | 131 | 3 | « sans doute » | — | `int_degree_eq_zero`, `two_eq_zero_of_int_graded` | reading to check | $\mathbb{Z}$-graded (n° 8): his guess holds; $\mathbb{Z}/2$-graded (margin p. 130): fails (super vector spaces) |
| 10.130 | 132 | 3 | c) $\mathrm{Coh}(X)$ | — | — | not formalised | |
| 10.131 | 132 | 2 | « A prouver » | rigidity | — | not formalised | rigid abelian ⊗-categories |
| 10.132 | 133 | 1 §6 | 13) | — | — | not formalised | $\mathrm{End}(F \otimes F) = U \hat\otimes U$ topological |
| 10.133 | 134 | 1 App. | Théorème (Husemöller) | cocomplete | — | not formalised | Milnor–Moore |
| 10.134 | 134–135 | 3 | Exemple 1 | — | — | not formalised | |
| 10.135 | 135 | 3 | Exemple 2, conjecture | — | — | conjecture | « fini » false |
| 10.136 | 136 | 2 | Corollaire | — | — | not formalised | rests on 10.133 |
| 10.137 | 138 | 3 | $\underline{C}^{K'}$ | — | — | not formalised | base change of representations |
| 10.138 | 139 | 3/6 | $(E_\varphi)^\vee$ | motives | — | conjecture | |
| 10.139 | 139 | 3 | $L_\chi^\vee \simeq L_\chi$ | — | `line_iso_iff`, `line_dual_iso_iff` | proved |  |
| 10.140 | 142 | 3 | (1)–(3) | — | `res_comp`, `tensor_eq_res_diag` | proved |  |
| 10.141 | 143 | 3 | (4)–(10) | — | `res_ind_sgn_ne` | refuted | (5) false (Mackey) |
| 10.142 | 143 | 3 | (11)–(13) | — | — | not formalised | induction product |
| 10.143 | 144 | 3 | (15)–(20) | — | — | not formalised | $T^n$ with $\mathfrak S_n \times G$ actions |
| 10.144 | 145 | 3 | (21) | — | — | not formalised |  |
| 10.145 | 146 | 3 | (22)–(24) | — | — | not formalised | Grothendieck groups, Chern rings |
| 10.146 | 146 | 3 | (25)–(26) | — | `ind_res_one_ne` | refuted | (26) false |
| 10.147 | 147 | 3 | (27) | — | `res_inner_iso` | partial | the $A$ half |
| 10.148 | 147 | 3 | (28)–(30) | — | `res_ind_sgn_ne` | refuted | (29) false (Mackey) |
| 10.149 | 147–148 | 3 | (31)–(34) | — | — | not formalised | rests on 10.142–10.145 |
| 10.150 | 149 | 3 | Récapitulation | — | `res_ind_diag_ne` | refuted | (iii) false (Mackey) |
| 10.151 | 150–151 | 3 | $A(T)$ dense | — | — | not formalised | completed group rings |
| 10.152 | 151 | 3 | Lemme | — | `lemme_151_false`, `lemme_151_false_of_three_le`, `sigma_two_nonpos` | refuted | every $n \ge 2$ |
| 10.153 | 151 | 3 | Chern ring | — | — | not formalised | Chern rings; « Il faudrait prouver » |
| 10.154 | 152 | 3 | $CK(G)$ | — | — | not formalised | |
| 10.155 | 153 | 3 | Proposition (torus) | — | — | not formalised | sign slip $1 - x^i t$ (both transcriptions) |
| 10.156 | 154 | 3 | (5), (5 bis) | — | — | conjecture | Borel |
| 10.157 | 156 | 1 §6, 2 | Lemme I | — | Mathlib `ModuleCat.ringEquivEndForget₂` | partial | case $\underline{C} = \mathrm{Mod}(R)$ |
| 10.158 | 157–158 | 2 | permitted modules | — | — | reading to check | |
| 10.159 | 159–160 | 2 | morphisms | — | — | not formalised | needs 10.157 in general |
| 10.160 | 160–161 | 2 | duality | — | `dualAct` | partial | $S \mapsto$ dual module only |
| 10.161 | 162–164 | 2 | diagonal | — | `diagonal_unique` | partial | reading settled by the second transcription |
| 10.162 | 165–166 | 2 | axioms | — | `contract_intertwines_iff`, `restrict_tens_iff`, `comm_intertwines_iff` | partial | « 1 » $= \eta\varepsilon$ (convolution unit), as p. 168 uses it; coalgebra part not formalised |
| 10.163 | 167 | 2 | summary | — | Mathlib `HopfAlgebra`; see 10.110, 10.162 | partial | finite level |
| 10.164 | 168 | 2 | group $G$ | — | `counit_eq_one_of_isUnit`; Mathlib `IsGroupLikeElem.antipode_mul_cancel` | proved |  |
| 10.165 | 169 | 2 | coefficients | — | Mathlib `IsPrimitiveElem.commutator` | partial | Lie algebra of primitives |
| 10.166 | 170–171 | 2 | $G$ total | — | — | reading to check | Cartier |
| 10.167 | 171–178 | 2 | reversed problem | — | — | reading to check | |
| 10.168 | 179 | 2 | Schéma | — | — | not formalised | |
| 10.169 | 180 | 3 | $\mathbb{Z}(I)$ | — | — | not formalised | Krull–Schmidt |
| 10.170 | 181 | 3 | hypergroupe discret | — | `no_trivial_summand` | refuted | char. 2, $k[\mathbb{Z}/2]$; « une unité » / « non nulle » (Book II) |
| 10.171 | 182 | 3 | class functions | — | — | not formalised | |
| 10.172 | 183 | 3 | $G = k$ | — | `frobRep_not_exp` | refuted | char. $p$; his margin « Caractéristique 0 ? » |
| 10.173 | 184–185 | 3 | Prop. | — | `poly_char_eq_one` | partial | degree argument; reduction to $Z$ not formalised |
| 10.174 | 185 | 3 | Corollaire | — | — | not formalised | rests on 10.173 |
| 10.175 | 185 | 3 | char. $p$, $E_h(y)$ | — | `frobRep_add`, `frobRep_inequiv` | partial | char. $p$ part proved |
| 10.176 | 186 | 3 | Prop. 2, Cor. | char. 0 | — | not formalised | nilpotent Jordan form |
| 10.177 | 187 | 3 | $\xi^n$ | char. 0 | (`xi_tensor_string`, $p = 0$) | partial | index slip |
| 10.178 | 188 | 3 | Proposition 3 | char. 0 | `table_188` | corrected | $+5$ → $+1$ |
| 10.179 | 189 | 3 | II Prop., Cor. | — | — | not formalised | comodules over $k[T^{\pm1}]$ |
| 10.180 | 190 | 3 | II Prop., Cor. | — | — | not formalised | rests on 10.179 |
| 10.181 | 191 | 3 | III, $[Y,X] = pX$ | char. 0 | `sY_sX`, `Y_X_pow` | partial | |
| 10.182 | 192–193 | 3 | Lemme 1 | — | via `indecomposable_is_string` | partial | other route |
| 10.183 | 193 | 3 | Lemme 2 | — | via `indecomposable_is_string` | partial | other route |
| 10.184 | 194 | 3 | Proposition | char. 0 | `indecomposable_is_string`, `indecomposable_is_string'`, `string_indecomposable`, `string_end_scalar` | partial | Lie-algebra level; $p \in \mathbb{N}$, $p \ne 0$; $Y$ diagonalisable |
| 10.185 | 194 | 3 | inequivalent, dual | — | `string_iso_imp`, `string_dual` | proved | |
| 10.186 | 195 | 3 | reduction to (1) | — | — | not formalised | needs $A(G)$ |
| 10.187 | 196–197 | 3 | leading term | — | `xi_tensor_string` | partial | |
| 10.188 | 197 | 3 | Proposition | — | `string_dual`, `xi_tensor_string` | partial | ring not formalised |
| 10.189 | 168 | 2 | Conclusion (boxed) | $G$ total | `antipode_unique_of_total`; Mathlib `HopfAlgebra.antipode_mul_antidistrib` | partial | uniqueness and $s^\vee = s^{-1}$; coalgebra automorphism not formalised |
| 10.190 | 131 | 3 | question, bialgebra example | — | — | conjecture | settled in characteristic 0 for moderate growth (Deligne 2002) |

**Totals (190 statements).** proved 9 · corrected 1 · refuted 9 · partial 35 · not formalised 99 ·
conjecture 24 · reading to check 13.

## 5. Divergences and doubts

1. **Mackey** (10.141 (5), 10.146 (26), 10.148 (29), 10.150 (iii)). The relations between
   restriction and induction on pp. 143–149 ignore Mackey's formula; both transcriptions agree on
   the formulas. Step 4 refuted each in Lean on the smallest case ($\langle(0\,1)\rangle \subset
   \mathfrak S_3$, $\{e\} \subset \mathfrak S_2$, the diagonal $\mathfrak S_2 \subset \mathfrak
   S_4$), with induction modelled as functions $f(hy) = h \cdot f(y)$.
2. **What step 4 decided on the rows that were suspect.** (10.113) « no fibre functor à la
   Koko » is false in characteristic 2, his own remark on p. 123; the core is proved in
   characteristic $\ne 2$ (*partial*). (10.129) depends on the grading group: true for
   $\mathbb{Z}$-gradings (n° 8, proved core), false for $\mathbb{Z}/2$-gradings (super vector
   spaces); *reading to check*. (10.170) $i * \check\imath \ni e$ fails in characteristic $p$
   (*refuted*). (10.107) b) does not follow from a), as his hand correction already says
   (*partial*, his guess confirmed). (10.162) « $= 1$ » is convolution notation for
   $\eta\varepsilon$ (*partial*). (10.122) answered negatively by his own p. 130 (*refuted*).
   (10.152) the Lemme fails for every $n \ge 2$ with genuine forms; the density claim it serves is
   true (*refuted*). (10.97) semisimplicity of non-polarised pre-Hodge structures (*not
   formalised*, hand counterexample). (10.64, 10.120) signs and order of factors he does not
   guarantee. (10.172) characteristic 0 only, as his margin asks (*refuted*).
3. **Errata of computation** (10.178, 10.177). $E_5 = \xi^4 - 3\xi^2 + 1$, not $+5$; the
   expansion of $\xi^n$ ends with $E_{n+1}$, as the table on the same page shows. Both
   transcriptions agree, so these are his slips.
4. **Lean file.** Fixed after the review (M3): the module docstring of `Folder10.lean` lists
   `indecomposable_is_string` among the results; `string_end_scalar`, `string_indecomposable`,
   `string_iso_imp` carry « 10, 194 »; `diagonal_unique` carries « 10, 164 » (it carried the scan
   number); `res_ind_sgn_ne` carries « 10, 143, 147 ». `Y_X_pow` and `indecomposable_is_string'`
   carry no attribute.
5. **Transcriptions.** Where they differ on a statement, see `review/transcriptions.md`, rows
   under « 10 ». The second transcription reads far more of pp. 7, 28, 156–179 than ours; the
   entries for those pages that rely on it are marked *reading to check*. Three disagreements
   change the mathematics: p. 185 « indécomposables » (ours, false) / « irréductible » (second,
   true); p. 186 « des groupes abéliens » (ours, false for $\mathbb{G}_m$) / « du groupe abélien
   $k$ »; p. 197 « $p\alpha \le pn$ » (ours) / « $pn + \alpha \le pn$ » (second, correct).
6. **References** are given from memory with their section numbers (Deligne–Milne, *Tannakian
   categories*, LNM 900, 1982; Saavedra Rivano, *Catégories tannakiennes*, LNM 265, 1972; Deligne,
   *Catégories tannakiennes*, Grothendieck Festschrift II, 1990, and *Catégories tensorielles*,
   Mosc. Math. J. 2, 2002; Manin 1963; Katz 1973, 1979; Katz–Messing 1974; Milnor–Moore 1965;
   Benson–Carlson 1986; Conrad–Gabber–Prasad 2015; Ziegler 2015; Etingof–Ostrik 2018; Waterhouse
   1979); they are to be checked at the review (step R). The review checked only the table of
   contents of the 2022 revision of Deligne–Milne: §4 is « Polarizations », §5 « Graded Tannakian
   categories »; polarisations are now cited to §4 (§5 for the graded setting). The numbered items
   (1.19, 2.8, 2.11, 2.20, 2.21, 3.2) are still unchecked against the text (step 10).
7. **What step 4 did.** Through Mathlib's monoidal API: 10.105, 10.106, 10.107, 10.109. Graded
   vector spaces and Pauli matrices: 10.122, 10.127 ($(\mathbb{Z}/2)^2$); 10.125, 10.128 stayed
   *not formalised* (the category of $G$-graded spaces is not set up). Mackey counterexamples:
   10.141, 10.146, 10.148, 10.150. $\mathbb{G}_a$, $\mathbb{G}_m$: 10.173, 10.175, 10.177, 10.178
   in Lean; 10.179, 10.180 stayed *not formalised* (comodules). Linear algebra: 10.30, 10.33,
   10.83, and 10.45. Also 10.139, 10.170 ($\mathbb{Z}/2$ in characteristic 2), 10.164, the
   dictionary 10.110–10.115 and 10.160–10.165, and the strings 10.181–10.188. Left for later: the
   core of 10.24.
   After the review: 10.3 (same-parity lemma), 10.129 ($\mathbb{Z}$-graded core), 10.152 (every
   $n \ge 2$), 10.189.
