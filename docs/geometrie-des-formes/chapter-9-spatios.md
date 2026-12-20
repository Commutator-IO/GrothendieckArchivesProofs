# Chapter IX — Dispositions and spatios (folder 156-9)

*[Ateliers]*, chapters IX and IX bis, handwritten notes of 5–15 July 1986, folder 156-9
(139 pages). Lean: `Grothendieck/Order/Folder156_9Strates.lean` (pp. 4–15),
`Grothendieck/Order/Folder156_9Spatios.lean` (pp. 71–110),
`Grothendieck/Order/Folder156_9.lean` (pp. 107–110), `Grothendieck/Order/Folder156_9Transposes.lean`
(p. 49 and pp. 83–121: density, transposes, comorphisms, commensurable families),
`Grothendieck/Order/Folder156_9Completions.lean` (the Proposition of p. 49 with At 4),
`Grothendieck/Order/Folder156_9Answers.lean` (Corollaire 2 of p. 110, the fence of the Question of
p. 110).
[Back to the register](README.md).

## 1. What the chapter does

The chapter starts with the simplest example, the segment: an ordered set $L$ gives strates
(points and open intervals), and a figure is a finite left-to-right sequence of them (the
atelier $\mathcal{A}(L)$, pp. 4–6). Allowing intervals that go to infinity
($\hat{\mathcal{A}}(L)$, pp. 7–15) makes what is disjoint from a figure again a figure, the
*complementary figure*. Then the central question: what is the place a strate occupies, without
points? The *support* of a set of strates is what is disjoint from everything disjoint from it.
The supports, ordered by inclusion with a complement, form what he calls a *spatios* (p. 77):
in current terms a complete ortholattice. A set with a symmetric disjunction is a *disposition*
(an orthogonality space), and its supports form a spatios (pp. 75–87). Maps between spatios have
*transposes* (pp. 87–100), and he notes the analogy with adjoints in Hilbert space. The condition
he then needs for his « axioms of supports » is orthomodularity (pp. 108–121); he doubts it always
holds (« J'en doute fort ! »), rightly. The folder ends with a philosophical critique and a
chapter IX bis on morphisms of ateliers and subdivisions.

Mathlib has complete lattices, `GaloisConnection`, `ClosureOperator`, `Order.Concept` and order
isomorphisms; it has no orthocomplemented or orthomodular lattices as such. The setting chosen:
`Disposition E` (a symmetric relation with Disp 2) whose supports are the closed sets of
`supp° = cosupp° ∘ cosupp°` as a `ClosureOperator`; `Spatios S`, a class on a complete lattice
with the complement and Spat 2, Spat 3 as fields. « Generates a Boolean subalgebra » is
formalised as: what $\vee$, $\wedge$, $\complement$ generate is distributive.

## 2. Setting and notation

| His term | Current name | Lean |
|---|---|---|
| strates of $\mathcal{A}(L)$, $\trianglelefteq$, $\mathring{\ll}$, $\ll$, $\mathrm{or}$, $\mathrm{ex}$, $<$ (pp. 4–5) | the magasin of an ordered set of 156-8; $<$ is its order of position | `Cell`, `cle`, `cintLe`, `cref`, `lo`, `hi`, `posLt` |
| strates of $\hat{\mathcal{A}}(L)$, with $I_{<a}$, $I_{>a}$ (pp. 7–9) | — | `Strates.HStrate`, `Strates.hdis`, `Strates.ombo` |
| $F^*$, the complementary préfigure (pp. 12–15) | — | `Strates.star`, `Strates.IsHPrefig`, `Strates.hOmb` |
| disposition $(E, \mathbin{\vert o\vert})$ (p. 75), Disp 1, Disp 2 | orthogonality space | `Disposition` (fields `disj`, `disp1`, `disp2`) |
| $\mathrm{cosupp}^\circ$, $\mathrm{supp}^\circ$ | polar, double polar | `Disposition.cosupp`, `Disposition.supp`, `Disposition.closure` |
| $\Sigma_E$, the supports | closed sets of the polarity | `Disposition.Supports` |
| $\sigma_E(x) = \mathrm{supp}^\circ\{x\}$ | — | `Disposition.sigma` |
| spatios (p. 77), Spat 1–Spat 3 | complete ortholattice | `Spatios` (fields `cpl`, `spat2_invol`, `spat2_le`, `spat3`) |
| disposition canonique of a spatios (p. 78) | $x \perp y \iff x \le \complement y$ | `Spatios.disposition` |
| the spatios of a disposition (p. 78) | — | `Disposition.instSpatios` |
| transposée (p. 89) | adjoint | the hypothesis `htr` of `transpose_inverse` |
| « engendrent une sous-algèbre de Boole » (p. 108) | generate a distributive sub-ortholattice | `GeneratesBoolean`, `Gen` |
| condition of Lemme 1 (p. 108) | orthomodular law for $b \le c$ | `L1` |
| atelier spatial, Atspat 1–3 (p. 49) | — | `AtspatData`, `AtspatData.Atspat3` |
| $X \mathring{\ll} Y$ by condition (R) (pp. 44–47) | — | `AtspatData.RingLE` |
| transposées (p. 89) | adjoint correspondences | `Transposes` |
| $\alpha_*(S) = \mathrm{supp}^\circ(\bar\alpha S)$ (pp. 89, 94) | — | `alphaStar` |
| graph $E \xleftarrow{f} \Gamma \xrightarrow{f'} E'$ of $\alpha_*$ (p. 104) | — | `Graph`, `Graph.f`, `Graph.f'` |
| sous-spatios booléen, commensurable (pp. 114, 119–120) | distributive complete sub-ortholattice | `IsBoolSub`, `Commensurable` |
| $e_J = \sup_{i \in J} e_i$ (p. 114) | — | `eJ` |
| admissible (p. 115) | — | `Admissible` |
| figure spatiale discrète, $B \ll A$ (p. 117) | — | `IsDiscrete`, `FigLE` |
| $a'$, $a''$, $\hat B$ (pp. 117–118) | — | `restP`, `restPP`, `bHat` |
| drapeau $A_0 \ll \dots \ll A_n$, $A''_i$ (p. 120) | flag | `IsFlag`, `flagUnion`, `restSet`, `flagRest` |

## 3. Results, in the order of the pages

The atelier $\mathcal{A}(L)$ of pp. 4–6 is the magasin of an ordered set of 156-8 (points $P_x$,
intervals $S_{a,b}$), and its objects are reused from `Folder156_8Magasin.lean` and
`Folder156_8Prefigures.lean`; the order $X < Y$ of p. 5 is the order of position of 156-8 p. 105.

**9.1 — Proposition (p. 5).** In $\mathcal{A}(L)$, if $X < Y$, $X' \ll X$ and $Y' \ll Y$ then
$X' < Y'$ or $X' = \mathrm{ex}\,X = Y' = \mathrm{or}\,Y$.
**Lean:** `Strates.prop_p5_le`, `Strates.prop_p5`, `Strates.posLt_iff_verts`,
`Strates.dis_iff_posLt_p5` in `Grothendieck/Order/Folder156_9Strates.lean`. Status: *proved*. His proof: $X' \ll X$ gives
$\mathrm{or}\,X \le \mathrm{or}\,X'$, $\mathrm{ex}\,X' \le \mathrm{ex}\,X$, so the vertices of
$X'$ are below those of $Y'$, with equality only in the exceptional case.

**9.2 — Corollaire (p. 5).** With $\mathring{\ll}$ in place of $\ll$, $X' < Y'$. This is At 3.
**Lean:** `Strates.cor_p5`, `Strates.dis_of_incid`, `Strates.incid_iff_dis_false` in `Grothendieck/Order/Folder156_9Strates.lean`.
Status: *proved*. His proof: in the exceptional case $\mathring{\ll}$ with $\trianglelefteq$ forces
$X' = X$ and $Y' = Y$, against $X < Y$. The page's last line, $X \triangleleft Y \Rightarrow X
\mathbin{\vert o\vert} Y$ (Mag 4), is proved; its converse, which Book V reads as a two-way
arrow, is false (`incid_iff_dis_false`).

**9.3 — Proposition (p. 6).** Strates are compatible iff equal or interiorly disjoint.
**Lean:** `Strates.prop_p6`, `Strates.tilde_inter_tilde`, `Strates.verts_inter_subsingleton` in
`Grothendieck/Order/Folder156_9Strates.lean`. Status: *proved*. The statement is `compat_iff` of 156-8 (the NB of 156-8 p. 91);
his key remark, $\tilde X \cap \tilde Y = \delta X \cap \delta Y$ of cardinal at most 1, is proved
separately.

**9.4 — Corollaire (p. 6).** The préfigures of $\mathcal{A}(L)$ are its chains for $\le$ ($X = Y$
or $X < Y$).
**Lean:** `Strates.cor_p6` in `Grothendieck/Order/Folder156_9Strates.lean`. Status: *proved*. The page says « finie »; it is not
needed. By 9.3 and $X \mathbin{\vert o\vert} Y \iff X < Y$ or $Y < X$, his route.

*Unlabelled, pp. 7–10 (not in the count).* The strates of $\hat{\mathcal{A}}(L)$ (the infinite
intervals $I_{<a}$, $I_{>a}$ added), their disjunction and their shadows in $\mathcal{A}(L)$. On
p. 9, $X \mathring{\ll} I_{<a}$ is read with $X < a$ (Book V); with $X \le a$, as our
transcription reads, the Lemme of p. 11 is false (`Strates.lemme_p11_page_false`). The order of
p. 10, written $\le$, is read « $=$ or $<$ » (with $\le$, 1° fails for $X = Y$ an interval).
**Lean:** `Strates.HStrate`, `Strates.hdis`, `Strates.ombo`, `Strates.omboPage` in `Grothendieck/Order/Folder156_9Strates.lean`.

**9.5 — Lemme (p. 11).** For $X, Y \in \hat{\mathcal{A}}(L)$, $X \mathbin{\vert\circ\vert} Y$ iff
the finite strates interior to $X$ are disjoint from those interior to $Y$.
**Lean:** `Strates.lemme_p11`, `Strates.lemme_p11_cell`, `Strates.mag3_hat`,
`Strates.lemme_p11_page_false` in `Grothendieck/Order/Folder156_9Strates.lean`. Status: *proved*, with the reading of p. 9
corrected as above. Necessity is Mag 3 (`mag3_hat`). Sufficiency for $I_{<a}$ against a finite
strate is his argument; the cases he leaves are completed: $I_{>b}$ by symmetry, two infinite
intervals on the same side (never disjoint), and $I_{<a}$ against $I_{>b}$.

**9.6 — Théorème (p. 15).** For a non-empty $\hat{\mathcal{A}}$-préfigure $F$ (finite, totally
ordered), $\mathrm{cosupp}^\circ F = \mathrm{cosupp}^\circ(\mathrm{Omb}^\circ F) =
\mathrm{Omb}^\circ(F^*)$, $F^*$ the complementary préfigure (the interstitial strates of $\delta
F$ not in $F$).
**Lean:** `Strates.theoreme_p15`, `Strates.hcosupp_eq_cosupp_hOmb`,
`Strates.theoreme_p15_of_finite_delta`, `Strates.star`, `Strates.IsHPrefig` in `Grothendieck/Order/Folder156_9Strates.lean`.
Status: *proved*. No proof on the page; the reading's proof is followed: the first equality is
the Lemme; a strate disjoint from all of $F$ lies in a gap of the finite flag $\delta F$, hence
under an interstitial strate not in $F$, and conversely the interstitial strates form a chain.

**9.7 — Corollaire 1 (p. 15).** $\mathrm{supp}^\circ F = \mathrm{supp}^\circ(\mathrm{Omb}^\circ F)
= \mathrm{Omb}^\circ(F^{**})$, « sous la condition $H_L$ ».
**Lean:** `Strates.Cor1Page`, `Strates.cor1_page_false`, `Strates.hsupp_eq_supp_hOmb`,
`Strates.cor1_p15` in `Grothendieck/Order/Folder156_9Strates.lean`. Status: *corrected*. False as written, but only in the degenerate case $F^* = \emptyset$,
where the Théorème, stated for non-empty préfigures, cannot be applied to $F^*$ and $F^{**}$ has
no meaning on the page (which says « pour simplifier »): $L$ a point satisfies
H, and $F = \{L\}$ has $F^* = \emptyset$, $\mathrm{supp}^\circ F = \mathcal{A}(L) \neq \emptyset =
\mathrm{Omb}^\circ(F^{**})$ (`cor1_page_false`). True with $F^* \neq \emptyset$, the reading's
hypothesis, in place of $H_L$ (`cor1_p15`), by the Théorème applied to $F$ and to $F^*$. The
first equality holds for every $F$ (`hsupp_eq_supp_hOmb`).

*Unlabelled, pp. 11–15 (not in the count).* Not formalised: the Corollaire of p. 11
($\Sigma_{\hat{\mathcal{A}}(L)} \simeq \Sigma_{\mathcal{A}(L)}$), the description of $F^{**}$ by
erasing redundant vertices and $\delta F^* = \delta F \smallsetminus F_{\mathrm{red}}$ (pp. 13–14),
Corollaire 2 (unfinished on p. 15), and the full $\mathring{\ll}$ on $\hat{\mathcal{A}}(L)$.

**9.8 — Proposition (p. 49, with pp. 43–48).** A spatial atelier is the same as data
$(\mathcal{A}, \trianglelefteq, \mathbin{\vert\circ\vert})$ with Atspat 1 ($\trianglelefteq$ an
order, $\mathbin{\vert\circ\vert}$ symmetric and antireflexive), Atspat 2 (two distinct comparable
strata are disjoint) and Atspat 3 ($X \mapsto \mathrm{Dép}\,X$, with its order, is injective).
On the way (p. 47), $X \mathring{\ll} Y$ defined by condition (R) is a preorder, and an order iff
Atspat 3 holds.
**Lean:** `AtspatData`, `AtspatData.Atspat3`, `AtspatData.At4`, `AtspatData.dep`,
`AtspatData.RingLE`, `ringLE_preorder`, `ringLE_antisymm_iff`, `atspat2_page_false` in
`Grothendieck/Order/Folder156_9Transposes.lean`; `prop49`, `prop49_page_false`,
`AtspatData.CondR`, `Spatial`, `toAtspatData`, `condR_of_ref`, `AtspatData.isMagasin_condR`,
`AtspatData.intLe_condR_iff`, `AtspatData.atspat3_of_injective` in `Grothendieck/Order/Folder156_9Completions.lean`. Status:
*corrected*. As listed on p. 49 (« avec les seuls axiomes » Atspat 1–3) it is false: four strata,
a stratum with two faces that are not disjoint, satisfy Atspat 1–3 and carry no atelier
structure, At 4 failing (`prop49_page_false`). With At 4 added (two distinct faces of a stratum
are disjoint, « il faut bien sûr l'imposer d'avance », pp. 46, 48) it holds (`prop49`): a spatial
atelier structure on $(\mathcal{A}, \trianglelefteq, \mathbin{\vert o\vert})$ exists iff
Atspat 1–3 and At 4 hold, and it is unique, $\ll$ being condition (R). At 1–At 4 are
`IsMagasin` of 156-8 (Mag 1–4 renamed on p. 40). His route: necessity of (R) (pp. 44–45); for
data with Atspat 1–3 and At 4, (R) satisfies At 1–At 4, antisymmetry being p. 47 (ii).
Before #239: the preorder (`ringLE_preorder`), and under At 4 antisymmetry iff Atspat 3
(`ringLE_antisymm_iff`). Atspat 2 as our
transcription reads it, with the non-strict $X \trianglelefteq Y$, contradicts antireflexivity:
it leaves no stratum at all (`atspat2_page_false`); the strict form, which Book V reads, is the
one formalised. His route for p. 47 (antisymmetry ⇔ injectivity): under At 4, distinct elements
of $\mathrm{Dép}\,X$ are disjoint and non-empty, so inclusion between them is equality, and maps
going both ways are identities.

*Scholie (p. 59, not in the count).*

**9.9 — Lemme 1 (p. 71).** A map $\alpha_* : \Sigma_E \to \Sigma_{E'}$ commuting with arbitrary
suprema is $\alpha_*(S) = \sup_{x \in S} \alpha_*(\sigma_E x)$, hence determined by $\alpha_* \circ
\sigma_E$; beside the lemma the page announces a bijection between such maps and all maps
$E \to \Sigma_{E'}$.
**Lean:** `lemme_p71`, `lemme_p71_injective`, `P71Bijection`, `lemme_p71_not_bijective`,
`Disposition.iSup_sigma` in `Grothendieck/Order/Folder156_9Spatios.lean`. Status: *corrected*.
The formula and the injection are proved, as on the page. The bijection (`P71Bijection`) is
false: on two points with nothing disjoint, $\sigma_E$ is constant, so a non-constant map into
the trivial disposition on two points comes from no $\alpha_*$.

*Lemme 2 (p. 72), with the Définition and Scholie of p. 73 (not in the count).* A first version of
Proposition 4 (transposes of $\alpha_*$, uniqueness of $\beta_*$, condition (iii)) and of the
bijection $\alpha_* \mapsto {}^t\alpha_*$, ${}^t{}^t\alpha_* = \alpha_*$, superseded by 9.19 and
9.18; its content is covered by `prop4` and `transpose_unique`.

*Unlabelled, p. 77 (not in the count).* Corollaires 1 and 2 of Spat 2: De Morgan for
$\complement$ and $\complement 0 = 1$. Immediate; in Lean as `Spatios.cpl_sup`, `Spatios.cpl_inf`,
`Spatios.sup_cpl`.

**9.10 — Proposition 1 (p. 79).** For a spatios $\Sigma$ with its canonical disposition,
$\sigma : \Sigma \to \Sigma_\Sigma$, $x \mapsto \mathrm{supp}^\circ\{x\}$, is an isomorphism of
spatios.
**Lean:** `prop1`, `prop1Iso`, `Disposition.instSpatios` in
`Grothendieck/Order/Folder156_9Spatios.lean`. Status: *proved*. An order isomorphism commuting
with $\complement$, inverse $S \mapsto \sup S$. The spatios $\Sigma_E$ of p. 78 is
`Disposition.instSpatios` (Spat 1, Spat 2 use Disp 1 only; Spat 3 uses Disp 2).

**9.11 — Proposition 2 (pp. 80–83).** A map $\alpha : E \to \Sigma$ extends to an isomorphism of
spatios $\Sigma_E \simeq \Sigma$ with $\tilde\alpha \circ \sigma_E = \alpha$ iff a) $\alpha$
respects the disjunction exactly and b) every element of $\Sigma$ is the supremum of the
$\alpha(x)$ below it; the isomorphism is $A \mapsto \sup_{x \in A} \alpha(x)$.
**Lean:** `prop2`, `prop2_unique`, `prop2Iso`, `CondA`, `CondB` in
`Grothendieck/Order/Folder156_9Spatios.lean`. Status: *proved*. The page writes $\sigma$ for
$\alpha$ in the diagram and in a) (both transcriptions); formalised with $\alpha$. $\beta \circ
\tilde\alpha = \mathrm{id}$ is proved directly by the inequalities the page gets from its lemma
of p. 82.

**9.12 — Lemme (p. 82).** In a spatios, if $A \le B$, $\complement A \le B'$ and $B
\mathbin{\vert o\vert} B'$, then $A = B$ and $\complement A = B'$.
**Lean:** `lemme_p82` in `Grothendieck/Order/Folder156_9Spatios.lean`. Status: *proved*.

**9.13 — Corollaire 1 (pp. 83–86).** For a part $E'$ of a disposition $E$, with the induced
disposition, five equivalent forms of « $E'$ is dense in $E$ »: (i) $\sigma_E(E')$ is dense for
the supremum in $\Sigma_E$; (ii) $S \mapsto S \cap E'$ maps $\Sigma_E$ into $\Sigma_{E'}$,
injectively; (iii) $\psi : S' \mapsto \mathrm{supp}^\circ_E S'$ is surjective; (iv) each
$\sigma(x)$ is the supremum of the $\sigma(x')$, $x' \in E'$, below it; (v) if all $x', y' \in
E'$ under $x$, $y$ (for $\sigma$) are disjoint, then $x \mathbin{\vert o\vert} y$. Then $S \mapsto S
\cap E'$ and $\psi$ are inverse isomorphisms of spatios.
**Lean:** `cor1_p83`, `cor1_p83_iso`, `cor1_p83_surjection_false` in `Grothendieck/Order/Folder156_9Transposes.lean`. Status:
*proved*. (ii) is unfinished on the page; it is formalised in the form the proof uses. Read with
the word « surjection » that Book V keeps (onto $\mathfrak{P}(E')$), (ii) is not equivalent to
(i) (`cor1_p83_surjection_false`, two points with nothing disjoint). His route: (i) ⇔ (iv) by
transitivity of density, (i) ⇒ (v) by the Sup argument of p. 84, (v) ⇒ (iv) through the Lemme
of p. 85 (`lemme_p85`), (ii) ⇔ (i) by Corollaire 2 (`cor2_p86`), (i) ⇒ (iii) and the
isomorphisms by Proposition 2 (`prop2Iso`).

**9.14 — Lemme (p. 85).** For a part $E$ of a spatios, dense for the supremum, and
$\xi \ge \sup S'$: $\xi = \sup S'$ iff every $\eta \in E$ disjoint from $S'$ is disjoint from
$\xi$.
**Lean:** `lemme_p85` in `Grothendieck/Order/Folder156_9Spatios.lean`. Status: *proved*.

**9.15 — Corollaire 2 (p. 86).** Under a), condition b) of Proposition 2 is equivalent to b′):
$\beta : S \mapsto \{x \mid \alpha(x) \le S\}$ maps $\Sigma$ into $\Sigma_E$ and is injective.
**Lean:** `cor2_p86` in `Grothendieck/Order/Folder156_9Spatios.lean`. Status: *proved*. b′) ⇒ b)
uses neither a) nor the first half of b′).

**9.16 — Corollaire 5 (p. 87).** Given a preorder $\le$ on $E$ and a part $E'$ such that
$x \mathbin{\vert o\vert} y$ as soon as the elements of $E'$ below $x$ are disjoint from those
below $y$, the spatios $\Sigma_E$ and $\Sigma_{E'}$ are isomorphic (by $S \mapsto S \cap E'$ and
$\psi$).
**Lean:** `Cor5Page`, `cor5_page_false`, `cor5_p87` in `Grothendieck/Order/Folder156_9Transposes.lean`. Status: *proved*.
« Disposition préordonnée » is defined nowhere; his one-line proof (the density hypothesis is
« plus forte a priori » than (v)) assumes the link $x' \le x \Rightarrow \sigma(x') \le \sigma(x)$
between the preorder and the disjunction, which `cor5_p87` takes. For an arbitrary preorder,
ignoring the disjunction, it fails (`cor5_page_false`): on two points with nothing disjoint, the
preorder where everything is below everything and $E' = \{1\}$, the hypothesis holds and $S
\mapsto S \cap E'$ is not injective. `Cor5Page` states the page's conclusion through its weakest
part, that injectivity. Corrected (`cor5_p87`): when the preorder is finer than the canonical
order ($x' \le x$ implies $\sigma(x') \le \sigma(x)$), the reading's hypothesis, the
isomorphism holds. His route: criterion (v) of Corollaire 1.

**9.17 — Proposition 3 (p. 89).** For $\alpha : E \to \mathfrak{P}(E')$ and $\beta : E' \to
\mathfrak{P}(E)$, equivalent: (i) $x \mathbin{\vert o\vert} \beta(x') \iff \alpha(x)
\mathbin{\vert o\vert} x'$ (they are transposes); (ii) the same for parts, with $\bar\alpha$,
$\bar\beta$; (iii) a) the same for supports, with $\alpha_*$, $\beta_*$, and b) $\alpha_*$ and
$\beta_*$ do not see the difference between a part and its support.
**Lean:** `Transposes`, `prop3` in `Grothendieck/Order/Folder156_9Transposes.lean`. Status: *proved*. (iii) is a) and b) together,
as on the page. The second relation of b) is written on the page with $\mathrm{supp}^\circ_E$ and
$\bar\beta B$; it is read with $\mathrm{supp}^\circ_{E'}$ and $\bar\beta A'$ (divergence 11). His
route: (i) ⇔ (ii) pointwise; (ii) ⇒ (iii) a) because disjointness does not change under taking
supports; (iii) ⇒ (ii) through the relations (∗∗) of (iii) b), as on p. 91; (ii) ⇒ (iii) b) is
the Corollaire 9.18.

**9.18 — Corollaire (pp. 90–93).** For transposes, $\bar\alpha(A)$ and
$\bar\alpha(\mathrm{supp}^\circ A)$ have the same support, and likewise for $\beta$; for $A =
\{x\}$, $\alpha_*(\sigma x) = \mathrm{supp}^\circ(\alpha x)$. For every $\alpha$, $\alpha_*(S)$ is
the supremum of the $\mathrm{supp}^\circ(\alpha x)$, $x \in S$. The transpose is unique up to
supports.
**Lean:** `cor_p91`, `cor_p91_sigma`, `alphaStar_eq_iSup`, `transpose_unique` in `Grothendieck/Order/Folder156_9Transposes.lean`.
Status: *proved*. His route (pp. 91–92): $A' \mathbin{\vert o\vert} \bar\alpha(A)$ iff
$\bar\beta(A') \mathbin{\vert o\vert} A$ iff $\bar\beta(A') \mathbin{\vert o\vert}
\mathrm{supp}^\circ A$ iff $A' \mathbin{\vert o\vert} \bar\alpha(\mathrm{supp}^\circ A)$, so the
orthogonals agree; uniqueness because $\mathrm{supp}^\circ \beta(x')$ is determined by the $x$
disjoint from it (p. 93).

**9.19 — Proposition 4 (pp. 94–96).** For $\alpha : E \to \mathfrak{P}(E')$, equivalent: (i)
$\alpha$ has a transpose; (ii) $\alpha_*(\mathrm{supp}^\circ A) = \mathrm{supp}^\circ(\bar\alpha
A)$ for every part $A$; (iii) $\{x \mid \alpha(x) \subset S'\}$ is a support for every support
$S'$; (iv) $\gamma(x') = \{x \mid \alpha(x) \mathbin{\vert o\vert} x'\}$ is a support for every
$x'$; (v) $\alpha_*$ commutes with arbitrary suprema and $\alpha_*(\sigma x) =
\mathrm{supp}^\circ(\alpha x)$.
**Lean:** `alphaStar`, `gammaP`, `prop4` in `Grothendieck/Order/Folder156_9Transposes.lean`. Status: *proved*. The numbering is the
page's final one ((v) was first (ii)). His chain (i) ⇒ (ii) ⇒ (iii) ⇒ (iv) ⇒ (i), with the
transpose $\beta(x') = \complement\gamma(x')$ (p. 95); (ii) ⇔ (v) by $\mathrm{supp}^\circ A =
\sup_{x \in A} \sigma_E(x)$, as on pp. 95–96.

*Scholie (pp. 96–98, not in the count).*

*Unlabelled, pp. 104–105 (not in the count).* For sets: a map $\alpha_* : \mathfrak{P}(E) \to
\mathfrak{P}(E')$ commuting with arbitrary unions has a graph $E \xleftarrow{f} \Gamma
\xrightarrow{f'} E'$ with $\alpha_*(A) = f'(f^{-1}A)$, and a transpose $\beta_*(S') =
f(f'^{-1}S')$. A): $\alpha_*$ respects disjointness iff it commutes with $S \cap T$, iff with
non-empty intersections, iff with differences (or only those with $T \subset S$), iff $f'$ is
injective. B): $\alpha_*(E) = E'$ iff $\beta_*$ kills no non-empty part iff $f'$ is surjective.
**Lean:** `CommSup`, `Graph`, `apply_eq_graph`, `betaStarSet_transpose`, `A_p104`, `B_p105` in
`Grothendieck/Order/Folder156_9Transposes.lean`. The page gives no proofs; ours are direct (A through the injectivity of $f'$, B
through its surjectivity).

**9.20 — Corollaire 1 (pp. 104–105).** For such an $\alpha_*$, equivalent: it respects
disjointness and $\alpha_*(E) = E'$; it commutes with $S \cap T$ and $\alpha_*(E) = E'$; with
finite intersections; with arbitrary intersections; with $\complement$, i.e. $f' : \Gamma \to
E'$ is bijective; $\alpha$ is a comorphism, $\alpha_*(A) = g^{-1}(A)$ for a map $g : E' \to E$,
namely $g = f \circ f'^{-1}$.
**Lean:** `cor1_p104`, `cor1_p104_g` in `Grothendieck/Order/Folder156_9Transposes.lean`. Status: *proved*. Both revised
transcriptions read $f' : \Gamma \xrightarrow{\sim} E'$ and $g = f f'^{-1}$, which is the correct
form; the misplacement of $f$ and $f'$ that the reading records is not on the page (divergence
5). Direct proof; the page gives none.

**9.21 — Corollaire 2 (p. 105).** Equivalent: $\alpha_*$ respects disjointness faithfully ($S
\cap T = \emptyset$ iff $\alpha_* S \cap \alpha_* T = \emptyset$); it respects disjointness and
kills no non-empty part; $f$ is surjective and $f'$ injective (a comorphism along a surjection
followed by an injective morphism).
**Lean:** `cor2_p105` in `Grothendieck/Order/Folder156_9Transposes.lean`. Status: *proved*. Direct, using A), B) and the
surjectivity of $f$.

**9.22 — Corollaire 3 (p. 105).** Equivalent: $\alpha_*$ commutes with $\complement$ and kills no
non-empty part; it respects disjointness faithfully and $\alpha_*(E) = E'$; $\alpha_*(A) =
g^{-1}(A)$ for a surjection $g : E' \to E$.
**Lean:** `cor3_p105` in `Grothendieck/Order/Folder156_9Transposes.lean`. Status: *proved*. Direct.

*Unlabelled, p. 107 (not in the count).* The question of p. 107: if a transpose pair both commute
with $\complement$, are they inverse isomorphisms? Yes, with neither suprema nor any Boolean
hypothesis.
**Lean:** `transpose_inverse` in `Grothendieck/Order/Folder156_9.lean`.

**9.23 — Lemme 1 (p. 108).** For $b \le c$ in a lattice with an antitone $\complement$, some $b^*$
disjoint from $b$ has $b \vee b^* = c$ iff $b \vee (\complement b \wedge c) = c$, and
$\complement b \wedge c$ is the largest such $b^*$.
**Lean:** `lemme1`, `lemme1_max` in `Grothendieck/Order/Folder156_9.lean`. Status: *proved*.

**9.24 — Lemme 2 (p. 108).** For $b \le c$, four forms of « $b$, $c$ generate a Boolean
subalgebra »: (i) that; (ii) a finite one of cardinal $2^n$, $n \in \{1, 2, 3\}$; (iii) $(b, c)$
and $(\complement c, \complement b)$ satisfy Lemme 1; (iv) $\alpha = b$, $\beta = c \wedge
\complement b$, $\gamma = \complement c$ satisfy relations.
**Lean:** `lemme2`, `Lemme2iv`, `Lemme2ivPage`, `lemme2_iv_page_iff`, `lemme2_iv_page_false`,
`Lemme2ivVariant`, `lemme2_iv_variant_iff`, `lemme2_ii_unit` in
`Grothendieck/Order/Folder156_9Spatios.lean`. Status: *corrected*. (iv) is formalised as the
relations $\complement(\alpha \vee \beta) = \gamma$, $\complement(\beta \vee \gamma) = \alpha$,
$\complement(\gamma \vee \alpha) = \beta$, and the four conditions are equivalent in a
non-trivial spatios. The last line of (iv) as our transcription reads it
($\complement\alpha \wedge (\gamma \vee \alpha) = \gamma$, $\complement\beta \wedge (\gamma \vee
\alpha) = \alpha$) holds iff Lemme 1 holds and $c = 1$, so it is refuted as a form of (i) with
$b = c = 0$. The second transcription's reading ($\complement\gamma$ for $\complement\beta$) is
equivalent to (iii). (ii) needs $\Sigma$ non-trivial: in the one-element spatios $n = 0$. The NB
on $n$ is not formalised.

**9.25 — Corollaire (pp. 108–110).** For a spatios, four forms of orthomodularity: every
$b \le c$ satisfies Lemme 1; every $b \le c$ generates a Boolean subalgebra; any two disjoint
elements do; any finite family of pairwise disjoint elements does.
**Lean:** `corollaire_p108`, `boolean_of_orthomodular` in
`Grothendieck/Order/Folder156_9Spatios.lean`. Status: *proved*. The cardinals in parentheses in
(iii) are not formalised.

**9.31 — Corollaire 2 (p. 110).** Under Corollaire 1 (iii) (orthomodularity): for $\alpha$,
$\beta \neq 0$ disjoint with $\alpha \vee \beta \neq 1$, $\alpha$, $\beta$, $\gamma = \complement(\alpha
\vee \beta)$ form a « base » of the Boolean algebra generated by $\alpha$, $\beta$; under the
conditions of Lemme 2, with $0 < b < c < 1$, $\alpha = b$, $\beta = c \wedge \complement b$,
$\gamma = \complement c$ form a base of the algebra generated by $b$, $c$.
**Lean:** `cor2_p110`, `cor2_p110_card`, `cor2_p110_lemme2`, `sup_inf_cpl_eq` in `Grothendieck/Order/Folder156_9Answers.lean`.
Status: *proved*. « Base »: the Sups of the subfamilies of $(\alpha, \beta, \gamma)$ are closed
under $\complement$ and are exactly the generated elements; with $\alpha, \beta \neq 0$, $\alpha
\vee \beta \neq 1$ there are $2^3$ of them. The page gives no proof; ours: $(\alpha \vee \beta)
\wedge \complement \alpha = \beta$ by the orthomodular law, then the computation of Lemme 2.

**9.26 — Question (p. 110).** Is every spatios orthomodular? Every finite one? If orthomodular,
is it Boolean? Is it, under the analogue of Corollaire 1 (iiii) for arbitrary families of
mutually disjoint elements? And what happens for an ordered set $L$ with $x \mathbin{\vert
o\vert} y$ iff $x < y$ or $y < x$ (« Il faudrait absolument … »)?
**Lean:** `o6_not_orthomodular`, `o6_supports`, `mo2_orthomodular`, `mo2_not_distrib`,
`mo2_supports` in `Grothendieck/Order/Folder156_9.lean`; `fenceLe`, `fenceLe_order`,
`o6_iff_fence` in `Grothendieck/Order/Folder156_9Answers.lean`. Status: *refuted*. All answers are no. He doubts the first two
(« J'en doute fort ! », « J'en doute également »), and the margin of the second, in both
transcriptions, claims a finite counterexample with card $\Sigma = 10$ (« Non, contre-exemple
avec card Σ = 10 »), which is not reconstructed; ours has 6 elements: the hexagon of the
four-point path is a finite spatios that is not orthomodular. The spatios $MO_2$ of the
disposition $0 \perp 1$, $2 \perp 3$ is orthomodular and not distributive; being finite, it also
answers the fourth question (arbitrary families of mutually disjoint elements reduce to finite
ones, which generate Boolean subalgebras by 9.25), checked by hand. The last request is answered
by $O_6$ itself: its disposition is exactly the comparability relation of the four-element fence
$0 < 1 > 2 < 3$ (`o6_iff_fence`), so for ordered sets too the spatios need not be orthomodular.

**9.27 — Lemme 1 (pp. 114–115).** Let $(e_i)$ be mutually disjoint elements of a spatios with
supremum $1$. They lie in a sub-spatios that is a Boolean algebra (they are commensurable) iff
$J \mapsto e_J$ commutes with $\complement$: $\complement e_J = e_{I \smallsetminus J}$. The image
of $J \mapsto e_J$ is then the smallest such sub-spatios. NB: for non-zero $e_i$, $J = \{i \mid e_i
\le e_J\}$.
**Lean:** `IsBoolSub`, `Commensurable`, `eJ`, `lemme1_p114`, `lemme1_p114_min`, `lemme1_p114_nb`
in `Grothendieck/Order/Folder156_9Transposes.lean`. Status: *proved*. The page's « non nuls » is used only for the NB. « Boolean »
is formalised as distributive, as elsewhere in the chapter. The page states and does not prove;
ours: in a distributive sub-spatios $e_{I \smallsetminus J}$ is a complement of $e_J$, hence
$\complement e_J$; conversely the image of $J \mapsto e_J$ is stable under suprema, $\complement$,
infima, and distributive ($e_J \wedge e_K = e_{J \cap K}$).

**9.28 — Corollaire 1 (p. 115).** For mutually disjoint $e_i$ with $e = \sup e_i$ possibly $\neq
1$, the family completed by $e_0 = \complement e$ is commensurable iff $\complement e_{I'} =
e_{I''} \vee e_0$ for every partition $I = I' \sqcup I''$, iff $e_{I'} = e \wedge \complement
e_{I''}$. *Admissible* parts are those satisfying this.
**Lean:** `famExt`, `cor1_p115`, `Admissible`, `admissible_iff` in `Grothendieck/Order/Folder156_9Transposes.lean`. Status:
*proved*. Lemme 1 for the completed family, splitting $J \subset I \sqcup \{0\}$ by $0 \in J$. The
cardinals and the isomorphism with $\mathfrak{P}(I \sqcup \{0\})$ are not formalised.

**9.29 — Lemme 2 (pp. 117–118).** For discrete spatial figures $B \ll A$ (non-zero mutually
disjoint elements, each $b$ under some $a$), with $a' = \sup\{b \in B \mid b \le a\}$ and $a'' =
a \wedge \complement a'$: $A \cup B$ is commensurable iff a) $a = a' \vee a''$ for every $a \in A$
and b) $\hat B = B \cup \{a'' \neq 0\}$ is admissible. The Boolean algebra generated by $\hat B$
is then the smallest one containing $A \cup B$.
**Lean:** `IsDiscrete`, `FigLE`, `restP`, `restPP`, `bHat`, `lemme2_p118`, `lemme2_p118_min` in
`Grothendieck/Order/Folder156_9Transposes.lean`. Status: *proved*. The page says the generated algebra is isomorphic to
$\mathfrak{P}(\hat B)$; it is $\mathfrak{P}(\hat B \sqcup \{e_0\})$ when $\sup A \neq 1$
(divergence 13); cardinals and isomorphisms are not formalised. The page has no proof; ours:
(i) ⇒ (ii) by distributivity for a) and Lemme 1 in the given sub-spatios for b); (ii) ⇒ (i)
because the algebra of $\hat B \cup \{e_0\}$ contains $B$ and $a = a' \vee a''$; minimality by
Lemme 1.

**9.30 — Lemme 3 (pp. 120–121).** For a flag $A_0 \ll A_1 \ll \dots \ll A_n$ of discrete spatial
figures, let $A''_0 = A_0$ and $A''_i$ the non-zero $a''_i$ for $A_{i-1} \ll A_i$. Then $A =
\bigcup A''_i$ is a discrete spatial figure, and the flag ($\bigcup A_i$) is commensurable iff
$A$ is.
**Lean:** `IsFlag`, `flagUnion`, `restSet`, `flagRest`, `lemme3_discrete`, `lemme3_forward`,
`Lemme3Page`, `lemme3_page_false`, `lemme3_corrected` in `Grothendieck/Order/Folder156_9Transposes.lean`. Status: *corrected*. The
discreteness of $A$ (`lemme3_discrete`, a sentence only Book V has) and the « il faut » direction
(`lemme3_forward`) hold. The « il suffit » direction is false (`lemme3_page_false`): in the
hexagon $O_6$, the flag $\{1\} \ll \{1, 3\}$ has $a'' = 0$, so $A = \{\{1\}\}$ is commensurable,
yet $\{1\}$ and $\{1, 3\}$ generate no Boolean subalgebra (Lemme 2 of p. 108). Corrected
(`lemme3_corrected`): it holds when condition a) of Lemme 2, $a_i = a'_i \vee a''_i$, holds at
each step, by induction on $i$. The page gives no proof (p. 121 is partly illegible).

## 4. Status table

| No. | Page | Label | Axioms | Lean | Status | Notes |
|---|---|---|---|---|---|---|
| 9.1 | 5 | Proposition | `𝒜(L)` | `Strates.prop_p5` | proved | His proof. |
| 9.2 | 5 | Corollaire | `𝒜(L)` | `Strates.cor_p5`, `Strates.incid_iff_dis_false` | proved | This is At 3. The converse of the last line is false. |
| 9.3 | 6 | Proposition | `𝒜(L)` | `Strates.prop_p6`, `Strates.tilde_inter_tilde` | proved | 156-8's `compat_iff`. |
| 9.4 | 6 | Corollaire | `𝒜(L)` | `Strates.cor_p6` | proved | « finie » not needed. |
| 9.5 | 11 | Lemme | `𝒜̂(L)` | `Strates.lemme_p11`, `Strates.lemme_p11_page_false` | proved | All cases. With `X ≤ a` on p. 9 (ours) it is false; read `X < a` (Book V). |
| 9.6 | 15 | Théorème | `𝒜̂(L)` | `Strates.theoreme_p15` | proved | The reading's proof. |
| 9.7 | 15 | Corollaire 1 | `𝒜̂(L)` | `Strates.cor1_page_false`, `Strates.cor1_p15` | corrected | False « sous la condition H_L » (`L` a point); true with `F* ≠ ∅`. |
| 9.8 | 49 (43–48) | Proposition | Atspat, At 4 | `prop49`, `prop49_page_false`, `ringLE_antisymm_iff`, `atspat2_page_false` | corrected | With Atspat 1–3 alone false; with At 4 (« à imposer d'avance ») proved, the structure unique, `≪` = condition (R). Atspat 2 with non-strict `⊴`, as we read it, is inconsistent. |
| 9.9 | 71 | Lemme 1 | disposition | `lemme_p71`, `lemme_p71_injective`, `P71Bijection`, `lemme_p71_not_bijective` | corrected | The bijection of the page is refuted (`σ_E` need not be injective); the formula and the injection are proved. |
| 9.10 | 79 | Proposition 1 | spatios | `prop1`, `prop1Iso` | proved | Order isomorphism commuting with `∁`, inverse `Sup`. `Σ_E` of p. 78 is `Disposition.instSpatios`. |
| 9.11 | 80–83 | Proposition 2 | disposition, spatios | `prop2`, `prop2_unique`, `prop2Iso` | proved | The page writes `σ` for `α` in the diagram and in a); `β ∘ α̃ = id` shown directly. |
| 9.12 | 82 | Lemme | spatios | `lemme_p82` | proved |  |
| 9.13 | 83–86 | Corollaire 1 | disposition | `cor1_p83`, `cor1_p83_iso`, `cor1_p83_surjection_false` | proved | (ii), unfinished on the page, in the form the proof uses. With « surjection » (Book V) it is not equivalent. |
| 9.14 | 85 | Lemme | spatios | `lemme_p85` | proved |  |
| 9.15 | 86 | Corollaire 2 | spatios | `cor2_p86` | proved | b′) ⇒ b) uses neither a) nor `β(Σ) ⊂ Σ_E`. |
| 9.16 | 87 | Corollaire 5 | disposition, preorder | `Cor5Page`, `cor5_page_false`, `cor5_p87` | proved | « Disposition préordonnée » undefined; made precise (preorder finer than the canonical order), the link his proof assumes. Ignoring the disjunction it fails. |
| 9.17 | 89 | Proposition 3 | disposition | `Transposes`, `prop3` | proved | The second relation of (iii) b) read with `supp°_E'` and `β̄ A'`. |
| 9.18 | 90–93 | Corollaire | transposes | `cor_p91`, `cor_p91_sigma`, `alphaStar_eq_iSup`, `transpose_unique` | proved |  |
| 9.19 | 94–96 | Proposition 4 | disposition | `alphaStar`, `gammaP`, `prop4` | proved | The page's final numbering ((v) was first (ii)). |
| 9.20 | 104–105 | Corollaire 1 | sets, A) and B) p. 104 | `cor1_p104`, `cor1_p104_g` | proved | A) and B): `A_p104`, `B_p105`. Both revised transcriptions read `f′ : Γ ≃ E′`, `g = f f′⁻¹`, the correct form. |
| 9.21 | 105 | Corollaire 2 | sets, A) and B) | `cor2_p105` | proved |  |
| 9.22 | 105 | Corollaire 3 | sets, A) and B) | `cor3_p105` | proved |  |
| 9.23 | 108 | Lemme 1 | lattice, antitone `∁` | `lemme1`, `lemme1_max` | proved |  |
| 9.24 | 108 | Lemme 2 | spatios | `lemme2`, `Lemme2ivPage`, `lemme2_iv_page_iff`, `lemme2_iv_page_false`, `lemme2_iv_variant_iff`, `lemme2_ii_unit` | corrected | The last line of (iv) as we read it forces `c = 1`: refuted. The second transcription's reading is equivalent to (iii). (ii) needs `Σ ≠ 0`. The NB on `n` is not formalised. |
| 9.25 | 108–110 | Corollaire | spatios | `corollaire_p108` | proved | The cardinals in parentheses in (iii) are not formalised. |
| 9.31 | 110 | Corollaire 2 | spatios, orthomodular | `cor2_p110`, `cor2_p110_card`, `cor2_p110_lemme2` | proved | « Base »: partial Sups closed under `∁`, equal to the generated elements. |
| 9.26 | 110 | Question | spatios | `o6_not_orthomodular`, `mo2_orthomodular`, `mo2_not_distrib`, `o6_iff_fence` | refuted | All answers no. His margin claims a counterexample of card 10; ours has 6. `O6` is the fence `0 < 1 > 2 < 3` he asks about. |
| 9.27 | 114–115 | Lemme 1 | spatios | `lemme1_p114`, `lemme1_p114_min`, `lemme1_p114_nb` | proved | « non nuls » used only for the NB. |
| 9.28 | 115 | Corollaire 1 | spatios | `cor1_p115`, `admissible_iff` | proved | Cardinals not formalised. |
| 9.29 | 117–118 | Lemme 2 | spatios | `lemme2_p118`, `lemme2_p118_min` | proved | The generated algebra is `𝔓(B̂ ⊔ {e₀})`, not `𝔓(B̂)`, when `Sup A ≠ 1`; not formalised. |
| 9.30 | 120–121 | Lemme 3 | spatios | `lemme3_discrete`, `lemme3_forward`, `lemme3_page_false`, `lemme3_corrected` | corrected | « Il suffit » false in `O6`; holds with condition a) of Lemme 2 at each step. |

Row 9.31 was added after the review of 20 December; it is numbered after the existing rows and
placed at its page. The Questions of p. 2 and pp. 99–100 are not statements and stay out of the
count, left open; the Question of p. 107 is the unlabelled item above, the Question of p. 110 is
9.26.

## 5. Divergences and doubts

1. **False** (9.9, p. 71). The announced bijection is only an injection
   (`lemme_p71_not_bijective`).
2. **False** (9.24, p. 108). The last line of (iv), as our transcription reads it, forces $c = 1$
   (`lemme2_iv_page_iff`, `lemme2_iv_page_false`); with the second transcription's
   $\complement\gamma$ it is right (`lemme2_iv_variant_iff`).
3. **False** (9.24 (ii), p. 108). In the one-element spatios $n = 0$, outside $\{1, 2, 3\}$
   (`lemme2_ii_unit`); the statement needs $\Sigma$ non-trivial.
4. **Misprint** (9.11, pp. 80–83). $\sigma$ written for $\alpha$ in the diagram and in a), in both
   transcriptions. Checked by hand.
5. **Misprint** (9.20, p. 105), in our modernised reading, not on the page. The reading and the
   first version of this register say the page misplaces $f$ and $f'$. Both revised
   transcriptions read $f' : \Gamma \xrightarrow{\sim} E'$ and $g = f f'^{-1}$, the correct form
   (`cor1_p104`, `cor1_p104_g`). Checked by hand on the transcriptions.
6. **False** (9.26, p. 110, as a hope). Spatios need not be orthomodular, even finite ones
   (`o6_not_orthomodular`), and orthomodular ones need not be Boolean (`mo2_not_distrib`). The
   author doubted the first two himself and claims in the margin a counterexample of cardinal
   10 (not reconstructed; ours has 6). $O_6$ is the comparability disposition of the fence
   $0 < 1 > 2 < 3$ (`o6_iff_fence`), the case the page asks for.
7. **Gap** (9.13, pp. 83–86). Condition (ii) is unfinished on the page; it is formalised in the
   form the proof uses (`cor1_p83`). With « surjection », which Book V keeps, it is not
   equivalent (`cor1_p83_surjection_false`).
8. **Misprint** (9.8, p. 49). Atspat 2 with the non-strict $X \trianglelefteq Y$, as our
   transcription reads it, contradicts the antireflexivity of Atspat 1 (`atspat2_page_false`);
   Book V's strict $X \triangleleft Y$ is formalised.
9. **False** (9.8, p. 49). « Avec les seuls axiomes » Atspat 1–3 the equivalence fails
   (`prop49_page_false`); with At 4, which pp. 46, 48 say must be imposed, it holds
   (`prop49`).
10. **Gap** (9.16, p. 87). « Disposition préordonnée » is undefined; made precise as a preorder
    finer than the canonical order, the link his proof assumes, the Corollaire holds
    (`cor5_p87`). `cor5_page_false` shows the link cannot be dropped.
11. **Misprint** (9.17, p. 89). The second relation of (iii) b) is written with
    $\mathrm{supp}^\circ_E$ and $\bar\beta B$; read with $\mathrm{supp}^\circ_{E'}$ and $\bar\beta
    A'$ (`prop3`). Checked by hand.
12. **False** (9.30, p. 120). The « il suffit » direction of Lemme 3 fails in the hexagon
    (`lemme3_page_false`); it holds with condition a) of Lemme 2 at each step
    (`lemme3_corrected`).
13. **False** (9.29, p. 118), a side claim. The generated algebra is isomorphic to
    $\mathfrak{P}(\hat B \sqcup \{e_0\})$, not $\mathfrak{P}(\hat B)$, when $\sup A \neq 1$
    (Corollaire 1 of p. 115). Checked by hand; not formalised.
14. **False** (9.7, p. 15). « Sous la condition $H_L$ » is not enough: a one-point $L$ satisfies H
    and $F = \{L\}$ fails (`Strates.cor1_page_false`); the needed hypothesis is $F^* \neq
    \emptyset$ (`Strates.cor1_p15`).
15. **Misprint** (p. 9, used by 9.5). $X \mathring{\ll} I_{<a}$ is read $X \le a$ in our
    transcription and $X < a$ in Book V; with $\le$ the Lemme of p. 11 is false
    (`Strates.lemme_p11_page_false`). The order of p. 10, written $\le$, is read « $=$ or $<$ ».
16. **False** (9.2, p. 5, as Book V reads it). The two-way arrow « $X \triangleleft Y
    \Leftrightarrow X \mathbin{\vert o\vert} Y$ » is false (`Strates.incid_iff_dis_false`); the
    implication holds.
17. **Gap** (9.6, p. 15). No proof on the page; the reading's proof works (`Strates.theoreme_p15`).
18. **Gap** (9.31, p. 110). Corollaire 2 is stated without proof; it holds under Corollaire 1
    (iii) (`cor2_p110`).

## References

- G. Kalmbach, *Orthomodular Lattices*, Academic Press, 1983: orthomodularity, the hexagon $O_6$
  as the standard non-orthomodular ortholattice, $MO_2$.
- D. J. Foulis and C. H. Randall, « Operational statistics I. Basic concepts », *J. Math. Phys.*
  13 (1972), 1667–1675: orthogonality spaces (a symmetric, irreflexive relation) and their
  complete ortholattices of closed sets, which are the dispositions and spatios of this chapter.
