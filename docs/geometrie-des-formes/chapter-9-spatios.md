# Chapter IX — Dispositions and spatios (folder 156-9)

*[Ateliers]*, chapters IX and IX bis, handwritten notes of 5–15 July 1986, folder 156-9
(139 pages). Lean: `Grothendieck/Order/Folder156_9Spatios.lean` (pp. 71–110),
`Grothendieck/Order/Folder156_9.lean` (pp. 107–110).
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

## 3. Results, in the order of the pages

**9.1 — Proposition (p. 5).** In $\mathcal{A}(L)$, if $X < Y$, $X' \ll X$ and $Y' \ll Y$ then
$X' < Y'$ or $X' = \mathrm{ex}\,X = Y' = \mathrm{or}\,Y$.
**Lean:** none. Status: *ready*.

**9.2 — Corollaire (p. 5).** With $\mathring{\ll}$, $X' < Y'$.
**Lean:** none. Status: *ready*. This is At 3.

**9.3 — Proposition (p. 6).** Strates are compatible iff equal or interiorly disjoint.
**Lean:** none. Status: *ready*.

**9.4 — Corollaire (p. 6).** The préfigures of $\mathcal{A}(L)$ are its finite chains.
**Lean:** none. Status: *ready*.

**9.5 — Lemme (p. 11).** For $X \in \hat{\mathcal{A}}(L)$, $X \mathbin{\vert\circ\vert} Y$ is tested
on the finite strates interior to $X$.
**Lean:** none. Status: *ready*. Proof given for $I_{<a}$; the other cases are to be checked.

**9.6 — Théorème (p. 15).** $\mathrm{cosupp}^\circ F = \mathrm{cosupp}^\circ(\mathrm{Omb}^\circ F)
= \mathrm{Omb}^\circ(F^*)$.
**Lean:** none. Status: *ready*.

**9.7 — Corollaire 1 (p. 15).** If $F^* \neq \emptyset$, $\mathrm{supp}^\circ F =
\mathrm{Omb}^\circ(F^{**})$.
**Lean:** none. Status: *ready*.

**9.8 — Proposition (p. 49).** A spatial atelier is the same as $(\mathcal{A}, \trianglelefteq,
\mathbin{\vert\circ\vert})$ with Atspat 1–3.
**Lean:** none. Status: *ready*. Left out by #208: it needs the atelier axioms.

*Scholie (p. 59, not in the count).*

**9.9 — Lemme (p. 71).** A map $\alpha_* : \Sigma_E \to \Sigma_{E'}$ commuting with arbitrary
suprema is $\alpha_*(S) = \sup_{x \in S} \alpha_*(\sigma_E x)$, hence determined by $\alpha_* \circ
\sigma_E$; beside the lemma the page announces a bijection between such maps and all maps
$E \to \Sigma_{E'}$.
**Lean:** `lemme_p71`, `lemme_p71_injective`, `P71Bijection`, `lemme_p71_not_bijective`,
`Disposition.iSup_sigma` in `Grothendieck/Order/Folder156_9Spatios.lean`. Status: *corrected*.
The formula and the injection are proved, as on the page. The bijection (`P71Bijection`) is
false: on two points with nothing disjoint, $\sigma_E$ is constant, so a non-constant map into
the trivial disposition on two points comes from no $\alpha_*$.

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

**9.13 — Corollaire 1 (pp. 83–86).** Five forms of « $E'$ is dense in $E$ ».
**Lean:** none. Status: *ready*. Left out by #208; its condition (ii) is unfinished on the page.

**9.14 — Lemme (p. 85).** For a part $E$ of a spatios, dense for the supremum, and
$\xi \ge \sup S'$: $\xi = \sup S'$ iff every $\eta \in E$ disjoint from $S'$ is disjoint from
$\xi$.
**Lean:** `lemme_p85` in `Grothendieck/Order/Folder156_9Spatios.lean`. Status: *proved*.

**9.15 — Corollaire 2 (p. 86).** Under a), condition b) of Proposition 2 is equivalent to b′):
$\beta : S \mapsto \{x \mid \alpha(x) \le S\}$ maps $\Sigma$ into $\Sigma_E$ and is injective.
**Lean:** `cor2_p86` in `Grothendieck/Order/Folder156_9Spatios.lean`. Status: *proved*. b′) ⇒ b)
uses neither a) nor the first half of b′).

**9.16 — Corollaire 5 (p. 87).** Density tested with a finer order gives $\Sigma_E \simeq
\Sigma_{E'}$.
**Lean:** none. Status: *ready*. Links to p. 11.

**9.17 — Proposition 3 (p. 89).** Three forms of « $\alpha$ and $\beta$ are transposes ».
**Lean:** none. Status: *ready*.

**9.18 — Corollaire (p. 91).** $\mathrm{supp}^\circ(\bar\alpha A) =
\mathrm{supp}^\circ(\bar\alpha(\mathrm{supp}^\circ A))$.
**Lean:** none. Status: *ready*.

**9.19 — Proposition 4 (p. 94).** Five forms of « $\alpha$ has a transpose ».
**Lean:** none. Status: *ready*.

*Scholie (pp. 96–98, not in the count).*

**9.20 — Corollaire 1 (p. 104).** Commuting with $\complement$ characterises the comorphisms
$A \mapsto g^{-1}(A)$.
**Lean:** none. Status: *ready*. The page misplaces $f$ and $f'$; corrected in the reading.
Formalise A) and B) of p. 104 first.

**9.21 — Corollaire 2 (p. 104).** Faithful respect of disjointness.
**Lean:** none. Status: *ready*.

**9.22 — Corollaire 3 (p. 104).** Comorphisms along a surjection.
**Lean:** none. Status: *ready*.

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

**9.26 — Question (p. 110).** Is every spatios orthomodular? Every finite one? If orthomodular,
is it Boolean?
**Lean:** `o6_not_orthomodular`, `o6_supports`, `mo2_orthomodular`, `mo2_not_distrib`,
`mo2_supports` in `Grothendieck/Order/Folder156_9.lean`. Status: *refuted*. All three answers are
no, as he suspected for the first two: the six-element hexagon of the four-point path is a
finite spatios that is not orthomodular; the spatios of the disposition $0 \perp 1$, $2 \perp 3$
is orthomodular and not distributive.

**9.27 — Lemme 1 (p. 114).** When a disjoint family lies in a complete Boolean subalgebra.
**Lean:** none. Status: *ready*.

**9.28 — Corollaire 1 (p. 115).** The same when $\sup e_i \neq 1$.
**Lean:** none. Status: *ready*.

**9.29 — Lemme 2 (p. 118).** When $A \cup B$ lies in a complete Boolean subalgebra.
**Lean:** none. Status: *ready*.

**9.30 — Lemme 3 (pp. 120–121).** Commensurability of a flag of figures.
**Lean:** none. Status: *ready*.

## 4. Status table

| No. | Page | Label | Axioms | Lean | Status | Notes |
|---|---|---|---|---|---|---|
| 9.1 | 5 | Proposition | `𝒜(L)` | — | ready |  |
| 9.2 | 5 | Corollaire | `𝒜(L)` | — | ready | This is At 3. |
| 9.3 | 6 | Proposition | `𝒜(L)` | — | ready |  |
| 9.4 | 6 | Corollaire | `𝒜(L)` | — | ready |  |
| 9.5 | 11 | Lemme | `𝒜̂(L)` | — | ready | Proof given for `I_{<a}`; check the other cases. |
| 9.6 | 15 | Théorème | `𝒜̂(L)` | — | ready |  |
| 9.7 | 15 | Corollaire 1 | `𝒜̂(L)` | — | ready |  |
| 9.8 | 49 | Proposition | Atspat | — | ready | Needs the atelier axioms. |
| 9.9 | 71 | Lemme | disposition | `lemme_p71`, `lemme_p71_injective`, `P71Bijection`, `lemme_p71_not_bijective` | corrected | The bijection of the page is refuted (`σ_E` need not be injective); the formula and the injection are proved. |
| 9.10 | 79 | Proposition 1 | spatios | `prop1`, `prop1Iso` | proved | Order isomorphism commuting with `∁`, inverse `Sup`. `Σ_E` of p. 78 is `Disposition.instSpatios`. |
| 9.11 | 80–83 | Proposition 2 | disposition, spatios | `prop2`, `prop2_unique`, `prop2Iso` | proved | The page writes `σ` for `α` in the diagram and in a); `β ∘ α̃ = id` shown directly. |
| 9.12 | 82 | Lemme | spatios | `lemme_p82` | proved |  |
| 9.13 | 83–86 | Corollaire 1 | disposition | — | ready | Its condition (ii) is unfinished on the page. |
| 9.14 | 85 | Lemme | spatios | `lemme_p85` | proved |  |
| 9.15 | 86 | Corollaire 2 | spatios | `cor2_p86` | proved | b′) ⇒ b) uses neither a) nor `β(Σ) ⊂ Σ_E`. |
| 9.16 | 87 | Corollaire 5 | disposition | — | ready | Links to p. 11. |
| 9.17 | 89 | Proposition 3 | disposition | — | ready |  |
| 9.18 | 91 | Corollaire | transposes | — | ready |  |
| 9.19 | 94 | Proposition 4 | disposition | — | ready |  |
| 9.20 | 104 | Corollaire 1 | sets, A) and B) p. 104 | — | ready | The page misplaces `f` and `f′`; corrected in the reading. Formalise A) and B) first. |
| 9.21 | 104 | Corollaire 2 | sets, A) and B) | — | ready |  |
| 9.22 | 104 | Corollaire 3 | sets, A) and B) | — | ready |  |
| 9.23 | 108 | Lemme 1 | lattice, antitone `∁` | `lemme1`, `lemme1_max` | proved |  |
| 9.24 | 108 | Lemme 2 | spatios | `lemme2`, `Lemme2ivPage`, `lemme2_iv_page_iff`, `lemme2_iv_page_false`, `lemme2_iv_variant_iff`, `lemme2_ii_unit` | corrected | The last line of (iv) as we read it forces `c = 1`: refuted. The second transcription's reading is equivalent to (iii). (ii) needs `Σ ≠ 0`. The NB on `n` is not formalised. |
| 9.25 | 108–110 | Corollaire | spatios | `corollaire_p108` | proved | The cardinals in parentheses in (iii) are not formalised. |
| 9.26 | 110 | Question | spatios | `o6_not_orthomodular`, `mo2_orthomodular`, `mo2_not_distrib` | refuted | All three answers are no, as he suspected for the first two. |
| 9.27 | 114 | Lemme 1 | spatios | — | ready |  |
| 9.28 | 115 | Corollaire 1 | spatios | — | ready |  |
| 9.29 | 118 | Lemme 2 | spatios | — | ready |  |
| 9.30 | 120–121 | Lemme 3 | spatios | — | ready |  |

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
5. **Misprint** (9.20, p. 104). $f$ and $f'$ misplaced; corrected in the reading. Checked by hand.
6. **False** (9.26, p. 110, as a hope). Spatios need not be orthomodular, even finite ones
   (`o6_not_orthomodular`), and orthomodular ones need not be Boolean (`mo2_not_distrib`). The
   author doubted the first two himself.
7. **Gap** (9.13, pp. 83–86). Condition (ii) is unfinished on the page. Checked by hand.
