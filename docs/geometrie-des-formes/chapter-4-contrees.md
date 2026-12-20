# Chapter IV — Analysis situs, first mouture: contrées (folder 156-4)

*Analysis situs (première mouture)*, chapter IV, handwritten notes of 10–14 June 1986, folder
156-4 (88 pages). Lean: `Grothendieck/Order/Folder156_4.lean` (supports, pp. 65–68),
`Grothendieck/Order/Folder156_4Axioms.lean` (the axioms C of the fourth and fifth starts).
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
p. 47) and `Depart5.Contree` (fifth start). Each theorem assumes only the axioms it uses. The
topological model of pp. 1–44 is not encoded.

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
| cosupport, support, partie saturée (pp. 65–68) | polar, double polar, Galois-closed set | `cosupp`, `supp`, `IsSaturated` (`Folder156_4.lean`) |

## 3. Results, in the order of the pages

**4.1 — Proposition (pp. 5–6).** In the topological model, two forms of the compatibility of two
figures (traces of strata saturated on both sides).
**Lean:** none. Status: *ready*. The page's induction stops; the reading gives a direct argument
by density of the open strata. The topological model is not encoded.

*Scholie (p. 23, not in the count).*

**4.2 — Proposition (p. 38).** $F$ is a sub-figure of $G$ iff $F$ refines $G$ and is compatible
with it.
**Lean:** none. Status: *ready*. Short proof on the page (third start, axioms Fig 2, Cont).

*Scholie (pp. 36–37, not in the count).*

**4.3 — Proposition (p. 41).** Under Cont 6 and Cont 7, three forms of « $F'$ is a subdivision of
$F$ » for a refinement $F'$ of $F$.
**Lean:** none. Status: *ready*. Cont 7 was added to close the proof.

**4.4 — Corollaire (p. 44).** If $F'$ refines $F$, every open shadow of an element of $F'$ lies in
the open shadow of a unique element of $F$.
**Lean:** none. Status: *ready*. The author then objects with pseudo-discs; it is to be checked
that the axioms are consistent with that case.

**4.5 — Corollaire 3 (p. 48).** $G \le F$ iff $G$ is compatible with $F$ and refines it.
**Lean:** `Depart4.cor3_p48` in `Grothendieck/Order/Folder156_4Axioms.lean`. Status: *proved*.
Fourth start, by the corrected C 4, as on the page. The direction $\Rightarrow$ assumes $\Sigma$
reflexive, which the page needs for $\ll$ to be an order (its Corollaire 2) but does not state.

**4.6 — Proposition (p. 50).** For $G \le F$ and $F' \ll F$,
$G' = \{X \in F' \mid X \ll G\}$ is the largest sub-figure of $F'$ refining $G$.
**Lean:** `Depart4.prop_p50` in `Grothendieck/Order/Folder156_4Axioms.lean`. Status: *proved*.
Uses C 1, C 3, C 6; the page's argument through $F' \cap \bar G'$.

**4.7 — Corollaire (p. 51).** $G'$ is the infimum of $F'$ and $G$ for $\ll$.
**Lean:** none. Status: *gap*. The step from $\Phi \subset \bar G'$ to $\Phi \ll G'$ is not
written on the page. Not attempted in Lean.

*Unlabelled, p. 54 (not in the count).* Corollaire 1 of p. 54, « $F \mapsto \bar F$ turns
suprema into unions », fails under C 1–C 4: in the diamond $M_3$ the strata of $a \vee b$ are
$a, b, c$. It holds when the multistrates are sup-prime. The injectivity half holds under C 2.
**Lean:** `Depart5.Cor1P54`, `Depart5.not_cor1_p54`, `Depart5.cor1_p54_of_supPrime`,
`Depart5.strates_injective` in `Grothendieck/Order/Folder156_4Axioms.lean`.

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
`Grothendieck/Order/Folder156_4Axioms.lean`. Status: *refuted*. In $M_3$ the atoms $a$, $b$ are
disjoint, $a \cup b = 1$, and the sub-figure $c$ of $1$ is no $F' \cup G'$. Under sup-primeness
the page's argument should apply; not formalised.

**4.10 — Proposition (pp. 59–61).** Under C 1–C 3, with figures of finite type, $(\mathfrak{F},
\le)$ is the same as $(\mathcal{M}, \le, R)$ with $R$ reflexive, symmetric and hereditary, the
figures being the closed pairwise compatible parts.
**Lean:** none. Status: *ready*. Base of steps 4 and 8 of the plan.

**4.11 — Proposition (pp. 62–63).** $F_0 \le F$ is a connected component of $F$ iff $\bar F_0$ is
a connected component of the poset $\bar F$, and $F$ is the disjoint union of its components.
**Lean:** none. Status: *ready*.

*Unlabelled, pp. 65–68 (not in the count).* The page presumes that the saturated parts form a
Boolean algebra. They form a complete ortholattice, not in general Boolean: the seven-element
model `Hexagon` satisfies the hypotheses of pp. 58–61 and its saturated parts are the six-element
hexagon, which is not distributive.
**Lean:** `cosupp_antitone`, `isSaturated_iInter`, `supp_union_cosupp`, `hexagon_hyp`,
`hexagon_saturated`, `hexagon_not_distrib` in `Grothendieck/Order/Folder156_4.lean`.

**4.12 — Lemme (p. 73).** If $F \preccurlyeq K \le F$ then $K = F$.
**Lean:** `Depart5.lemma_p73` in `Grothendieck/Order/Folder156_4Axioms.lean`. Status: *proved*.
The proof is not the page's: the page derives the Lemma from C 5 and the Corollaire of p. 74
(a strict sub-figure has a figure disjoint from it and not from $F$), and says that Corollaire
does not follow from C 1–C 4. The Lemma follows from the uniqueness in C 6 (a) alone: $K$ and $F$
are both subdivisions of $K$ contained in $F$.

*Unlabelled, pp. 73–75, 84 (not in the count).* The Corollaire of p. 73 ($\ll$ is transitive, by
C 7₀); the Corollaire of p. 74 does not follow from C 1–C 8, in the page's own model (the closed
parts of $0 < 1$, $\preccurlyeq$ the equality), as the page says; with $\preccurlyeq$ the equality
C 5–C 8 hold (p. 75, « tautologiques »); Remarque (i) of p. 84, $\ll$ is an order under C 6 (a)
and C 7₀; C 8 (0) follows from C 6 (a).
**Lean:** `Depart5.raff_trans`, `Depart5.CorP74`, `Depart5.not_cor_p74`, `Depart5.eq_axioms`,
`Depart5.remarque_p84_i`, `Depart5.c8₀_of_c6a`, `Depart5.eq_of_le_sd` in
`Grothendieck/Order/Folder156_4Axioms.lean`.

**4.13 — Proposition (p. 76).** For $G \ll F$ and $F' \le F$, there is a largest sub-figure $G'$
of $G$ refining $F'$ (the refinement of $F'$ induced by $G$); its strata are the strata of $G$
refining $F'$, and $G'$ is the infimum of $G$ and $F'$ for $\ll$.
**Lean:** `Depart5.prop_p76` in `Grothendieck/Order/Folder156_4Axioms.lean`. Status: *partial*.
Existence, maximality and the strata are proved from C 1, C 2, C 6 (a)(b), as on p. 77
($G' = G \wedge \bar F'$). The infimum property is Lemme 2 (4.15), open.

**4.14 — Lemme 1 (p. 77).** If $G \preccurlyeq F$, $F' \le F$ and $G'$ is the subdivision of $F'$
induced by $G$, every $K$ refining $G$ and $F'$ refines $G'$.
**Lean:** `Depart5.lemma1_p77` in `Grothendieck/Order/Folder156_4Axioms.lean`. Status: *proved*.
The page's argument, with C 6 (b); the transitivity of induction, used without being said, is
proved from the uniqueness in C 6 (a).

**4.15 — Lemme 2 (p. 78).** The second half of the infimum property of 4.13.
**Lean:** none. Status: *gap*. Abandoned on the page. A search among set
models (closed compatible parts of a poset, at most six figures, every order $\preccurlyeq$,
C 1–C 8 checked) found no counterexample; counterexamples exist once C 5 is dropped.

**4.16 — Proposition (pp. 78–79).** For $X \in \mathcal{M}$ with $X \ll F$: a) some strate $Y$ of
$F$ has $X \ll Y$; b) among them there is a least one.
**Lean:** `Depart5.prop_p78_a` in `Grothendieck/Order/Folder156_4Axioms.lean`. Status: *partial*.
a) is proved under sup-primeness, by C 2 and C 6 (c): the subdivision is the supremum of those
induced on the strata, and $X$, irreducible, lies under one. The page uses the commutation of
induction with suprema instead. b) uses the unproved commutation of induction with infima; no
counterexample in the finite search.

**4.17 — Corollaire (p. 80).** If $F \ll G$, sending a strate of $F$ to the least strate of $G$ it
refines is an increasing map $\bar F \to \bar G$.
**Lean:** none. Status: *ready*. Depends on 4.16 b).

**4.18 — Corollaire (pp. 80–82).** If $G \le F$, every strate of $F$ refining $G$ is a strate of
$G$: $\bar F \cap \mathcal{M}_{\ll G} = \bar G$.
**Lean:** none (C 8 (0) is redundant: `Depart5.c8₀_of_c6a`). Status: *ready*. The proof needs the
inverse images of 4.15. No counterexample in the finite search.

**4.19 — Corollaire (pp. 82–83).** If $F \ll G$ and $G \ll F$ then $F = G$.
**Lean:** `Depart5.raff_antisymm`, `Depart5.raff_trans`, `Depart5.remarque_p84_i` in
`Grothendieck/Order/Folder156_4Axioms.lean`. Status: *proved*. The page's proof: from
$F \le G' \preccurlyeq G \le F' \preccurlyeq F$, C 7₀ gives $F \le H \preccurlyeq F$, then
$F = H$, then the Lemme of p. 73. The step $F = H$ is drawn from C 6 (a) (`eq_of_le_sd`) where
the page invokes C 8 (a), which is stated for multistrates only. Book V, *Tame topology and
finite figures*, working version of 15 December 2026, chapter `05r_abstract_calculus`
(AI-produced, no human review), reaches the same no-cycle law from C 6 (a).

**4.20 — Proposition (p. 88).** The multishadow of a figure is an admissible family of parts of
$\mathcal{L}$.
**Lean:** none. Status: *gap*. The folder stops on the statement; 156-6 p. 45 turns it into the
axiom At 8.

## 4. Status table

| No. | Page | Label | Axioms | Lean | Status | Notes |
|---|---|---|---|---|---|---|
| 4.1 | 5–6 | Proposition | topological model, pp. 1–4 | — | ready | The page's induction stops; the reading gives a direct argument by density of the open strata. |
| 4.2 | 38 | Proposition | Fig 2, Cont | — | ready | Short proof on the page. |
| 4.3 | 41 | Proposition | Cont 6, Cont 7 | — | ready | Cont 7 was added to close the proof. |
| 4.4 | 44 | Corollaire | Cont 8 | — | ready | The author then objects with pseudo-discs: check the axioms are consistent with that case. |
| 4.5 | 48 | Corollaire 3 | C 4 (corrected) | `Depart4.cor3_p48` | proved | Fourth start. `⇒` uses `Σ` reflexive, needed by the page's Cor. 2 but not stated. |
| 4.6 | 50 | Proposition | C 1, C 3, C 6 | `Depart4.prop_p50` | proved | The page's argument through `F′ ∩ Ḡ′`. |
| 4.7 | 51 | Corollaire | C 4, C 6 | — | gap | The step from `Φ ⊂ Ḡ′` to `Φ ≪ G′` is not written on the page. Not attempted in Lean. |
| 4.8 | 56 | Proposition | C 1–C 3 | `Depart5.not_prop_p56_a`, `Depart5.prop_p56_a_of_supPrime`, `Depart5.prop_p56_b`, `Depart5.strates_injective` | corrected | a) fails under C 1–C 4 in `M₃` (`Depart5.DiamondM3`), where Cor. 1 of p. 54 fails too (`Depart5.not_cor1_p54`); a) holds under sup-primeness. b) from C 1. |
| 4.9 | 56–57 | Proposition | C 1–C 3 | `Depart5.not_prop_p56_57` | refuted | In `M₃` the sub-figure `c` of `a ∨ b` is no `F′ ∪ G′`. Under sup-primeness the page's argument should apply; not formalised. |
| 4.10 | 59–61 | Proposition | C 1–C 3, finite type | — | ready | Base of steps 4 and 8. |
| 4.11 | 62–63 | Proposition | C 1–C 3 | — | ready |  |
| 4.12 | 73 | Lemme | C 5 | `Depart5.lemma_p73`, `Depart5.not_cor_p74`, `Depart5.eq_axioms` | proved | From the uniqueness in C 6 (a) alone, not C 5. The Corollaire of p. 74 the page argues through does not follow from C 1–C 8, as the page says. |
| 4.13 | 76 | Proposition | C 6 | `Depart5.prop_p76` | partial | Existence, maximality and strata proved. The infimum property is Lemme 2 (4.15), open. |
| 4.14 | 77 | Lemme 1 | C 6 (b) | `Depart5.lemma1_p77` | proved | Transitivity of the induction proved by the uniqueness in C 6 (a). |
| 4.15 | 78 | Lemme 2 | C 6 | — | gap | Abandoned on the page. No counterexample among set models (≤ 6 figures) satisfying C 1–C 8; counterexamples once C 5 is dropped. |
| 4.16 | 78–79 | Proposition | C 6 (c), finite dimension | `Depart5.prop_p78_a` | partial | a) under sup-primeness. b) uses the unproved commutation of induction with infima; no counterexample in the finite search. |
| 4.17 | 80 | Corollaire | as above | — | ready | Depends on 4.16 b). |
| 4.18 | 80–82 | Corollaire | C 7, C 8 (a) | — | ready | C 8 (0) follows from C 6 (a) (`Depart5.c8₀_of_c6a`); the proof also needs the inverse images of 4.15. No counterexample in the finite search. |
| 4.19 | 82–83 | Corollaire | C 7₀, C 8 | `Depart5.raff_antisymm`, `Depart5.raff_trans`, `Depart5.remarque_p84_i` | proved | The page's proof, with `F ≤ H ≼ F ⇒ F = H` from C 6 (a) instead of C 8 (a). |
| 4.20 | 88 | Proposition | fifth start | — | gap | The folder stops on the statement. 156-6 p. 45 turns it into axiom At 8. |

## 5. Divergences and doubts

1. **False** (4.8 a), p. 56, and Corollaire 1, p. 54). Under C 1–C 4 the strata do not turn
   suprema into unions, and not every closed part of $\bar F$ comes from a sub-figure
   (`Depart5.not_cor1_p54`, `Depart5.not_prop_p56_a`, diamond $M_3$). The reading's sup-primeness
   repairs both (`Depart5.cor1_p54_of_supPrime`, `Depart5.prop_p56_a_of_supPrime`).
2. **False** (4.9, pp. 56–57). The decomposition of sub-figures of $F \cup G$ fails in $M_3$
   (`Depart5.not_prop_p56_57`).
3. **Gap** (4.12, p. 73). The page's route goes through the Corollaire of p. 74, which does not
   follow from the axioms (`Depart5.not_cor_p74`); the Lemma itself holds by another route
   (`Depart5.lemma_p73`).
4. **Gap** (4.19, pp. 82–83). The page invokes C 8 (a), stated for multistrates only, for an
   arbitrary figure; closed by C 6 (a) (`Depart5.eq_of_le_sd`).
5. **Gap** (4.5, p. 48). The reflexivity of $\Sigma$ is used but not stated (`Depart4.cor3_p48`
   takes it as a hypothesis).
6. **Gap** (4.7, p. 51; 4.15, p. 78). The step $\Phi \subset \bar G' \Rightarrow \Phi \ll G'$ is
   missing; Lemme 2 is abandoned on the page. Checked by hand; finite search for 4.15.
7. **False** (presumption of p. 68). The saturated parts need not form a Boolean algebra
   (`hexagon_not_distrib`).
8. **Gap** (4.20, p. 88). The folder stops on the statement. Checked by hand.
