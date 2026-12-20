# Chapter VII — Analysis situs, third mouture: the axioms ML and supports (folder 156-7)

*Analysis situs (troisième mouture)*, chapter VII, handwritten notes of 23–26 June 1986, folder
156-7 (113 pages). Lean: `Grothendieck/Order/Folder156_7ML.lean` (the structure `ML`, pp. 24–34,
and the theorem of p. 93), `Grothendieck/Order/Folder156_7.lean` (supports, pp. 61–98),
`Grothendieck/Order/Folder156_7Ficelle.lean` and `Grothendieck/Order/Folder156_7Grid.lean` (the
two-strand string and the grids).
[Back to the register](README.md).

## 1. What the chapter does

The chapter sorts the dozen axioms of 156-6 and asks from how little data a whole atelier can be
rebuilt. The answer changes several times: first the multistrates with $\le$, $\ll$ and a
disjunction $\parallel$ between lieux, under six axioms ML 0–ML 5 (pp. 24–37, with Lemmes 1–8 and
the Théorème-Scholie); then the disjunction of lieux alone; then a « dense » part of multistrates
(MΛ, p. 42); then *supports* built from disjunction — the cosupport of $A$ is what is disjoint
from all of $A$, the support is the cosupport of the cosupport (pp. 61–100); finally a new
primitive relation, « intérieurement disjoints », and the structure of *magasin* (pp. 101–113),
the starting point of 156-8. Along the way the supports turn out not to combine like parts of a
set: on the « ficelle à deux brins » and on a four-vertex path the lattice of supports is not
distributive, and the general Lemme 3 of p. 97 is refuted by the author on p. 98 (« Rideau… »).

Mathlib has Galois connections, `Concept` lattices, orthocomplemented lattices in some forms,
complete atomic Boolean algebras. The setting chosen: a structure `ML M` over a partial order,
with $\ll$ (`ll`) and $\parallel$ (`par`) as fields and ML 0–ML 5 as fields `ml0` … `ml5` in the
final numbering of p. 34, compatibility *defined* by formula (1) of p. 29; supports as the closed
sets of the polarity of a symmetric relation (`cosupp`, `supp`, `IsSupp`); the theorem of p. 93
in the form of the formal *Lemme* of p. 96 (a family of non-empty parts $A_i$ pairwise
$\parallel$, $S_J = \mathrm{Supp}(\bigcup_{i \in J} A_i)$). The ateliers of this mouture (At L,
At D, At C) are not encoded.

## 2. Setting and notation

| His term | Current name | Lean |
|---|---|---|
| $(\mathcal{M}, \le, \ll, \parallel)$ with ML 0–ML 5 (pp. 24–34) | — | `ML` (fields `ll`, `par`, `ml0` … `ml5`) |
| lieu | minimal element for $\ll$ | `ML.IsLieu` |
| $\mathrm{omb}\,X$, $\mathrm{omb}(X)^\circ$ | lieux refining $X$, interior lieux | `ML.omb`, `ML.ombInt` |
| raffinement intérieur $Y \mathring{\ll} X$ (p. 25) | — | `ML.IntLl` |
| $\mathrm{omb}\,L$, $L = X \cap Y$ | — | `ML.ombL` |
| compatible $X \between Y$ (formula (1), p. 29) | — | `ML.Compat` |
| cosupport, support (pp. 61–63) | polar, double polar | `cosupp`, `supp`, `IsSupp` |
| réalisation par points $X \mapsto \vert X \vert$ (p. 80) | — | `img`, `supportsIso` |
| ficelle à deux brins (pp. 81–83) | product of two chains, « nested » relation | `nested`, `pt`, `Supports`, `lieu` |
| $S_J$ (p. 92) | — | `SJ` |

## 3. Results, in the order of the pages

**7.1 — Proposition 1 (p. 8).** $F' \between G'$ iff $F'_L \between G'_L$.
**Lean:** none. Status: *gap*. Wished for: $\Leftarrow$ is an axiom (At C). A margin note says the
criterion fails in the simplicial case. Needs the restrictions $F_P$.

**7.2 — Lemme 1 (p. 21).** $x_P = \emptyset$ iff $x \notin \mathrm{omb}\,P$.
**Lean:** none. Status: *ready*. Needs the restrictions $F_P$ of this mouture.

**7.3 — Lemme 2 (p. 21).** $F_P = \emptyset$ iff $F \parallel P$.
**Lean:** none. Status: *ready*. At D for $\Rightarrow$.

**7.4 — Lemme 1 (p. 25).** For $X$, $Y$ under a common element, $X \le Y$, $X \ll Y$,
$\mathrm{omb}\,X \subset \mathrm{omb}\,Y$, $\mathrm{omb}(X)^\circ \subset \mathrm{omb}\,Y$ and
$\mathrm{omb}(X)^\circ \cap \mathrm{omb}\,Y \neq \emptyset$ are equivalent.
**Lean:** `ML.lemme1`, `ML.le_of_ombInt_of_bound` in `Grothendieck/Order/Folder156_7ML.lean`.
Status: *proved*. The hypothesis « $X$, $Y$ under a common element » is added: the page's
hypothesis is illegible; its proof applies ML 1 to $X \le W \ge Y$, the reading adds it, and the
Lemme A of p. 40 states it.

**7.5 — Corollaire (p. 26).** Two distinct such strates have disjoint interiors; NB: the strate
given by ML 3 is the least one refined by $x$.
**Lean:** `ML.cor26`, `ML.ml3_isLeast` in `Grothendieck/Order/Folder156_7ML.lean`. Status:
*proved*.

**7.6 — Lemme 2 (p. 27).** If $Z \ll X \ge X'$ and a lieu $x \mathring{\ll} Z$ refines $X'$,
then $Z \ll X'$, and $x \mathring{\ll} X' \iff Z \mathring{\ll} X'$.
**Lean:** `ML.lemme2_ll`, `ML.lemme2` in `Grothendieck/Order/Folder156_7ML.lean`. Status:
*proved*. By ML 1.

**7.7 — Corollaires 1–4 (pp. 28–29).** Every $Z \ll X$ is an interior refinement of some
$X' \le X$; refinements and interior refinements are tested on shadows; $\mathring{\ll}$ is
transitive.
**Lean:** `ML.cor1_28`, `ML.cor2_28`, `ML.cor3_28`, `ML.cor4_29` in
`Grothendieck/Order/Folder156_7ML.lean`. Status: *proved*. Corollaire 4 is At 7.

**7.8 — Lemme 3 (pp. 29–30).** Two strates of one multistrate are compatible.
**Lean:** `ML.lemme3` in `Grothendieck/Order/Folder156_7ML.lean`. Status: *proved*.

**7.9 — Lemme 4 (p. 30).** Under $X \between Y$, the conditions of Lemme 1 are equivalent.
**Lean:** `ML.lemme4` in `Grothendieck/Order/Folder156_7ML.lean`. Status: *proved*.

**7.10 — Lemme 5 (pp. 30–31).** Compatibility is hereditary: $X \between Y$, $X' \le X$,
$Y' \le Y$ give $X' \between Y'$.
**Lean:** `ML.lemme5`, `ML.par_of_mem_ombL` in `Grothendieck/Order/Folder156_7ML.lean`. Status:
*proved*. The page's proof: ML 1 applied twice, then ML 5.

**7.11 — Lemme 6 and corollary (p. 32).** If $X \between Y$, $Z \mathring{\ll} X$ and $Z \ll Y$,
then $X \le Y$; if $Z \mathring{\ll} X$, $Z \mathring{\ll} Y$ and $X \between Y$, then $X = Y$.
**Lean:** `ML.lemme6_cor`, `ML.lemme6` in `Grothendieck/Order/Folder156_7ML.lean`. Status:
*proved*. Compare the Corollaires 1, 2 of 156-8 p. 9 (`le_of_compat_of_intLe`,
`eq_of_compat_of_intLe`), for another structure.

**7.12 — Lemme 7 (p. 32).** For lieux, $x \between y$ iff $x = y$ or $x \parallel y$.
**Lean:** `ML.lemme7` in `Grothendieck/Order/Folder156_7ML.lean`. Status: *proved*. Part a)
only; part b) ($\parallel$ is the disjunction of the built atelier) needs that atelier, see 7.13.

**7.13 — Lemme 8 (p. 33).** At L 2 holds in the constructed atelier: $X \between Y$ with no
common strate iff all lieux of $X$ and $Y$ are pairwise $\parallel$.
**Lean:** `ML.lemme8` in `Grothendieck/Order/Folder156_7ML.lean`. Status: *proved*.

**7.14 — Théorème-Scholie (pp. 33–37).** ML 0–ML 5 characterise the data coming from a specious
atelier satisfying At 1–At 7, At L 1–At L 3, At CL.
**Lean:** `ML.lemme1` … `ML.lemme8` in `Grothendieck/Order/Folder156_7ML.lean`. Status: *partial*. Its proof, Lemmes 1–8 (7.4–7.13), is formalised in
`Folder156_7ML.lean`; the construction of the atelier $\Phi$ of p. 35 and the converse are not.

**7.15 — Proposition (p. 42).** Characteristic properties MΛ 0–MΛ 4 of an atelier with a dense
part $\Lambda$.
**Lean:** none. Status: *ready*.

*Unlabelled, pp. 61–63 (not in the count).* Cosupport, support, supports as the closed parts of
the polarity. **Lean:** `cosupp`, `supp`, `IsSupp` in `Grothendieck/Order/Folder156_7.lean`.

**7.16 — Lemme (p. 76).** $\vert A \vert \subset \vert B \vert \Rightarrow \mathrm{supp}\,A \subset
\mathrm{supp}\,B$.
**Lean:** none. Status: *ready*. Axiom (iii)$_\mathcal{M}$.

**7.17 — Corollaire (p. 76).** $A \mapsto \vert A \vert$ is injective on supports and induces
inclusion.
**Lean:** none. Status: *ready*.

**7.18 — Lemme 2 (p. 78).** Under Hyp, $\vert A \vert = \vert \mathrm{supp}\,A \vert$ and
complements are respected.
**Lean:** none. Status: *ready*. Hyp′ for intersections.

**7.19 — Proposition (p. 80).** For $X \mapsto \vert X \vert : \mathcal{M} \to \mathfrak{P}(P)$
with Supp¹ ($X \parallel Y \iff \vert X \vert \cap \vert Y \vert = \emptyset$) and Supp² (every
point is some $\vert X \vert$): $\vert \mathrm{cosupp}\,A \vert = P \smallsetminus \vert A \vert$,
$\vert \mathrm{supp}\,A \vert = \vert A \vert$, $A \subset \mathrm{supp}\,B \iff \vert A \vert
\subset \vert B \vert$, and the supports are $\mathfrak{P}(P)$.
**Lean:** `img_supp`, `img_cosupp`, `subset_supp_iff`, `supp_subset_supp_iff`, `orth_iff`,
`supportsIso`, `supportsIso_cosupp` in `Grothendieck/Order/Folder156_7.lean`. Status: *proved*.
For any relation (symmetry follows from Supp¹); the surjectivity onto $\mathfrak{P}(P)$, which the
page does not write, comes from Supp². The supports are a complete atomic Boolean algebra.

*Unlabelled, pp. 81–83 (not in the count).* The « ficelle à deux brins »: lieux $I \times I'$,
two lieux disjoint when nested. Every singleton is a support when the strands have no least
element (not otherwise); Supp¹ fails for point supports; $\vert A \vert \subsetneq \vert
\mathrm{supp}\,A \vert$; the supports are not distributive. On the finite grids $m \times n$
($m, n \ge 2$) they are modular, or orthomodular, exactly for $2 \times 2$ (the edition's
computation, not on the pages).
**Lean:** `ficelle_supp_singleton`, `ficelle_finite_not_supp`, `ficelle_mem_supp`,
`ficelle_not_distrib`, `ficelle_not_supp1`, `ficelle_img_ssubset` in
`Grothendieck/Order/Folder156_7.lean`; `supports_not_distrib` in
`Grothendieck/Order/Folder156_7Ficelle.lean`; `grid_isModularLattice_iff`,
`grid_orthomodular_iff` in `Grothendieck/Order/Folder156_7Grid.lean`.

**7.20 — Corollaire (p. 86).** $X^\circ_s = \{Y \in \mathrm{Omb}\,X \mid Y_{\partial X} =
\emptyset\}$.
**Lean:** none. Status: *ready*. At D, At supp; the axiom is « un peu artificiel » (margin).

**7.21 — Lemme 1 (p. 89).** $X \parallel Y$ iff the interiors of their strates are pairwise
disjoint.
**Lean:** none. Status: *ready*. At D₀, At L 2, At L 3.

**7.22 — Lemme 2 (p. 89).** $Y \mathring{\ll} X$ iff $Y^\circ \subset X^\circ$; membership in
$X^\circ$.
**Lean:** none. Status: *ready*.

**7.23 — Théorème (p. 93).** For a figure $F$, $A \mapsto S_A$ embeds $\mathfrak{P}(\tilde F)$ in
the supports: (a) $S_A \subset S_B \iff A \subset B$; (b) it commutes with $\vee$ and $\wedge$;
(c) with difference; (d) $S_{\tilde F} = \mathrm{supp}\,F$.
**Lean:** `thm93_a`, `thm93_sup`, `thm93_d`, `thm93_inf_false`, `thm93_diff_false`,
`thm93_diff_false_cycle`, `lemme97_2`, `SJ` in `Grothendieck/Order/Folder156_7ML.lean`. Status:
*partial*. Stated, as p. 96 does, for the formal lemma: $\parallel$ symmetric and antireflexive,
non-empty parts $A_X = X^\circ$ pairwise $\parallel$. Proved: (a), by Lemmes 1 and 2 of p. 97 as on
the page; (b) for suprema (« trivial »); (d), from the corollary of Lemme 1 of p. 89 taken as a
hypothesis, as p. 94 takes it. Refuted for the formal lemma: (b) for infima, on a five-point graph
($S_{01} \cap S_{02} = \{0, 3\}$ but $S_0 = \{0\}$; a new counterexample), and (c), on the path of
p. 98 and on the five-cycle. In the clique ateliers of these graphs $X^\circ = \{X\}$, so the
counterexamples would refute (b), (c) for ateliers too; that these ateliers satisfy At 1–At 7,
At L 1–At L 3 is checked in Book V, *Tame topology and finite figures*, working version of
15 December 2026, chapter `06af_support_counterexamples.tex` (AI-produced, no human review), not
in Lean. Hence *partial*, not *refuted*.

**7.24 — Lemme 3 (pp. 93–94).** $X^\circ \subset S_B \Rightarrow X \in B$.
**Lean:** `lemme97_1` in `Grothendieck/Order/Folder156_7ML.lean`. Status: *partial*. Its formal
form (Lemme 1 of p. 97), from divisibility and Lemme 4 (7.25) as hypotheses; Lemme 4 itself is not
formalised. The Lean attribute cites pp. 94 and 97.

**7.25 — Lemme 4 (p. 93).** $X^\circ \parallel Y^\circ$ for distinct compatible $X$, $Y$.
**Lean:** none. Status: *ready*. Needs At D and the restrictions.

**7.26 — Lemme 3 (p. 97).** For supports, $S \parallel S' \Rightarrow S' = (S \vee S') \cap \complement
S$ — the orthomodular law.
**Lean:** `path_lemma3_false`, `path_supports` in `Grothendieck/Order/Folder156_7.lean`. Status:
*refuted*. Refuted on p. 98 by the author on the path $A' - A - B - B'$: $\{A\}$, $\{B\}$ are
disjoint supports, $\{A\} \vee \{B\} = \mathcal{M}$, and $(S \vee S') \cap \complement S =
\{A', B\} \neq \{B\}$. The supports of the path are the hexagon of 156-4. Whether At L 1 restores
the lemma is left open on the page.

**7.27 — Lemme (p. 99).** $X^\circ_\ell$ is the supremum of the $X'^\circ_\ell$ over a
subdivision.
**Lean:** none. Status: *gap*. Only checked on a realisation by points.

**7.28 — Corollaire (p. 100).** If $Z$ is disjoint from all $\mathrm{omb}(X')^\circ$, it is
disjoint from $\mathrm{omb}(X)^\circ$.
**Lean:** none. Status: *gap*. Equivalent to 7.27; the page proves one inclusion and stops.

**7.29 — Proposition 1 (pp. 101–103).** In a magasin, $X \parallel Y$ iff all strates are
interiorly disjoint.
**Lean:** none. Status: *ready*. By definition.

**7.30 — Proposition 2 (?) (pp. 103–104).** At C (specious) in a magasin.
**Lean:** none. Status: *gap*. $\Rightarrow$ proved on the page; $\Leftarrow$ needs a further
axiom.

**7.31 — Lemme (pp. 103–104).** Under C, interior lieux of two refinements avoiding $L$ are
disjoint.
**Lean:** none. Status: *ready*.

**7.32 — Proposition (?) (p. 104).** $X \mathbin{\vert\circ\vert} Y$ iff $x \parallel y$ for all
interior lieux.
**Lean:** none. Status: *gap*. $\Rightarrow$ proved; $\Leftarrow$ left open on the page.

*Scholie (pp. 106–108, `≬`-magasins and `∣∘∣`-magasins; not in the count).*

## 4. Status table

| No. | Page | Label | Axioms | Lean | Status | Notes |
|---|---|---|---|---|---|---|
| 7.1 | 8 | Proposition 1 | At 1–At 7; `⇐` is At C | — | gap | Wished for: `⇐` is an axiom. A margin note says the criterion fails in the simplicial case. |
| 7.2 | 21 | Lemme 1 | At 1–At 7 | — | ready |  |
| 7.3 | 21 | Lemme 2 | At 1–At 7, At D for `⇒` | — | ready |  |
| 7.4 | 25 | Lemme 1 | ML 0–ML 2 | `ML.lemme1` | proved | Hypothesis « `X`, `Y` under a common element » added, as the reading and the Lemme A of p. 40 do; the page's hypothesis is illegible. |
| 7.5 | 26 | Corollaire | ML 1, ML 2 | `ML.cor26`, `ML.ml3_isLeast` | proved | With the NB of p. 26: the strate of ML 3 is least. |
| 7.6 | 27 | Lemme 2 | ML 1 | `ML.lemme2_ll`, `ML.lemme2` | proved |  |
| 7.7 | 28–29 | Corollaires 1–4 | ML 0–ML 3 | `ML.cor1_28`, `ML.cor2_28`, `ML.cor3_28`, `ML.cor4_29` | proved | Corollaire 4 is At 7. |
| 7.8 | 29–30 | Lemme 3 | ML 0, ML 1, ML 5 | `ML.lemme3` | proved |  |
| 7.9 | 30 | Lemme 4 | ML 0, ML 2, ML 4 | `ML.lemme4` | proved |  |
| 7.10 | 30–31 | Lemme 5 | ML 0, ML 1, ML 4, ML 5 | `ML.lemme5` | proved |  |
| 7.11 | 32 | Lemme 6 | ML 0–ML 4 | `ML.lemme6`, `ML.lemme6_cor` | proved | Compare `le_of_compat_of_intLe` (156-8). |
| 7.12 | 32 | Lemme 7 | ML 0, ML 4 | `ML.lemme7` | proved | Part a). Part b) needs the built atelier; see 7.13. |
| 7.13 | 33 | Lemme 8 | ML 0, ML 2, ML 4 | `ML.lemme8` | proved | Disjunction in the built atelier iff all lieux pairwise `∥`. |
| 7.14 | 33–37 | Théorème-Scholie | ML 0–ML 5 | `ML.lemme1`, `ML.lemme8` | partial | Its proof, Lemmes 1–8 (7.4–7.13), is formalised; the construction of the atelier `Φ` of p. 35 and the converse are not. |
| 7.15 | 42 | Proposition | MΛ | — | ready |  |
| 7.16 | 76 | Lemme | (iii)_𝓜 | — | ready | Same definitions as `img`, `supp`. |
| 7.17 | 76 | Corollaire | (iii)_𝓜 | — | ready |  |
| 7.18 | 78 | Lemme 2 | (iii)_𝓜, (vi a)_𝓜, Hyp | — | ready | Hyp′ for intersections. |
| 7.19 | 80 | Proposition | Supp¹_P, Supp²_P | `img_supp`, `img_cosupp`, `subset_supp_iff`, `supp_subset_supp_iff`, `orth_iff`, `supportsIso`, `supportsIso_cosupp` | proved |  |
| 7.20 | 86 | Corollaire | At D, At supp | — | ready | The axiom is « un peu artificiel » (margin). |
| 7.21 | 89 | Lemme 1 | At D₀, At L 2, At L 3 | — | ready |  |
| 7.22 | 89 | Lemme 2 | At L 1–At L 3 | — | ready |  |
| 7.23 | 93 | Théorème | At L 1–At L 3 | `thm93_a`, `thm93_sup`, `thm93_d`, `thm93_inf_false`, `thm93_diff_false`, `thm93_diff_false_cycle` | partial | For the formal lemma of p. 96. (a), (b) for suprema, (d) proved; (b) for infima and (c) refuted. That the clique ateliers satisfy At L 1–At L 3 is checked in Book V, not in Lean. |
| 7.24 | 93–94 | Lemme 3 | At L 1 | `lemme97_1` | partial | Formal form (p. 97, Lemme 1), from divisibility and Lemme 4 (7.25) as hypotheses; Lemme 4 itself is not formalised. |
| 7.25 | 93 | Lemme 4 | At L 1 | — | ready |  |
| 7.26 | 97 | Lemme 3 | symmetric relation | `path_lemma3_false` | refuted | Refuted on p. 98 by the author. Whether At L 1 restores it is open on the page. |
| 7.27 | 99 | Lemme | At L 2, Supp¹, Supp² | — | gap | Only checked on a realisation by points. |
| 7.28 | 100 | Corollaire | At L 2, Supp¹, Supp² | — | gap | Equivalent to the previous one; the page proves one inclusion and stops. |
| 7.29 | 101–103 | Proposition 1 | Mag | — | ready | By definition. |
| 7.30 | 103–104 | Proposition 2 (?) | Mag 4, Mag 5″ | — | gap | `⇒` proved on the page; `⇐` needs a further axiom. |
| 7.31 | 103–104 | Lemme | At C, Mag | — | ready |  |
| 7.32 | 104 | Proposition (?) | Mag 5″, At L 1–3 | — | gap | `⇒` proved; `⇐` left open on the page. |

## 5. Divergences and doubts

1. **Gap** (7.4, p. 25). The hypothesis of Lemme 1 is illegible; « under a common element » is
   added after the proof and the Lemme A of p. 40 (`ML.lemme1`). Checked by hand.
2. **False** (7.23 (b) for infima, (c), p. 93, in the form of the formal lemma of p. 96).
   `thm93_inf_false`, `thm93_diff_false`, `thm93_diff_false_cycle`. For ateliers of this mouture,
   only through Book V's check that the clique ateliers satisfy the axioms.
3. **False** (7.26, p. 97). Refuted by the author himself on p. 98 (`path_lemma3_false`).
4. **Gap** (7.27, 7.28, pp. 99–100). One inclusion only, checked on a realisation by points.
   Checked by hand.
5. **Gap** (7.1, 7.30, 7.32). The converse directions are wished for or made into axioms.
   Checked by hand.
6. **Misprint** (numbering, pp. 29–34). Page 29 calls the symmetry of $\parallel$ « ML 0 » and
   page 30 calls the disjunction of lieux « ML 4 »; page 34 renumbers. The Lean fields follow
   p. 34. The footnote of p. 34 « ML 4 est vide » refers to the old numbering: with the numbering
   of p. 34 it is ML 5 that is vacuous when $\le$ is discrete. Checked by hand.
