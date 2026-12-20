# Chapter VII — Analysis situs, third mouture: the axioms ML and supports (folder 156-7)

*Analysis situs (troisième mouture)*, chapter VII, handwritten notes of 23–26 June 1986, folder
156-7 (113 pages). Lean: `Grothendieck/Order/Folder156_7ML.lean` (the structure `ML`, pp. 24–34,
and the theorem of p. 93), `Grothendieck/Order/Folder156_7.lean` (supports, pp. 61–98),
`Grothendieck/Order/Folder156_7Ficelle.lean` and `Grothendieck/Order/Folder156_7Grid.lean` (the
two-strand string and the grids), `Grothendieck/Order/Folder156_7Atelier.lean` (the ateliers of
this mouture, the Théorème-Scholie, pp. 3–37 and 84–98), `Grothendieck/Order/Folder156_7Supports.lean`
(pp. 8, 37, 42, 75–78, 93–105: dense parts, point supports, the Lemme of p. 99, the magasin
spécial).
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
$\parallel$, $S_J = \mathrm{Supp}(\bigcup_{i \in J} A_i)$), and again for ateliers. The ateliers
of this mouture are a structure `Atelier 𝔉` on a partial order, with $\ll$ and At 0–At 7 (numbering
of p. 23) as fields; At L 1–At L 3, At CL (spéc), At D and At supp 1 are propositions on it. The
order notions of pp. 3–7 (`IsMult`, `depl`, `Compat`, `Disj`, `IntLl`) are those of 156-6,
literally the same.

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
| atelier, At 0–At 7 (pp. 3–6, 23) | — | `Atelier` (fields `ll`, `at0` … `at7`) |
| At L 1–At L 3, At CL (spéc), At D (pp. 15, 19–20) | — | `Atelier.AtL1`, `Atelier.AtL2`, `Atelier.AtL3`, `Atelier.AtCL`, `Atelier.AtD` |
| restriction $F'_L$ (p. 14) | — | `Atelier.IsRestr` |
| the atelier $\Phi$ of the data ML, sous-atelier spécieux (pp. 35–36) | — | `ML.atelier`, `ML.IsSousAtelier`, `ML.tilde` |
| $X^\circ$ (p. 89), $S_B$ (p. 92) | — | `Atelier.interior`, `Atelier.SA` |
| At supp 1, $X^\circ_s$ (p. 86) | — | `Atelier.AtSupp1`, `interiorS` |
| clique atelier of a graph | — | `cliqueAtelier` |
| MΛ 0–MΛ 5 (p. 42), dense part $\Lambda$ | — | `MLambda`, `IntLlD` |
| Hyp (p. 77) | — | `Hyp77` |
| subdivision $F \preccurlyeq X$ (p. 100) | $F \ll X$ with the same support | `Atelier.Subdiv` |
| magasin spécial, Mag 1″–Mag 5″ (pp. 101–105) | — | `MagSpec` |
| condition C (p. 103) | — | `MagSpec.CondC` |

## 3. Results, in the order of the pages

**7.1 — Proposition 1 (p. 8).** For compatible $F$, $G$ with $L = F \cap G$, and refinements $F'
\ll F$, $G' \ll G$: $F' \between G'$ iff $F'_L \between G'_L$.
**Lean:** `Atelier.prop1_8`, `Atelier.prop1_8_mp`, `Atelier.prop1_8_mpr`,
`Atelier.ll_of_intLl_of_ll`, `Atelier.disj_of_not_ll` in `Grothendieck/Order/Folder156_7Supports.lean`;
`Atelier.Prop1_8Mpr`, `N7`, `hN7`, `Atelier.not_prop1_8Mpr_N7`, `Atelier.not_atL3_and_atCL_N7` in
`Grothendieck/Order/Folder156_234.lean`. Status: *corrected*.
$\Rightarrow$ holds in every atelier (the restrictions are sub-figures). $\Leftarrow$ is proved
under At L 3 and At CL (spéc), which the page does not assume: it says « on voudrait » and then
posits $\Leftarrow$ as the axiom At CD 1. At 1–At 7 alone do not give it
(`Atelier.not_prop1_8Mpr_N7`, #255): the margin says the criterion is « faux dans le cas simplicial »,
and the atelier of seven multistrates built from its drawing (two triangles, their common side, two
points on it, the two arcs joining them) refutes it. The reconstruction of the drawing is ours. Every atelier of the Théorème-Scholie
(any sous-atelier spécieux of an ML datum, the clique ateliers included) satisfies At L 3 and
At CL, hence $\Leftarrow$; a countermodel from At 1–At 7 alone must be built outside that range,
and the margin's simplicial example (a rhombus with a circle) was not reconstructed (#239). Our proof (he gives none): by At 3,
reduce to strates, then to At CL (spéc) on lieux outside the intersection; a lieu not refining
$L$ has least strates in $F$, $G$ that differ, and At L 3 applies; two lieux refining $L$ have
their least strates in $F'_L$, $G'_L$, compatible, and At L 3 applies. Book V
(`06o_optional_implications.tex`) proves the same implication; used as a cross-check only.

*Unlabelled, pp. 3–6 and 23 (not in the count).* The ateliers of the third mouture. At 6 is
stated on p. 5 for a strate $X$ of $F$, where it is vacuous by At 5; pp. 6 and 23 state it for $X
\ll F$, which is the field.
**Lean:** `Atelier`, `Atelier.At6Page`, `Atelier.at6_page` in `Grothendieck/Order/Folder156_7Atelier.lean`.

**7.2 — Lemme 1 (p. 21).** For a lieu $x$, the restriction $x_P$ is empty iff $x$ is not in
$\mathrm{omb}\,P$.
**Lean:** `Atelier.lemme1_21` in `Grothendieck/Order/Folder156_7Atelier.lean`. Status: *proved*. The page's hypotheses $P \le Q$,
$x \in \mathrm{omb}\,Q$ are not needed. His argument: a lieu has no strate but itself, so $x_P$
is $x$ or empty.

**7.3 — Lemme 2 (p. 21).** For $P \le Q$ and $F \ll Q$, $F_P = \emptyset$ iff $F \parallel P$.
**Lean:** `Atelier.lemme2_21` in `Grothendieck/Order/Folder156_7Atelier.lean`. Status: *proved*. Under At 1–At 7 and At D, At D
being used only for $\Rightarrow$, as the page says. $\Leftarrow$ is his argument (a strate of
$F_P$ refining a strate $W$ of $P$ and disjoint from it contradicts At 5). For $\Rightarrow$ the
page only says « by At D »; completed: each strate of $F$ refines a strate $Q_1$ of $Q$,
compatible with every strate $Y$ of $P$, and At D applied to $Q_1 \cap Y$ gives disjointness,
which is then tested on strates.

**7.4 — Lemme 1 (p. 25).** For $X$, $Y$ under a common element, $X \le Y$, $X \ll Y$,
$\mathrm{omb}\,X \subset \mathrm{omb}\,Y$, $\mathrm{omb}(X)^\circ \subset \mathrm{omb}\,Y$ and
$\mathrm{omb}(X)^\circ \cap \mathrm{omb}\,Y \neq \emptyset$ are equivalent.
**Lean:** `ML.lemme1`, `ML.le_of_ombInt_of_bound` in `Grothendieck/Order/Folder156_7ML.lean`.
Status: *proved*. The hypothesis « $X$, $Y$ under a common element » is added: the page's
hypothesis is illegible; its proof applies ML 1 to $X \le W \ge Y$, the reading adds it, and the
Lemme A of p. 40 states it. It cannot be dropped: the review gives a three-element example (hand
check, not in Lean).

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

**7.14 — Théorème-Scholie (pp. 33–37).** Data $(\mathcal{M}, \le, \ll, \parallel)$, with
$\parallel$ symmetric and antireflexive, satisfy ML 0–ML 5 iff they are isomorphic to the
multistrates of a specious atelier satisfying At 1–At 7, At L 1–At L 3 and At CL, with its order,
its refinement and the disjunction of its lieux. Conversely (p. 36), every sous-atelier spécieux
of the atelier $\Phi$ built from the data is an atelier with these axioms.
**Lean:** `theoreme_scholie`, `Atelier.toML`, `ML.atelier`, `ML.IsSousAtelier`,
`ML.isSousAtelier_phi`, `ML.atL1`, `ML.atL2`, `ML.atL3`, `ML.atCL`, `ML.atD`, `ML.tilde`,
`ML.isMult_iff`, `ML.isLieu_atelier`, `Atelier.sous_atelier`, `ML.comap` in `Grothendieck/Order/Folder156_7Atelier.lean`, with
`ML.lemme1` … `ML.lemme8` in `Grothendieck/Order/Folder156_7ML.lean`. Status: *proved*, both
directions. What differs from the page:
- the statement does not assume that $\ll$ is an order, since both sides force it;
- necessity uses only At L 1 and At L 3, not At L 2 or At CL;
- the atelier $\Phi$ also satisfies At D (`ML.atD`), which the statement does not say (p. 22 (c)
  announces At L 2 and At L 3 $\Rightarrow$ At D; that implication is not in Lean);
- non-emptiness of $\mathfrak{F}$ is added to (i)–(iii) of a sous-atelier (`ML.IsSousAtelier`;
  (iii) gives it when $\mathcal{M} \neq \emptyset$);
- (iii) reads « $\{\{X\}\}$ » in both transcriptions; $\tilde X = \mathcal{M}_{\le X}$ is used, as
  p. 35 names the elementary figures.

Sufficiency follows pp. 33–35: $\Phi$ with inclusion and the $\ll$ of p. 35; At 1–At 3 from
unions and (i), At 4 by definition, At 5 by Lemme 4, At 6 by Corollaire 1 of p. 28 and Lemme 6,
At 7 by Corollaire 4, At L 2 by Lemme 8, At CL « by definition », At L 3 by ML 5. The page does
not check that $\ll$ is antisymmetric on $\Phi$; it needs ML 1–ML 3 and Lemmes 2 and 4
(`ML.figLl_subset`). Necessity is ours, the page leaving it implicit: ML 1 from At 6 and At 7
(least strates), ML 2 is At L 1, ML 3 is At 6, ML 5 from At 6 and At L 3; the lieux of the atelier
are exactly the $\ll$-minimal multistrates.

*Unlabelled, p. 37 (not in the count).* ML 6: the data of an atelier with At L 1–At L 3 satisfy
ML 6 (two multistrates are disjoint iff their lieux are; this is At L 2).
**Lean:** `ML.ML6`, `Atelier.toML_ml6` in `Grothendieck/Order/Folder156_7Supports.lean`.

**7.15 — Proposition (p. 42).** Characteristic properties MΛ 0–MΛ 5 of the data $(\mathcal{M},
\le, \ll, \between, \Lambda)$ of an atelier with a part $\Lambda$ of multistrates dense for
$\mathring{\ll}$.
**Lean:** `MLambda`, `IntLlD`, `Atelier.prop42` in `Grothendieck/Order/Folder156_7Supports.lean`;
`MLambdaOrd`, `MLambdaOrd.atelier`, `MLambdaOrd.prop42_sufficiency`, `Atelier.prop42_ord` in
`Grothendieck/Order/Folder156_234.lean`. Status: *proved*, in both directions, with $\ll$ an order, as for the
data of the Théorème-Scholie (p. 33, « deux relations d'ordre »). Necessity: every atelier with a dense $\Lambda$ satisfies MΛ 0–MΛ 5; density is used only for MΛ 2. As
in the necessity proof of the Théorème-Scholie, with any multistrate in place of a lieu; MΛ 5 by
At 6 on a common upper bound. Sufficiency is not proved on the page (pp. 43–49 end on « Non »,
« on tourne en rond »); ours (#255) is the construction of pp. 35–36 with an element of $\Lambda$
interior to $X$ in place of a lieu. MΛ 1 is taken with $X' \le X$, as on p. 39 and in Book V; our
transcription of p. 42 reads $X' \ll X$. The structure `MLambda` has no order axioms on $\ll$,
and without them sufficiency is trivially false (a non-antisymmetric $\ll$ on two incomparable
points satisfies MΛ 0–MΛ 5); `MLambdaOrd` adds transitivity and antisymmetry.

*Unlabelled, pp. 61–63 (not in the count).* Cosupport, support, supports as the closed parts of
the polarity. **Lean:** `cosupp`, `supp`, `IsSupp` in `Grothendieck/Order/Folder156_7.lean`.

**7.16 — Lemme (p. 76).** Under (iii)$_\mathcal{M}$ ($X \parallel Y$ iff $\vert X \vert \cap
\vert Y \vert = \emptyset$), $\vert A \vert \subset \vert B \vert \Rightarrow \mathrm{supp}\,A
\subset \mathrm{supp}\,B$, and conversely when $B$ is a support.
**Lean:** `lemme76`, `lemme76_converse`, `lemme76_converse_false`, `supp_subset_supp_iff_subset` in
`Grothendieck/Order/Folder156_7Supports.lean`. Status: *proved*. Under (iii)$_\mathcal{M}$ alone, as on the page. Without « $B$
support » the converse fails (`lemme76_converse_false`), the counterexample p. 75 promises but
does not give. His argument (cosupports computed through (iii)$_\mathcal{M}$).

**7.17 — Corollaire (p. 76).** On the supports, $A \mapsto \vert A \vert$ is injective and
induces inclusion.
**Lean:** `cor76`, `cor76_injective` in `Grothendieck/Order/Folder156_7Supports.lean`. Status: *proved*. As on the page.

**7.18 — Lemme 2 (p. 78).** Under Hyp (p. 77: every point outside $\vert A \vert$ lies in some
$\vert X \vert$ with $X \parallel A$), $\vert \mathrm{supp}\,A \vert = \vert A \vert$, and
inclusion of supports, of parts in supports and reverse inclusion of cosupports are read on the
$\vert A \vert$.
**Lean:** `lemme2_78`, `Hyp77`, `hyp77_iff`, `img_cosupp_subset` in `Grothendieck/Order/Folder156_7Supports.lean`. Status:
*proved*. (vi a)$_\mathcal{M}$ is not needed. Hyp is equivalent to $\vert \mathrm{cosupp}\,A
\vert = P \smallsetminus \vert A \vert$ (`hyp77_iff`), and the Lemme follows from $\vert
\mathrm{supp}\,A \vert = P \smallsetminus (P \smallsetminus \vert A \vert)$, his argument. Hyp′
for intersections is not formalised.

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

**7.20 — Corollaire (p. 86).** Under At supp 1 and At D, $X^\circ_s = \{Y \in \mathrm{Omb}\,X
\mid Y_{\partial X} = \emptyset\}$, which is the $X^\circ$ of p. 89.
**Lean:** `interiorS`, `Atelier.AtSupp1`, `Atelier.cor86` in `Grothendieck/Order/Folder156_7Atelier.lean`. Status: *proved*.
$Y_{\partial X} = \emptyset$ is taken as $Y \parallel \partial X$, which p. 89 gives as equivalent.
$\subset$ is At supp 1; $\supset$ because $Y \ll X$ puts $Y$ in the support of $X$ by At D₀, the
page's NB. The axiom is « un peu artificiel » (margin).

**7.21 — Lemme 1 (p. 89).** For multistrates, $X \parallel Y$ iff the interiors of their strates
are pairwise disjoint.
**Lean:** `Atelier.lemme1_89` in `Grothendieck/Order/Folder156_7Atelier.lean`. Status: *proved*. Under At L 2, At L 3, At D.
$\Rightarrow$ by At D₀, as on the page; $\Leftarrow$ puts each lieu in its least strate and uses
At L 2, At L 3 (the page only says « utilise L2, L3 »).

**7.22 — Lemme 2 (p. 89).** For $Y \ll X$: a) $Y \mathring{\ll} X$ iff $Y^\circ \subset
X^\circ$; b) $Y \in X^\circ$ iff the interiors of all strates of $Y$ are in $X^\circ$.
**Lean:** `Atelier.lemme2a_89`, `Atelier.lemme2b_89` in `Grothendieck/Order/Folder156_7Atelier.lean`. Status: *proved*. Under
At L 1–At L 3 and At D. a) $\Leftarrow$ follows p. 90 ($X^\circ \neq \emptyset$), with At 5 in
place of At D; a) $\Rightarrow$ and b) $\Leftarrow$ are proved on the lieux (At L 2, At L 3, At 7),
not through the restrictions of pp. 90–91; b) $\Rightarrow$ is his ($X^\circ$ is closed under
$\ll$).

**7.23 — Théorème (p. 93).** For a figure $F$, $A \mapsto S_A$ embeds $\mathfrak{P}(\tilde F)$ in
the supports: (a) $S_A \subset S_B \iff A \subset B$; (b) it commutes with $\vee$ and $\wedge$;
(c) with difference; (d) $S_{\tilde F} = \mathrm{supp}\,F$.
**Lean:** `thm93_a`, `thm93_sup`, `thm93_d`, `thm93_inf_false`, `thm93_diff_false`,
`thm93_diff_false_cycle`, `lemme97_2`, `SJ` in `Grothendieck/Order/Folder156_7ML.lean`;
`Atelier.interior`, `Atelier.SA`, `Atelier.thm93_a_atelier`, `Atelier.thm93_sup_atelier`,
`thm93_inf_false_atelier`, `thm93_diff_false_atelier`, `thm93_diff_false_cycle_atelier`,
`cliqueAtelier`, `cliqueAtelier_axioms`, `inf_false_of_graph`, `diff_false_of_graph` in
`Grothendieck/Order/Folder156_7Atelier.lean`. Status: *corrected*: (a), (b) for suprema and (d) hold,
(b) for infima and (c) are false. The author already writes « ? Faux » beside the formal lemma in
the margin of p. 96. First for the formal lemma of p. 96 ($\parallel$ symmetric and
antireflexive, non-empty parts $A_X = X^\circ$ pairwise $\parallel$): (a), by Lemmes 1 and 2 of
p. 97 as on the page; (b) for suprema (« trivial »); (d), from the corollary of Lemme 1 of p. 89
taken as a hypothesis, as p. 94 takes it. Refuted for the formal lemma: (b) for infima, on a
five-point graph ($S_{01} \cap S_{02} = \{0, 3\}$ but $S_0 = \{0\}$; a new counterexample), and
(c), on the path of p. 98 and on the five-cycle. Then for ateliers (#221): (a) and (b) for
suprema are proved (`Atelier.thm93_a_atelier` under At L 1–At L 3 and At D,
`Atelier.thm93_sup_atelier`); (b) for infima and (c) are false for genuine ateliers. The clique
atelier of a graph satisfies At 1–At 7, At L 1–At L 3, At CL (spéc) and At D
(`cliqueAtelier_axioms`, a case of the Scholie), has $\{x\}^\circ = \{\{x\}\}$, and its $S_B$ is
the graph support, so the counterexamples carry over (`inf_false_of_graph`,
`diff_false_of_graph`, `thm93_inf_false_atelier`, `thm93_diff_false_atelier`,
`thm93_diff_false_cycle_atelier`). What Book V's chapter on support counterexamples claims is now
checked in Lean. (d) is proved for ateliers by #230 (`Atelier.thm93_d_atelier`, under At L 2,
At L 3, At D: $S_{\tilde G} = \mathrm{supp}\,G = \mathrm{Supp}_\mathcal{M} \tilde G$), by his
argument of p. 94, which reduces it to the corollary of Lemme 1 of p. 89, here proved
(`Atelier.disj_iff_interior`, `Atelier.cosupp_deplM` in `Grothendieck/Order/Folder156_7Supports.lean`). So (a), (b) for suprema
and (d) hold for ateliers; (b) for infima and (c) are false.

**7.24 — Lemme 3 (pp. 93–94).** If $B \cup \{X\}$ is admissible (pairwise compatible) and
$X^\circ \subset S_B$, then $X \in B$.
**Lean:** `lemme97_1` in `Grothendieck/Order/Folder156_7ML.lean`; `Atelier.lemme3_94`,
`Atelier.interior_nonempty` in `Grothendieck/Order/Folder156_7Atelier.lean`. Status: *proved*. For ateliers, under At L 1–At L 3
and At D (#221); before, only its formal form (Lemme 1 of p. 97, with divisibility and Lemme 4
as hypotheses). His proof (p. 94). $X^\circ \neq \emptyset$ comes from At L 1 via At L 2, At L 3:
an interior lieu of $X$ is disjoint from $\partial X$.

**7.25 — Lemme 4 (pp. 93–95).** For distinct compatible multistrates $X$, $Y$, every element of
$X^\circ$ is disjoint from every element of $Y^\circ$.
**Lean:** `Atelier.lemme4_95` in `Grothendieck/Order/Folder156_7Atelier.lean`. Status: *proved*. Under At D only. His proof; in
the case $L = Y$ it needs $Y' \ll Y$ (At D₀), which Book V reads and ours hesitates on (p. 95).

**7.26 — Lemme 3 (p. 97).** For supports, $S \parallel S' \Rightarrow S' = (S \vee S') \cap \complement
S$ — the orthomodular law.
**Lean:** `path_lemma3_false`, `path_supports` in `Grothendieck/Order/Folder156_7.lean`. Status:
*refuted*. Refuted on p. 98 by the author on the path $A' - A - B - B'$: $\{A\}$, $\{B\}$ are
disjoint supports, $\{A\} \vee \{B\} = \mathcal{M}$, and $(S \vee S') \cap \complement S =
\{A', B\} \neq \{B\}$. The supports of the path are the hexagon of 156-4. Whether At L 1 restores
the lemma is left open on the page; it does not (#230): the clique atelier of the same path
satisfies At L 1–At L 3, At CL, At D, and the orthomodular law fails in its supports
(`lemme3_97_false_atelier`, `lemme3_false_of_graph` in `Grothendieck/Order/Folder156_7Supports.lean`).

**7.27 — Lemme (p. 99).** For a subdivision $F \preccurlyeq X$ of a multistrate, $X^\circ$ is
the supremum, in the supports, of the $X'^\circ$, $X'$ the interior strates of $F$.
**Lean:** `Atelier.Lemme99`, `Atelier.Lemme99Int`, `Atelier.Subdiv`, `Atelier.interiorStrates`,
`Atelier.ombIntM`, `lemme99_false`, `N9`, `D9` in `Grothendieck/Order/Folder156_7Supports.lean`. Status: *refuted*. False with
either reading of $X^\circ$ (the $\mathrm{Supp}\,\mathrm{omb}(X)^\circ$ of p. 99, or the
$X^\circ$ of p. 89). The counterexample is the atelier $\Phi$ of a nine-element ML datum
(`N9`, `D9`), with At L 1–At L 3, At CL, At D: $X_1 < X$, $Q < P$, $P \ll X$, $Q \ll X_1$, lieux
$y$ interior to $X$ and $u$, $p$, $q$, $z$; the disjunctions $u \parallel y$, $u \parallel p$, $q
\parallel y$, $q \parallel p$ are forced by ML 5 and $z \parallel p$ is chosen. Then $F =
\tilde P \preccurlyeq \tilde X$, $\tilde F^\circ = \{\tilde P\}$ with $\tilde P^\circ =
\{\tilde p\}$, but $\tilde y \in \tilde X^\circ$, and $\tilde z$ is disjoint from $\tilde p$
but not from $\tilde y$. $F \preccurlyeq X$ is encoded as $F \ll X$ with the same support (p. 100,
`Atelier.Subdiv`). The page proves $\supset$, reduces $\subset$ to lieux and to points, and stops;
it checks the lemma only on a realisation by points, and that version is not settled. In the counterexample the cosupports of $\tilde P$ and $\tilde X$ are
both empty, so « same support » carries no information there.

**7.28 — Corollaire (p. 100).** If $Z$ is disjoint from all $\mathrm{omb}(X')^\circ$, $X'$ the
interior strates of $F$, it is disjoint from $\mathrm{omb}(X)^\circ$.
**Lean:** `Atelier.Cor100`, `lemme99_false` in `Grothendieck/Order/Folder156_7Supports.lean`. Status: *refuted*. The same
counterexample ($Z = \tilde z$).

**7.29 — Proposition 1 (pp. 101–103).** In a magasin spécial, $X \parallel Y$ iff all their
strates are pairwise interiorly disjoint.
**Lean:** `MagSpec`, `MagSpec.Compat`, `MagSpec.Par`, `MagSpec.prop1_103` in `Grothendieck/Order/Folder156_7Supports.lean`.
Status: *proved*. As on the page (« tautologique »), using the antireflexivity of
$\mathbin{\vert\circ\vert}$ (Mag 5″). On the encoding of the magasin spécial, see divergence 13.

*Unlabelled, pp. 102–103 (not in the count).* Compatibility is hereditary, compatible distinct
elements are interiorly disjoint, and Mag 6 (a common refinement of $X$, $Y$ lies under a common
strate). **Lean:** `MagSpec.compat_of_le`, `MagSpec.io_of_compat`, `MagSpec.mag6` in `Grothendieck/Order/Folder156_7Supports.lean`.

**7.30 — Proposition 2 (?) (pp. 103–104).** At C (spéc) in a magasin spécial: $X \between Y$ iff
condition C (lieux of refinements avoiding $L = X \cap Y$ are disjoint).
**Lean:** `MagSpec.CondC`, `MagSpec.RestrEmpty`, `MagSpec.prop2_103_mp`, `prop2_103_mpr_false`,
`N6`, `G6` in `Grothendieck/Order/Folder156_7Supports.lean`. Status: *corrected*. $\Rightarrow$ is proved by his proof (Mag 1″,
2″, 5″). $\Leftarrow$, for which the page asks a further « axiome genre At L1 », is false even
with divisibility (every multistrate has an interior lieu): in the six-element magasin `N6`
($K < X$, $K < Y$, interior lieux $x$, $y$, $k$, $\mathbin{\vert\circ\vert}$ exactly what
Mag 4″, 5″ force plus $x \mathbin{\vert\circ\vert} y$), condition C holds and $X \between Y$
fails. The corrected form is the direct sense.

**7.31 — Lemme (pp. 103–104).** Under C, for refinements $X' \ll X$, $Y' \ll Y$ with $X'_L =
Y'_L = \emptyset$, lieux of $X'$ and $Y'$ are disjoint.
**Lean:** `MagSpec.lemme104` in `Grothendieck/Order/Folder156_7Supports.lean`. Status: *proved*. His proof ($x_L = \emptyset$
by Mag 3″); it holds for all lieux $x \ll X'$, not only interior ones.

**7.32 — Proposition (?) (pp. 104–105).** $X \mathbin{\vert\circ\vert} Y$ iff $x \parallel y$ for
all interior lieux $x$ of $X$ and $y$ of $Y$.
**Lean:** `MagSpec.ombInt`, `MagSpec.prop104_mp`, `prop104_mpr_false` in `Grothendieck/Order/Folder156_7Supports.lean`. Status:
*corrected*. $\Rightarrow$ holds (p. 105, Mag 5″). $\Leftarrow$, left open on the page, is false
even with divisibility, in the same magasin `N6`.

*Scholie (pp. 106–108, `≬`-magasins and `∣∘∣`-magasins; not in the count).*

## 4. Status table

| No. | Page | Label | Axioms | Lean | Status | Notes |
|---|---|---|---|---|---|---|
| 7.1 | 8 | Proposition 1 | At 1–At 7; At L 3, At CL for `⇐` | `Atelier.prop1_8`, `Atelier.prop1_8_mp`, `Atelier.prop1_8_mpr`, `Atelier.not_prop1_8Mpr_N7` | corrected | `⇒` in every atelier. `⇐` false from At 1–At 7 alone (the simplicial example of the margin); true under At L 3 and At CL (spéc). The page posits it as At CD 1. |
| 7.2 | 21 | Lemme 1 | At 1–At 7 | `Atelier.lemme1_21` | proved | The hypotheses `P ≤ Q`, `x ∈ omb Q` are not needed. |
| 7.3 | 21 | Lemme 2 | At 1–At 7, At D for `⇒` | `Atelier.lemme2_21` | proved | `⇒` completed from « by At D ». |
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
| 7.14 | 33–37 | Théorème-Scholie | ML 0–ML 5 | `theoreme_scholie`, `ML.atelier`, `ML.isSousAtelier_phi`, `Atelier.toML`, `Atelier.sous_atelier`, `ML.atD` | proved | Both directions. Necessity uses only At L 1, At L 3. `Φ` also satisfies At D. Non-emptiness added to sous-ateliers; `X̃` for the page's `{{X}}`. |
| 7.15 | 42 | Proposition | MΛ | `MLambda`, `Atelier.prop42`, `MLambdaOrd.prop42_sufficiency`, `Atelier.prop42_ord` | proved | Both directions, with `≪` an order (p. 33). Sufficiency, not proved on the page, by the construction of pp. 35–36 (#255). MΛ 1 with `X′ ≤ X` (p. 39). |
| 7.16 | 76 | Lemme | (iii)_𝓜 | `lemme76`, `lemme76_converse`, `lemme76_converse_false` | proved | Converse when `B` is a support; false otherwise. |
| 7.17 | 76 | Corollaire | (iii)_𝓜 | `cor76`, `cor76_injective` | proved |  |
| 7.18 | 78 | Lemme 2 | (iii)_𝓜, Hyp | `lemme2_78`, `hyp77_iff` | proved | (vi a)_𝓜 not needed. Hyp′ for intersections not formalised. |
| 7.19 | 80 | Proposition | Supp¹_P, Supp²_P | `img_supp`, `img_cosupp`, `subset_supp_iff`, `supp_subset_supp_iff`, `orth_iff`, `supportsIso`, `supportsIso_cosupp` | proved |  |
| 7.20 | 86 | Corollaire | At D, At supp | `Atelier.cor86` | proved | `Y_{∂X} = ∅` read as `Y ∥ ∂X` (p. 89). The axiom is « un peu artificiel » (margin). |
| 7.21 | 89 | Lemme 1 | At D₀, At L 2, At L 3 | `Atelier.lemme1_89` | proved |  |
| 7.22 | 89 | Lemme 2 | At L 1–At L 3, At D | `Atelier.lemme2a_89`, `Atelier.lemme2b_89` | proved | Partly on the lieux, not by the restrictions of pp. 90–91. |
| 7.23 | 93 | Théorème | At L 1–At L 3, At D | `thm93_a`, `thm93_sup`, `thm93_d`, `Atelier.thm93_a_atelier`, `Atelier.thm93_sup_atelier`, `Atelier.thm93_d_atelier`, `thm93_inf_false_atelier`, `thm93_diff_false_atelier`, `thm93_diff_false_cycle_atelier`, `cliqueAtelier_axioms` | corrected | (a), (b) for suprema and (d) proved for ateliers; (b) for infima and (c) false: clique ateliers satisfy At 1–7, At L 1–3, At CL, At D. |
| 7.24 | 93–94 | Lemme 3 | At L 1–At L 3, At D | `Atelier.lemme3_94`, `Atelier.interior_nonempty`, `lemme97_1` | proved | `B ∪ {X}` admissible. |
| 7.25 | 93–95 | Lemme 4 | At D | `Atelier.lemme4_95` | proved | His proof; needs `Y′ ≪ Y` on p. 95. |
| 7.26 | 97 | Lemme 3 | symmetric relation; At L 1–3 | `path_lemma3_false`, `lemme3_97_false_atelier` | refuted | Refuted on p. 98 by the author. At L 1 does not restore it (`lemme3_97_false_atelier`). |
| 7.27 | 99 | Lemme | At L 1–3, At CL, At D | `lemme99_false`, `Atelier.Lemme99`, `Atelier.Lemme99Int` | refuted | False for ateliers, either `X°`: nine-element ML datum. The realisation-by-points version is not settled. |
| 7.28 | 100 | Corollaire | At L 1–3, At CL, At D | `lemme99_false`, `Atelier.Cor100` | refuted | Same counterexample. |
| 7.29 | 101–103 | Proposition 1 | Mag 5″ | `MagSpec.prop1_103` | proved | « Tautologique ». |
| 7.30 | 103–104 | Proposition 2 (?) | Mag 1″, 2″, 5″ | `MagSpec.prop2_103_mp`, `prop2_103_mpr_false` | corrected | `⇒` his proof. `⇐` false even with divisibility (`N6`). |
| 7.31 | 104 | Lemme | condition C, Mag 3″ | `MagSpec.lemme104` | proved | For all lieux of `X′`, not only interior ones. |
| 7.32 | 104–105 | Proposition (?) | Mag 5″ | `MagSpec.prop104_mp`, `prop104_mpr_false` | corrected | `⇒` holds. `⇐` false even with divisibility (`N6`). |

## 5. Divergences and doubts

1. **Gap** (7.4, p. 25). The hypothesis of Lemme 1 is illegible; « under a common element » is
   added after the proof and the Lemme A of p. 40 (`ML.lemme1`). Checked by hand.
2. **False** (7.23 (b) for infima, (c), p. 93). For the formal lemma of p. 96
   (`thm93_inf_false`, `thm93_diff_false`, `thm93_diff_false_cycle`) and for ateliers of this
   mouture with At 1–At 7, At L 1–At L 3, At CL, At D (`cliqueAtelier_axioms`,
   `thm93_inf_false_atelier`, `thm93_diff_false_atelier`, `thm93_diff_false_cycle_atelier`).
3. **False** (7.26, p. 97). Refuted by the author himself on p. 98 (`path_lemma3_false`); At L 1
   does not restore it (`lemme3_97_false_atelier`).
4. **False** (7.27, 7.28, pp. 99–100). The page proves one inclusion and checks the rest on a
   realisation by points; for ateliers both fail (`lemme99_false`). The realisation-by-points
   version is not settled.
5. **False** (7.30, 7.32, pp. 103–105). The converse directions, wished for on the page, are
   false even with divisibility (`prop2_103_mpr_false`, `prop104_mpr_false`).
6. **Misprint** (numbering, pp. 29–34). Page 29 calls the symmetry of $\parallel$ « ML 0 » and
   page 30 calls the disjunction of lieux « ML 4 »; page 34 renumbers. The Lean fields follow
   p. 34. The footnote of p. 34 « ML 4 est vide » refers to the old numbering: with the numbering
   of p. 34 it is ML 5 that is vacuous when $\le$ is discrete. Checked by hand.
7. **Misprint** (At 6, p. 5). Written for a strate $X$ of $F$, At 6 is vacuous by At 5
   (`Atelier.at6_page`); pp. 6 and 23 have $X \ll F$, the form used.
8. **Gap** (7.14, pp. 33–37). Necessity is left implicit on the page, and sufficiency does not
   check that $\ll$ is antisymmetric on $\Phi$. Both are done (`theoreme_scholie`): necessity
   needs only At L 1 and At L 3, and $\Phi$ satisfies At D as well (`ML.atD`). Non-emptiness is
   added to the conditions (i)–(iii) of a sous-atelier (`ML.IsSousAtelier`), and $\{\{X\}\}$ in
   (iii) is read $\tilde X$.
9. **Gap** (7.3, 7.21, pp. 21, 89). One direction is only « by At D » or « utilise L2, L3 »;
   completed (`Atelier.lemme2_21`, `Atelier.lemme1_89`).
10. **Misprint** (7.25, p. 95). Our transcription reads $Y' \le Y$ where the proof needs $Y' \ll
    Y$ (Book V's reading, `Atelier.lemme4_95`).
11. **Gap** (7.23 (d), p. 93). The page takes the corollary of Lemme 1 of p. 89 for granted; it
    is proved, and (d) holds for ateliers (`Atelier.thm93_d_atelier`).
12. **Gap** (7.15, p. 42), closed. Sufficiency of MΛ 0–MΛ 5 is not proved on the page (« on tourne
    en rond »); it holds with $\ll$ an order (`MLambdaOrd.prop42_sufficiency`). MΛ 1 is read with $X' \le X$, as on
    p. 39, where our transcription of p. 42 has $X' \ll X$. Checked by hand.
13. **Gap** (magasin spécial, pp. 101–105). Mag 1″–Mag 3″ are not written on the page; `MagSpec`
    takes them as the variants of Prat Λ 1, 3, 4 (p. 51) with $\Lambda = \mathcal{M}$, Mag 3″
    with $X' \le X$. Mag 5″ is read with conclusion $X' \mathbin{\vert\circ\vert} Y'$ where the
    page writes $X \mathbin{\vert\circ\vert} Y$. Checked by hand.
14. **Gap** (7.27, p. 100). The subdivision $F \preccurlyeq X$ is encoded as $F \ll X$ with the
    same support (`Atelier.Subdiv`), as p. 100 suggests. Checked by hand.
15. **False** (7.1, p. 8). The converse, wished for and posited as At CD 1, does not follow from
    At 1–At 7 (`Atelier.not_prop1_8Mpr_N7`), as the margin says of the simplicial case; it holds
    under At L 3 and At CL (spéc) (`Atelier.prop1_8_mpr`).
