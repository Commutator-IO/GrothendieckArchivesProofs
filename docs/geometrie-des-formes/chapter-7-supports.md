# Chapter VII — Analysis situs, third mouture: the axioms ML and supports (folder 156-7)

*Analysis situs (troisième mouture)*, chapter VII, handwritten notes of 23–26 June 1986, folder
156-7 (113 pages). Lean: `Grothendieck/Order/Folder156_7ML.lean` (the structure `ML`, pp. 24–34,
and the theorem of p. 93), `Grothendieck/Order/Folder156_7.lean` (supports, pp. 61–98),
`Grothendieck/Order/Folder156_7Ficelle.lean` and `Grothendieck/Order/Folder156_7Grid.lean` (the
two-strand string and the grids), `Grothendieck/Order/Folder156_7Atelier.lean` (the ateliers of
this mouture, the Théorème-Scholie, pp. 3–37 and 84–98), `Grothendieck/Order/Folder156_7Supports.lean`
(pp. 8, 37, 42, 75–78, 93–105: dense parts, point supports, the Lemme of p. 99, the magasin
spécial), `Grothendieck/Order/Folder156_234.lean` (7.15 sufficiency, 7.1 converse refuted),
`Grothendieck/Order/Folder156_7Answers.lean` (At D from At L 2 + At L 3, the hypothesis of
Lemme 1 of p. 25, statements of pp. 8–20), `Grothendieck/Order/Folder156_7Finish.lean` (7.42–7.46,
7.49–7.53, 7.58).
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
`Atelier.Prop1_8Mpr`, `Atelier.not_prop1_8Mpr_N7`, `Atelier.not_atL3_and_atCL_N7`, `N7` in
`Grothendieck/Order/Folder156_234.lean`. Status: *corrected*. $\Rightarrow$ holds in every atelier (the restrictions are
sub-figures). $\Leftarrow$, which the page wishes for (« on voudrait ») and then posits as the
axiom At CD 1, is **false** from At 1–At 7 alone (#255, `not_prop1_8Mpr_N7`): the atelier built
from seven multistrates read from the drawing in the margin (« faux dans le cas simplicial »:
two triangles of a rhombus with common diagonal, two marked points on it, two arcs of a circle
through them) has $F'_L = G'_L$ compatible and $F'$, $G'$ not. Corrected form: $\Leftarrow$
holds under At L 3 and At CL (spéc), which every atelier of the Théorème-Scholie satisfies. Our proof (he gives none): by At 3,
reduce to strates, then to At CL (spéc) on lieux outside the intersection; a lieu not refining
$L$ has least strates in $F$, $G$ that differ, and At L 3 applies; two lieux refining $L$ have
their least strates in $F'_L$, $G'_L$, compatible, and At L 3 applies. Book V
(`06o_optional_implications.tex`) proves the same implication; used as a cross-check only.

**7.33 — Cor. Main 1 (p. 8).** $F \parallel G$, $F' \ll F$, $G' \ll G$ give $F' \parallel G'$.
**Lean:** `Atelier.corMain1_8` in `Grothendieck/Order/Folder156_7Answers.lean`. Status: *proved*, under At D (strate by strate,
At D₀). The page derives it from At CD 1; the same statement is Cor. 3 of p. 9 and Cor. Main 1
(« At D₀ ») of p. 16.

**7.34 — Cor. Main 2 (p. 8).** For $F \between G$, $L = F \cap G$, $F' \ll F$, $G' \ll G$:
$F' \parallel G' \iff F'_L \parallel G'_L$.
**Lean:** `Atelier.corMain2_8` in `Grothendieck/Order/Folder156_7Answers.lean`. Status: *proved*, under At D. $\Rightarrow$
because restrictions are sub-figures; $\Leftarrow$ by At D on $X \cap Y \le L$ for strates
$X' \ll X$, $Y' \ll Y$ (ours). The same statement is Propriété $1'_0$ of p. 9 and the Proposition
of p. 16, which the page derives from At CD $1'_0$, At D.

**7.35 — Cor. 1–3 (p. 9).** Consequences of At CD $1'_0$: Propriété $1'_0$ holds; if $F'_L =
\emptyset$ then $F'$ is disjoint from every $G' \ll G$; $F \parallel G$ gives $F' \parallel G'$.
**Lean:** `Atelier.corMain2_8`, `Atelier.cor2_9`, `Atelier.corMain1_8` in `Grothendieck/Order/Folder156_7Answers.lean`. Status:
*proved*, under At D.

**7.36 — Corollaire 4 (p. 9, margin).** For $F' \ll F$, $L \le F$: $F'_L = \emptyset$ implies
$F' \parallel L$.
**Lean:** `Atelier.lemme2_21` in `Grothendieck/Order/Folder156_7Atelier.lean`. Status: *proved*,
under At D: it is the $\Rightarrow$ of 7.3.

**7.37 — Proposition (p. 14).** The statement of 7.1, aimed at by the axiom At C.
**Lean:** `Atelier.prop1_8_mp`, `Atelier.not_prop1_8Mpr_N7`, `Atelier.prop1_8_mpr`. Status:
*corrected*, as 7.1.

*Unlabelled, pp. 3–6 and 23 (not in the count).* The ateliers of the third mouture. At 6 is
stated on p. 5 for a strate $X$ of $F$, where it is vacuous by At 5; pp. 6 and 23 state it for $X
\ll F$, which is the field.
**Lean:** `Atelier`, `Atelier.At6Page`, `Atelier.at6_page` in `Grothendieck/Order/Folder156_7Atelier.lean`.

**7.38 — Proposition (p. 16).** For $F \between G$: $F' \parallel G' \iff F'_L \parallel G'_L$, the
aim of At D (p. 15). **Lean:** `Atelier.corMain2_8` in `Grothendieck/Order/Folder156_7Answers.lean`. Status: *proved*, under
At D (= 7.34).

**7.39 — Cor. Main 1 (At D₀) (p. 16).** The statement of 7.33. **Lean:** `Atelier.corMain1_8` in
`Grothendieck/Order/Folder156_7Answers.lean`. Status: *proved*, under At D.

**7.40 — Prop. (p. 16).** Under At pol 1, $F \between G$ iff (i) pairs of strates with a lower bound
meet in a strate, (ii) refinements avoiding $L$ are disjoint. **Lean:** none. Status: *not
formalised*: At pol 1 is not encoded, and the margin rejects it (« On ne veut pas cet axiome »).

**7.41 — Proposition (p. 17).** The same for specious ateliers under At spéc, without (i).
**Lean:** none. Status: *not formalised*: At spéc is not encoded; its form on the lieux is
At CL (spéc), p. 20.

**7.42 — Cor. Main 1 (p. 17).** Under At C, gluing of refinements over $F = \mathrm{Sup}\,F_i$.
**Lean:** `Atelier.AtC`, `Atelier.corMain1_17`, `Atelier.glue_of_bddAbove`,
`Atelier.compat_strates_of_atC` in `Grothendieck/Order/Folder156_7Finish.lean`. Status: *partial*. The version that glues on
sub-figures: a compatible system $F'_i \ll F_i$ ($F'_i$, $F'_j$ inducing the same refinement of
$F_i \cap F_j$) is induced by a unique $F' \ll F$ as soon as the $F'_i$ are majorised, with no
further axiom; under At C this holds for a finite family (At C makes the strates of the $F'_i$
pairwise compatible, At 3 then bounds a finite family). Missing: infinite families, where At C
gives only pairwise compatibility and At 1 needs a bound; and the version that glues on the
strates (At 11 of 156-6), for which the compatibility condition differs. The page gives no
proof; the route is ours.

**7.43 — Corollaire 2 (p. 18).** As At fil, for families filtering for $\ll$ and $\le$.
**Lean:** none. Status: *not formalised*. The page writes only « Énoncé analogue à At fil »;
which order the family filters for (the margin of At fil asks whether $i \le j$ should give $F_i
\ll F_j$ and « prendre Sup pour $\ll$ ??») is not fixed, and the infinite gluing it would rest
on is the open part of 7.42.

**7.44 — Prop. (p. 18).** At supp with a figure $F$ in place of $X$. **Lean:**
`Atelier.AtSupp`, `Atelier.prop_18` in `Grothendieck/Order/Folder156_7Finish.lean`. Status: *proved*, from At supp and At D. A
multistrate $Y \parallel G$ not disjoint from $F$ is not disjoint from some strate $X$ of $F$;
At supp for $X$ and $G \vert X$ gives $Y' \ll X$; At D, for $Y' \ll X$ and each strate $W$ of
$G$ with its least strate in $F$, gives $Y' \parallel G$. The page gives no proof; the Question
that follows invokes At D for the same step. Whether At supp alone suffices is not settled.

**7.45 — Question (p. 18).** When $Y \parallel G$ and $Y$ is not disjoint from $F$, is there $Y'
\ll Y$ with $Y' \ll F$? **Lean:** `Atelier.Question18`, `Ex45.not_question_18`, `Ex45.axioms`,
`Atelier.question_18_of_compat`, `Atelier.question_18_of_atEns` in `Grothendieck/Order/Folder156_7Finish.lean`. Status: *refuted*: no in
general. In the three-element atelier `Ex45` (two incompatible points $a$, $b$, $\ll = \le$),
which satisfies At 1–At 7, At L 1–At L 3, At D and At supp, $\bot \ll a$, $b \parallel \bot$,
$b$ is not disjoint from $a$, and nothing non-empty refines both. Yes when $Y \between F$ (a
strate of a common sub-figure), and yes under At ens, as the page says.

**7.46 — Cor 1–3 (p. 19).** Under At ens ($X \parallel Y$ iff $\mathrm{Omb}\,X \cap
\mathrm{Omb}\,Y = \emptyset$): the same for figures; $x \parallel F$ iff $x \notin
\mathrm{omb}\,F$; $x \parallel y$ iff $x \neq y$ for lieux. **Lean:** `Atelier.AtEns`,
`Atelier.cor1_19`, `Atelier.cor2_19`, `Atelier.cor3_19`, `Atelier.atSupp_of_atEns` in `Grothendieck/Order/Folder156_7Finish.lean`.
Status: *proved*. Direct from At ens, At 3 and At 4, as the page says; also the NB « At ens D
⇒ At supp ».

**7.47 — Cor of At L 2 (p. 20).** For figures, $F \parallel G$ iff their lieux are pairwise
disjoint. **Lean:** `Atelier.cor_atL2_20` in `Grothendieck/Order/Folder156_7Answers.lean`. Status: *proved*.

**7.48 — Cor of At L 3 (p. 20).** Two lieux interior to two distinct strates of a figure are
disjoint. **Lean:** `Atelier.cor_atL3_20` in `Grothendieck/Order/Folder156_7Answers.lean`. Status: *proved*.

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
**Lean:** `ML.lemme1`, `ML.le_of_ombInt_of_bound` in `Grothendieck/Order/Folder156_7ML.lean`;
`ML.lemme1_without_bound_false`, `E73.D` in `Grothendieck/Order/Folder156_7Answers.lean`. Status: *corrected*. The hypothesis
« $X$, $Y$ under a common element » is added: our transcription has an illegible word there,
Book V (scan 026) reads no hypothesis; the proof applies ML 1 to $X \le W \ge Y$, the reading
adds it, and the Lemme A of p. 40 states it. The hypothesis is necessary: on the three-element
datum $\{X, Y, x\}$ (discrete order, $x \ll X$, $x \ll Y$, empty $\parallel$), ML 0–ML 5 hold,
$x \in \mathrm{omb}(X)^\circ \cap \mathrm{omb}\,Y$ and $X \not\le Y$
(`ML.lemme1_without_bound_false`). Read without it, as Book V does, the Lemme is false.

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
**Lean:** `ML.lemme7` in `Grothendieck/Order/Folder156_7ML.lean`; `ML.disj_tilde_lieu` in
`Grothendieck/Order/Folder156_7Atelier.lean`. Status: *proved*. Part a) is `ML.lemme7`; part b)
($\parallel$ is the disjunction of the built atelier on lieux) is `ML.disj_tilde_lieu`.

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
- the atelier $\Phi$ also satisfies At D (`ML.atD`); the page implies it, since p. 22 (c) states
  At L 2 + At L 3 ⇒ At D, now proved for every atelier (`Atelier.atD_of_atL2_atL3`);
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

**7.49 — Lemme A (p. 40).** For $X$, $Y$ under a common element, (i) $X \le Y$, (ii) $X \ll Y$,
(ii bis)–(iv) on $\mathrm{omb}_\Lambda$ are equivalent (the ML Lemme 1 of p. 25 with $\Lambda$).
**Lean:** `MLambdaOrd.at5`, `MLambdaOrd.le_of_intLlD_of_compat` in `Grothendieck/Order/Folder156_234.lean`;
`MLambdaOrd.lemmeA_40`, `MLambdaOrd.ombΛ`, `MLambdaOrd.ombΛInt` in `Grothendieck/Order/Folder156_7Finish.lean`. Status: *proved*: the
five conditions, with $\mathrm{omb}_\Lambda$, under MΛ 0–MΛ 5 and $\ll$ an order, by the
reasoning of Lemme 1 of p. 25 that the page recalls.

**7.50 — Lemme B (p. 40).** $Y \ll X$ gives $Y \mathring{\ll} X' \le X$ for some $X'$.
**Lean:** `MLambdaOrd.exists_intLlD` in `Grothendieck/Order/Folder156_234.lean`. Status: *proved*.

**7.51 — Lemme C (p. 40).** For $Y \ll X \ge X'$: (i) $Y \ll X'$, (i bis)–(iii) on
$\mathrm{omb}_\Lambda$ are equivalent. **Lean:** `MLambdaOrd.ll_of_intLlD` in `Grothendieck/Order/Folder156_234.lean`.
`MLambdaOrd.lemmeC_40` in `Grothendieck/Order/Folder156_7Finish.lean`. Status: *proved*: the four conditions, (iii) ⇒ (i) by MΛ 1.

**7.52 — Corollaire (p. 40).** Five forms of $Y \mathring{\ll} X'$. **Lean:**
`MLambdaOrd.cor_40` in `Grothendieck/Order/Folder156_7Finish.lean`. Status: *proved*, as Cor. 3 of p. 28, as the margin says. In (iv) the
page keeps « $Z \ll X'$ » from p. 28; read $Y \ll X'$.

**7.53 — Lemme A′ (p. 41).** Lemme A with $X \between Y$ in place of a common bound, the relation
$\mathrm{omb}_\Lambda X \cap \mathrm{omb}_\Lambda Y = \mathrm{omb}_\Lambda L$ being posited.
**Lean:** `MLambdaOrd.at5` in `Grothendieck/Order/Folder156_234.lean`; `MLambdaOrd.lemmeA'_41`
in `Grothendieck/Order/Folder156_7Finish.lean`. Status: *proved*: the five conditions under $X \between Y$, with MΛ 5, the axiom the page
posits for it.

**7.54 — Lemme B (p. 41) and its Cor.** $Z \mathring{\ll} X$, $Z \mathring{\ll} Y$, $X \between Y$
give $X = Y$; more generally $X \between Y$, $Z \mathring{\ll} X$, $Z \ll Y$ give $X \le Y$.
**Lean:** `MLambdaOrd.le_of_intLlD_compat` in `Grothendieck/Order/Folder156_234.lean`. Status: *proved*: the Cor, and the
Lemme by the Cor both ways.

**7.15 — Proposition (p. 42).** Characteristic properties MΛ 0–MΛ 5 of the data $(\mathcal{M},
\le, \ll, \between, \Lambda)$ of an atelier with a part $\Lambda$ of multistrates dense for
$\mathring{\ll}$.
**Lean:** `MLambda`, `IntLlD`, `Atelier.prop42` in `Grothendieck/Order/Folder156_7Supports.lean`;
`MLambdaOrd`, `MLambdaOrd.prop42_sufficiency`, `MLambdaOrd.atelier`, `Atelier.prop42_ord` in
`Grothendieck/Order/Folder156_234.lean`. Status: *proved*. Necessity: every atelier with a dense $\Lambda$ satisfies
MΛ 0–MΛ 5, and $\ll$ is an order (`Atelier.prop42`, `Atelier.prop42_ord`); density is used only
for MΛ 2. Sufficiency, with $\ll$ an order as the data of the Théorème-Scholie are (#255,
`MLambdaOrd.prop42_sufficiency`): the parts of $\mathcal{M}$ closed under $\le$ and pairwise
$\between$ form an atelier whose multistrates are the $\tilde X$, with $\tilde\Lambda$ dense.
The page gives no proof (pp. 43–49 end on « Non », « on tourne en rond »); ours follows the
construction of $\Phi$ of pp. 35–36 with the Lemmes A, B, C, A′ of pp. 40–41. MΛ 1 is taken
with $X' \le X$, as on p. 39 and in Book V; our transcription of p. 42 reads $X' \ll X$. Without
order axioms on $\ll$ (the structure `MLambda`) sufficiency is trivially false.

**7.55 — Lemme 1 (p. 48).** In the attempt of pp. 43–49: a) $X \parallel_\mathcal{M} Y$ iff
$X \between Y$ and $\tilde X \cap \tilde Y = \emptyset$; b) on $\Lambda$ the two disjunctions agree.
**Lean:** none. Status: *not formalised*: part of the attempt the page abandons (« on tourne en
rond »), superseded by 7.15.

**7.56 — Lemmes 2 and 3 (p. 49).** Disjunction of refinements tested on $L$; $\mathrm{omb}_\Lambda
X \cap \mathrm{omb}_\Lambda Y = \mathrm{omb}_\Lambda L$. **Lean:** none. Status: *not
formalised*: the axiom MΛ 6 is posited. « Je n'arrive pas à la prouver », « Je n'y arrive pas
non plus »; the page then proposes to add both as an axiom MΛ 6 and drops the attempt (« On
tourne en rond »). Whether MΛ 0–MΛ 5 of p. 47 imply them is not settled.

**7.57 — Proposition (p. 54).** Conditions for the canonical morphism $F \mapsto
\mathrm{multomb}\,F$, $\mathfrak{F} \to \mathrm{Fig}(\mathcal{L})$, to be an embedding onto a
specious sub-atelier. **Lean:** none. Status: *not formalised*: the conditions are read only in
part.

**7.58 — Lemme 1 (p. 55).** For $\Lambda$ dense, $\varphi_\Lambda$ induces bijections
$\mathrm{Ssfig}(F) \to \mathrm{Ssfig}(\varphi_\Lambda F)$. **Lean:** `Atelier.le_iff_ombΛ`,
`Atelier.multombΛ_injOn`, `Atelier.subFam_multombΛ`, `Atelier.exists_multombΛ_eq` in `Grothendieck/Order/Folder156_7Finish.lean`.
Status: *proved*: the argument of (1.53) in 156-6 (6.6, `Grothendieck.Folder156_6.Atelier.exists_multomb_eq`)
with $\Lambda$ for the lieux, as the page says (« Ça a été vu pour $\Lambda = \mathcal{M}$ »).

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
**Lean:** `Atelier.lemme1_89` in `Grothendieck/Order/Folder156_7Atelier.lean`;
`Atelier.lemme1_89_of_atL` in `Grothendieck/Order/Folder156_7Answers.lean`. Status: *proved*. Under At L 2, At L 3 (At D,
which Lean first added, follows from them by p. 22 (c): `Atelier.atD_of_atL2_atL3`).
$\Rightarrow$ by At D₀, as on the page; $\Leftarrow$ puts each lieu in its least strate and uses
At L 2, At L 3 (the page only says « utilise L2, L3 »).

**7.22 — Lemme 2 (p. 89).** For $Y \ll X$: a) $Y \mathring{\ll} X$ iff $Y^\circ \subset
X^\circ$; b) $Y \in X^\circ$ iff the interiors of all strates of $Y$ are in $X^\circ$.
**Lean:** `Atelier.lemme2a_89`, `Atelier.lemme2b_89` in `Grothendieck/Order/Folder156_7Atelier.lean`;
`Atelier.lemme2a_89_of_atL`, `Atelier.lemme2b_89_of_atL` in `Grothendieck/Order/Folder156_7Answers.lean`. Status: *proved*.
Under At L 1–At L 3, as on the page (At D follows from At L 2, At L 3). a) $\Leftarrow$ follows p. 90 ($X^\circ \neq \emptyset$), with At 5 in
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
`Grothendieck/Order/Folder156_7Atelier.lean`; `Atelier.thm93_a_atelier_of_atL`,
`Atelier.thm93_d_atelier_of_atL` in `Grothendieck/Order/Folder156_7Answers.lean`. Status: *corrected*: (a), (b) for suprema
and (d) proved, (b) for infima and (c) refuted. The author had already withdrawn the formal
Lemme of p. 96 (« ? Faux » in its margin) and Lemme 3 of p. 97 (« Faux », then « Rideau… » on
p. 98). First for the formal lemma of p. 96 ($\parallel$ symmetric and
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
`thm93_diff_false_cycle_atelier`). What Book V, *Tame topology and finite figures*, working
version of 15 December 2026, chapter `06af_support_counterexamples.tex` (AI-produced, no human
review), claims about these ateliers is now checked in Lean. (d) is proved for ateliers by #230 (`Atelier.thm93_d_atelier`, under At L 2,
At L 3, At D: $S_{\tilde G} = \mathrm{supp}\,G = \mathrm{Supp}_\mathcal{M} \tilde G$), by his
argument of p. 94, which reduces it to the corollary of Lemme 1 of p. 89, here proved
(`Atelier.disj_iff_interior`, `Atelier.cosupp_deplM` in `Grothendieck/Order/Folder156_7Supports.lean`). So (a), (b) for suprema
and (d) hold for ateliers; (b) for infima and (c) are false. At D is redundant in (a) and (d):
it follows from At L 2, At L 3 (`Atelier.thm93_a_atelier_of_atL`,
`Atelier.thm93_d_atelier_of_atL`).

**7.24 — Lemme 3 (pp. 93–94).** If $B \cup \{X\}$ is admissible (pairwise compatible) and
$X^\circ \subset S_B$, then $X \in B$.
**Lean:** `lemme97_1` in `Grothendieck/Order/Folder156_7ML.lean`; `Atelier.lemme3_94`,
`Atelier.interior_nonempty` in `Grothendieck/Order/Folder156_7Atelier.lean`; `Atelier.lemme3_94_of_atL` in
`Grothendieck/Order/Folder156_7Answers.lean`. Status: *proved*. For ateliers, under At L 1–At L 3 (#221; the At D first added
follows from At L 2, At L 3); before, only its formal form (Lemme 1 of p. 97, with divisibility and Lemme 4
as hypotheses). His proof (p. 94). $X^\circ \neq \emptyset$ comes from At L 1 via At L 2, At L 3:
an interior lieu of $X$ is disjoint from $\partial X$.

**7.25 — Lemme 4 (pp. 93–95).** For distinct compatible multistrates $X$, $Y$, every element of
$X^\circ$ is disjoint from every element of $Y^\circ$.
**Lean:** `Atelier.lemme4_95` in `Grothendieck/Order/Folder156_7Atelier.lean`. Status: *proved*. Under At D only. His proof; in
the case $L = Y$ it needs $Y' \ll Y$ (At D₀), which Book V reads and ours hesitates on (p. 95).

**7.59 — Lemme (p. 96).** The formal Lemme: $\parallel$ symmetric and antireflexive, non-empty
parts $A_i$ pairwise $\parallel$, $S_J = \mathrm{Supp}\bigcup_{i \in J} A_i$; (a)–(d) as in 7.23.
**Lean:** `thm93_a`, `thm93_sup`, `thm93_d`, `thm93_inf_false`, `thm93_diff_false`, `SJ` in
`Grothendieck/Order/Folder156_7ML.lean`. Status: *corrected*. The margin has « ? Faux »; (a), (b)
for suprema, (d) proved, (b) for infima and (c) refuted, as in 7.23.

**7.60 — Lemmes 1 and 2 (p. 97).** $S_{\{i\}} \subset S_B \Rightarrow i \in B$; for disjoint $B$,
$C$, every element of $S_B$ is $\parallel$ to every element of $S_C$. **Lean:** `lemme97_1`,
`lemme97_2` in `Grothendieck/Order/Folder156_7ML.lean`. Status: *proved*. His proofs.

**7.26 — Lemme 3 (p. 97).** For supports, $S \parallel S' \Rightarrow S' = (S \vee S') \cap \complement
S$ — the orthomodular law.
**Lean:** `path_lemma3_false`, `path_supports` in `Grothendieck/Order/Folder156_7.lean`. Status:
*refuted*. Marked « Faux » in the margin of p. 97 and refuted on p. 98 by the author on the path $A' - A - B - B'$: $\{A\}$, $\{B\}$ are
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
it checks the lemma only on a realisation by points, and that version is not settled. The
witness is degenerate in one respect: $F = \tilde P \preccurlyeq \tilde X$ holds because the
cosupports of $\tilde P$ and $\tilde X$ are both empty ($\tilde z$ meets $\tilde q$, $\tilde u$,
$\tilde y$), so « same support » carries no information there. The definition of p. 100 is met
as written; the author's intended reading by points ($\vert F \vert = \vert X \vert$) is not
tested by it.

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

**7.61 — Cor. de Mag 4″ (p. 102).** $X \between Y$, $X \neq Y$ give $X \mathbin{\vert\circ\vert} Y$.
**Lean:** `MagSpec.io_of_compat` in `Grothendieck/Order/Folder156_7Supports.lean`. Status:
*proved*.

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
| 7.1 | 8 | Proposition 1 | At 1–At 7; At L 3, At CL for `⇐` | `Atelier.prop1_8`, `Atelier.prop1_8_mp`, `Atelier.prop1_8_mpr`, `Atelier.not_prop1_8Mpr_N7` | corrected | `⇒` in every atelier. `⇐` false from At 1–At 7 (the margin's simplicial example, `N7`); true under At L 3 and At CL (spéc). |
| 7.33 | 8 | Cor. Main 1 | At D | `Atelier.corMain1_8` | proved | For figures, strate by strate (At D₀). The page derives it from At CD 1. |
| 7.34 | 8 | Cor. Main 2 | At D | `Atelier.corMain2_8` | proved | `F' ∥ G' ⟺ F'_L ∥ G'_L`; `⇐` is At D carried to figures. |
| 7.35 | 9 | Cor. 1–3 | At D | `Atelier.corMain2_8`, `Atelier.cor2_9`, `Atelier.corMain1_8` | proved | Cor. 1 is Propriété 1'₀ (= 7.34); Cor. 3 is 7.33. |
| 7.36 | 9 | Corollaire 4 (margin) | At D | `Atelier.lemme2_21` | proved | `F'_L = ∅ ⇒ F' ∥ L`: the `⇒` of 7.3. |
| 7.37 | 14 | Proposition | At C | `Atelier.prop1_8_mp`, `Atelier.not_prop1_8Mpr_N7`, `Atelier.prop1_8_mpr` | corrected | The statement of 7.1 again, aimed at by At C; same verdict. |
| 7.38 | 16 | Proposition | At D | `Atelier.corMain2_8` | proved | The statement of 7.34, aimed at by At D (p. 15). |
| 7.39 | 16 | Cor. Main 1 (At D₀) | At D | `Atelier.corMain1_8` | proved | The statement of 7.33. |
| 7.40 | 16 | Prop. | At pol 1 | — | not formalised | At pol 1 not encoded; the margin rejects it (« On ne veut pas cet axiome »). |
| 7.41 | 17 | Proposition | At spéc | — | not formalised | At spéc not encoded (its lieux form is At CL, p. 20). |
| 7.42 | 17 | Cor. Main 1 | At C | `Atelier.corMain1_17`, `Atelier.glue_of_bddAbove` | partial | Gluing on sub-figures: finite families under At C; any majorised family. Infinite families under At C, and the gluing on strates, open. |
| 7.43 | 18 | Corollaire 2 | At fil | — | not formalised | Only « Énoncé analogue à At fil »: the filtering order is not fixed, and it rests on the open part of 7.42. |
| 7.44 | 18 | Prop. | At supp, At D | `Atelier.prop_18` | proved | With At D, which the page's Question invokes for this step; At supp alone not settled. |
| 7.45 | 18 | Question | At D, At L 1 | `Ex45.not_question_18`, `Atelier.question_18_of_compat`, `Atelier.question_18_of_atEns` | refuted | No in general (`Ex45`, with At L 1–3, At D, At supp); yes for `Y ≬ F` and under At ens. |
| 7.46 | 19 | Cor 1–3 | At ens | `Atelier.cor1_19`, `Atelier.cor2_19`, `Atelier.cor3_19`, `Atelier.atSupp_of_atEns` | proved | Direct, and the NB At ens ⇒ At supp. |
| 7.47 | 20 | Cor (At L 2) | At L 2 | `Atelier.cor_atL2_20` | proved | At L 2 for figures. |
| 7.48 | 20 | Cor (At L 3) | At L 3 | `Atelier.cor_atL3_20` | proved | Strates of one figure are compatible. |
| 7.2 | 21 | Lemme 1 | At 1–At 7 | `Atelier.lemme1_21` | proved | The hypotheses `P ≤ Q`, `x ∈ omb Q` are not needed. |
| 7.3 | 21 | Lemme 2 | At 1–At 7, At D for `⇒` | `Atelier.lemme2_21` | proved | `⇒` completed from « by At D ». |
| 7.4 | 25 | Lemme 1 | ML 0–ML 2 | `ML.lemme1`, `ML.lemme1_without_bound_false` | corrected | Without « `X`, `Y` under a common element » (Book V reads none; ours illegible) false on three elements; with it, proved. |
| 7.5 | 26 | Corollaire | ML 1, ML 2 | `ML.cor26`, `ML.ml3_isLeast` | proved | With the NB of p. 26: the strate of ML 3 is least. |
| 7.6 | 27 | Lemme 2 | ML 1 | `ML.lemme2_ll`, `ML.lemme2` | proved |  |
| 7.7 | 28–29 | Corollaires 1–4 | ML 0–ML 3 | `ML.cor1_28`, `ML.cor2_28`, `ML.cor3_28`, `ML.cor4_29` | proved | Corollaire 4 is At 7. |
| 7.8 | 29–30 | Lemme 3 | ML 0, ML 1, ML 5 | `ML.lemme3` | proved |  |
| 7.9 | 30 | Lemme 4 | ML 0, ML 2, ML 4 | `ML.lemme4` | proved |  |
| 7.10 | 30–31 | Lemme 5 | ML 0, ML 1, ML 4, ML 5 | `ML.lemme5` | proved |  |
| 7.11 | 32 | Lemme 6 | ML 0–ML 4 | `ML.lemme6`, `ML.lemme6_cor` | proved | Compare `le_of_compat_of_intLe` (156-8). |
| 7.12 | 32 | Lemme 7 | ML 0, ML 4 | `ML.lemme7`, `ML.disj_tilde_lieu` | proved | a) and b), b) in the built atelier. |
| 7.13 | 33 | Lemme 8 | ML 0, ML 2, ML 4 | `ML.lemme8` | proved | Disjunction in the built atelier iff all lieux pairwise `∥`. |
| 7.14 | 33–37 | Théorème-Scholie | ML 0–ML 5 | `theoreme_scholie`, `ML.atelier`, `ML.isSousAtelier_phi`, `Atelier.toML`, `Atelier.sous_atelier`, `ML.atD`, `Atelier.atD_of_atL2_atL3` | proved | Both directions. Necessity uses only At L 1, At L 3. `Φ` also satisfies At D, as p. 22 (c) implies. Non-emptiness added to sous-ateliers; `X̃` for the page's `{{X}}`. |
| 7.49 | 40 | Lemme A | MΛ | `MLambdaOrd.lemmeA_40`, `MLambdaOrd.at5` | proved | All five conditions, with `omb_Λ`. |
| 7.50 | 40 | Lemme B | MΛ | `MLambdaOrd.exists_intLlD` | proved |  |
| 7.51 | 40 | Lemme C | MΛ | `MLambdaOrd.lemmeC_40`, `MLambdaOrd.ll_of_intLlD` | proved | All four conditions. |
| 7.52 | 40 | Corollaire | MΛ | `MLambdaOrd.cor_40` | proved | As Cor. 3 of p. 28; (iv) read with `Y` for the page's `Z`. |
| 7.53 | 41 | Lemme A′ | MΛ 5 | `MLambdaOrd.lemmeA'_41` | proved | All five conditions under `X ≬ Y`, with MΛ 5, which the page posits for it. |
| 7.54 | 41 | Lemme B | MΛ 5 | `MLambdaOrd.le_of_intLlD_compat` | proved | Its Cor directly; Lemme B by the Cor both ways. |
| 7.15 | 42 | Proposition | MΛ | `MLambda`, `Atelier.prop42`, `MLambdaOrd.prop42_sufficiency`, `Atelier.prop42_ord` | proved | Both directions with `≪` an order (#255); the page gives no proof of sufficiency. MΛ 1 with `X′ ≤ X` (p. 39). |
| 7.55 | 48 | Lemme 1 | MΛ | — | not formalised | Part of the attempt of pp. 43–49 that the page abandons. |
| 7.56 | 49 | Lemmes 2 and 3 | MΛ | — | not formalised | Axiom MΛ 6 posited: « Je n'arrive pas », the page adds them as MΛ 6 and drops the attempt. |
| 7.57 | 54 | Proposition | At L | — | not formalised | The conditions are read only in part. |
| 7.58 | 55 | Lemme 1 | `Λ` dense | `Atelier.exists_multombΛ_eq`, `Atelier.multombΛ_injOn`, `Atelier.subFam_multombΛ` | proved | The argument of (1.53) of 156-6, with `Λ` for the lieux. |
| 7.16 | 76 | Lemme | (iii)_𝓜 | `lemme76`, `lemme76_converse`, `lemme76_converse_false` | proved | Converse when `B` is a support; false otherwise. |
| 7.17 | 76 | Corollaire | (iii)_𝓜 | `cor76`, `cor76_injective` | proved |  |
| 7.18 | 78 | Lemme 2 | (iii)_𝓜, Hyp | `lemme2_78`, `hyp77_iff` | proved | (vi a)_𝓜 not needed. Hyp′ for intersections not formalised. |
| 7.19 | 80 | Proposition | Supp¹_P, Supp²_P | `img_supp`, `img_cosupp`, `subset_supp_iff`, `supp_subset_supp_iff`, `orth_iff`, `supportsIso`, `supportsIso_cosupp` | proved |  |
| 7.20 | 86 | Corollaire | At D, At supp | `Atelier.cor86` | proved | `Y_{∂X} = ∅` read as `Y ∥ ∂X` (p. 89). The axiom is « un peu artificiel » (margin). |
| 7.21 | 89 | Lemme 1 | At L 2, At L 3 | `Atelier.lemme1_89`, `Atelier.lemme1_89_of_atL` | proved | At D follows from At L 2, At L 3 (`atD_of_atL2_atL3`). |
| 7.22 | 89 | Lemme 2 | At L 1–At L 3 | `Atelier.lemme2a_89`, `Atelier.lemme2b_89`, `Atelier.lemme2a_89_of_atL`, `Atelier.lemme2b_89_of_atL` | proved | Partly on the lieux, not by the restrictions of pp. 90–91. Without At D. |
| 7.23 | 93 | Théorème | At L 1–At L 3 | `thm93_a`, `thm93_sup`, `thm93_d`, `Atelier.thm93_a_atelier`, `Atelier.thm93_sup_atelier`, `Atelier.thm93_d_atelier`, `thm93_inf_false_atelier`, `thm93_diff_false_atelier`, `thm93_diff_false_cycle_atelier`, `cliqueAtelier_axioms` | corrected | (a), (b) for suprema and (d) proved; (b) for infima and (c) false for ateliers (clique ateliers satisfy At 1–7, At L 1–3, At CL, At D). The author marks the formal Lemme « ? Faux » (p. 96). |
| 7.24 | 93–94 | Lemme 3 | At L 1–At L 3 | `Atelier.lemme3_94`, `Atelier.interior_nonempty`, `lemme97_1`, `Atelier.lemme3_94_of_atL` | proved | `B ∪ {X}` admissible. Without At D. |
| 7.59 | 96 | Lemme (formal) | `∥` symmetric, antireflexive | `thm93_a`, `thm93_sup`, `thm93_d`, `thm93_inf_false`, `thm93_diff_false`, `SJ` | corrected | Marked « ? Faux » by the author. (a), (b) for suprema, (d) proved; (b) for infima, (c) refuted. |
| 7.25 | 93–95 | Lemme 4 | At D | `Atelier.lemme4_95` | proved | His proof; needs `Y′ ≪ Y` on p. 95. |
| 7.60 | 97 | Lemmes 1 and 2 | formal lemma | `lemme97_1`, `lemme97_2` | proved | His proofs. |
| 7.26 | 97 | Lemme 3 | symmetric relation; At L 1–3 | `path_lemma3_false`, `lemme3_97_false_atelier` | refuted | Refuted on p. 98 by the author. At L 1 does not restore it (`lemme3_97_false_atelier`). |
| 7.27 | 99 | Lemme | At L 1–3, At CL, At D | `lemme99_false`, `Atelier.Lemme99`, `Atelier.Lemme99Int` | refuted | False for ateliers, either `X°`: nine-element ML datum. The realisation-by-points version is not settled. |
| 7.28 | 100 | Corollaire | At L 1–3, At CL, At D | `lemme99_false`, `Atelier.Cor100` | refuted | Same counterexample. |
| 7.29 | 101–103 | Proposition 1 | Mag 5″ | `MagSpec.prop1_103` | proved | « Tautologique ». |
| 7.61 | 102 | Cor. de Mag 4″ | Mag 4″ | `MagSpec.io_of_compat` | proved | Compatible distinct elements are interiorly disjoint. |
| 7.30 | 103–104 | Proposition 2 (?) | Mag 1″, 2″, 5″ | `MagSpec.prop2_103_mp`, `prop2_103_mpr_false` | corrected | `⇒` his proof. `⇐` false even with divisibility (`N6`). |
| 7.31 | 104 | Lemme | condition C, Mag 3″ | `MagSpec.lemme104` | proved | For all lieux of `X′`, not only interior ones. |
| 7.32 | 104–105 | Proposition (?) | Mag 5″ | `MagSpec.prop104_mp`, `prop104_mpr_false` | corrected | `⇒` holds. `⇐` false even with divisibility (`N6`). |

Rows 7.33–7.61 were added after the review of 20 December (labelled statements the first
inventory left out); they are numbered after the existing rows and placed at their page. The
struck statements of pp. 7, 8 (Cor 1, Cor 2) and 44 stay out.

## 5. Divergences and doubts

1. **False** (7.4, p. 25). The hypothesis of Lemme 1 is illegible in ours and absent in Book V;
   without « under a common element » the Lemme is false (`ML.lemme1_without_bound_false`), so
   the hypothesis the reading adds after the proof and the Lemme A of p. 40 is forced
   (`ML.lemme1`).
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
   needs only At L 1 and At L 3, and $\Phi$ satisfies At D as well (`ML.atD`), as the page's
   p. 22 (c) implies (At L 2 + At L 3 ⇒ At D, `Atelier.atD_of_atL2_atL3`). Non-emptiness is
   added to the conditions (i)–(iii) of a sous-atelier (`ML.IsSousAtelier`), and $\{\{X\}\}$ in
   (iii) is read $\tilde X$.
9. **Gap** (7.3, 7.21, pp. 21, 89). One direction is only « by At D » or « utilise L2, L3 »;
   completed (`Atelier.lemme2_21`, `Atelier.lemme1_89`).
10. **Misprint** (7.25, p. 95). Our transcription reads $Y' \le Y$ where the proof needs $Y' \ll
    Y$ (Book V's reading, `Atelier.lemme4_95`).
11. **Gap** (7.23 (d), p. 93). The page takes the corollary of Lemme 1 of p. 89 for granted; it
    is proved, and (d) holds for ateliers (`Atelier.thm93_d_atelier`).
12. **False** (7.1, p. 8). The converse, wished for and posited as At CD 1, is false from At 1–At 7
    (`Atelier.not_prop1_8Mpr_N7`, the margin's simplicial example); it holds under At L 3 and
    At CL (spéc) (`Atelier.prop1_8_mpr`).
13. **Gap** (magasin spécial, pp. 101–105). Mag 1″–Mag 3″ are not written on the page; `MagSpec`
    takes them as the variants of Prat Λ 1, 3, 4 (p. 51) with $\Lambda = \mathcal{M}$, Mag 3″
    with $X' \le X$. Mag 5″ is read with conclusion $X' \mathbin{\vert\circ\vert} Y'$ where the
    page writes $X \mathbin{\vert\circ\vert} Y$. Checked by hand.
14. **Gap** (7.27, p. 100). The subdivision $F \preccurlyeq X$ is encoded as $F \ll X$ with the
    same support (`Atelier.Subdiv`), as p. 100 suggests. Checked by hand.
15. **Gap** (p. 22 (c)). At L 2 + At L 3 ⇒ At D is stated without proof; it holds
    (`Atelier.atD_of_atL2_atL3`), so the At D added next to At L 2 and At L 3 in 7.21–7.24 is
    redundant.
