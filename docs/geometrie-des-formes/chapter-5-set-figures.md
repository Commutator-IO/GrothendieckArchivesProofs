# Chapter V — Algèbre des figures: figures of sets (folder 156-5)

*Algèbre des figures*, chapter V, handwritten notes of 14–18 June 1986, folder 156-5 (48 pages).
Lean: `Grothendieck/Order/Folder156_5.lean` (pp. 12–14, 38–48),
`Grothendieck/Order/Folder156_5Sets.lean` (p. 31), `Grothendieck/Order/Folder156_5Model.lean`
(pp. 1–11 and the true parts of p. 31), `Grothendieck/Order/Folder156_5Contree.lean` (pp. 7–46:
compatibility, refinement, subdivision, intersection, the Lemme of p. 40 for topological spaces,
and the set model of the axioms C), `Grothendieck/Order/Folder156_234.lean` (point (d) of the
Lemme of p. 40).
[Back to the register](README.md).

## 1. What the chapter does

Between the first mouture of the *Analysis situs* (156-4) and the second (156-6), the chapter
builds the poorest model of the axioms C: a *figure* of a set $L$ is an *admissible family* of
parts of $L$ — every point of its support lies in a least member, and every member $A$ has a
non-empty open stratum $A^\circ = A \smallsetminus \bigcup_{B \subsetneq A} B$. Sub-figure,
refinement $\ll$ and subdivision $\preccurlyeq$ are defined on such families and the axioms are
checked one by one. On 18 June (p. 36) the author sees that a figure is a part $S \subset L$ with
an « ultra-topologie », a topology where every union of closed sets is closed — an Alexandrov
topology, that is a preorder, the members being the closures of the points — and the comparisons
become closed subspace, continuous inclusion and finer topology. The last problem, extending a
subdivision of a member to the whole figure, becomes gluing two topologies along a closed set
(pp. 38–48), where the author corrects himself several times (« c'est faux !! », « ultra faux »).

Mathlib has Alexandrov topologies and specialisation preorders, `LowerSet`, closure operators;
it has no admissible families. The setting chosen: figures as finite families
`Finset (Finset L)` with the folder's own definitions (`Sets.IsFigure`, `Sets.SubFig`,
`Sets.Raff`, `Sets.Subd`) for page 31; figures as `Set (Set L)` for pages 12–14; and, for pages
38–48, ultra-topologies encoded directly by their specialisation preorders (closed sets are the
down-closed sets, a finer topology has a smaller preorder).

## 2. Setting and notation

| His term | Current name | Lean |
|---|---|---|
| strate ouverte $A^\circ$ (p. 1) | — | `stratum`, `Sets.ostrat` |
| famille admissible, figure (pp. 1–4) | poset-stratified set; Alexandrov space | `Admissible`, `Sets.IsFigure` |
| support $\vert F \vert$ | union of the members | `Sets.supp` |
| sous-figure (p. 6) | closed sub-family | `SubFig`, `Sets.SubFig` |
| compatible (p. 7) | sub-figures of a common figure | `Compatible` |
| multiplicité (p. 11) | figure with a greatest member | `Mult` |
| raffinement $F \ll G$ (pp. 19–22, form a)) | — | `Sets.Raff` |
| subdivision $F \preccurlyeq G$ (pp. 22–23) | refinement with the same support | `Sets.Subd` |
| $\varphi(A)$, least member containing $A$ | — | `Sets.IsPhi` |
| subdivision induite $F''.G$ (p. 29) | trace | `Sets.trace` |
| ultra-topologie (p. 36) | Alexandrov topology, specialisation preorder | a relation `r` with `IsPre` |
| fermé | down-closed set | `DownClosed` |
| topologie recollée $\tau'$ (pp. 40–41) | glued topology | `glue` |
| $\mathfrak{T}$ (p. 40) | topologies finer than $\tau$ inducing $\tau'_0$ | `Admits` |

## 3. Results, in the order of the pages

**5.1 — Proposition 1 (pp. 1–2).** For a family $F$ of parts of a set, equivalent: 1° every
point of $\vert F \vert$ lies in a least member; 2° α) $A \cap B$ is the union of the members it
contains and β) every point lies in an open stratum; 3° γ) the open strata partition $\vert F
\vert$, δ) every member is a union of open strata, η) $A^\circ \subset B$, $A^\circ \neq \emptyset$
imply $A \subset B$. Admissible means 1° with non-empty open strata.
**Lean:** `Cond1`, `CondAlpha`, `CondBeta`, `CondGamma`, `CondDelta`, `CondEta`,
`prop1_one_iff_two`, `prop1_two_three`, `prop1_three_one`, `least_of_mem_stratum`,
`admissible_iff` in `Grothendieck/Order/Folder156_5Model.lean`. Status: *proved*. For any family of parts of any set. 1° and
β) are stated for points of $\vert F \vert$; both transcriptions write « $x \in L$ » and « $x \in
\mathfrak{L}$ » (divergence 6). $\partial A$ uses strict inclusion (both write $B \subset A$). His
proof: the key step 2° ⇒ 3° is that a point of $A^\circ$ lying in $B$ lies in a member $C \subset
A \cap B$, which cannot be strictly inside $A$.

**5.2 — Proposition (pp. 6–7).** For $\Psi \subset F$, $F$ admissible: $\Psi$ is closed in $F$
(a sub-figure) iff $\Psi$ is admissible and its partition into open strata is induced by that of
$F$ on $\vert \Psi \vert$.
**Lean:** `stratum_subFig`, `admissible_of_subFig`, `Rel`, `SubfamCondB`, `prop_p6` in `Grothendieck/Order/Folder156_5Model.lean`.
Status: *proved*. b) ⇒ a) needs neither the saturation of $\vert \Psi \vert$ added in the margin
nor more than $R_\Psi \subset R_F$. His proof: a closed sub-family has the same open strata and
least members (p. 6); for b) ⇒ a), a point of $B^\circ$ lies in some $C^\circ$ of $\Psi$, in
$B^\circ$'s class, and $C = B$ by η) and leastness.

*Unlabelled, pp. 10–11 (not in the count).* The set model of the axioms C of the first mouture:
the admissible families ordered by sub-figure satisfy C 1 (a bounded family has its union for
supremum) and C 2 (a figure is the supremum of its multiplicities $F_A$, which are irreducible).
With 5.3–5.10 (#232) it also satisfies C 3, C 5, C 6 (a)(b)(c), C 7₀, C 8 (0) and C 8 of the
fifth start of 156-4, with $\preccurlyeq$ an order (`setFig_axioms`); C 4 fails (`not_C4`). C 6
(b), (c), C 8 (0) and C 8 are not stated on the page (p. 26 says only « C8 trivial »); C 8 is
taken in the form of 156-4, p. 86. The model fails C 4 because of the multiplicity $\{L\}$, which
is comparable to no other (5.14), not for a deep reason; so readers of chapter IV should not take
`not_C4` as a defect of the whole axiom list, and the model does not test the infimum results of
156-4 under the full list. Whether restricting to proper parts of $L$ restores C 4 is not
checked.
**Lean:** `SetFig`, `setFig_c1`, `setFig_c2`, `isLUB_union`, `val_eq_union`, `irred_restrict` in
`Grothendieck/Order/Folder156_5Model.lean`; `setFig_c3`, `disj_iff`, `setFig_c5`, `setFig_c6a`,
`setFig_c6b`, `setFig_c6c`, `admissible_extend`, `subd_extend`, `setFig_c7₀`, `setFig_c8₀`,
`setFig_c8`, `setFig_isOrder`, `setFig_axioms` in `Grothendieck/Order/Folder156_5Contree.lean`.

*Scholie (p. 7, not in the count).*

**5.3 — Proposition (pp. 7–11).** For admissible $F$, $G$, equivalent forms of their
compatibility: a) $F \cup G$ is admissible and $F$, $G$ are sub-figures of it (a′) they are
sub-figures of a common figure); b), c) conditions on $F \cap G$ and on the least members; d) the
« Remarque à prop. p. 7 » of p. 11.
**Lean:** `CompatA`, `CompatB`, `CompatC`, `CompatD`, `prop_p7`, `compatA_of_compatible`,
`compatB_of_compatA`, `compatC_of_compatB`, `compatA_of_compatC`, `compatD_of_compatA`,
`compatC_of_compatD` in `Grothendieck/Order/Folder156_5Contree.lean`. Status: *proved*. His chain a′) ⇔ a) ⇒ b) ⇒ c) ⇒ a) is
followed; d), with no proof on the page, is a) ⇒ d) ⇒ c), as in the reading. In b) ⇒ c) both
transcriptions read the intersection closed « dans $\Psi$ »; the argument needs $\mathfrak{L} \cap
\Psi$ closed in $\mathfrak{L}$ (divergence 7).

**5.4 — Corollaires 1–3 (pp. 9–10).** For compatible $F$, $G$: 1) they induce the same figure on
$\vert F \vert \cap \vert G \vert$; 2) $F \subset G$ iff $\vert F \vert \subset \vert G \vert$;
3) unions of compatible figures.
**Lean:** `cor1_p9`, `cor2_p9`, `cor3_p10`, `strataFam`, `compatible_strataFam_iff`,
`cor1_p9_converse_false` in `Grothendieck/Order/Folder156_5Contree.lean`. Status: *proved*. Cor. 1 from 5.2 applied in $F \cup
G$, Cor. 2 from c), not through the Scholie of p. 7, Cor. 3 from a). The converse of 1) is false,
as the page says: $\mathfrak{L}$ and $\mathfrak{L}^\circ$ are compatible only if equal
(`compatible_strataFam_iff`), with the example $\{\{p\}, \{p, q\}\}$ (`cor1_p9_converse_false`,
ours).

**5.14 — Prop. (p. 13).** If card $L \le 1$, $\mathcal{M}$ is connected; if card $L \ge 1$ (read
$> 1$), the multiplicities with a minimal element lie in one component; hence, for finite figures,
$\mathcal{M}$ is connected, and C 4 of the first mouture is automatic (p. 14).
**Lean:** `sameComp_univ`, `not_compatible_univ`, `not_C4` in
`Grothendieck/Order/Folder156_5.lean`. Status: *refuted*. The first half is right. The second and
its consequence fail for every $L$ with two points, already with finite figures: the multiplicity
$\{L\}$ is alone in its component (`sameComp_univ`), and $\{L\}$, $\{\{x\}\}$ are incompatible
multiplicities in different components (`not_C4`). The NB of p. 14 ($F \boxtimes G$ and its open
strata) is not formalised.

**5.5 — Proposition (pp. 19–22).** Equivalent forms of $F \ll G$: a) every $A \in F$ has a
least member $\varphi(A)$ of $G$ containing it, and $A \cap B$ is a union of members of $F$; b),
b′) through the open strata; b″) (margin of p. 21). $\ll$ is an order (p. 22).
**Lean:** `Raff`, `RaffB`, `RaffB'`, `RaffSpec`, `prop_p19`, `raff_iff_spec`, `raff_of_subFig`,
`raff_refl`, `raff_trans`, `raff_antisymm` in `Grothendieck/Order/Folder156_5Contree.lean`. Status: *proved*. His proof: a) ⇒ b)
(p. 20, $A^\circ \subset \varphi(A)^\circ$), b) ⇒ b′) by the marginal lemma of p. 20, b′) ⇒ a)
(p. 21); b″) proved directly. The page writes « $A \cap F$ » for $A \cap B$.

**5.15 — Corollaire (p. 21).** Condition b) of 5.5 is equivalent to b′): every $A^\circ$ lies in
some $B^\circ$, and $A^\circ \subset B$ implies $A \subset B$.
**Lean:** `RaffB'`, `prop_p19` (second conjunct) in `Grothendieck/Order/Folder156_5Contree.lean`.
Status: *proved*, by the marginal lemma of p. 20, as in 5.5.

**5.6 — Proposition (pp. 22–23).** For $F \ll G$, equivalent: a) $F$ is maximal among the
refinements of $G$ (a subdivision); b) $\vert F \vert = \vert G \vert$; c) every open stratum of
$G$ is a union of open strata of $F$ (margin of p. 23).
**Lean:** `Subd`, `MaxRaff`, `StrataUnion`, `prop_p22`, `raff_union`, `pts`, `nb_p26` in `Grothendieck/Order/Folder156_5Contree.lean`.
Status: *proved*. His argument for a) ⇒ b): for $x \in \vert G \vert \smallsetminus \vert F
\vert$, $F \cup \{\{x\}\}$ refines $G$ (Corollaire of p. 23, `raff_union`). In a) ours reads
« élément maximal », Book V « minimal »; the proof needs maximal.

**5.16 — Corollaire (p. 23).** Two compatible figures refining $G$ have a union refining $G$.
**Lean:** `raff_union` in `Grothendieck/Order/Folder156_5Contree.lean`. Status: *proved*; used in
5.6, a) ⇒ b). The NB of p. 24 is not formalised.

**5.7 — Proposition (p. 25).** $F \ll G$ iff $F$ is a sub-figure of a subdivision of $G$.
**Lean:** `prop_p25` in `Grothendieck/Order/Folder156_5Contree.lean`. Status: *proved*. His proof, with $G' = F \amalg
\coprod_{x \in \vert G \vert \smallsetminus \vert F \vert} \{\{x\}\}$ (Book V reads $\vert F \vert
\smallsetminus \vert G \vert$ and « de $F$ »; ours, which the proof needs, is kept).

**5.8 — Proposition (p. 28).** $F.G$ is the infimum of $F$ and $G$ for $\ll$, with support $\vert
F \vert \cap \vert G \vert$; every family has an infimum, of support $\bigcap \vert F_i \vert$;
$F.G = F \cap G$ for compatible $F$, $G$.
**Lean:** `interFig`, `interFig_eq`, `prop_p28`, `infFig`, `prop_p28_family`, `interFig_eq_inter` in
`Grothendieck/Order/Folder156_5Contree.lean`. Status: *proved*. For the empty family the infimum is $\{L\}$. Not his route (he
reads the infimum off the diagram of p. 27): $F.G$ is the figure of $\vert F \vert \cap \vert G
\vert$ with the intersection of the two preorders, then b″).

**5.9 — Proposition (p. 29).** $F' \mapsto F'.G$ respects $\ll$, $\preccurlyeq$ and $\le$, and
$F'.G = \{C \in F.G \mid C \subset \vert F' \vert\}$ for $F' \le F$.
**Lean:** `prop_p29` in `Grothendieck/Order/Folder156_5Contree.lean`. Status: *proved*. a), b) as on the page; c) by the
preorder description, not his argument.

**5.10 — Corollaire (p. 29).** Axiom C 6 holds for set figures: for $G \le F$ and $F'
\preccurlyeq F$, $F'.G = \{A \in F' \mid A \subset \vert G \vert\}$ is the unique subdivision of
$G$ that is a sub-figure of $F'$.
**Lean:** `cor_p29`, `eq_trace`, `setFig_c6a` in `Grothendieck/Order/Folder156_5Contree.lean`. Status: *proved*. Not detailed on
the page; proved as the reading suggests, from b) and c) of 5.9, with the margin's form.

**5.11 — Corollaire (p. 31).** Among the subdivisions $F''$ of $F$ inducing $G'$ on the
sub-figure $G$, $F' = G' \cup (F \smallsetminus G)$ is characterised by each of: a) the largest
for $\preccurlyeq$ (struck on the page, margin « Ultra faux »); b) $\varphi$ induces a bijection
$F'' \smallsetminus G' \to F \smallsetminus G$; c) every $A^\circ$, $A \in F \smallsetminus G$, is
an open stratum of $F''$; d) $F'' \supset F \smallsetminus G$.
**Lean:** `Sets.CorP31` (b) ⇔ c) ⇔ d) ⇔ $F'' = F'$, as stated), `Sets.example1_p31`,
`Sets.example2_p31`, `Sets.not_corP31`, `Sets.condD_iff` in
`Grothendieck/Order/Folder156_5Sets.lean`; `Sets.condB_iff_condC`, `Sets.condC_condD_iff`,
`Sets.eq_of_condC_condD`, `Sets.condC_extended`, `Sets.subd_extended` in `Grothendieck/Order/Folder156_5Model.lean`. Status:
*corrected*. As stated, refuted: On two points $p, q$:
$F = \{\{p,q\}\}$, $G = G' = \emptyset$, $F'' = \{\{p\},\{p,q\}\}$ satisfies d) not b), and
$F'' \neq F'$; $F = \{\{p\},\{p,q\}\}$, $G = G' = \{\{p\}\}$, $F'' = \{\{p\},\{q\}\}$ satisfies b)
and c) not d), and $F'' \neq F'$. These are the reading's examples, checked by `decide`.
`condD_iff`: d) says exactly $F' \subset F''$. The true parts are proved (#226): b) ⇔ c)
(`condB_iff_condC`, his argument of p. 33 made precise: open strata of $F''$ and of $F$ outside
$\vert G \vert$); c) and d) together characterise $F'$ (`condC_condD_iff`, the reading's
correction); and a), struck on the page with « Ultra faux », is true: every subdivision $F''$ of
$F$ inducing $G'$ subdivides $F'$, so $F'$ is the largest (`subd_extended`, the reading's
argument).

**5.12 — Lemme (p. 40).** For $T$ closed in $(S, \tau)$ and $\tau'_0$ finer than $\tau$ on $T$,
the set $\mathfrak{T}$ of topologies finer than $\tau$ inducing $\tau'_0$ has a coarsest element
$\tau'$, with explicit closed sets (points (a)–(d)).
**Lean:** `glue`, `glue_isPreorder`, `glue_admits`, `le_glue` in
`Grothendieck/Order/Folder156_5.lean`; `GlueClosed`, `topSet`, `glueTop`, `lemma_p40_a`,
`lemma_p40_b`, `lemma_p40_c`, `lemma_p40_d` in `Grothendieck/Order/Folder156_5Contree.lean`;
`specRel_glueTop`, `specializationPreorder_glueTop`, `isClosed_glueTop_iff_downClosed` in
`Grothendieck/Order/Folder156_234.lean`. Status: *proved*. (a), (b), (c) for
arbitrary topological spaces (Mathlib `TopologicalSpace`), by the page's proof of pp. 42–43: the
closed sets of (b) form a topology finer than $\tau$ inducing $\tau'_0$, coarser than every element
of $\mathfrak{T}$. (d): $\tau'$ is Alexandrov when $\tau$ and $\tau'_0$ are (`lemma_p40_d`); the
preorder of (d), `glue`, is the specialisation preorder of $\tau'$ = `glueTop` for any space, $T$
and $\tau'_0$ finer than the induced topology (`specRel_glueTop`, `specializationPreorder_glueTop`,
#255); and when $\tau$, $\tau'_0$ are Alexandrov the closed sets of $\tau'$ are exactly the parts
closed downwards for `glue` (`isClosed_glueTop_iff_downClosed`), point (d) as the page states it.
The page states (d) without proof; ours computes the closure of a point of $T$ and of a point of
$U$ from (b). (b) reads « fermée pour $\mathcal{T}'$ » in ours, « pour $\tau$ » in Book V.

**5.17 — Corollaire (p. 44).** Under the conditions of the Lemme (ultra-topologies), a part $A$ of
$U = S \smallsetminus T$ has the same closure for $\tau'$ and for $\tau$.
**Lean:** `cl_glue_eq` in `Grothendieck/Order/Folder156_5.lean`. Status: *proved*, in the preorder
encoding, as the page's argument (a closed set for $\tau'$ containing $A$ contains its
$\tau$-closure). The margin's formula $\overline{X}^{(\tau')} = \overline{X \cap U}^{(\tau)} \cup
\overline{X \cap T}^{(\tau'_0)}$ is not stated separately.

**5.18 — Corollaire (p. 45).** A part of $S$ is closed for $\tau$ iff it is closed for $\tau'$ and
its trace on $T$ is closed for $\tau|_T$: $\tau$ is final for $(S, \tau') \to S$ and
$(T, \tau|_T) \to S$.
**Lean:** `glue_downClosed_iff` in `Grothendieck/Order/Folder156_5.lean`. Status: *proved*, in the
preorder encoding. The page reads « une partie de $T$ », where the trace on $T$ asks for a part
of $S$.

**5.19 — Corollaire (p. 46, first).** (Ultra-topological case.) If the topology of $\mathcal{J}'$ is a
quotient of that of $\mathcal{J}$ ($\varphi^*$ surjective), then so for $\varphi$ (the conclusion is
partly illegible).
**Lean:** none. Status: *not formalised*: the conclusion is not read, and the quotients $I$, $I'$
of the poset encoding are not built (as for 5.13).

**5.20 — Corollaire (p. 46, second).** (Ultra-topological case.) If $\varphi^*$ is surjective with
0-connected fibres, so is $\varphi$.
**Lean:** none. Status: *not formalised*: 0-connectedness of fibres needs the connected components
of the posets $I$, $I'$, which are not encoded; the page's one step is that of 5.13.

*Unlabelled, pp. 41–48 (not in the count).* Characterisation e) of pp. 41–42 is false, as
p. 48 says (« ultra faux »), on a three-point model; the closing condition of p. 48 (every part
of $U = S \smallsetminus T$ has the same closure for $\tau$ and $\tau'$) characterises $\tau'$.
**Lean:** `threePoint_e_false`, `eq_glue_iff`, `eq_glue_iff_closure` in
`Grothendieck/Order/Folder156_5.lean`. No finiteness is needed.

*Unlabelled, pp. 3, 14, 24 (not in the count).* Not formalised: p. 3, Remarques (β) is automatic
when the family is finite or artinian); p. 14, NB, the construction $F \boxtimes G$ and its open
strata; p. 24, NB.

**5.13 — Corollaire (p. 46).** If the fibres $\varphi^{*-1}(J_{\le x})$ are weakly contractible,
so are the $\varphi^{-1}(I_{\le x})$.
**Lean:** `cor_p46` in `Grothendieck/Order/Folder156_5Contree.lean`. Status: *partial*. In the preorder encoding of
`Folder156_5.lean` ($I$, $I'$ replaced by $S$ with $r$ and with `glue r T r₀`), for every property
of preordered parts that depends only on the induced preorder and holds when the part has a
greatest element. The page's step is the proof: over $x \notin J$ the fibre has the greatest
element $x$. Weak contractibility and the quotients $I$, $I'$ need the homotopy theory of posets
(nerves), which Mathlib does not have; not encoded.

## 4. Status table

| No. | Page | Label | Axioms | Lean | Status | Notes |
|---|---|---|---|---|---|---|
| 5.1 | 1–2 | Proposition 1 | sets | `prop1_one_iff_two`, `prop1_two_three`, `prop1_three_one`, `admissible_iff` | proved | For points of `|F|` (both transcriptions: « `x ∈ L` »). |
| 5.2 | 6–7 | Proposition | admissible | `prop_p6`, `stratum_subFig`, `admissible_of_subFig` | proved | b) ⇒ a) without the margin's saturation. |
| 5.3 | 7–11 | Proposition | admissible | `prop_p7` | proved | a), a′), b), c), d) equivalent. d) (p. 11) has no proof on the page. |
| 5.4 | 9–10 | Corollaires 1–3 | admissible | `cor1_p9`, `cor2_p9`, `cor3_p10`, `cor1_p9_converse_false` | proved | The converse of 1) is false, as the page says. |
| 5.5 | 19–22 | Proposition | admissible | `prop_p19`, `raff_iff_spec`, `raff_antisymm` | proved | `≪` is an order. |
| 5.6 | 22–23 | Proposition | admissible | `prop_p22`, `raff_union` | proved |  |
| 5.7 | 25 | Proposition | admissible | `prop_p25` | proved |  |
| 5.8 | 28 | Proposition | admissible | `prop_p28`, `prop_p28_family`, `interFig_eq_inter` | proved | Not his route: preorder description. |
| 5.9 | 29 | Proposition | admissible | `prop_p29` | proved |  |
| 5.10 | 29 | Corollaire | admissible | `cor_p29`, `eq_trace`, `setFig_c6a` | proved | Not detailed on the page. |
| 5.11 | 31 | Corollaire | admissible | `Sets.not_corP31`, `Sets.example1_p31`, `Sets.example2_p31`, `Sets.condB_iff_condC`, `Sets.condC_condD_iff`, `Sets.subd_extended` | corrected | b) ⇔ c) ⇔ d) ⇔ `F″ = F′` is false on two points. True: b) ⇔ c); c) ∧ d) ⇔ `F″ = F′`; the struck a). |
| 5.12 | 40 | Lemme | topology | `glue_admits`, `le_glue`, `lemma_p40_a`, `lemma_p40_b`, `lemma_p40_c`, `lemma_p40_d`, `specRel_glueTop`, `specializationPreorder_glueTop`, `isClosed_glueTop_iff_downClosed` | proved | (a)–(c) for any topological space; (d): `glue` is the specialisation preorder of `glueTop`, and for Alexandrov `τ`, `τ′₀` its closed sets are the `glue`-down-closed parts (#255). |
| 5.13 | 46 | Corollaire | finite posets | `cor_p46` | partial | In the preorder encoding, for properties holding with a greatest element. Weak contractibility not encoded (no nerves in Mathlib). |
| 5.14 | 13 | Prop. | sets | `sameComp_univ`, `not_C4` | refuted | `card L ≤ 1` half right; for two points `{L}` is alone in its component and `𝓜` is not connected, so C 4 is not automatic. |
| 5.15 | 21 | Corollaire | admissible | `prop_p19` | proved | b) ⇔ b′) of 5.5. |
| 5.16 | 23 | Corollaire | admissible | `raff_union` | proved | Used in 5.6. |
| 5.17 | 44 | Corollaire | ultra-topologies | `cl_glue_eq` | proved | Preorder encoding. |
| 5.18 | 45 | Corollaire | ultra-topologies | `glue_downClosed_iff` | proved | Preorder encoding; `τ` final for `τ′` and `τ|_T`. |
| 5.19 | 46 | Corollaire | ultra-topologies | — | not formalised | Conclusion illegible; quotient posets not encoded. |
| 5.20 | 46 | Corollaire | ultra-topologies | — | not formalised | 0-connected fibres: components of the quotient posets not encoded. |

## 5. Divergences and doubts

1. **False** (5.11, p. 31). The four characterisations are not equivalent (`Sets.not_corP31`,
   `Sets.example1_p31`, `Sets.example2_p31`). The margin of p. 42 says the author had forgotten a
   condition at p. 31.
2. **False** (5.14, pp. 13–14). $\mathcal{M}$ is not connected and C 4 is not vacuous (`not_C4`).
3. **False** (e), pp. 41–42, refuted by the author on p. 48). Checked in Lean on his three-point
   model (`threePoint_e_false`).
4. **Gap** (5.10, p. 29). Not detailed on the page; proved from 5.9 (`cor_p29`).
5. **Gap** (5.11, pp. 32–33). The proof of b ⇔ c ⇔ d rests on a lemma announced and never
   written; the two examples refute it in each direction. What is true is proved
   (`Sets.condB_iff_condC`, `Sets.condC_condD_iff`), and the struck a) holds
   (`Sets.subd_extended`), against the margin « Ultra faux ».
6. **Misprint** (5.1, pp. 1–2). Both transcriptions write « pour tout $x \in L$ » in 1° and
   « $\forall x \in \mathfrak{L}$ » in β) where points of $\vert F \vert$ are meant
   (`prop1_one_iff_two`). Checked by hand.
7. **Misprint** (5.3, p. 8). In b) ⇒ c) both transcriptions read the intersection closed « dans
   $\Psi$ »; the argument needs $\mathfrak{L} \cap \Psi$ closed in $\mathfrak{L}$ (`prop_p7`).
   Likewise « $A \cap F$ » for $A \cap B$ on p. 19 (`prop_p19`). Checked by hand.
8. **Gap, closed** (5.12 (d), pp. 40–41). The page states (d) without proof. That `glue` is the
   specialisation preorder of `glueTop` is proved by #255 (`specRel_glueTop`,
   `isClosed_glueTop_iff_downClosed`).
9. **Gap** (5.13, p. 46). Weak contractibility is not encoded; only the page's step is
   (`cor_p46`). Checked by hand.
