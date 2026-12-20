# Review of chapter II (folder 156-2): failles, lieux and rives

- Date: 20 December 2026
- Reader: fresh AI reader, did not write the proofs
- Commit reviewed: `18f044dee0cb8765d39c32e921c77ba4f0851393` (origin/main)
- Register: [chapter-2-failles.md](../chapter-2-failles.md)
- Sources read: our transcription `transcripts/156-2/batch-01.fr.tex` (pp. 1–18, whole); Book V
  pages `156-2_scan002`–`scan019` (the whole folder; the Book V chapters do not cite 156-2); the
  modern reading `156-2.modern.tex`; the Lean files `Folder156_2Failles.lean` and
  `Folder156_2.lean`. Nothing was compiled; Lean statements were read, not elaborated.

Working notes of 6–7 June 1986. The folder is a first draft of definitions: none of the four
numbered statements has a full proof on the page, the author marks his own doubt (« vérifier »,
p. 16), strikes two claims of p. 10 with « Faux ! », and stops in mid-definition on p. 18. The two
refuted claims of pp. 7–8 are quick remarks, not theorems.

## Statement by statement

| No. | Verdict | Note |
|---|---|---|
| 2.1 | *faithful with remarks* | p. 5, `prop_p5`, `prop_p5_left`, `IsLieuInt.xSide_eq`. `FailleABC` is a)–c) of pp. 2–3 with « non ouverts » (Book V; ours leaves the word unread, but its bracket « $a$ non isolé » says the same). `IsSplit` is Li a) of p. 4 word for word. No hypothesis added; d) unused, as the page says (« il ne manque que l'hypothèse d) »). Two remarks on the register's proof sketch: (i) the page labels its steps a) and b) only, b) covering both halves of condition c); (ii) « $X$ connexe » in step a) is not a slip: the page has just reduced to $A, B, C$ points, and a reduced faille is connected (NB of p. 3). What Lean avoids is the reduction itself (p. 3), which is not formalised. The misprint « $X \smallsetminus \{c\}$ » for $X \smallsetminus \{a\}$ is real (both transcriptions; $X \smallsetminus \{c\}$ is disconnected anyway since $c$ is a lieu). |
| 2.2 | *faithful with remarks* | p. 6, `LemmeP6Page`, `lemmeP6Page_false`, `lemme_p6`. `LemmeP6Page` is the page (both transcriptions omit $Z = Z' \cup Z''$; our transcription notes it). The counterexample $Z = \mathbb{Q}$, $Z' = Z'' = \{0\}$ satisfies every written hypothesis, so *corrected* is formally right; but it is degenerate ($Z' = Z''$) and only shows the omitted covering hypothesis, which the use on the same page ($X/C = X_{A,C}/C \cup X_{B,C}/C$) supplies. The register should say « omitted hypothesis », not suggest a mathematical error. `lemme_p6` with a compact base: compactness is part of the definition of p. 1, not an added hypothesis. The application to d) for the halves is not formalised (said). |
| 2.3 | *faithful with remarks* | p. 7, `lemme_p7`, `lieuInt_xSide_iff`, `swap_aux`. Both halves of the page (the bracket « en échangeant les rôles ») are stated, with `F_{B,C}` = `(xSide X C B, {B, C})`. Proved under `FailleABC` only, so more general than the page. *Partial* and its reason are accurate: for the lieux of p. 6 the missing step is that $C$ regularly immersed in $X$ is so in $X_{A,D}$, which is NB (1) of p. 2. The same locality makes our reading of p. 6 (« immergé dans $X$ », `IsLieuReg`) and Book V's (« dans $U$ ») equivalent, since $U$ is an open neighbourhood of $C$; worth one sentence in `review/transcriptions.md`. |
| 2.4 | *to correct* | p. 9, `PropP9Page`, `prop_p9_refl_antisymm_a`. The page says the lieux form « un ens. ordonné » satisfying a)–c). `PropP9Page` lists reflexivity, antisymmetry, a), b), b′), c) and **omits transitivity**, so the Lean statement of the page is weaker than the page and than the register's own wording (« form a poset »). Transitivity is proved only for the lieux of p. 4 (`lieuLe_trans`), not for `LieuLeReg`; the register says so, but not that `PropP9Page` lacks it (M1). b), b′), c) are rendered correctly (« filtrant décroissant »: any two elements $> x$ have a common lower bound $> x$; non-emptiness is automatic, $\beta > x$). The errata row for 2.4 cites `Cone.not_exists_level_subset_nat` as « the Lean counterexample »: it is a fact about cones on a non-compact base, not a faille where b) or c) fails (M1). |
| U p. 7 | *faithful with remarks* | `LieuComposantePage`, `lieuComposantePage_false`, `tee_faille`, `tee_D_lieu`, `tee_C_lieu_D`. Not in the count. Both transcriptions read the claim; the « T » satisfies a)–c) (checked against the Lean proofs' statements) and, by hand, d) and the condition of p. 6 (cones on 1, 2, 3 or 4 points). Valid. The failure needs a disconnected lieu $D$ (here the tip $(1,2)$ and the point $(3,0)$): for $D$ a point in a reduced faille the claim holds (hand check, M2). What fails is his reduction « OPS réduits à des points »: contracting $D$ turns the « T » into a loop in which $C$ *is* a lieu. |
| U p. 8 | *faithful with remarks* | `OrdreP8Page`, `ordreP8Page_false`, `lieuLe_iff_subset`. Valid, and robust to the transcription difference (« simplement » / « aussi »). It is the p. 7 failure again: if every lieu of $F_{A,D}$ were a lieu of $F$, the two definitions would agree (this is `lieuLe_iff_subset`). Divergences 4 and 5 are one fault, and the register could say so. |
| U pp. 14–15 | *to correct* | `toComp_injective`, `riv_one_eq_zero_iff`, `toComp_mul`, `toComp_one`. `Riv` is faithful (germs along $A$ of functions locally constant off $A$, the colimit of p. 14), and injectivity of $(*)$ is the page's « injective » added above the line. But divergence 3 (« False »: « si $A$ n'est pas vide » should be « non ouvert ») and the errata row rest on our transcription alone. Book V reads the parenthesis « si $A$ n'est pas ouvert », and has a margin NB, at the same place where ours reads « Cette algèbre … Riv(A) … faisceau » with gaps, stating that the algebra Riv is zero iff $A$ is open as well as closed: that is `riv_one_eq_zero_iff`. The disagreement is missing from `review/transcriptions.md` (M3). |

Counts: 0 faithful, 3 faithful with remarks, 1 to correct (numbered statements); of the three
unlabelled claims reviewed, 2 faithful with remarks and 1 to correct.

## Main comments

**M1 — The Lean form of Proposition 2.4 drops transitivity.**
*Location:* 2.4, p. 9; `PropP9Page`; register section 3 and table; errata row « 2.4, p. 9 ».
*Observation:* « ensemble ordonné » includes transitivity; `PropP9Page` has six conjuncts
(reflexivity, antisymmetry, a), b), b′), c)) and no transitivity for `LieuLeReg`. A future
proof of `Faille X A B → PropP9Page X A B` would not give what the page says. Also, `PropP9Page`
carries no faille hypothesis; the target is `∀ X A B, Faille X A B → PropP9Page X A B`, which no
declaration states. Separately, the errata row lists `Cone.not_exists_level_subset_nat` in the
counterexample column, which reads as if 2.4 were refuted without « compact »; it is not: no
faille is built, and the Lean definition of a conical neighbourhood already requires a compact
base (`IsConeNbhd`).
*Evidence:* `PropP9Page`, `prop_p9_refl_antisymm_a`, `lieuLe_trans`, `LieuLeReg` (checked by hand).
*Action:* add a transitivity conjunct to `PropP9Page` (renaming nothing), or say in its docstring
and in the register that it omits transitivity, which is open for the lieux of p. 6; state the
target with `Faille` in the docstring. In the errata, move `Cone.not_exists_level_subset_nat` to
the « corrected form » or notes column and mark the row « gap ».

**M2 — The claim of p. 7 fails only through disconnected lieux; the faulty step is the reduction.**
*Location:* p. 7 (« Tout lieu d'une des failles composantes est un lieu de $F$ »), p. 8;
divergences 4 and 5.
*Observation:* in a reduced faille $(X, \{a,b\})$ with $d$ a point lieu, every lieu $C$ of
$F_{a,d}$ is a lieu of $F$. Proof by hand: write $X_{a,d} \smallsetminus C = W_a \sqcup W_d$. Then
$W_a$ is open and closed in $X \smallsetminus C$ (open in $U_{a,d} \smallsetminus C$, closed in
the closed $X_{a,d} \smallsetminus C$). Its complement $W_d \cup U_{b,d}$ is connected:
$U_{b,d}$ is connected and has $d$ in its closure, since otherwise it would be open and closed
in the connected $X \smallsetminus \{a\}$. The « T » needs $D = \{(1,2), (3,0)\}$. The page proves
everything « OPS réduits à des points », and contracting $D$ changes the lieux: in $X/D$ the
« T » closes into a loop and $C$ becomes a lieu. Book V reads a margin of p. 6 that goes the
safe way (a lieu of $F$ stays a lieu after contracting a closed $D$ on one side); the converse
is what fails. This is his own quick remark, not a theorem. Lemme 2.3 is unaffected because it
assumes $C$ a lieu of $F$.
*Evidence:* `lieuComposantePage_false`, `ordreP8Page_false`; the point case checked by hand.
*Action:* in divergence 4 add « holds when the lieu $D$ is a point (hand check); fails through the
reduction to points, which does not preserve lieux »; in divergence 5 add « consequence of 4 ».
Optionally prove the point case in Lean.

**M3 — Transcription disagreements not recorded, one of which changes a verdict.**
*Location:* `review/transcriptions.md`, rows for 156-2.
*Observation:* comparing the two transcriptions page by page, these differences are missing:
- p. 15, bi-rive: ours « si $A$ n'est pas vide », Book V « si $A$ n'est pas ouvert ». Book V
  also reads a margin NB: Riv is zero iff $A$ is open as well as closed. Ours leaves that margin
  mostly unread. With Book V's reading the page is right and `riv_one_eq_zero_iff` is its margin.
  Divergence 3, the errata row « 156-2, 15 » and the docstring of `riv_one_eq_zero_iff` (« the
  reading's « A non ouvert » for the page's « A ≠ ∅ » ») all take ours as certain.
- p. 2, NB (3): ours « sous-variété … dans une variété », Book V « sous-espace modéré compact dans
  esp. modéré » (e.g. a triangulated space with a compact subcomplex). Book V's is the one that
  is true: a non-compact closed submanifold, such as a line in $\mathbb{R}^2$, has no conical
  neighbourhood with compact base in $X/A$. Not formalised.
- p. 10: ours « $\infty$ de structures de faille réduite », Book V « même une structure ». The
  modern reading's reservation about trees answers ours; with Book V's reading there is nothing
  to correct.
- p. 17, the name of the relation between two mailles: ours « compatibles » (bold), Book V
  « comparables » (underlined) with « compatibles » struck.
- p. 3 margin NB (contracting a closed $C \subset U$ keeps a faille) and p. 6 margin NB (a lieu
  stays a lieu after contracting a closed $D$ on one side): read in Book V, mostly unread in
  ours.
*Evidence:* `156-2_scan003`, `scan004`, `scan007`, `scan011`, `scan016`, `scan018` against
`batch-01.fr.tex` (checked by hand).
*Action:* add these rows to `review/transcriptions.md`. Change divergence 3 to « reading to
check »: false on our reading, correct on Book V's. Do the same for the errata row, and reword
the docstring of `riv_one_eq_zero_iff` neutrally. A look at the facsimile of p. 15 would
settle it.

**M4 — Labelled statements with no row.**
*Location:* register section 3.
*Observation:* besides 2.1–2.4 and the two unlabelled claims, the pages carry:
- p. 2, NB (1) locality of regular immersion, NB (2) the case $A = \emptyset$, NB (3) (M3), margin
  NB (4) « $A$ ouvert ⇔ $a$ isolé ⇔ $S = \emptyset$ » (Book V). Only NB (1) is mentioned, as a
  missing tool. Note that `RegImm X ∅` is false (it asks for a point of $A$), while NB (2) says
  the hypothesis is true for $A = \emptyset$; harmless here, since p. 1 adds « non vide ».
- p. 3: c′) ⇒ c) and the converse for finitely many components (the modern reading gives both
  proofs; easy); « faille iff the contracted faille is one »; NB « faille réduite est connexe »;
  margin p. 4, $X' \smallsetminus \{a\}$, $X' \smallsetminus \{b\}$ connected and dense, not
  necessarily $X' \smallsetminus \{a,b\}$.
- p. 4: the decomposition Li a) is unique. This is proved, `IsSplit.side_eq_left`, but not cited
  as the page's claim. Margin NB: $A$, $B$ connected ⇒ $U_{A,C}$, $U_{B,C}$ connected.
- p. 6: Exemple (the $S_{A,t}$ are lieux for small $t$); margin NB (reduction of a lieu to a
  point lieu).
- pp. 7–9: equivalences of categories, for one lieu, two lieux and $n$ lieux (« pour mémoire »).
  p. 9 NB (2): reversing the orientation reverses the order. NB (2) is exactly the second
  conjunct of `lemme_p7` for interior lieux, so it is proved for the lieux of p. 4 and could be
  cited.
- p. 10: NB « compact triangulé admet une structure de faille ssi connexe et non réduit à un
  point »; the segment carries a unique reduced structure; margin, the structures
  $A = [0,\alpha]$, $B = [\beta,1]$ on $[0,1]$; two claims struck « Faux ! » by the author.
- pp. 11–13: Exemples 1)–3) and the product condition $C \times {]-1,1[}$.
- p. 14: NB 1) $\mathrm{Riv}(A,X) \simeq \mathrm{Comp}(S_{A,X})$ for $A$ regularly immersed; NB 2)
  Godement's theorem; $\mathrm{Comp}(\tilde A) \simeq \Gamma(A, i_*\mathbb{F}_2)$.
- pp. 16–18: mailles. The claim that $\tilde A$ is then regularly immersed in $\tilde X$ carries
  his own marginal « vérifier ». Also the construction $\mathrm{Dec}_\beta(A,X)$, orientation,
  the compatibility of two mailles, and the claimed symmetry (p. 18), where the text stops.
The register's catch-all paragraph names the reduction (p. 3), the Example of p. 6, the
equivalences, c′), d) for the halves and pp. 10–13. It omits p. 2 NB (2)–(4), p. 3 NB, p. 4
uniqueness, p. 9 NB (2), p. 14 NB 1)–2) and pp. 16–18.
*Evidence:* our transcription pp. 1–18; Book V `156-2_scan002`–`scan019` (checked by hand).
*Action:* extend the « not formalised » paragraphs, citing `IsSplit.side_eq_left` for p. 4 and
`lemme_p7` for p. 9 NB (2); give pp. 16–18 their own paragraph.

**M5 — References and the partial reasons.**
*Location:* 2.3, 2.4, pp. 14–15; issue #234.
*Observation:*
- Godement's theorem is named without a checkable reference. The modern reading gives
  R. Godement, *Topologie algébrique et théorie des faisceaux*, II, Théorème 3.3.1. Also
  G. Bredon, *Sheaf Theory*, 2nd ed., Theorem II.9.5. Both assume $A$ closed in $X$ paracompact
  (or a fundamental system of paracompact neighbourhoods); the page's $A$ is closed (heading of
  p. 14).
- The partial reasons of 2.3 and 2.4 rest on the locality NB (1) of p. 2. With the Lean definition
  (`IsConeNbhd` asks $V$ closed in $X/A$), passing from a conical neighbourhood in $X'/A$ to one in
  $X/A$ needs a small level $V_t$ to be closed in $X/A$. This is clear if $X/A$ is Hausdorff,
  less so in general. So the missing step may need a separation hypothesis and not only effort.
  Not settled.
- Issue #234, part B, still says « Failles and conical neighbourhoods are not encoded. Under way
  in step 7 ». Since #250 they are encoded, 2.1 is proved and 2.2 corrected; what remains is the
  locality NB (1), boundaries of cones as lieux, and Godement's theorem.
*Evidence:* `IsConeNbhd`, `RegImm`; issue #234 body (checked by hand).
*Action:* add the Godement and Bredon references to the register (pp. 14–15) and to the module
docstring of `Folder156_2.lean`. Add « may need Hausdorff » to the locality item of divergence 6.
Update the 156-2 line of #234 B.
