# Review of chapter IX (folder 156-9): dispositions and spatios

20 December 2026. Reader: fresh AI reader, did not write the proofs. Commit reviewed: `origin/main`
`7af50892f896b676489888f185f33cc733e491a8`.

Method: the transcription (`transcripts/156-9/batch-*.fr.tex`) scanned from p. 1 to p. 139 for
labelled statements; Book V pages fetched for pp. 87 and 110 where a verdict depends on the
wording; each Lean statement read from source (not built) and compared with the page, not with
its docstring. [Chapter register](../chapter-9-spatios.md). These are private working notes from
1986: « J'en doute fort ! », the unfinished (ii) of p. 83 and the partly illegible p. 121 are his
own question marks or interruptions, not errors.

## Statement by statement

- **9.1** (p. 5, Proposition): *faithful*.
- **9.2** (p. 5, Cor.): *faithful*. The two-way arrow of Book V's last line is correctly refuted
  and recorded.
- **9.3** (p. 6, Proposition): *faithful*.
- **9.4** (p. 6, Corollaire): *faithful*. « finie » dropped, a generalisation.
- **9.5** (p. 11, Lemme): *faithful with remarks*. The verdict depends on reading $X < a$ on p. 9
  (Book V) rather than $X \le a$ (ours). The choice follows the rule of #203 (the version the
  proof needs) and is recorded.
- **9.6** (p. 15, Théorème): *faithful*. `IsHPrefig` includes finiteness, which « préfigure »
  carries in this chapter (p. 6).
- **9.7** (p. 15, Cor. 1): *faithful with remarks*. The counterexample (`cor1_page_false`, $L$ a
  point, $F = \{L\}$) is the degenerate case $F^* = \emptyset$. There the Théorème, stated for
  non-empty préfigures, cannot be applied to $F^*$, and $F^{**}$ has no meaning on the page. The
  page also says « pour simplifier ». Correct as a verdict. The register could say that the only
  failure is this degenerate case.
- **9.8** (p. 49, Proposition): *faithful with remarks*. Correct. The missing At 4 is the
  author's own « il faut bien sûr l'imposer d'avance » (pp. 46, 48), so the page contradicts its
  own « avec les seuls axiomes ». Our transcription's note on Atspat 2 mentions an oblique stroke
  that could be a negation. With a negation Atspat 2 would contradict Mag 4. The strict reading is
  the right choice.
- **9.9** (p. 71, Lemme 1): *faithful*. `noDisj` satisfies Disp 1–2 of p. 75, so the
  counterexample is a disposition in his sense. The register calls it « Lemme »; the page has
  « Lemme 1 ».
- **9.10** (p. 79, Prop. 1): *faithful*.
- **9.11** (pp. 80–83, Prop. 2): *faithful*.
- **9.12** (p. 82, Lemme): *faithful*.
- **9.13** (pp. 83–86, Cor. 1): *faithful with remarks*. (ii) is formalised as « maps into
  $\Sigma_{E'}$ and is injective », the form the proof uses. Recorded in #234.
- **9.14** (p. 85, Lemme): *faithful*.
- **9.15** (p. 86, Cor. 2): *faithful*.
- **9.16** (p. 87, Cor. 5): *faithful with remarks*. « Disposition préordonnée » is defined
  nowhere. His one-line proof says the density hypothesis is « plus forte a priori » than (v).
  That holds only if $x' \le x$ implies $\sigma(x') \le \sigma(x)$, i.e. the preorder is
  compatible with the disjunction ($x \mathbin{\vert o\vert} y$, $x' \le x \Rightarrow x'
  \mathbin{\vert o\vert} y$). That is the hypothesis of `cor5_p87`. The counterexample
  `cor5_page_false` uses the chaotic preorder, which ignores the disjunction. See M3.
- **9.17** (p. 89, Prop. 3): *faithful with remarks*. Two symbols are read against both
  transcriptions ($\mathrm{supp}^\circ_{E'}$, $\bar\beta A'$), the only well-typed choice. Recorded.
- **9.18** (pp. 90–93, Cor.): *faithful*.
- **9.19** (pp. 94–96, Prop. 4): *faithful*.
- **9.20** (pp. 104–105, Cor. 1): *faithful*.
- **9.21** (p. 105, Cor. 2): *faithful*.
- **9.22** (p. 105, Cor. 3): *faithful*.
- **9.23** (p. 108, Lemme 1): *faithful*.
- **9.24** (p. 108, Lemme 2): *faithful with remarks*. The main correction, the « i.e. » line of
  (iv), is a slip ($\complement\beta$ for $\complement\gamma$) that Book V's reading repairs. Calling
  it « refuted » is right only for our reading. The second point, $n = 0$ in the one-element
  spatios, is a convention ($\{0\}$ has $2^0$ elements). `lemme2` assumes `Nontrivial S`, and the
  register says so.
- **9.25** (pp. 108–110, Cor.): *faithful*. « Boolean » is formalised as distributivity of what
  $\vee$, $\wedge$, $\complement$ generate. With Spat 3 ($x \wedge \complement x = 0$, p. 77) that
  is the same as a Boolean subalgebra.
- **9.26** (p. 110, Question): *to correct* (description, not verdict). 1) The register says « as
  he suspected for the first two ». For the finite case the margin, in both transcriptions, says
  « Non, contre-exemple avec card $\Sigma$ = 10 ». He claims a counterexample of 10 elements;
  ours has 6. 2) The page asks a fourth question: is $\Sigma$ Boolean under the analogue of
  (iiii) for arbitrary families of mutually disjoint elements? It is not addressed. `MO2` answers
  it too (finite, so arbitrary families reduce to finite ones), but nothing states this.
  3) The page ends by asking for the case of an ordered set $L$ with $x \mathbin{\vert o\vert} y$
  iff $x < y$ or $y < x$. `O6` (the path 0–1–2–3) is exactly this for the fence $0 < 1 > 2 < 3$.
  The register should say so: it answers his explicit request.
- **9.27** (pp. 114–115, Lemme 1): *faithful*.
- **9.28** (p. 115, Cor. 1): *faithful*.
- **9.29** (pp. 117–118, Lemme 2): *faithful with remarks*. The side claim on $\mathfrak{P}(\hat
  B)$ is checked by hand only. Recorded.
- **9.30** (pp. 120–121, Lemme 3): *faithful*. The counterexample satisfies the page's
  hypotheses (a flag of discrete figures), and the correction adds the condition a) of Lemme 2
  that his own Lemme 2 requires.

Labelled statements missing from the register:

- **Cor. 2, p. 110**: *to correct*. « Si $\alpha, \beta \neq 0$, $\alpha \vee \beta \neq 1$ …,
  $\alpha$, $\beta$, $\gamma = \complement(\alpha \vee \beta)$ forment une base de l'algèbre de Boole
  engendrée », and the same for $b < c$ under Lemme 2. A labelled statement, and in reach of
  `lemme2` and `corollaire_p108`. Absent from section 3, the status table and #234.
- **Lemme 2, p. 72, with the Définition and Scholie of p. 73**: *to correct* (mention). A first
  version of Prop. 4 (transposes of $\alpha_*$, uniqueness of $\beta_*$, condition (iii)), and of
  the bijection $\alpha_* \mapsto {}^t\alpha_*$, ${}^t{}^t\alpha_* = \alpha_*$. Its content is
  covered by `prop4` and `transpose_unique`. The register should say so rather than skip it.
- **Cor. 1 and Cor. 2, p. 77** (De Morgan for $\complement$, $\complement 0 = 1$): *faithful with
  remarks*. Immediate from Spat 2, and the `Spatios` class has them. Worth one line under
  « Unlabelled ».
- **Questions of p. 2 and pp. 99–100**: not statements, but the register lists the Question of
  p. 107 and counts that of p. 110. One line saying they are left open would complete the scan.

Counts over the 30 register rows: faithful 21, faithful with remarks 8, to correct 1 (9.26,
description). Further: *to correct* 2 for missing statements (Cor. 2 p. 110; Lemme 2 p. 72 with
p. 73), and 1 *faithful with remarks* for an unmentioned triviality (Cor. 1–2 p. 77).

## Main comments

**M1.** *Location*: Cor. 2, p. 110. *Observation*: a labelled statement with no entry in the
register. *Evidence*: checked by hand (our transcription p. 110). *Action*: add a row (9.25a).
It should follow from `corollaire_p108` (iii) and the computation in `lemme2` (the atoms
$\alpha$, $\beta$, $\gamma$ of the generated algebra).

**M2.** *Location*: 9.26, the status table and errata line. *Observation*: the register
understates his position (he claims a finite counterexample of cardinal 10), omits the fourth
sub-question, and does not note that `O6` is the spatios of an ordered set (the four-element
fence) with the comparability disjunction. That is the case he says must absolutely be settled.
*Evidence*: `o6_not_orthomodular`, `O6` in `Grothendieck/Order/Folder156_9.lean`; the margin in
both transcriptions (ours p. 110, Book V `156-9_scan111.tex`). *Action*: rewrite the note. It
would be worth proving that `O6` is the comparability disposition of the fence, a one-line
`decide`.

**M3.** *Location*: 9.16, errata, divergence 10. *Observation*: « false for an arbitrary
preorder » refutes a reading in which « préordonnée » carries no link with the disjunction. His
proof shows the link he assumes, and `cor5_p87`'s hypothesis is exactly that link. *Evidence*:
`cor5_page_false`, `cor5_p87`; p. 87 of both transcriptions (Book V « disjoncteur
préordonné »). *Action*: reclassify divergence 10 as *gap* (undefined term, made precise), and
keep `cor5_page_false` as showing that the link cannot be dropped. Use the same treatment for
8.24 (chapter 8, M4).

**M4.** *Location*: 9.7. *Observation*: the refutation is a degenerate case ($F^* = \emptyset$)
outside the scope of the Théorème the Corollaire applies. *Evidence*: `cor1_page_false`,
`cor1_p15`. *Action*: one sentence in the register; the status *corrected* can stay.

**M5.** *Location*: references. *Observation*: orthogonality spaces, complete ortholattices,
orthomodularity, $O_6$ and $MO_2$ are named with no checkable reference. *Action*: cite, e.g.,
G. Kalmbach, *Orthomodular Lattices*, Academic Press, 1983 (the hexagon $O_6$ as the standard
non-orthomodular ortholattice, $MO_2$), and for orthogonality spaces D. J. Foulis and C. H.
Randall, « Operational statistics I », *J. Math. Phys.* 13 (1972) 1667–1675. Book V is not used
as a source in this chapter's register except as a transcription, which is as #203 asks.

**M6.** *Location*: #234 and the register. *Observation*: every *not formalised* reason in this
chapter is accurate and agrees with #234: 9.13 (ii); the Corollaire and Cor. 2 of pp. 11–15;
cardinals in 9.25, 9.28, 9.29. No hypothesis is added silently: every one in `prop49`,
`cor1_p15`, `cor5_p87`, `lemme3_corrected` and `lemme2` (`Nontrivial`) is in the register.
*Evidence*: the signatures, read against the page. *Action*: none.

## Answers (21 December 2026)

- **9.7, M4.** Fixed: the register says the only failure is the degenerate case `F* = ∅`.
- **9.9.** Fixed: « Lemme 1 ».
- **9.16, M3.** Fixed: *proved* with « disposition préordonnée » made precise; divergence 10 and
  the errata row reclassified as a gap; `cor5_page_false` kept.
- **9.26, M2.** Fixed: the description gives his margin (« contre-exemple avec card Σ = 10 », not
  reconstructed; ours has 6), the fourth sub-question (answered by `MO2`, finite, checked by
  hand), and the fence: `O6` is the comparability disposition of `0 < 1 > 2 < 3`
  (`o6_iff_fence`, by `decide`).
- **Cor. 2, p. 110, M1.** Fixed: row 9.31, *proved* (`cor2_p110`, `cor2_p110_card`,
  `cor2_p110_lemme2`).
- **Lemme 2, p. 72, with p. 73.** Fixed: mentioned as a superseded first version, covered by
  `prop4` and `transpose_unique`.
- **Cor. 1–2, p. 77; Questions of p. 2 and pp. 99–100.** Fixed: one line each, not in the count.
- **M5.** Fixed: Kalmbach and Foulis–Randall cited.
- **M6.** No action asked.
