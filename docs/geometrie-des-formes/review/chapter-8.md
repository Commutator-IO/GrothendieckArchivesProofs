# Review of chapter VIII (folder 156-8): magasins

20 December 2026. Reader: fresh AI reader, did not write the proofs. Commit reviewed: `origin/main`
`7af50892f896b676489888f185f33cc733e491a8`.

Method: the transcription (`transcripts/156-8/batch-*.fr.tex`) read from p. 7 to p. 126 for
labelled statements; Book V pages fetched for pp. 9–11, 30, 50–51, 107 and compared where the
verdict depends on a symbol; each Lean statement read from source (not built) and compared with
the page, not with its docstring. [Chapter register](../chapter-8-magasins.md).
These are private working notes from 1986: « Vérifier ! », « je ne suis pas sûr », the « ?? » of
p. 37 and the unfinished lines are his own question marks, not errors.

## Statement by statement

- **8.1** (p. 9, Prop. 1₀): *faithful*.
- **8.2** (p. 9, margin, Prop. 2): *to correct*. The verdict rests on our reading « Si $X \neq Y$,
  $X \mathbin{\vert\circ\vert} Y \Leftrightarrow X \lessgtr Y$ », whose « $X \neq Y$ » is marked
  uncertain. Book V reads the margin as « Prop. 2₀: si $X \lessgtr Y$, alors $X
  \mathbin{\vert\circ\vert} Y \Leftrightarrow X \neq Y$ ». The margin's own proof fits only Book V:
  « ⇒ par Mag 3 a) » is antireflexivity, which gives $X \neq Y$ and nothing about $\lessgtr$;
  « Inv. » is `dis_of_compat`. Under Book V's reading the statement is true (`dis_of_compat` and
  `IsMagasin.dis_irrefl`). The disagreement is not in `review/transcriptions.md`. See M1.
- **8.3** (p. 9, Cor. 1): *faithful with remarks*. Both transcriptions now read $X \le Y$ on the
  right (ours was re-read). The status-table note, « the second transcription reads $X \le Y$ »,
  suggests they still differ. `le_of_compat_of_intLe` with its converse is the page as read.
- **8.4** (p. 9, Cor. 2): *faithful*.
- **8.5** (p. 10, Cor. 3): *faithful*. Book V writes « $X \cdot\!\ll Y$ » (the dot our note
  describes), which supports $\ll$.
- **8.6** (p. 10, Prop. 3; Book V « 3₀ »): *faithful*.
- **8.7** (p. 11, Prop. 3 (second)): *faithful with remarks*. The register says the hypothesis $F
  \lessgtr G$ is struck. In our transcription only « $F' \ll F$ » and « $L = F \cap G$ … » are
  struck, and « Soient $F, G$, $F \lessgtr G$ » stands. The Lean statements do not use it, which
  generalises the page. Say « dropped (not used) », not « struck ».
- **8.8** (p. 12, Prop. 4 with Cor. 1): *faithful*. `raff_glue` assumes each $F_i$ closed and
  $\bigcup F_i$ a figure. That is the page's setting: sub-figures covering a figure.
- **8.9** (p. 12, Prop. 5 and its corollaries): *faithful*.
- **8.10** (pp. 34–35, Proposition): *faithful*.
- **8.11** (pp. 36–37, Cor. 1–6): *faithful with remarks*. Cor. 5 and 6 are readings of vague
  lines, as the register says. Cor. 3 on the page also has struck lines for $\lessgtr$. Fine.
- **8.12** (p. 39, Proposition): *faithful with remarks*. Mag 4′ of p. 30 reads « alors *non* $X
  \mathbin{\vert\circ\vert} Y$ » in our transcription (« non » uncertain). Book V has the negation
  struck. `IsMagasin'.mag4'` takes the positive form, the only one compatible with Mag 4 of p. 7.
  This disagreement is not in `review/transcriptions.md`. « These magasins are faithful »
  (`isFidele_disOf`) is an addition, not on the page; harmless.
- **8.13** (pp. 45–50, Proposition): *faithful*. The monotonicity hypothesis is in our margin and
  in Book V's body, and is recorded.
- **8.14** (p. 47, Cor. 1): *faithful*. `fam_cor1` is stronger: a chain of equivalences.
- **8.15** (p. 48, Cor. 2): *faithful*.
- **8.16** (pp. 66–69, Théorème): *faithful with remarks*. $\mathrm{Fig\acute el}(P)$ is undefined
  on these pages. `IsFigElHom` is a reasonable encoding (a), b), c) and condition (i) of p. 45 for
  each $\tilde X$), and it is not a restatement of `IsExactSupport`, so the equivalence has content.
- **8.17** (pp. 76–77, Proposition): *faithful with remarks*. The verification he leaves
  (« Il faudra bien que je me tape la vérification ! ») is done.
- **8.18** (p. 77, Cor.): *faithful*.
- **8.19** (p. 85, Proposition): *faithful*.
- **8.20** (p. 86, Cor. 1–2): *to correct*. The register says « under the same hypotheses » as
  8.19. Yet `suppM_iInter`, `suppM_sdiff`, `cor2_p86_inf` and `cor2_p86_sdiff` add
  `IsFaithfulSupport` (`hfid`), which `prop_p85` does not take. The page writes « [fidèle] » in
  the definition (p. 84). The margin of p. 85 says full faithfulness « implique la fidélité ».
  The register should name the added hypothesis, and say whether that margin claim holds (it
  would remove `hfid`) or is left open.
- **8.20a** (p. 92, Lemme): *faithful with remarks*. (iii) « $a$ ne soit pas un plus grand
  élément » is taken literally. Fails on a two-element antichain. Probably « maximal » was meant,
  and that is `CondIII'`. The verdict covers both.
- **8.20b** (p. 93, Lemme): *faithful*.
- **8.20c** (p. 93, Cor.): *faithful with remarks*. The word (« parfait » / « ponctuel ») is
  doubtful. Recorded.
- **8.21** (p. 96, Proposition): *faithful*. Proved without « finie non vide ».
- **8.22** (pp. 97–98): *faithful*.
- **8.23** (p. 99, Lemme 1 and Cor. 1–4): *faithful*.
- **8.24** (pp. 107–108, Lemme): *faithful with remarks*. The refutation
  (`union_isPrefig_one_sided_false`) is of a one-sided reading of a statement whose hypothesis is
  symmetric in $\Phi$, $\Psi$, an evident « up to exchange ». See M4.
- **8.25** (pp. 108–110, Théorème): *faithful with remarks*. The *partial* reason is accurate and
  matches #234. Two things are missing. P. 108 gives a criterion for « ouverte » (card $D \ge 2$,
  $\alpha = \partial D$ minus the extremal points of $\mathcal{L}$). And « segment fermé,
  semi-ouvert, ouvert » (p. 103, card $T = 2$) is the intended sense.
- **8.25a** (p. 112, Lemme): *faithful*.
- **8.26** (p. 114, Lemme): *faithful*.
- **8.27** (pp. 116–117, Théorème): *faithful with remarks*. P. 116 does not state H. It comes
  from the margin of p. 111 (« hyp. p. 91 ») and is needed (`can_supp_segment`). Not formalised:
  the description of $\Phi_0$, and « adhérence au sens des relations $\triangleleft$ » in the
  margin of p. 117. The struck Corollaire of p. 115 rightly stays out.
- **8.28** (pp. 122–124, Proposition): *faithful with remarks*. « Une préfigure quelconque » is
  proved for non-empty préfigures with finitely many vertices. Recorded.
- **8.29** (p. 124, Cor. 1): *faithful*.
- **8.30** (p. 125, Cor. 2): *faithful*.

Labelled statements missing from the register, or misdescribed there:

- **Cor. 3, p. 50**: *to correct*. The register and #234 list it as struck, with its proof on
  p. 51 « entirely struck ». In both transcriptions the statement (a), b), c), an equivalence for
  indexed set figures) is not struck. On p. 51 parts of the proof are struck, but the margin
  concludes (« … cqfd »). It is a labelled statement missing from the count. See M2.
- **Cor. 2, p. 13**: *to correct*. The register calls it unlabelled and gives no reason. The
  label is clear and the statement legible: for $G \ll F = \bigcup F_i$, $G \le F$ iff $G \vert F_i
  \le F_i$ for all $i$, and $\lessgtr$, $\parallel$, $\le$, $\ll$ are tested on the $G_{F_i}$. It
  is formalisable with `restr`. It is in neither the register's reasons nor #234. Issue 203,
  step 2, leaves it open.
- **pp. 14–29 and p. 61**: *to correct*. The section on lieux, M-ateliers and polyidéal magasins
  carries labelled statements that the register never mentions: Proposition–Scholies of pp. 15,
  16 and 17 (the register lists « Scholies (pp. 15, 17, 20) »), « Prop. » of p. 22, « Prop. » of
  p. 26 (four equivalent conditions for $\mathrm{Figpol}$), and « Définition-prop. » of p. 61
  (sub-magasins). Each needs a line with its reason for staying out of the count.
- **Cor. 3, p. 125**: *to correct* (label only). It appears as « the complementary préfigure of
  pp. 125–126 » among unlabelled items. Give it its label.
- **p. 38 remark**: *to correct* (reason). « Two distinct lieux need not be disjoint … is not
  formalised (no model is given) ». The repository has the model: in the magasin of a divisible
  ordered set that is not totally ordered, the lieux are the points (`isLieu_cref_iff`), Mag L 1
  holds (`magL1_iff`), and two incomparable points are distinct lieux that are not disjoint
  (`magL2_lieux_iff`). A one-line corollary.

Counts over the 34 register rows: faithful 20, faithful with remarks 12, to correct 2 (8.2, 8.20).
Five further *to correct* lines concern statements missing from the register or misdescribed
(Cor. 3 p. 50, Cor. 2 p. 13, pp. 14–29 and p. 61, Cor. 3 p. 125, the p. 38 reason).

## Main comments

**M1.** *Location*: 8.2, margin of p. 9; register, errata, `review/transcriptions.md`.
*Observation*: the two transcriptions disagree on the hypothesis of Prop. 2: ours « $X \neq Y$ »
(uncertain), Book V « $X \lessgtr Y$ », with conclusion $X \mathbin{\vert\circ\vert} Y
\Leftrightarrow X \neq Y$. Rule 2 of #203 says to formalise the version the surrounding proof
uses. The margin's « ⇒ par Mag 3 a) » proves the implication from disjointness to $X \neq Y$, not to
$X \lessgtr Y$. *Evidence*: `dis_of_compat` plus `IsMagasin.dis_irrefl` prove Book V's form;
`twoSegments_not_compat` refutes ours. *Action*: record the disagreement in
`review/transcriptions.md`. Give 8.2 status *proved* for Book V's reading, keep
`twoSegments_not_compat` as the refutation of the other reading, and amend the errata line.

**M2.** *Location*: Cor. 3 of p. 50, register (section 3, unlabelled pp. 50–51) and #234 (A,
« Struck statements »). *Observation*: not struck in either transcription; its proof is
partly struck but completed in the margin of p. 51. *Evidence*: checked by hand
(`batch-*.fr.tex` p. 50; Book V `156-8_scan051.tex`, `156-8_scan052.tex`). *Action*: add a row
(8.15a), or say why it stays out. Its content (a) monotone, b) $X_i^\circ$ non-empty and pairwise
disjoint, c) each $\Phi_i$ a figure of sets) is close to 8.13 and probably within reach of
`famCondI_iff_condIII`. Remove it from the struck list of #234.

**M3.** *Location*: 8.20, Lean `suppM_iInter`, `suppM_sdiff`, `cor2_p86_inf`, `cor2_p86_sdiff`.
*Observation*: faithfulness of the support function is assumed in these four and not in 8.19.
The register does not say so. *Evidence*: the signatures (`hfid : IsFaithfulSupport le dis s`).
*Action*: state the hypothesis in the register; try to derive it on $F$ from
`IsFullyFaithfulFor`, as the margin of p. 85 asserts, or record that this is open.

**M4.** *Location*: 8.24, errata, divergence 14. *Observation*: « false by symmetry » refutes the
statement read one-sided. The hypothesis is symmetric, the conclusion one-sided, and in his notes
that reads as « up to exchange ». The sign read « $\le_{\mathrm{pos}}$ » could also be his
$\lessgtr$, made of $\le$ and $\ge$ superposed (p. 7), which would mean exactly « comparable ».
Not checked on the facsimile. *Evidence*: `union_isPrefig_one_sided_false`, `union_isPrefig_iff`;
p. 107 of both transcriptions. *Action*: reclassify divergence 14 as *misprint*, and the errata
entry accordingly; keep the status *corrected* or change it to *proved*, by the same rule
as M1.

**M5.** *Location*: register section 3, pp. 13–29 and p. 61. *Observation*: the M-atelier and
polyidéal section has six labelled statements and no line in the register; issue 203 does not
list them either. *Evidence*: checked by hand (labels at pp. 15, 16, 17, 22, 26, 61).
*Action*: add an « Unlabelled / not in the count » paragraph naming them, with the reason: an
earlier axiomatics (At M, Figpol) that the fourth mouture replaces on p. 30. Or count them.

**M6.** *Location*: `review/transcriptions.md`. *Observation*: two more disagreements bear on
formalised content: p. 9 (M1) and p. 30, Mag 4′ (« non » in ours, struck in Book V). *Evidence*:
checked by hand. *Action*: add both rows.

**M7.** *Location*: references. *Observation*: the register uses « polar, double polar » for
$\mathrm{cosupp}^\circ$, $\mathrm{supp}^\circ$ with no reference. *Action*: cite a standard source
for the closure of a polarity (e.g. G. Birkhoff, *Lattice Theory*, 3rd ed., AMS Colloquium
Publications 25, 1967, ch. V, on polarities and Galois connections). Not needed for any verdict.

## Answers (21 December 2026)

- **8.2, M1.** Fixed: Book V's reading is proved (`prop2_p9`) and 8.2 is *proved*; our reading
  stays refuted (`twoSegments_not_compat`); errata, divergence 1 and `review/transcriptions.md`
  amended.
- **8.3.** Fixed: both transcriptions read `X ≤ Y`.
- **8.7.** Fixed: « dropped (not used) », not « struck ».
- **8.20, M3.** Fixed in the register: the added hypothesis `IsFaithfulSupport` is named (8.20
  and divergence 21). Replied on the margin: as a condition on all `X`, `Y`, faithfulness cannot
  follow from full faithfulness for one figure `F`; whether the proofs need it only on `F` is left
  open.
- **8.24, M4.** Fixed: read « up to exchange », *proved*; divergence 14 and the errata row
  reclassified as misprint. The `≶` reading of the sign was not checked on the facsimile.
- **8.25.** Replied: the criterion for « ouverte » is already in the row; the sense « segment
  fermé, semi-ouvert, ouvert » of p. 103 is now cited.
- **Cor. 3, p. 50, M2.** Fixed: row 8.32, *ready* (not struck; b) read in Book V). #234 is not
  edited here.
- **Cor. 2, p. 13.** Fixed: row 8.31, *partial* (`cor2_p13` proves the first assertion).
- **pp. 14–29 and 61, M5.** Fixed: a « not in the count » paragraph names the statements of
  pp. 15, 16, 17, 22, 26, 61 with the reason (earlier axiomatics replaced on p. 30).
- **Cor. 3, p. 125.** Fixed: labelled in the « not in the count » paragraph.
- **p. 38.** Fixed: the remark is proved (`lieux_not_dis`).
- **M6.** Fixed: rows for p. 9 (margin) and p. 30 (Mag 4′) in `review/transcriptions.md`.
- **M7.** Fixed: Birkhoff, *Lattice Theory*, ch. V, cited.
