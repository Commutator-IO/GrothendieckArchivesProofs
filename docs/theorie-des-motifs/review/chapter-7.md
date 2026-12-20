# Review of chapter 7 (folder 16): Hard Lefschetz and the standard conjectures

- Date: 20 December 2026
- Reader: fresh AI reader, did not write the proofs
- Commit reviewed: `00f0fe732742279bd4cdf2c1aa222374a3c65b2c` (origin/main)
- Register: [chapter-7-hard-lefschetz.md](../chapter-7-hard-lefschetz.md)
- Sources read: our transcription `transcripts/16/batch-01.fr.tex` (pp. 2–17, 19), `batch-02.fr.tex`
  (pp. 21, 39), `batch-03.fr.tex` (pp. 41–54, whole); Book II pages `16_scan009`, `scan010`,
  `scan015`–`scan017`, `scan040`; the Lean files `Folder16.lean`, `Folder16Primitive.lean`,
  `Folder16Graduation.lean`, `Folder16Formulaire.lean`, `Folder16Problem5.lean` (statements and
  docstrings read; nothing was compiled or elaborated). Pp. 24–37 were read for the rows that
  depend on them, not line by line.

These are private working notes (1966–1967) and two carbon copies of letters. Several of the gaps
below are his own: « Démonstration à fournir » on p. 12, the « $L$ ? » in the margin of p. 39, the
« Mais » on which p. 39 stops, the interrupted sketch of p. 28.

## Statement by statement

| No. | Verdict | Note |
|---|---|---|
| 16.1 | *faithful* | `Graduation` is (1.1) plus (3.0); the register says the support is assumed from (3.0) on. |
| 16.2 | *faithful* | `unicite_projecteurs` asks (3.1), (3.2) of both families; the page's « détermine de proche en proche » is read as uniqueness among families satisfying them, which is what his annihilator argument gives (`demi_pas` only yields $\pi_i \le \pi'_i$ from one side). |
| 16.3 | *faithful* | `condition_quatre_quatre` is his argument of p. 6 line by line. |
| 16.4 | *faithful* | |
| 16.5 | *faithful with remarks* | The witness of `seule_famille_fausse` meets the page's hypotheses for the p. 8 sentence: $\Phi_0$ for $n = 1$ is a graded subring of $\operatorname{End}(\mathbb{Z}^3)$ containing the $\pi_i$, and (6.1) holds ($L : M^0 \to M^2$ an isomorphism, $L^0$ on $M^1$). Checked by hand that $\pi'$ has the same homogeneous elements in every degree (degree $0$: diagonal $\times\, \mathbb{Z}$; $\pm 2$: $\mathbb{Z}L$, $\mathbb{Z}\Lambda$; others $0$), which is `homogene_πUn_iff`, `homogene_πUn'_iff`. Not in `review/transcriptions.md`: the second sentence of p. 8 ends « en termes des conditions (4.1) et (4.2) » in ours, « (1.1) et (1.3) » in Book II (scan009); on Book II's reading the page states the false uniqueness twice (M2). |
| 16.6 | *faithful* | |
| 16.7 | *faithful* | |
| 16.8 | *faithful with remarks* | (v) is refuted faithfully: Book II reads « la seule famille … de $\mathcal{E}$ satisfaisant (1.1.) et (1.3) », with « (en termes intrinsèques : $\mathcal{E}$ gradué) », which is exactly what `seule_famille_fausse` contradicts; the hypotheses (i)–(iii) hold in $\Phi_0$ (`lefschetz_πUn`). The page does not ask the $\pi'_i$ to be non-zero, so $\pi'_1 = 0$ is admissible (and $\pi'$ satisfies (1.1), (3.0)). The witness is the smallest possible and needs no module. |
| 16.9 | *faithful* | |
| 16.10 | *faithful with remarks* | The counterexample meets the page: lower-triangular $2 \times 2$ matrices form a graded subring of $\operatorname{End}(R^2)$ (degrees $0$, $2$), (6.1) holds, (iv) holds, and $\mathcal{E}^{(-2)} = 0$ so (ii) fails. But `reciproque_trois_un_fausse` and `projecteurs_mem_of_primitifs` carry « 16, 9 » for the margin of p. 12; Divergence 7 does not list them. |
| 16.11 | *faithful* | |
| 16.12 | *faithful* | |
| 16.13 | *faithful with remarks* | Refutation correct ($\xi_0^n = n!\,\mathrm{vol}$ for the standard form). The docstring of `lambda0_L0_un_ne_un` puts between guillemets a French sentence (« $\Lambda_0L_0(1) = n$, alors que (6.15) exige $1$ … ») that is on no page of the folder; Divergence 7 lists only its attribute « 16, 16 » (M3). |
| 16.14 | *faithful with remarks* | Range $\alpha, \beta \le n - i$ confirmed by the page itself: p. 16 gives for $n = 1$ the basis $\pi_0, \pi_1, \pi_2, L, \Lambda$, i.e. $\sum_i (n-i+1)^2 = 5$ elements; the written range $2n - i$ would give $13$. Also: the defining formulas $\varphi^{\beta,\alpha}_i = L_0^{\beta-\alpha}\pi_{i+2\alpha,\alpha}$ use the p. 8 notation $\pi_{k,\alpha}$, which means « projection on $L^\alpha P^i$ » only for $k = i + 2\alpha \le n$ (above the middle p. 8 counts $\alpha$ from the top); `HomPhi0` follows the transcription's note (« the arrow $L^\alpha P^i \to L^\beta P^i$ »), the only consistent reading. Neither point is in the register (M4). |
| 16.15 | *faithful* | Left side of `proposition_page_14` asks the $w_i$ in $\mathcal{E}$ instead of $\Lambda \in \mathcal{E}$; equivalent by `lefschetz_iff_pseudoInverse`. Gradedness of $\varphi$ is not a field of `HomPhi0` but follows from `proj = π` and the table. |
| 16.16 | *to correct* | p. 16, `cor_page_16_tel_quel`, `seule_famille_fausse`. The witness for the criterion is faithful (both transcriptions: $(w_iL^{n-i} - 1)\pi_{2n-i}$; `cor_page_16_tel_quel` even quantifies over all $w$). But the register treats only the criterion as false and says the $\pi_i$ are unique « among the gradings for which some $u$ exists ». The Cor.'s first sentence says more: the $\pi_i$ are determined « en termes de la structure d'anneau gradué de $\mathcal{E}$ par les conditions (1.1) et (1.3) » (Book II scan017; ours similar). That is the false clause (v) of p. 9 again: with $\mathcal{E} = \Phi_0$, $n = 1$, $u = \mathrm{id}$, the family $\pi'$ of `seule_famille_fausse` satisfies (1.1), (1.3). The register (16.16, the table, Divergence 8 or 17) should say so and cite `seule_famille_fausse` (M1). Calling the criterion a slip of the pen for the two conditions of $(6.3)_i$ is right; it is his own unchecked line. |
| 16.17 | *faithful* | Book II's reading (« au plus un ») is the one answered by « Non »; `question_non` fits it. |
| 16.18 | *faithful with remarks* | `conditions_necessaires` is right, but `review/transcriptions.md` (row 16, 17) still says « 16.18 is *reading to check* » while the register now says *proved*; align the row. |
| 16.19 | *faithful* | |
| 16.20 | *faithful* | |
| 16.21 | *faithful* | Relations, basis and the two claims checked by hand ($L'^3 = L'\cdot LL' = L\cdot L'^2 = L^2L' = L^3$; $L'$ sends $L$ and $L'$ both to $LL'$). |
| 16.22 | *faithful* | |
| 16.23 | *faithful* | |
| 16.24 | *faithful* | |
| 16.25 | *faithful* | |
| 16.26 | *faithful* | |
| 16.27 | *faithful* | |
| 16.28 | *faithful* | |
| 16.29 | *faithful* | |
| 16.30 | *faithful* | |
| 16.31 | *faithful* | |
| 16.32 | *faithful* | |
| 16.33 | *faithful* | |
| 16.34 | *faithful* | |
| 16.35 | *faithful* | |
| 16.36 | *faithful* | |
| 16.37 | *faithful* | `h37` sums the tops $p_{j,n-j}$, $j < n$, i.e. degrees $n+1, \dots, 2n$, as on the page. |
| 16.38 | *faithful* | |
| 16.39 | *faithful with remarks* | Checked by hand on the decomposition of 16.34: with $\Lambda_Y$ inserted the identity holds exactly when $L^{j+1}_YP^i(Y) \neq 0$ can occur, i.e. $j + 1 \le (n-1) - i$, i.e. $i + j < n - 1$, which is Book II's range (scan040); for $i + j = n - 1$, $\varphi^*$ kills the top $L^{n-i}_XP^i(X)$ ($L_Y^{n-i}$ kills $P^i(Y)$) and no inserted operator can recover it. That also fits his conclusion: what « reste en suspens » is the $p^i_X$, i.e. the bottoms and tops. The register should prefer Book II's range together with the $\Lambda$ reading. |
| 16.40 | *faithful* | |
| 16.41 | *faithful* | |
| 16.42 | *faithful* | |
| 16.43 | *faithful with remarks* | Lean reading accurate (`hD` is the first clause of b), as the register says). On the reference: that $C(X) \Rightarrow D(X)$ over $\mathbb{C}$ (through the Hodge index theorem) is standard and is stated, for instance, in F. Charles, *Remarks on the Lefschetz standard conjecture and hyperkähler varieties* (arXiv:1002.5011), introduction, with a reference to Kleiman's surveys; D. I. Lieberman, *Numerical and homological equivalence of algebraic cycles on Hodge manifolds*, Amer. J. Math. 90 (1968), 366–374, is the right paper by title and is cited in that literature, but I could not read it, so the attribution of this implication to Lieberman is **not verified** here. Cite Kleiman, *Algebraic cycles and the Weil conjectures* (Dix exposés, 1968) and *The standard conjectures* (Motives, Proc. Sympos. Pure Math. 55, 1994) as the checkable references, and Lieberman as the usual attribution (M5). « In general it is open » is right. |
| 16.44 | *faithful with remarks* | The NB's whole point (« the preliminary condition in b) is then automatically satisfied ») is the hypothesis `h𝒜` of `rationalite_car_zero`: algebraic endomorphisms come from $F$-linear maps of a rational structure. That is the comparison with Betti cohomology, which is assumed. The status *proved* is generous; *partial* (like 16.43, 16.45) with « the comparison is a hypothesis » would be consistent. |
| 16.45 | *faithful* | |
| 16.46 | *faithful* | Jannsen, *Motives, numerical equivalence, and semi-simplicity*, Invent. Math. 107 (1992), is the right reference. |
| 16.47 | *faithful with remarks* | The gap in « we take $y = \Lambda_Y\varphi^+(x)$ » is real (checked by hand: for $x \in H^{n+1}(X)$, $n$ odd, $\varphi_*\Lambda_Y\varphi^*x = x - p^X_{n+1}x$, and $\varphi^*$ kills $L_XP^{n-1}(X)$). The page's indices are mixed: the bounds $2i \le n - 1$, $2i \ge n - 1$ are in codimension, the groups $H^i(Y) \to H^{i+2}(X)$ in degree (with twist dropped). Lean (`APrime`, `ADoublePrime`) takes $H^{2r}$, bound $2r$, and $\varphi_* : H^{2r}(Y) \to H^{2r+2}(X)$, which is the only consistent reading; the register's « Lean indexes by codimension » should say that the page itself mixes the two. |
| 16.48 | *faithful with remarks* | Odd case and `odd_step_fails_without_splitting` read; the even-case chain (`lefschetz_surj_of_aPrimeZero_even`, `aZero_even_of`) not checked line by line. The struck sentence « if $X$ is even-dimensional … » (machine-struck) is correctly left out. |
| 16.49 | *faithful* | |
| 16.50 | *faithful with remarks* | Gap confirmed by hand: $T_k$ keeps $H^\alpha$ for $k \le \alpha \le 2n - k$, and $\zeta^{n-k}$ on $\zeta^mH^{k-2m}$ ($m \ge 1$) is $\zeta^{n-k+m}$ on $P$-pieces of length $n - k + 2m$, non-zero; Book II's insertion « $u_i$ de degré $-2(n-i)$ » does not close it. Hypotheses: $\tau(\zeta) = \zeta$ and $\tau(\pi_a) = \pi_{2n-a}$ hold for the Poincaré-duality transpose of the cup product with a hyperplane class, so `lefschetz_of_transposition` is faithful and weaker than the page (no $\tau$-stability of $A$; $\zeta \in A$ only for `lemme_page_50`). Reading « $L$ » as $\Lambda$ is forced ($\zeta \in A$ is assumed, so « contient $L$ » with $L = \zeta$ would be empty). |
| 16.51 | *faithful with remarks* | The page's range is $1 \le i \le n$ with « inverse de $\zeta^i$ », Lean's $i < n$ with $\zeta^{n-i}$. Both cover degrees $0, \dots, n-1$ if $\zeta^i$ is read as $H^{n-i} \to H^{n+i}$ (index from the middle); with « $H^{2n-i} \to H^i$ » as written, $i = 0$ would be missing and $i = n$ trivial. The register should record the range as well as the operator. |

Counts: 37 faithful, 13 faithful with remarks, 1 to correct.

## Main comments

**M1 — The Cor. of p. 16 repeats the false uniqueness of p. 9.**
*Location:* 16.16 (p. 16); table row 16.16; Divergences 8, 17.
*Observation:* the register records only the criterion $(w_iL^{n-i} - 1)\pi_{2n-i} = 0$ as false.
The first sentence of the Cor. also states that the $\pi_i$ are determined by the graded ring
structure « par les conditions (1.1) et (1.3) ». In $\Phi_0$ for $n = 1$ with $u = \mathrm{id}$ the
hypotheses of the Cor. hold and $\pi'$ (`πUn'`) is a second such family.
*Evidence:* `seule_famille_fausse`, `lefschetz_πUn`; Book II scan017 and our p. 16 (checked by hand).
*Action:* in 16.16 and Divergence 17, add « p. 16, first sentence: same false claim as (v) of p. 9
(`seule_famille_fausse` with $u = \mathrm{id}_{\Phi_0}$); what holds is uniqueness among gradings
admitting such a $u$ (`unicite_lefschetz`) ». No Lean change needed; the docstring of
`seule_famille_fausse` could name p. 16 as well.

**M2 — The two false-uniqueness witnesses are faithful.**
*Location:* 16.5, 16.8, 16.16.
*Observation:* `PhiUn` with `πUn` is $\Phi_0$ for $n = 1$, a graded subring of
$\operatorname{End}(\mathbb{Z}^3)$ satisfying (6.1)–(6.3), so it meets every hypothesis of p. 8,
the Théorème of p. 9 and the Cor. of p. 16. `πUn'` satisfies (1.1), (3.0), and has the same
homogeneous elements (hence (1.3) a), b) and (1.4)); nothing on the page asks $\pi'_1 \neq 0$. For
the criterion of the Cor., $L\pi_2 = 0$ makes $(wL - 1)\pi_2 = -\pi_2 \neq 0$ for every $w$. Both
transcriptions read $\pi_{2n-i}$ there ($\pi_i$ struck in Book II). One unrecorded disagreement:
p. 8, end of the paragraph after $(6.3)_i$, « (4.1) et (4.2) » (ours) against « (1.1) et (1.3) »
(Book II).
*Evidence:* `seule_famille_fausse`, `cor_page_16_tel_quel`, `homogene_πUn_iff`,
`homogene_πUn'_iff` (read, not built); hand computation in $M_2(\mathbb{Z}) \times \mathbb{Z}$.
*Action:* add the p. 8 row to `review/transcriptions.md`; nothing else.

**M3 — A docstring quotes a sentence that is not on the page.**
*Location:* `Folder16.lean`, `lambda0_L0_un_ne_un` (and its attribute « 16, 16 »).
*Observation:* the docstring puts in guillemets « $\Lambda_0L_0(1) = n$, alors que (6.15) exige $1$ …
l'identification ne vaut donc que pour $n = 1$ ». Neither transcription has it on p. 13 or p. 16;
it is the edition's comment. Likewise `reciproque_trois_un_fausse` and
`projecteurs_mem_of_primitifs` carry « 16, 9 » for the margin of p. 12.
*Evidence:* `transcripts/16/batch-01.fr.tex` pp. 13, 16; Book II scan017 (checked by hand).
*Action:* in a Lean PR, remove the guillemets (or rephrase as the edition's remark) and fix the
three attributes; extend Divergence 7 to list them.

**M4 — $\Phi_0$: index range and the meaning of $\pi_{i+2\alpha,\alpha}$.**
*Location:* 16.14 (p. 14), Divergences 6 and 18.
*Observation:* the page's own example on p. 16 (basis of five elements for $n = 1$) fixes the range
$\alpha, \beta \le n - i$; the written $2n - i$ would give thirteen. The defining formulas of the
$\varphi^{\beta,\alpha}_i$ through $\pi_{i+2\alpha,\alpha}$ agree with p. 8's notation only for
$i + 2\alpha \le n$, since p. 8 indexes the pieces of $M^{2n-i}$ from the top.
*Evidence:* our p. 14 and its note, Book II scan015, p. 16 (checked by hand); `HomPhi0`.
*Action:* add both remarks to 16.14 and Divergence 18; the « doubtful » in Divergence 6 can become
« settled by p. 16 ».

**M5 — The Lieberman reference (16.43) is plausible but unverified.**
*Location:* 16.43; the step 10 map of the conjectures if it repeats it.
*Observation:* $C(X) \Rightarrow D(X)$ in characteristic $0$ through the Hodge index theorem is
standard (stated over $\mathbb{C}$ in the introduction of arXiv:1002.5011, with references to
Kleiman). Lieberman's 1968 paper in Amer. J. Math. 90 is on exactly this question for Hodge
manifolds, but its text was not accessible here; secondary sources cite it mostly for abelian
varieties.
*Evidence:* the arXiv paper above (read); Lieberman's paper not read.
*Action:* cite Kleiman 1968 (*Dix exposés*) and Kleiman 1994 as the checkable references and keep
Lieberman with « usually attributed to »; mark it checked once someone reads the paper.

**M6 — 16.39: the range decides as much as the inserted letter.**
*Location:* 16.39 (p. 39), Divergence 11, `review/transcriptions.md` row 16, 39.
*Observation:* with $\Lambda_Y$ inserted, $\varphi_*p^{i,j}_Y\Lambda_Y\varphi^* = p^{i,j+1}_X$ holds
for $i + j < n - 1$ (Book II) and fails for $i + j = n - 1$ (ours), where $\varphi^*$ kills the top
$L^{n-i}_XP^i(X)$. With $L_Y$ it fails in every case. His conclusion, that only the $p^i_X$
(bottoms and tops) remain, agrees with $\Lambda_Y$ and Book II's range.
*Evidence:* hand computation on the decomposition of 16.34 (weak and hard Lefschetz for $X$, $Y$).
*Action:* keep *reading to check*, but write in 16.39 « most likely $\Lambda_Y$, range
$i + j < n - 1$ (Book II); then true ».

**M7 — A small labelled formula has no row.**
*Location:* p. 45, left margin: « N.B. $(\varphi^*\Lambda_X)L_X + L_Y(\varphi^*\Lambda_X) =
\varphi^*(\varphi_*\Lambda_Y\varphi^* + \mathrm{id}_X)$ ».
*Observation:* the transpose of the identity of p. 41 (16.40). It holds: by (5),
$\Lambda_XL_X + L_X\Lambda_X = \varphi_*\Lambda_Y\varphi^* + \mathrm{id}_X - p^X_n$, and
$\varphi^*p^X_n = 0$ because $P^n(X) = \operatorname{Ker}\varphi^*$ (16.33). It is a one-line
corollary of `formule_cinq` with $\varphi^*L_X = L_Y\varphi^*$ and $\varphi^*p^X_n = 0$ as
hypotheses. The other unlabelled statements of pp. 43–46 are correctly listed as not in the count.
*Evidence:* our p. 45 (checked by hand).
*Action:* add it to 16.40 or 16.41 (« also the transposed formula of the p. 45 margin »), or as a
row *not formalised*; optionally a three-line Lean lemma next to `formule_page_41`.

**M8 — Status of 16.44.**
*Location:* 16.44 (p. 48), table.
*Observation:* the step that makes the NB true in characteristic $0$ (algebraic correspondences
preserve a rational structure) is the hypothesis `h𝒜`; what is proved is the linear algebra after
it.
*Evidence:* `rationalite_car_zero`, `inverse_algebrique_car_zero`.
*Action:* change the status to *partial* (or keep *proved* with « in the linear-algebra form; the
comparison with rational cohomology is assumed » in the table's notes column).

## Answers

Answered on 20 December 2026 in the pull request `answer-motifs-7`. The Lean files changed are
`Folder16.lean` (docstrings and two attributes), `Folder16Graduation.lean` and
`Folder16Formulaire.lean` (one new theorem each); each compiles with no error and no warning
under the library's options with `warningAsError`.

- **M1 (16.16, to correct): fixed.** 16.16, its table row and Divergence 17 now say that the first
  sentence of the Cor. repeats the false clause (v) of p. 9, refuted by `seule_famille_fausse`
  with $\mathcal{E} = \Phi_0$, $n = 1$, $u = \mathrm{id}$, and cite `unicite_lefschetz` for what
  holds (uniqueness among the gradings admitting such a $u$). The status stays *corrected*: both
  clauses are refuted in Lean and a corrected form is proved. The docstring of
  `seule_famille_fausse` and the module docstring of `Folder16Graduation.lean` name p. 16 too;
  the errata row of 16.16 is updated.
- **M2 (p. 8): fixed.** New row « 16, 8 » in `review/transcriptions.md`: « (4.1) et (4.2) »
  (ours) against « (1.1) et (1.3) » (Book II, « 1.3 » doubtful), undecided, with what each
  reading implies.
- **M3 (docstring, attributes): fixed in part.** The docstring of `lambda0_L0_un_ne_un` no longer
  puts the sentence between guillemets; it is paraphrased as the edition's remark.
  `reciproque_trois_un_fausse` and `projecteurs_mem_of_primitifs` now carry « 16, 12 » (the step
  « (iv) implique (ii) » is on p. 12, not p. 9), and their docstrings say so; both are listed in
  Divergence 7. The attribute « 16, 16 » of `lambda0_L0_un`, `lambda0_L0_un_ne_un` is unchanged
  (outside this answer), as Divergence 7 says.
- **M4 ($\Phi_0$, 16.14): not done here.** Outside the items of this answer; left for a later pass.
- **M5 (16.43): fixed.** 16.43 now cites Kleiman 1968 (*Dix exposés*) and Kleiman 1994 (*Motives*,
  Proc. Sympos. Pure Math. 55) as the checkable references and says that the implication is
  usually attributed to Lieberman (Amer. J. Math. 90, 1968), a paper not checked here.
- **M6 (16.39): fixed.** 16.39, its table row, Divergence 11, the errata row and the « 16, 39 »
  row of `review/transcriptions.md` now say which reading makes the identity true ($\Lambda_Y$
  inserted, $i + j < n - 1$, Book II's range) and that it fails for $i + j = n - 1$ or with
  $L_Y$. The status stays *reading to check* until the facsimile is read.
- **M7 (p. 45 margin): fixed.** New row 16.52 (numbered last so that the numbers already cited
  stay valid), proved in Lean as `formule_marge_page_45` (`@[montpellier "16, 45"]`) from (4),
  the margin of (5), $\varphi^*L_X = L_Y\varphi^*$ and $\varphi^*p^X_n = 0$; status *partial*,
  the last two being hypotheses (16.33 is not formalised), as for 16.37 and 16.40.
- **M8 (16.44): fixed.** Status *partial*: the comparison with rational cohomology is the
  hypothesis `h𝒜`.
- **16.18 row of `review/transcriptions.md`: fixed.** It now says that every arrow of both
  readings holds and 16.18 is *proved*.
- **16.51 (range): fixed.** The register records the page's $1 \le i \le n$ against Lean's
  $i < n$, and the new `corollaire_page_50_le` proves the version with $i \le n$ (the case
  $i = n$ is $\zeta^0$ on $H^n$, inverted by $1$). It gets no page attribute, since the page's
  index is read from the middle. A row for the range is added to `review/transcriptions.md`.
- **Totals.** Folder 16: 52 statements (proved 22, corrected 3, refuted 2, partial 13, not
  formalised 10, conjecture 1, reading to check 1); register: 733. `scripts/check_register.py`
  passes for both registers.
