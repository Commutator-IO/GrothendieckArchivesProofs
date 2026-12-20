# Review of chapter 1 (folder 10): Tensor categories and Tannaka duality

- Date: 20 December 2026
- Reader: fresh AI reader, did not write the proofs
- Commit reviewed: `a62a130671e1213f23ae42218e6d3536490bbac8` (origin/main)
- Register: [chapter-1-tensor-categories.md](../chapter-1-tensor-categories.md)
- Sources read: our transcription `transcripts/10/batch-01.fr.tex` (pp. 3–4, 11),
  `batch-04.fr.tex` (pp. 62–64), `batch-06.fr.tex` (pp. 105–107, 117–120), `batch-07.fr.tex`
  (pp. 121–123, 128–131, 139), `batch-08.fr.tex` (pp. 142–151), `batch-09.fr.tex` (pp. 164–168,
  180), `batch-10.fr.tex` (pp. 181–188); Book II scans `10_scan119`, `132`, `144`, `147`, `148`,
  `150`, `152`, `165`, `167`, `169`, `182`, `184`, `186`, `189` (scan = page + 1, checked again on
  scans 165, 182, 184 and 189, which carry the sheet number); the Lean files `Folder10.lean`,
  `Folder10TensorCategories.lean`, `Folder10Dictionary.lean`, `Folder10RepresentationRings.lean`,
  `Folder10Polarisations.lean`, `Folder10Filtrations.lean` (statements and docstrings read,
  nothing compiled or elaborated); the table of contents of Deligne–Milne, *Tannakian
  categories* (revised version, 2022).

Order of work, as asked: (1) every row the register calls false on the page, (2) every row
marked *proved* or *corrected*, (3) the *partial* rows, (4) a sample of the other rows, (5)
labelled statements with no row. The 64 rows of the pages listed above were read against the
page. The other 124 rows (pp. 5–10, 12–30, 59–61, 65–104, 108–116, 124–127, 132–138, 152–160,
169–179, 189–197) were checked for consistency of status and reason only. 116 of them are
marked « page not re-read »; their *faithful* means only that nothing in the register is
inconsistent. The other 8 carry a remark on a reference, an attribute or a leftover word.

Exclusions are right: no row cites pp. 32–57 (SGA 3 typescript; Book I scans 033–058) or pp.
85–86. The numbering jumps from 10.39 (p. 30) to 10.40 (p. 59) and from 10.73 (p. 83) to
10.74 (p. 88).

These are private working notes, not dated on the leaves: the typescript « ⊗-catégories » and his
hand notes on it, drafts for Saavedra, computations. Many open points are his own (« A
prouver », « à regarder », « ??? », « Caractéristique 0 ? », « sans doute »). Two of the three
rows to correct below take as an error what is his own correction or his notation.

## Statement by statement

| No. | Verdict | Note |
|---|---|---|
| 10.1 | *faithful with remarks* | Matrix model with $L$ the unit and $\mathrm{End}(M)$ the full matrix algebra; the bijection $\mathrm{Hom}(M \otimes M, L) \simeq \mathrm{End}(M)$ itself ($a \mapsto Fa$) is not stated, only its effect on transposes (`transpose_form_eq`). *Proved* is the chapter-7 practice for a linear-algebra model; the register says what is not modelled. |
| 10.2 | *faithful* | The page's parenthesis (End semisimple, restriction to subobjects) is what the row lists. |
| 10.3 | *faithful with remarks* | The page assumes $\varphi$, $\psi$ both $\varepsilon$-symmetric. Then the two halves are equivalent: $(c^\dagger)^\dagger = \varepsilon_F\varepsilon_G\, c$ and $\mathrm{Tr}(c\,c^\dagger) = \mathrm{Tr}(c^\dagger c)$, so `CrossPos F G ↔ CrossPos G F` is a short lemma (checked by hand); for opposite parities the two halves exclude each other, which is why the page's hypothesis matters. The partiality is honestly described; say « same parity, as on the page » rather than « for forms of the same parity ». |
| 10.4 | *faithful* | Witness and the margin's mechanism (an object with no maps to or from $M$) as on the page. |
| 10.5 | *faithful* | True: positive elements of a finite-dimensional real algebra with positive involution are $a^*a$, and $\mathrm{Tr}((bca^{-1})^\dagger(bca^{-1})) > 0$ (checked by hand). |
| 10.6 | *faithful* |  |
| 10.7 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.8 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.9 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.10 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.11 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.12 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.13 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.14 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.15 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.16 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.17 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.18 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.19 | *faithful* | Hand argument checked against p. 11 (the page's own trace computation). |
| 10.20 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.21 | *faithful with remarks* | Deligne–Milne: polarisations, Weil forms and their description by Hodge-type elements are §4 « Polarizations » (checked on the table of contents of the 2022 revised version); §5 is « Graded Tannakian categories » (graded polarizations, Tate triples). Cite §4, and §5 for the graded setting (M6). |
| 10.22 | *faithful with remarks* | Same reference remark as 10.21 (§4, not §5). |
| 10.23 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.24 | *faithful with remarks* | Note « the linear-algebra core is *ready* » survives from step 0 while no row may be *ready* any more (M5). |
| 10.25 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.26 | *faithful with remarks* | Same reference remark as 10.21. |
| 10.27 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.28 | *faithful with remarks* | Same reference remark as 10.21. |
| 10.29 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.30 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.31 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.32 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.33 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.34 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.35 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.36 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.37 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.38 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.39 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.40 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.41 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.42 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.43 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.44 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.45 | *faithful* |  |
| 10.46 | *faithful* |  |
| 10.47 | *faithful with remarks* | $D_4 \not\simeq Q_8$ is right (6 against 2 elements of square 1). The step « hence their categories are not ⊗-equivalent by Tannaka duality (Mathlib's finite-group form) » needs more than Mathlib has: Mathlib recovers $G$ from `FDRep k G` *with its forgetful functor*; an abstract ⊗-equivalence needs the uniqueness of the fibre functor over an algebraically closed field (Deligne 1990). Also, the page's « caractères numériques » 1), 2), 4) (p. 62–63) coincide for $D_4$, $Q_8$ only once the equality of character tables is granted, which is not formalised (as the row says). |
| 10.48 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.49 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.50 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.51 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.52 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.53 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.54 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.55 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.56 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.57 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.58 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.59 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.60 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.61 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.62 | *faithful with remarks* | Note « the eigenvalue criterion is *ready* » is a step-0 leftover (M5). |
| 10.63 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.64 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.65 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.66 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.67 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.68 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.69 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.70 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.71 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.72 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.73 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.74 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.75 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.76 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.77 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.78 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.79 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.80 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.81 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.82 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.83 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.84 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.85 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.86 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.87 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.88 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.89 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.90 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.91 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.92 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.93 | *faithful* |  |
| 10.94 | *faithful* | The page says « conjecture de Hodge standart »; reading it as the Hodge conjecture for the Betti–Hodge functor is right. |
| 10.95 | *faithful* |  |
| 10.96 | *faithful* |  |
| 10.97 | *faithful* | Example checked by hand: $e_0$, $(\sqrt2,1,i)$, $(\sqrt2,1,-i)$ span $\mathbb{C}^3$ (determinant $-2i$); a complement of $\mathbb{Q}e_0$ would have complexification $V^{1,-1} \oplus V^{-1,1}$, whose real points are the plane $x_0 = \sqrt2\,x_1$, not rational. The page's definition (p. 105: rational $V$, bigrading of $V_{\mathbb{C}}$, total grading over $\mathbb{Q}$, Hodge symmetry) is exactly what the example satisfies; no polarisation is asked. |
| 10.98 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.99 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.100 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.101 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.102 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.103 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.104 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.105 | *faithful with remarks* | `braiding_unit_unit` uses Mathlib's monoidal axioms, which include the triangle; on the page the compatibility of $(\mathbf 1, u, v)$ with $\varphi$ is only a margin of d), and p. 119 asks whether it is a consequence. The row should say that *proved* is for Mathlib's axioms (page's d) plus its margin). |
| 10.106 | *faithful* | Uniqueness proved from left compatibility alone, stronger than the page; « A vérifier » (existence of the compatibilities) left open, as he leaves it. |
| 10.107 | *to correct* | p. 118, 3) b); `not_unit_of_tensor`, `unit_of_tensor_of_isIso`. The witness is right, but the page does not claim b) follows from a). The typed « c'est peut-être conséquence formelle de a) » is corrected by hand: « peut-être » struck and « sans doute pas une » written in (ours: struck word plus margin; Book II scan119: « ce n'est sans doute pas une conséquence formelle de a) – à regarder, cf plus bas »). On p. 119 he adds « (mais bien de b)) » and strikes « sous réserve de vérification indiquée dans 3° ». So his last word is the Lean result, and « cf plus bas » points at p. 168, the invertible case (`unit_of_tensor_of_isIso`). Not *corrected* and not false on the page: *partial* (the N.B. « Cet $i$ sera alors uniquement déterminé » has no Lean statement). Remove it from the « false on the page » lists (§1, README, issue #235, errata row 10.107) (M1). |
| 10.108 | *faithful* |  |
| 10.109 | *faithful* |  |
| 10.110 | *faithful* | Dictionary statements read: each `…_intertwines_iff` quantifies over all modules and is an iff with the coalgebra axiom; faithful at the algebra level. |
| 10.111 | *faithful* |  |
| 10.112 | *faithful* |  |
| 10.113 | *faithful with remarks* | Correct as described. Since « de car. nulle » is struck on p. 121, the claim is stated for every $k$ and is false in characteristic 2 (his own remark, p. 123); the status could equally be *corrected*. Not a defect. |
| 10.114 | *faithful* |  |
| 10.115 | *faithful* |  |
| 10.116 | *faithful* |  |
| 10.117 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.118 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.119 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.120 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.121 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.122 | *faithful with remarks* | Hypotheses of the p. 128 question are met by the p. 130 example ($A = k[G]$, commutative with antipode; $B$ the twisted group algebra, associative and unital; the fibre functor respects $\mathbf 1$, $\varphi$, $\vee$, not $\psi$). The Lean names check only that two Pauli matrices anticommute and that the cocycle is not a coboundary; $B \simeq k^\alpha[G] \simeq M_2(k)$ is by hand, as the row says. |
| 10.123 | *faithful* |  |
| 10.124 | *faithful* |  |
| 10.125 | *faithful* | Example checked: in $\{e, p\}$ with $p^2 = p$, $g'g'' = e$ only for $g' = g'' = e$. |
| 10.126 | *faithful* |  |
| 10.127 | *faithful* | Only $\ell = 2$ is proved, as the row says; the page has « deux groupes cycliques isomorphes d'ordre premier à car. $k$ ». |
| 10.128 | *faithful* |  |
| 10.129 | *to correct* | p. 131; no Lean. The verdict depends on what « foncteurs fibres gradués » means, and the register reads it one way without saying so. With n° 8 (pp. 121–122), a twisted fibre functor takes values in $\mathrm{Gradf}(k) = \underline{D}^{\mathbb{Z}}$ (Z-graded, Koszul rule). For $G$ finite, a ⊗-functor to Z-graded spaces sends each invertible $L_g$ to a line of degree $d(g)$ with $d : G \to \mathbb{Z}$ additive, so $d = 0$. The functor is then an ordinary fibre functor, which the page has just excluded for $\sigma \ne 1$. So with Z-gradings his « sans doute … même résultat négatif » is *true* (checked by hand; for $\sigma(1,1) = -1$ on $\mathbb{Z}/2$ the Koszul sign $+1$ on $F(L)^{\otimes 2}$ against $-1$ gives $2 = 0$, `two_eq_zero_of_koszul_line`). The super-vector-space witness needs Z/2-gradings (« gradués mod 2 », margin of p. 130), and then it is right. Status should be *reading to check* (or *corrected*, stating both readings), with the Z-graded case recorded as true (M2). |
| 10.130 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.131 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.132 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.133 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.134 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.135 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.136 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.137 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.138 | *faithful* |  |
| 10.139 | *faithful* | The identification of rank-one $K'$-motives of level 0, weight 0 with characters of $\pi$ is the page's own (p. 139); the Lean is the rest. |
| 10.140 | *faithful* | Definitional, as the row says. |
| 10.141 | *faithful with remarks* | Witness faithful ($\mathrm{Res}\,\mathrm{Ind}\,\mathrm{sgn} = 1 + 2\,\mathrm{sgn}$; induction modelled correctly; $(0\,1)$ fixes `wSgn`). Over $\mathbb{Q}$ only, enough against a formula asserted for any $k$. Book II (scan144) has more than ours: a struck second line of (5), $I^u A^u(M') = M'^{[G':G]}$, and a margin (*) $A^{u_{p,q}}(M * M') = (M \boxtimes M')^{(p+q)!/p!q!}$, the module form of (29), false by the same witness. Equation numbers differ ((11)–(14) in Book II against (10)–(13) in ours). Neither is in the register or `review/transcriptions.md` (M4). |
| 10.142 | *faithful* |  |
| 10.143 | *faithful* |  |
| 10.144 | *faithful* |  |
| 10.145 | *faithful* | Book II adds « involutif » and a margin « $A(u)$ injectif si $u$ surjectif (Jordan–Hölder) » (scan147), not registered (M4). |
| 10.146 | *faithful* | Witness faithful; both lines of (26) as read in both transcriptions (Book II scan147). For $A(u)I(u)$ the counterexample is 10.141's, since for $\{e\} \subset \mathfrak S_2$ that half holds. |
| 10.147 | *faithful* |  |
| 10.148 | *faithful with remarks* | Witness faithful: $u_{2,1}$ embeds $\mathfrak S_2 \times \mathfrak S_1$ as $\langle(0\,1)\rangle$, and $\mathrm{sgn} * 1 = \mathrm{Ind}_{\langle(0\,1)\rangle}^{\mathfrak S_3}\mathrm{sgn}$. `res_ind_sgn_ne` carries only « 10, 143 »; the refutation of (29) is in its docstring. Add « 10, 147 » or a one-line corollary so that the p. 147 attribution is visible. |
| 10.149 | *faithful* |  |
| 10.150 | *faithful* | Witness checked by hand: $(0\,1)(2\,3)$ acts on the six 2-subsets with fixed points $\{0,1\}$, $\{2,3\}$ and two 2-cycles, so the restriction is $4 + 2\,\mathrm{sgn}$; `wOne` is the indicator of the coset $H(1\,2)$ and is moved. |
| 10.151 | *faithful* |  |
| 10.152 | *faithful with remarks* | Book II reads « formes linéaires entières », so genuine integral forms, as the register says. The refutation is wider than $n = 2$: for real forms $\sigma^1 = \sigma^2 = 0$ forces every $\alpha^i = 0$ ($\sum (\alpha^i)^2 = 0$), so for $n \ge 3$ only $C^n = 0$ is reached. $C^n$ is an index, not a power; `lemme_151_false` takes the admissible special case $C^2 = C \cdot C$. Worth one sentence in the row. |
| 10.153 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.154 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.155 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.156 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.157 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.158 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.159 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.160 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.161 | *faithful with remarks* | `diagonal_unique` carries « 10, 165 », but the sentence (« … suffit déjà à déterminer un $U \to U \hat\otimes U$ unique ») is on p. 164: Book II scan165 is sheet 164, and our p. 164 has the same words. Off by one, scan number for page (M3). |
| 10.162 | *to correct* | p. 166; `contract_intertwines_iff`. The Lean is right but the verdict is not. « $P(\vee \otimes 1)\Delta = 1$ » is right if « 1 » is the unit of the convolution algebra, i.e. $\eta\varepsilon$. That is how he uses it on p. 168, where it gives $\check s s = 1$ for $s \in G$; with $1 = \mathrm{id}_U$ he would get $\check s s = s$ (both transcriptions, Book II scan169). So this is notation, not an error. Status *partial* (the coalgebra-isomorphism part and the right-hand evaluation are not formalised), with a note that « 1 » means $\eta\varepsilon$. Remove « the antipode axiom written « = 1 » » from the false-on-the-page lists and the errata row 10.162 (M1). |
| 10.163 | *faithful* |  |
| 10.164 | *faithful with remarks* | Correct. But the boxed « Conclusion » of p. 168 (Book II scan169) has no row: if $G$ is total, there is at most one continuous linear $\vee$ with $P(\vee \otimes 1)\Delta = 1$, and it is automatically an anti-automorphism, $\varepsilon$-invariant, a coalgebra automorphism, with $s^\vee = s^{-1}$ (M4). |
| 10.165 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.166 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.167 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.168 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.169 | *faithful* |  |
| 10.170 | *faithful with remarks* | Witness faithful: $k[\mathbb{Z}/2]$ over $\mathbb{F}_2$ is indecomposable and self-dual, and `no_trivial_summand` excludes any trivial summand of $\mathrm{End}\,V$ (finite check). Reading: ours « a toujours pour composante une unité suivant $e$ », Book II (scan182) « composante non nulle ». The register's « true in characteristic 0 » holds for « non nulle » (trace splitting). It fails for « une unité » (multiplicity exactly 1) over a non-closed field: the rotation of order 4 on $\mathbb{R}^2$ has $\dim \mathrm{End}_G = 2$, so $e$ occurs twice in $V \otimes V^\vee$. Record the reading and qualify « true in characteristic 0 » (absolutely indecomposable $V$, or Book II's reading). Benson–Carlson 1986 is the right reference. |
| 10.171 | *faithful* |  |
| 10.172 | *faithful with remarks* | Only the second clause is refuted (classification by nilpotent operators); « toutes les représentations rationnelles de $k$ sont unipotentes » holds in every characteristic. His margin « Caractéristique 0 ? » and his own p. 185 already make the point, so this is his doubt confirmed rather than an unnoticed error. `frobRep_not_exp` is sufficient; `frobRep_inequiv` (infinitely many classes in dimension 2 against two nilpotent classes) refutes the bijection directly. |
| 10.173 | *faithful* | Book II scan186 confirms « irréductible »; with « indécomposables » the commutant argument (a field) would not apply. |
| 10.174 | *faithful* |  |
| 10.175 | *faithful* |  |
| 10.176 | *faithful* |  |
| 10.177 | *faithful* |  |
| 10.178 | *faithful* | Recomputed: $\xi^4 = \xi(2E_2 + E_4) = 2E_1 + 3E_3 + E_5$, $E_5 = \xi^4 - 3\xi^2 + 1$; both transcriptions read « + 5 » (Book II scan189). The Clebsch–Gordan rule is the definition of `strE`, tied to representations only through `xi_tensor_string` at $p = 0$; the row says so. |
| 10.179 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.180 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.181 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.182 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.183 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.184 | *faithful* | Hypotheses added are listed ($p \in \mathbb{N}$, $p \ne 0$; $Y$ diagonalisable with integer weights). For $p = 0$ the strings are still the indecomposables (Jordan blocks on weight spaces), so the restriction is one of convenience. |
| 10.185 | *faithful with remarks* | `string_iso_imp`, `string_end_scalar`, `string_indecomposable` carry « 10, 191–197 » though the statements are on p. 194 (Divergence 4 says so; still open). |
| 10.186 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.187 | *faithful* | Status and reason checked for consistency; page not re-read. |
| 10.188 | *faithful* | Status and reason checked for consistency; page not re-read. |


Counts: 165 faithful (116 of them on status only, page not re-read), 20 faithful with remarks,
3 to correct (10.107, 10.129, 10.162).

**The rows that are false on the page, one by one.**

| Row | Page | Witness faithful to the page? | Reading certain? |
|---|---|---|---|
| 10.141 (5) | 143 | yes (`res_ind_sgn_ne`) | yes, both transcriptions |
| 10.146 (26) | 146 | yes (`ind_res_one_ne`) | yes, both |
| 10.148 (29) | 147 | yes (same witness) | yes, both |
| 10.150 (iii) | 149 | yes (`res_ind_diag_ne`) | yes, both |
| 10.152 Lemme | 151 | yes (`lemme_151_false`); false for every $n \ge 2$ | yes; Book II « entières » |
| 10.170 hypergroupe | 181 | yes in characteristic 2 (`no_trivial_summand`) | « une unité » / « non nulle »: refutation holds for both |
| 10.172 nilpotent classification | 183 | yes (`frobRep_not_exp`) | yes; his margin already doubts it |
| 10.107 b) from a) | 118 | the witness is right | **the page says the opposite** (« sans doute pas une ») |
| 10.162 « = 1 » | 166 | the Lean is right | **« 1 » is the convolution unit** (p. 168) |
| 10.178 $E_5$ | 188 | yes (`table_188`) | yes, both read « + 5 » |
| 10.122 question | 128/130 | yes, by his own p. 130 (Lean: matrices only) | yes |
| 10.97 semisimplicity | 107 | yes (paper, checked) | yes |
| 10.129 « sans doute » | 131 | only for Z/2-gradings | **« gradués » ambiguous; Z-graded: true** |

## Main comments

**M1 — Two « errors » on the page are his own correction and his notation.**
*Location:* 10.107 (p. 118), 10.162 (p. 166); §1 « Step 4 », README, issue #235 step 4,
errata rows 10.107 and 10.162.
*Observation:* (a) On p. 118 the typed « (c'est peut-être conséquence formelle de a) — à
regarder) » is corrected in his hand: « peut-être » struck, « sans doute pas une » written in.
Book II scan119 reads the whole as « ce n'est sans doute pas une conséquence formelle de a) – à
regarder, cf plus bas ». On p. 119 he adds « (mais bien de b)) » to the sentence on morphisms of
⊗-functors and strikes the reservation about 3°. `not_unit_of_tensor` confirms his corrected
guess. His « cf plus bas » is p. 168 (ε(s)² = ε(s), s invertible), the case that
`unit_of_tensor_of_isIso` proves. (b) On p. 166, « $P(\vee \otimes 1)\Delta = 1$ » is used on
p. 168 to get $\check s s = 1$, which holds only if « 1 » is $\eta\varepsilon$, the unit of the
convolution algebra. With $1 = \mathrm{id}_U$ it would give $\check s s = s$. The formula is the
antipode axiom in convolution notation.
*Evidence:* our p. 118 (struck word, margin), Book II scan119; our pp. 166, 168, Book II scans
167, 169 (checked by hand); `not_unit_of_tensor`, `unit_of_tensor_of_isIso`,
`contract_intertwines_iff`.
*Action:* 10.107 → *partial* (3) b) answered as he guessed; the N.B. « $i$ uniquement
déterminé » not formalised), label « b) not a formal consequence of a) (his corrected remark) ».
10.162 → *partial*, with « 1 = $\eta\varepsilon$ (convolution unit), as p. 168 uses it ». Remove
both from the « false on the page » lists and from `errata.md`; add the p. 118 reading (« ce
n'est sans doute pas une ») to `review/transcriptions.md`. The chapter's totals become corrected 1,
partial 35. No Lean change: the docstring of `not_unit_of_tensor` already quotes « sans doute
pas »; the docstring of `contract_intertwines_iff` (« must be … not `1` ») should say « read
`1` as `η ∘ e` ».

**M2 — 10.129: the verdict depends on the grading group.**
*Location:* 10.129 (p. 131); errata row 10.129; §1.
*Observation:* in n° 8 (pp. 121–122) twisted fibre functors take values in Z-graded spaces with
the Koszul rule. For a finite $G$ a ⊗-functor to Z-graded spaces puts every invertible object in
degree 0 (degrees add, $G$ is finite), so it is an ordinary fibre functor; for $\sigma \ne 1$ there
is none, as the page has just shown. With that reading his « sans doute … même résultat négatif en
toute caractéristique » is true. The register's super-vector-space witness ($G = \mathbb{Z}/2$,
$\sigma(1,1) = -1$, identity functor) needs Z/2-graded targets, which his margin of p. 130
(« foncteurs fibres gradués mod 2 ») does consider.
*Evidence:* our pp. 121–122, 130–131, Book II scan132 (checked by hand);
`two_eq_zero_of_koszul_line` gives the sign clash for one line.
*Action:* status *reading to check* (or *corrected*, stating both readings): true for Z-graded
twisted fibre functors (n° 8), false for Z/2-graded ones (super vector spaces, Deligne 2002).
Update the errata row. Optional Lean: for a finite group, an additive degree map to ℤ is zero, and
the Koszul clash of `two_eq_zero_of_koszul_line` then refutes any Z-graded fibre functor for
$\sigma(g, g) = -1$.

**M3 — One attribute is a scan number.**
*Location:* `Folder10Dictionary.lean`, `diagonal_unique` (« 10, 165 »); row 10.161.
*Observation:* the uniqueness of the diagonal is stated on p. 164 (Book II scan165 is sheet
164; our p. 164 has the same words). Also still open from Divergence 4: `string_end_scalar`,
`string_indecomposable`, `string_iso_imp` carry « 10, 191–197 » for statements of p. 194, and the
module docstring of `Folder10.lean` lists « every indecomposable is a string » under *Not
formalised* although `indecomposable_is_string` proves it (at the Lie-algebra level).
`res_ind_sgn_ne` refutes (29) of p. 147 but carries only « 10, 143 ».
*Evidence:* our p. 164; Book II scan165; the files.
*Action:* in a Lean PR: « 10, 164 » on `diagonal_unique`; « 10, 194 » on the three string
theorems; update the `Folder10.lean` docstring; add « 10, 147 » for (29) (a second attribute or a
one-line corollary).

**M4 — Labelled statements and readings with no row.**
*Location:* pp. 143, 146, 168, 131.
*Observation:* (a) p. 168, boxed « Conclusion » (Book II scan169; ours mostly illegible): if
$G$ is total in $U$ there is at most one continuous linear $\vee$ with $P(\vee \otimes 1)\Delta =
1$, and it is automatically an algebra anti-automorphism, $\varepsilon$-invariant, a coalgebra
automorphism, with $s^\vee = s^{-1}$ on $G$. True; at the algebra level this is the uniqueness
of the convolution inverse of $\mathrm{id}$, and Mathlib has `HopfAlgebra.antipode_mul_antidistrib`.
(b) p. 143 (Book II scan144 only): a struck second line of (5), $I^uA^u(M') = M'^{[G':G]}$,
and a margin (*) $A^{u_{p,q}}(M * M') = (M \boxtimes M')^{(p+q)!/p!q!}$. The margin is (29) at
the module level and is false by `res_ind_sgn_ne`. (c) p. 146 (Book II scan147): margin
« $A(u)$ injectif si $u$ surjectif (Jordan–Hölder) », true (inflation). (d) p. 131, last
sentence: he asks for an example of a ⊗-category given by a bialgebra that has a commutativity
constraint but no constraint admitting a fibre functor (graded if need be) over any extension.
This is an open question on the page, with no row. (e) p. 181: « une unité » (ours) against
« non nulle » (Book II), see 10.170.
*Evidence:* the scans named (checked by hand).
*Action:* new rows numbered after 10.188, so that cited numbers stay valid: (a) as *partial* or
*proved* (algebra level); (d) as *conjecture* (question). Fold (b) into 10.141 and 10.148, (c)
into 10.145, and add (b), (e) and the p. 118 reading of M1 to `review/transcriptions.md`.

**M5 — The chapter document is out of date in three places.**
*Location:* `chapter-1-tensor-categories.md`, line « Totals (188 statements) » after the table;
§5 « Divergences » items 1, 2 and 7; §3 intro and rows 10.24, 10.62.
*Observation:* the Totals line still gives the step-0 figures (proved 1 · partial 7 · … · ready
78), against the table and README (proved 8, corrected 3, refuted 10, partial 33, not formalised
99, conjecture 23, reading to check 12). Divergences 1–2 still call the refuted rows
« suspect … candidates for *refuted* in step 4 », and item 7 gives the step-4 order of work. The
§3 intro defines « Ready » although no row is ready, and 10.24 and 10.62 still say « *ready* ».
`scripts/check_register.py` apparently checks the README totals, not this line.
*Evidence:* the document; the status column counted (`grep '^| 10\.'`).
*Action:* replace the Totals line by the table's counts (after M1, M2: proved 8, corrected 1,
refuted 9, partial 35, not formalised 99, conjecture 23, reading to check 13); rewrite
Divergences 1, 2, 7 as a record of what step 4 did; drop « ready » from §3 and rows 10.24, 10.62
(or say « core within reach »).

**M6 — References: Deligne–Milne section numbers.**
*Location:* 10.21, 10.22, 10.26, 10.28; module docstring of `Folder10Polarisations.lean`.
*Observation:* the register and the docstring cite Deligne–Milne 1982 « §5 » for
polarisations. In the paper, §4 is « Polarizations » (Weil forms, description of the
polarisations, compatibility). §5 is « Graded Tannakian categories », with graded polarizations
and Tate triples, which is the setting of pp. 3–16 (graded, $K(1)$). The numbered items cited
elsewhere (1.19, 2.8, 2.11, 2.20, 2.21, 3.2) could not be checked here: only the table of contents
was read. Divergence 6 already says that all references are from memory.
*Evidence:* table of contents of the revised version (2022), whose numbering is that of the
1982 article.
*Action:* cite §4 for Weil forms and Hodge-type elements, §5 for the graded and Tate setting;
check the numbered items against the text before the map of conjectures (step 10).

**M7 — What holds up.**
The four Mackey counterexamples (pp. 143–149) are faithful, minimal, and agree with both
transcriptions; the hand checks give $1 + 2\,\mathrm{sgn}$, the regular representation, and
$4 + 2\,\mathrm{sgn}$. The p. 151 Lemme is false as written for every $n \ge 2$ (genuine
integral forms, Book II « entières »). The p. 181 and p. 183 witnesses meet the page's
hypotheses, and p. 183 is his own doubt. The $E_5$ correction is a plain slip that both
transcriptions keep. The pre-Hodge example of p. 107 satisfies the page's own definition (p. 105).
The dictionary theorems at the level of an algebra $U$ (`*_intertwines_iff`,
`acts_monoidally_iff`, `counit_eq_one_of_isUnit`) say what pp. 120 and 165–168 say, without
topology, as the register states. The partial rows describe their gaps honestly. For 10.3 the
missing half is a two-line lemma under the page's own hypothesis that both forms are
$\varepsilon$-symmetric.

## Answers

Answered on 20 December 2026 in the register, the errata, `review/transcriptions.md`, the README
totals and the `Folder10*` Lean files (compiled one by one with the library's options and
`-DwarningAsError=true`; the new theorems use only `propext`, `Classical.choice`, `Quot.sound`).
No declaration was renamed or removed. Folder 10 now counts 190 rows: proved 9, corrected 1,
refuted 9, partial 35, not formalised 99, conjecture 24, reading to check 13.

**To correct.**

- **10.107** (p. 118). Agreed: his hand correction (« sans doute pas une ») is his last word, and
  Lean confirms it. Status *partial* (the N.B. on $i$ has no Lean statement); label « b) not from
  a) ». Removed from the « false on the page » list of §1, from Divergence 2 and from the errata.
  Docstrings of `not_unit_of_tensor` and `unit_of_tensor_of_isIso` (and the module docstring) now
  say that they confirm his corrected guess and prove the case his « cf plus bas » points to. The
  reading is in `review/transcriptions.md`.
- **10.129** (p. 131). Agreed. Both readings are stated; status *reading to check*. New Lean:
  `int_degree_eq_zero` (an additive $G \to \mathbb{Z}$, $G$ finite, is zero) and
  `two_eq_zero_of_int_graded` (with $\mathbb{Z}$-graded targets as in n° 8 the Koszul sign on a
  line $F(L_g)$ is $+1$, so $\sigma(g,g) = -1$ forces $2 = 0$): his guess holds for that reading.
  With $\mathbb{Z}/2$-graded targets (margin of p. 130) super vector spaces refute it (not in
  Lean). No attribute on the new theorems, since the page's term is ambiguous. Errata row rewritten
  with both readings.
- **10.162** (p. 166). Agreed: « 1 » is $\eta\varepsilon$, as p. 168 uses it. Status *partial*;
  errata row removed; the docstrings of `contract_intertwines_iff` and of the module say « read
  `1` as `η ∘ e` ».

**M1.** Done as above. The totals the review expected (corrected 1, partial 35) hold, by another
count: 10.3 moved from *partial* to *proved* (M7) and the new row 10.189 is *partial*.

**M2.** Done as for 10.129; the optional Lean is in `Folder10TensorCategories.lean`.

**M3.** `diagonal_unique` → « 10, 164 »; `string_end_scalar`, `string_indecomposable`,
`string_iso_imp` → « 10, 194 »; `res_ind_sgn_ne` → « 10, 143, 147 » (one attribute with both
pages). The module docstring of `Folder10.lean` lists `indecomposable_is_string` among the results
and no longer under *Not formalised*, and says that the file also holds p. 65. Divergence 4 records
the change. Attribute arguments only; no renames.

**M4.**
- (a) p. 168, boxed « Conclusion »: new row **10.189**, *partial*. `antipode_unique_of_total`
  (attributed « 10, 168 »): when the invertible group-like elements span $U$, a linear $S$ with
  $\mu(S \otimes 1)\Delta = \eta\varepsilon$ is unique and $S(s) = s^{-1}$ on $G$.
  Anti-multiplicativity and $\varepsilon \circ S = \varepsilon$ for a Hopf algebra are Mathlib's;
  « coalgebra automorphism » for a bialgebra with $G$ total is not formalised.
- (b) p. 143, Book II only: recorded in 10.141 and 10.148 as « not in the count ». The struck
  second line of (5) is not registered (struck passages are not). The margin (*), the module form
  of (29), is false by `res_ind_sgn_ne`; it has an errata row « — » and a transcription row.
- (c) p. 146, Book II only: « involutif » and the margin « $A(u)$ injectif si $u$ surjectif »
  recorded in 10.145 as « not in the count » (true: inflation), and in `review/transcriptions.md`.
- (d) p. 131, end: new row **10.190**, *conjecture* (question). In characteristic 0, for rigid
  categories of moderate growth, Deligne 2002 rules out such an example; otherwise not settled
  here.
- (e) p. 181: the reading difference is in 10.170, in the errata and in
  `review/transcriptions.md`. « True in characteristic 0 » is now qualified: true for « non
  nulle », and for « une unité » only with $V$ absolutely indecomposable (the rotation of order 4
  on $\mathbb{R}^2$ gives multiplicity 2).

**M5.** Totals line replaced by the table's counts (190 statements). Divergences 1, 2 and 7
rewritten as a record of step 4 and of this answer. « Ready » removed from the §3 intro; 10.24 and
10.62 say « within reach ».

**M6.** 10.21, 10.22, 10.26, 10.28 and the docstring of `Folder10Polarisations.lean` cite
Deligne–Milne §4 for polarisations and §5 for the graded setting, and say that only the table of
contents of the 2022 revision was checked. Divergence 6 says the numbered items are still to be
checked (step 10).

**M7.**
- p. 151: `lemme_151_false_of_three_le` covers $n \ge 3$ ($\sigma^1 = \sigma^2 = 0$ forces every
  form to vanish, so $\sigma^n = 0$, with Mathlib's `Multiset.esymm`). With `lemme_151_false`
  this covers every $n \ge 2$. The note on $C^n$ as an index is in 10.152.
- p. 3: `cross_cross`, `crossPos_comm`, `isWeil_sum_iff_same_parity` prove the two-line lemma
  under the page's hypothesis (same $\varepsilon$). 10.3 is *proved* in the matrix model, as 10.1.

**Remarks on other rows.** 10.105: the row now says that *proved* is for Mathlib's axioms
(triangle included). 10.148: attribution visible (« 10, 143, 147 »). 10.161: attribute fixed
(M3). 10.185: attributes fixed (M3). 10.47: the row now says that the last step (no ⊗-equivalence)
needs the uniqueness of the fibre functor (Deligne 1990), beyond Mathlib's finite-group Tannaka
duality. 10.113 is unchanged (status could be *corrected*, as the review says; kept *partial*
because the passage to « no fibre functor » is not formalised).
