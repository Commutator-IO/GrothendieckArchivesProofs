# The four drafts of *Analysis situs* compared

Folders 156-4, 156-6, 156-7 and 156-8 are four successive drafts (« moutures ») of the same
*Analysis situs*:

- the contrées of 156-4 (C 1–C 8, fifth start);
- the ateliers of the second mouture, 156-6 (At 1–At 13);
- the data ML and the ateliers of the third mouture, 156-7;
- the magasins of 156-8 (Mag 1–Mag 4, and Mag 1′–Mag 4′ with $\mathring{\ll}$ primitive).

Each draft has its own Lean structure. This document compares them by theorems, which is step 8
of [issue #203](https://github.com/Commutator-IO/GrothendieckArchivesProofs/issues/203). The
comparisons are in `Grothendieck/Order/Folder156_Versions.lean` (#247). No structure was changed,
merged or renamed for them.

The results V.1–V.10 are not in the count of 169 statements of the chapter registers. Where a
cell gives no Lean name, it says « not decided ». « ✗ » marks a model that separates two
drafts.
[Back to the register](README.md).

## 1. What the pages say about the earlier drafts

His own remarks come first.

| Page | Remark, in our words | Lean |
|---|---|---|
| 156-6 p. 13 | The first mouture took $\le$ and $\preccurlyeq$ and defined $\ll$ by (1.29), $G \le F' \preccurlyeq F$. Its order properties were laborious, so he starts from $\le$ and $\ll$. | `contree_raff` |
| 156-6 p. 16 (margin) | C 1, C 2, C 3 of chapter IV are renamed At 1, At 2, At 3. | `at1_iff_c1`, `at2_iff`, `at3_iff_c3`: not literally, since At 2 is C 2 plus sup-primeness (V.1) |
| 156-7 pp. 1–3 | The figure is the fundamental notion; At 1–At 7 are « sine qua non ». | `atelierEquiv` |
| 156-7 p. 23 | The récapitulation: At 5 and At 6 of 156-6 exchanged. | `toThird`, `toSecond`, `atelierEquiv` |
| 156-7 p. 8 | Proposition 1 is « équivalent à l'ancien At 12 », renamed At CD 1. | `at12_of_atL3_atCL` |
| 156-7 pp. 105–106 | From data with At L 1–At L 3, interior disjointness is defined by the interior lieux, (\*). Mag 4″ comes from At L 3, and Mag 5″ from $X' \mathring{\ll} X \Rightarrow \mathrm{omb}(X')^\circ \subset \mathrm{omb}(X)^\circ$. | `disInt`, `isMagasin_mult` |
| 156-7 pp. 109–110 | « Je reprends tout ». Mag 1–3 are struck (Mag 3 being the induced refinements); the final list is Mag 1–Mag 4. | `induced_of_isMagasin`, `magSpec_iff` |
| 156-8 p. 7 | Mag 1–Mag 4, « cf GF VII, p. 110 », with a margin on Mag 4 and « l'ancien At … ». | `magSpec_iff`; Mag 4 is At L 3 in `isMagasin_mult` (section 5) |
| 156-8 pp. 17–20 | Better to start from the magasin: the atelier canonique of a magasin is the set of its figures. | `figAtelier`, `cellAtelier` |
| 156-8 pp. 28–30 | Mag 1′–Mag 4′, with $\mathring{\ll}$ primitive, are « neither simpler nor less simple » than Mag 1–4. $X \le Y$ and $X \mathring{\ll} Y$ together mean $X = Y$. | `isMagasin'_of_isMagasin`, `le_intLe_iff_eq` |

## 2. Draft × draft

Each cell says what the draft of the row gives in the draft of the column.

| from \ to | 156-4 contrée (C) | 156-6 atelier (At) | 156-7 atelier / ML | 156-8 magasin (Mag) |
|---|---|---|---|---|
| **156-4 contrée** | — | (1.29) is an order containing $\le$: `contree_raff`. At 1–At 3 iff C 1–C 3 plus sup-primeness: `at123_of_c123`, `at2_iff`. At 4, one direction: `at4_mp_raff`. At 5 iff Prop. 78 b): `at5_raff_iff`. ✗ the eight-figure model (C 1–C 8, sup-prime, At 5 fails): `twoCells_no_second`. ✗ $M_3$ (C 1–C 4): `diamondM3_no_second` | ✗ `twoCells_no_third`, `diamondM3_no_third` | not decided: C has no $\mathbin{\vert\circ\vert}$ |
| **156-6 atelier** | C 1–C 3 plus sup-primeness: `second_c123`. ✗ C 4: `cliqueAtelier_not_c4` | — | Same structure: `toThird`, `atelierEquiv`. At 8 iff At L 1: `at8_iff_atL1`. At 10 iff At L 3: `at10_iff_atL3`. At 9 and At 11 give At L 2: `atL2_of_at9_at11`. At 8 and At 10 give ML 0–ML 5: `toML` | At 8 and At 10 give Mag 1–4 on the multistrates: `isMagasin_mult_second` |
| **156-7 atelier / ML** | C 1–C 3 plus sup-primeness: `third_c123`. ✗ C 4: `cliqueAtelier_not_c4` | `toSecond`. At L 2 gives At 9: `at9_of_atL2`. At L 3 and At CL give At 12: `at12_of_atL3_atCL`. ML gives an atelier: `theoreme_scholie` | — | At L 1 and At L 3 give Mag 1–4 with (\*): `isMagasin_mult`. Magasin spécial iff Mag 1–4: `magSpec_iff` |
| **156-8 magasin** | not decided | Through the figures and `toSecond`: At 1–At 7 of the figures | The figures satisfy At 0–At 7: `figAtelier`, `cellAtelier`. At L 1 of the figures iff Mag L 1 (= ML 2): `atL1_figAtelier_iff`. Mag 3″ (induced refinements): `induced_of_isMagasin`. ✗ At L 1, ML 2, At 8 (divisibility): `fin2_isMagasin_not_magL1`, `cellAtelier_fin2_not_atL1` | Mag gives Mag′: `isMagasin'_of_isMagasin`. Mag′ gives Mag: not decided |

## 3. Axiom × axiom

| Axiom | 156-4 (C, fifth start) | 156-6 | 156-7 | 156-8 | Lean |
|---|---|---|---|---|---|
| sup of bounded families | C 1 | At 1 | At 1 | the figures (`figAtelier`) | `at1_iff_c1` |
| figure = sup of its strata | C 2 (irreducible strata) | At 2 (sup-prime strata) | At 2 | — | `at2_iff`; ✗ `diamondM3_not_at2` |
| compatibility by strata | C 3 | At 3 | At 3 | Prop. 2 b), p. 11 | `at3_iff_c3`, `figAtelier` |
| components compatible | C 4 | — | — | — | ✗ `cliqueAtelier_not_c4` |
| $\ll$ by strata | (1.29), Prop. 78 a) | At 4 | At 4 | p. 8 | `at4_mp_raff` (one direction); the other: not decided |
| least refined stratum | Prop. 78 b) (false, 4.16) | At 5 | At 6 | Mag 2 | `at5_raff_iff`, `twoCells_no_second`; `figAtelier` |
| compatible, $X \ll Y \Rightarrow X \le Y$ | — | At 6 | At 5 | Cor. 3, p. 10 | `toThird`, `figAtelier`; for (1.29): not decided |
| $\mathring{\ll}$ transitive | — | At 7 | At 7, Lemme 2 Cor. 4 (ML) | Prop. 3, p. 10 | `figAtelier`; for (1.29): not decided |
| divisibility | p. 88 (false, 4.20) | At 8 | At L 1, ML 2 | Mag L 1 | `at8_iff_atL1`, `atL1_figAtelier_iff`; ✗ `fin2_isMagasin_not_magL1`, `cellAtelier_fin2_not_atL1` |
| disjunction by lieux | — | At 9 | At L 2 | — | `at9_of_atL2`, `atL2_of_at9_at11`, `atL2_of_at9_atD`; At 9 alone gives At L 2: not decided |
| lieux of compatible strata | — | At 10 | At L 3, ML 5 | Mag 4 | `at10_iff_atL3`, `isMagasin_mult` (Mag 4 from At L 3) |
| compatibility of refinements | — | At 12 | At CD 1, from At L 3 and At CL | — | `at12_of_atL3_atCL` |
| induced refinements | C 6 (a) | Prop. p. 64 | ML 1, Mag 3″ | consequence of Mag 1–4 | `induced_of_isMagasin` |
| interior disjointness | — | — | (\*) p. 105, Mag 4″, Mag 5″ | Mag 3, Mag 4 | `disInt`, `isMagasin_mult`, `magSpec_iff` |

## 4. Results

| No. | Page | Lean | Status | Note |
|---|---|---|---|---|
| V.1 | 156-6 p. 16 | `at1_iff_c1`, `at2_iff`, `at3_iff_c3`, `second_c123`, `third_c123`, `at123_of_c123`, `diamondM3_not_at2` | corrected | « C 1–C 3 renamed At 1–At 3 » holds for At 1 and At 3. At 2 needs sup-primeness besides C 2, and fails without it in $M_3$. |
| V.2 | 156-6 p. 13 | `contree_raff`, `at4_mp_raff`, `at5_raff_iff`, `twoCells_no_second`, `twoCells_no_third` | proved | (1.29) gives the order data of an atelier. At 5 for (1.29) is 4.16 b), false in the eight-figure model. |
| V.3 | 156-7 p. 23 | `toThird`, `toSecond`, `atelierEquiv`, `toThird_isLieu`, `toThird_omb`, `toThird_ombInt` | proved | At 1–At 7 of the two moutures are the same axioms, with 5 and 6 exchanged. |
| V.4 | 156-6 pp. 45, 61, 64; 156-7 pp. 19–20 | `at8_iff_atL1`, `at10_iff_atL3`, `at9_of_atL2`, `atL2_of_at9_at11`, `atL2_of_at9_atD`, `toML` | proved | At L 2 is At 9 plus (1.58). |
| V.5 | 156-7 p. 8 | `at12_of_atL3_atCL` | proved | The old At 12 follows from At L 3 and At CL (spéc), so it is no longer an axiom. |
| V.6 | 156-7 pp. 101–110; 156-8 p. 7 | `eq_of_intLe_of_le`, `induced_of_isMagasin`, `toMagSpec`, `isMagasin_of_magSpec`, `magSpec_iff` | proved | The struck Mag 3 of p. 109 is a theorem of Mag 1–Mag 4. |
| V.7 | 156-8 pp. 28–30 | `isMagasin'_of_isMagasin`, `le_intLe_iff_eq` | partial | Mag gives Mag′. Mag′ gives Mag, with $\ll$ defined by (\*) of p. 28: not formalised. |
| V.8 | 156-7 p. 105 | `disInt`, `intLe_mult_iff`, `isMagasin_mult`, `isMagasin_mult_second` | proved | His argument: Mag 4″ by At L 3, Mag 5″ by $\mathrm{omb}(X')^\circ \subset \mathrm{omb}(X)^\circ$; Mag 2 from At 6. |
| V.9 | 156-8 pp. 8, 17–19 | `Fig`, `tildeF`, `isMult_iff_tildeF`, `figRef_tildeF`, `intLl_tildeF`, `figAtelier`, `cellAtelier` | proved | The page defines the atelier canonique. That it satisfies At 0–At 7 is ours. |
| V.10 | 156-8 p. 14; 156-7 p. 34 | `isLieu_tildeF_iff`, `atL1_figAtelier_iff`, `fin2_isMagasin_not_magL1`, `cellAtelier_fin2_not_atL1` | proved | The lieux of the figure atelier are the $\tilde x$, for $x$ a lieu. At L 1 iff Mag L 1. Mag 1–4 do not give divisibility. |

**How each was proved, and whose proof**

- **V.1.** A sup-prime element is irreducible. With At 2, every irreducible element is a strate of itself, hence sup-prime. So the strata of the two drafts coincide, and At 3 is C 3. In $M_3$ the atoms are irreducible and not sup-prime. This is ours: the page only renames.
- **V.2.** The order properties come from C 6 (a) and C 7₀ (`raff_trans`, `raff_antisymm`, which follow pp. 73 and 82–83). At 4 in one direction is his Prop. 78 a). At 5, restated with equal strata, is 4.16 b).
- **V.3–V.5.** Checked field by field. (1.58) comes from At 11 (his route) or from At D, and At 12 from `prop1_8_mpr`.
- **V.6.** Ours. Mag 2 gives $Y' \le Y$ with $Z \mathring{\ll} Y'$, then $X'' \le X$ with $Y' \mathring{\ll} X''$. Prop. 3 gives $Z \mathring{\ll} X''$. Two faces of $X$ in which $Z$ is interior coincide, so $X'' \le X'$.
- **V.8.** His argument of p. 105.
- **V.9.** The figures are closed under bounded unions, and the multistrates are the $\tilde X$. At 5, At 6 and At 7 are Cor. 3 p. 10, Mag 2 with Cor. 2 p. 9, and Prop. 3 p. 10.
- **V.10.** Ours. A lieu of the figure atelier is some $\tilde x$. Divisibility fails on two points (`magL1_iff`).

## 5. What differs from the pages

- **At 2 is not C 2 renamed** (156-6 p. 16). The multistrates change from irreducible (156-4 p. 53) to strictly irreducible (156-6 (1.20)). The two agree exactly under sup-primeness, which the reading had added to 156-4.
- **Only the constructions on objects are formalised.** 156-8 p. 20 and 156-7 p. 107 announce *equivalences of categories*; only the constructions, in the directions listed, are in Lean.

## 6. Not decided

- At 4 (⇐), At 6 and At 7 for (1.29) in an arbitrary contrée.
- Whether At 1–At 7 give (1.58), and hence whether At 9 alone gives At L 2.
- Whether every atelier of 156-7 comes from a magasin (156-8 p. 19 asks for At Fil).
- Mag′ ⇒ Mag.
- The fourth start of 156-4 against the fifth, beyond the shared model.
- The margin of 156-8 p. 7 as a statement.

## 7. Where the two transcriptions differ

| Folder, page | Ours | Book V | Kept, and why |
|---|---|---|---|
| 156-6, 16 (references for C 1–C 3) | « §§ 5, 6, 8 », doubtful | « pages 53, 54, 58 » | Book V's: these are the pages of C 1, C 2, C 3 in the fifth start, which the comparison uses. |
| 156-8, 7 (margin by Mag 4) | « assouplit légèrement l'ancien At 2 », doubtful | « absorbe élégamment l'ancien At L3 » | Book V's: in `isMagasin_mult`, Mag 4 is exactly At L 3. |
| 156-7, 106 (divisibility axiom) | « Mag 5″ », doubtful; « (certain) » | « Mag 6″ »; « (sans condition supplémentaire) » | Label only. |
