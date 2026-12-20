# Review of chapter 2 (folder 11): Correspondences and Poincaré algebras

- Date: 20 December 2026
- Reader: fresh AI reader, did not write the proofs
- Commit reviewed: `07c795c959cf6ecd7e019921769abbca4e4447b3` (origin/main)
- Register: [chapter-2-correspondences.md](../chapter-2-correspondences.md)
- Sources read: our transcription `transcripts/11/batch-01.fr.tex` (pp. 2–20), `batch-02.fr.tex`
  (pp. 22–39), `batch-03.fr.tex` (pp. 41–56), all three whole; Book II pages `11_scan003`,
  `scan007`, `scan009`, `scan011`, `scan015`, `scan017`, `scan021`, `scan023`, `scan025`,
  `scan034`, `scan038`, `scan040`, `scan042`, `scan046`, `scan051`, `scan057` (scan = page + 1
  holds throughout the folder: the odd scans 003–031 are pp. 2–30, then 034 = p. 33, …,
  057 = p. 56); the Lean files `Folder11Correspondences.lean`, `Folder11Bivariant.lean`,
  `Folder11.lean`, and the statements cited from `Folder11GradedPoincare.lean` (statements and
  docstrings read; nothing was compiled or elaborated).

These are undated working notes (the archive says from 1961). Several gaps below are his own:
the « att. signes ! » that runs through pp. 4–16, the « vérifier que c'est multiplicatif ! » and
« à vérifier » of pp. 14–16, the line that stops after « engendré » on p. 22, the question of
p. 30, the « il convient de préciser les axiomes » of p. 41, the page that stops on a comma at
p. 47, the « ? » of p. 56.

## Statement by statement

| No. | Verdict | Note |
|---|---|---|
| 11.1 | *to correct* | p. 2, `Folder11.Correspondences.Bivariant` (and every theorem of `Folder11Correspondences`). The Lean setting is a `CartesianMonoidalCategory`, which has a terminal object. Book II reads the first line of p. 2 as « pas néc. objet final », ours reads « (et un) objet final » with doubt, and `review/transcriptions.md` (row 11, 2) keeps Book II's reading, adding « No statement depends on it ». Pages 16 and 20 treat a final object as an extra case, which supports Book II. So the Lean adds a hypothesis that the kept reading excludes, and the register does not say so. The proofs of 11.1–11.6 and 11.8–11.12 use only binary products (only 11.7 uses `toUnit`). Either state it in the register (11.1 and § 2, and amend the transcriptions row), or restate the setting with binary products (M2). The proof itself is his, and checked: both sides reach `p_{XT*}(p_{ZT}^* w · p_{YZ}^* v · p_{XY}^* u)` with the product order kept, so neither commutativity nor a sign is needed. |
| 11.2 | *faithful with remarks* | `comp_unit_left` is his argument (the square `δ_X × Y` is the base change of `δ_X` along a projection, which is `Exch.base`). The « analogue » is written `Δ_X ∘ u = u` in both transcriptions where `Δ_Y` is meant. The margin differs: ours has « pour ces signes voir calculs pour `Δ_X ∘ v = v` », Book II (scan007) has « pas de signe pour calculer `Δ_X ∘ v = v` ». That difference is not in `review/transcriptions.md`, and it has no effect on the Lean, which needs no sign. Same terminal-object remark as 11.1. |
| 11.3 | *faithful with remarks* | `graphClass_comp` assumes, besides `Exch`, the exchange formula for the square of graphs (`hG`, or `GraphExch` for `graphFunctor`). That square is cartesian in any category with products (checked: a cone `(a, c), (a', b)` forces `a = a'`, `b = f a`, `c = g b`), and the page marks it « (cartésien) » (certain in Book II, doubtful in ours). So the hypothesis is within the page, whose p. 2 leaves the exact exchange condition open: Book II reads « dont le besoin exact sera vu ds la suite ». But the hypothesis is never needed. He uses it only at `1`, and there it follows from `Exch.base`: `λ'_*(1) = p_{21}^* Γ_{f*}(1)` (base change of `Γ_f` along `p_{21}`), hence `λ^* λ'_*(1) = (p_{21} λ)^* Γ_{f*}(1) = Γ_{f*}(1)`, since `p_{21} ∘ (id_X × Γ_g) = id`. So `φ` is a functor under `Exch` alone (M1). |
| 11.4 | *faithful* | His proof. `act_unit` needs no exchange. |
| 11.5 | *faithful* | The final « `= x` » is a slip for `f_*(x)` in both transcriptions. |
| 11.6 | *faithful* | Marking it *partial* is right: `tr_comp` needs commutative `A(X)`, and in the graded case transposition is anti-multiplicative only up to a Koszul sign, which is his « vérifier ». Book II's « anti-foncteur » fits the use on p. 16. |
| 11.7 | *faithful with remarks* | `gauge_transpose` is his computation. Centrality of `u` is the page's own hypothesis (inserted in Book II: « si `u` central … »), and with it no sign appears, so his « mod. signe ! » is absorbed. The page's setting « si c'est des alg. de Poincaré » is not needed. The sentence just before it, that for Poincaré `A(X)` the gauged algebras and the `f^*` determine `A`, has no row (M4). |
| 11.8 | *faithful with remarks* | Checked: `stable_iff_cond2` and `stable_iff_stableBox` take no `Exch`, and `act_graphClass` and `act_push_graph'` use only functoriality and the projection formula, so the register's « No exchange formula is needed » is right. His 2° ⇒ 1° for `f^*` uses « stabilité par isom. », which 2° does not give; Lean's route through the class of `(f, id)` (a) and c)) avoids that gap, as the register says. `Sub` asks additive subgroups. The page's hypothesis is « stables par somme » in ours (doubtful) and an illegible abbreviation in Book II (scan021), while p. 22 heads the section « Sous-anneaux bivariants » (both readings). Subgroups are the reasonable reading, but `review/transcriptions.md` has no row for p. 20 (M3). |
| 11.9 | *faithful* | |
| 11.10 | *faithful with remarks* | The objection holds, checked by hand. On the blow-up `X̃` of `P²` at a point, `E = i_*(1_E)` lies in `A_sp`, hence so does `E · E = −[pt]`. The `CH_0` (or `H^4`) part of any `f_*(1_Y)` comes from the 0-dimensional components of `Y` only, so it is a non-negative multiple of `[pt]`. This works in any characteristic, with Chow rings or cohomology, and whether stable sub-functors are asked to be groups or only closed under sums (if groups, `−1 = −f_*(1)` already suffices). So the transcription difference « car. 0 » / « du moins » (row 11, 22) indeed has no effect. The register could add that the CH_0 part of `f_*(1_Y)` comes only from the 0-dimensional components. Leaving it *not formalised* rather than *refuted* is consistent with the absence of intersection theory in Mathlib. |
| 11.11 | *faithful* | |
| 11.12 | *to correct* | p. 24, `Folder11.Correspondences.Bivariant.Sub.gen_spec`, `Sub.values`. The register leaves open whether the page's set needs sums (« an illegible word follows « `A'(X) ∪` » … may be the page's own « sommes » », Divergence 5). Book II (scan025) reads the place: a struck illegible word, then the insertions « `A'(X) ∪` » and « `1` ou » before `φ(x_1, …, x_n)`. So the page's `B(X)` is `A'(X) ∪ {1} ∪ {φ(x_1, …, x_n)}`, with no sums. As a sub-functor in the sense of p. 20 (closed under sums; « Sous-anneaux » on p. 22) this is false. Counterexample, meeting every hypothesis: any `𝒱`, the constant theory `A(X) = ℤ[a]` (`Bivariant.const`, which satisfies `Exch`), `A' = ℤ`, `E_X = {a}`. Every exterior product of elements of `E` is a power `a^n` (`n ≥ 1`), every `u ∈ A'` is an integer, so the page's `B(X)` is `ℤ ∪ {m a^n}`, which does not contain `1 + a`, while the smallest stable sub-functor is `ℤ[a]` (`gen_spec`). On the other hand, with only the monoid structure that p. 18 suggests (no sums), the page's set is the right one in the commutative case (`values_pull`, `values_push`, `values_mul`, `values_mul_left`). Proposed status: *corrected* (commutative case), the counterexample a few lines over `const` (M3). Add the p. 24 reading to `review/transcriptions.md`. |
| 11.13 | *faithful* | |
| 11.14 | *faithful with remarks* | The claim of p. 28 itself, that `k` is initial and `A ⊗ B` is the coproduct of graded algebras, is Mathlib's `Algebra.TensorProduct.productMap` in the commutative case, and no theorem names it. `poincare_tensor` and `adj_tensor` are cited here but carry the attributes « 11, 37, 41 » and « 11, 41 », not « 11, 28 ». |
| 11.15 | *faithful with remarks* | `graph_exchange` is p. 30's computation (`λ` and `λ'` swap names between pp. 10 and 30, as both transcriptions have it, and the formula agrees). Its docstring says this is « the square that page 10 needs »: page 10 needs it only at `1`, where it follows from base change along a projection (11.3, M1). |
| 11.16 | *faithful* | The excess intersection reference (Fulton, *Intersection theory*, § 6.3) is right, and so is the `δ² = χ y_1 y_2` illustration: `δ^* δ_*(1)` is the top Chern class of the tangent bundle, not the `1` that naive base change would give. |
| 11.17 | *faithful* | The two readings of the Remarque agree: in a commutative ring, `f^*` and `f_*` both bijective ⟺ `f^*` bijective and `f_*(1)` a unit, since `f_* f^* = (· f_*(1))`. |
| 11.18 | *faithful* | Checked: on homogeneous `x`, `y` both formulas pick up the same `(−1)^{ij}` (`δ` even), as the page says (Book II's margin: « signe `(−1)^{δj}` »). |
| 11.19 | *faithful with remarks* | *partial* is honest. A remark on the graded route: the second projection formula follows from `(***)` in any algebra, commutative or not (`κ(y f_*(f^*(z) x)) = κ(f^*(yz) x) = κ(yz f_*(x))`), and the first then follows by 11.18. A noncommutative `exists_push_iff`, with `two_projection_formulas`, would give the graded case of the page without the `DiagonalData` axioms that `GradedPoincare.push_unique` assumes. |
| 11.20 | *faithful* | |
| 11.21 | *faithful with remarks* | « Not a product » is proved for the canonical projections (`p^*(a) = a ⊗ 1`, `p_* = id ⊗ κ`), which is the page's « jouerait le rôle d'une application diagonale », not for every choice of projections. The register's « so `k ⊗ k` is not the product » should say « with its projections ». The refuting half is complete: `k` in degree `0` with `κ = 0` is an object of the page's category (p. 35 refuses to restrict to Poincaré algebras), so only the positive half (product for Poincaré algebras) is limited to the commutative case. |
| 11.22 | *faithful* | The counterexample meets the page: the constant object is a simplicial bivariant algebra whose value at a point is Poincaré, and `constFun_not_full` needs only `P ≠ k` (for example `k[t]/t²` with `κ(a + bt) = b`). Book II also reads « sous-catégorie pleine » with no « spécial ». |
| 11.23 | *faithful with remarks* | Reading confirmed: Book II (scan040) has « ss-vectoriel » (with « gpe » struck) and `x ⊗ y`, ours « ss-algèbre » and `x ⊠ y`. `⊗` and `⊠` mean the same through Künneth, so only « algèbre / vectoriel » matters, and Book II's is the weaker hypothesis, hence the stronger proposition. Under it, (i) ⇒ (ii) holds (products as pull-back along the diagonal, the transposed graphs obtained from the symmetric group) and (ii) ⇒ (i) is 1° ⇒ 2° of 11.8. So the proposition is close to `stable_iff_cond2` for `𝒱` the category of the `X^I`, plus the generation of simplicial maps by the listed surjections, injections and permutations. *Reading to check* could become *ready*. |
| 11.24 | *faithful* | Ours now reads « on ne donne pas de `κ_A` » (#253), as Book II does: the gauge comes only with « jaugée », as the register uses it. |
| 11.25 | *faithful* | |
| 11.26 | *faithful* | |
| 11.27 | *faithful with remarks* | Two points. (a) Page 45 writes the composite in the order `p_{21}^* u · p_{32}^* v` and says « OK mod signes ». `act_comp_page45` proves that order for commutative rings only, `act_comp` the order of p. 2 for all rings. Rows 11.6 and 11.11, where the graded case differs by a Koszul sign, are *partial*; here the page itself claims only « mod signes », so *proved* can stand, but the register should state the rule it applies. (b) The second version lives on the `X^I` for finite *non-empty* sets (p. 37), whose opposite category has binary products (disjoint union) but no terminal object. It is an instance of the Lean `Bivariant` only after adding `I = ∅` with `A(∅) = k`, which the page does not do (M2). |
| 11.28 | *faithful with remarks* | `act_unit` is his computation. The same point (b) as 11.27 applies to reading 11.1 and 11.2 as « the associativity and units announced ». |
| 11.29 | *faithful* | Both transcriptions have the slips `δ ∈ H^n(X)` and `y_1 y_2 y_3` in degree `2n` of `X²` (Book II scan051 checked). `DiagData.tr_one` (`∫ 1 = 0`) holds as soon as `X` has positive dimension; the model `k[t]/t²` shows the axioms are consistent. |
| 11.30 | *faithful* | |
| 11.31 | *faithful* | |
| 11.32 | *faithful* | |
| 11.33 | *faithful* | Book II also reads « on trouve `δ_I` ». Ours notes a stroke on the index, which may be his own mark for `I − {i}`. Lean's `δ_{I∖{i}}` is right either way: the projection maps the small diagonal of `X^I` isomorphically onto that of `X^{I−{i}}`. |

Counts: 19 faithful, 12 faithful with remarks, 2 to correct.

## Main comments

**M1 — The exchange hypothesis for the square of graphs is not needed.**
*Location:* 11.3 (p. 10), 11.15 (p. 30); `graphClass_comp` (`hG`), `GraphExch`, `graphFunctor`,
`graphFunctor_comp_actFunctor`; docstring of `graph_exchange`.
*Observation:* on p. 10 he applies exchange to the cartesian square of graphs only at `1`:
`λ^* λ'_*(1) = Γ_{f*}(Γ_{gf}^*(1))`. That value already follows from the base change of `Γ_f` along
the projection `p_{21}`, which `Exch.base` gives: `λ'_*(1) = p_{21}^* Γ_{f*}(1)`, and
`p_{21} ∘ λ = id_{X×Y}`. So beyond the page's p. 8 cases (base change along projections) and the
identifications of reordered products, nothing more is used. The graph square is cartesian in any
category with products, so `GraphExch` is not a hypothesis foreign to the page, only a superfluous
one.
*Evidence:* checked by hand against the statements of `Exch.base`, `pull_comp`, `graphR`
(`lift (𝟙 _) (snd ≫ g) ≫ fst = 𝟙`); both transcriptions of p. 10.
*Action:* in a Lean PR, prove `graphClass_comp` from `hA` alone (keep the old statement as a
corollary so no name is lost), and drop `GraphExch` from `graphFunctor` through a new declaration.
In the register, 11.3 (text and table row) should say that the square of graphs is not needed, and
11.15 that `graph_exchange` is p. 30's check, not something p. 10 requires. Divergence 7's « marked
« (cartésien) » in both » should note that ours reads the word with doubt. Until then the register
is accurate as it stands.

**M2 — A terminal object is assumed that the page does not ask for.**
*Location:* 11.1–11.12, 11.26–11.28; `Folder11.Correspondences` (`CartesianMonoidalCategory`);
`review/transcriptions.md` row 11, 2.
*Observation:* Book II reads p. 2 as « pas néc. objet final », and pp. 16 and 20 add a final object
as a special case. The transcription review keeps that reading and says no statement depends on
it, but every Lean statement of pp. 2–24 does, through its setting. Only `gauge_transpose`
(11.7) uses the terminal object. The second version (pp. 43–47), on non-empty finite sets, has no
terminal object either.
*Evidence:* Book II scan003, scan017, scan021; `Folder11Correspondences.lean` header and
`gauge_transpose` (read).
*Action:* record the added hypothesis in 11.1 and in § 2 of the chapter, and replace « No statement
depends on it » in the transcriptions row. Optionally, generalise the setting to chosen binary
products, which the proofs of 11.1–11.6 and 11.8–11.12 allow.

**M3 — 11.12 can be settled; two transcription rows are missing.**
*Location:* 11.12 (p. 24), 11.8 (p. 20); Divergence 5; `review/transcriptions.md`.
*Observation:* Book II reads the place after « `A'(X) ∪` » as the insertion « `1` ou », not a word
for sums. With sub-functors closed under sums (p. 20 « somme », doubtful; p. 22 « Sous-anneaux »),
the page's `B(X)` is wrong: constant theory `ℤ[a]`, `A' = ℤ`, `E = {a}`, so `1 + a ∉ B(X)`. In the
monoid version that p. 18 proposes, the page's set is right (commutative case).
*Evidence:* Book II scan021, scan023, scan025; `Bivariant.const`, `const_exch`, `gen_spec` and the
`values_*` lemmas (read; the counterexample checked by hand).
*Action:* change 11.12 to *corrected* (commutative case), with the counterexample over `const`
(a short Lean lemma) and the monoid remark. Rewrite Divergence 5 for 11.12. Add rows for p. 20
(« somme » / illegible) and p. 24 (« `1` ou ») to `review/transcriptions.md`, and for the margin of
p. 6 (11.2).

**M4 — An unregistered claim on p. 16.**
*Location:* p. 16, before 11.7.
*Observation:* « si c'est des alg. de Poincaré, il suffit alors de connaître » the gauged algebras
and the `f^*` « pour connaître `A` »: with a final object `e`, `κ_X = (X → e)_*` and
`κ_Y f_* = κ_X`, so `κ_Y(y f_*(x)) = κ_X(f^*(y) x)` and `f_*` is determined by `f^*` when `φ_Y` is
injective. This is the first appearance of 11.19 and has no row and no unlabelled mention.
*Evidence:* our p. 16 and Book II scan017 (checked by hand); `push_unique_of_inj` gives it once the
two identities are written in `Bivariant`.
*Action:* add an unlabelled mention under 11.7 (or a row 11.7a, outside the count, pointing to
11.19). A three-line corollary of `push_unique_of_inj` is possible.

**M5 — Signs and commutativity: one rule for all rows.**
*Location:* 11.6, 11.11, 11.12, 11.19, 11.27; Divergences 6 and 8.
*Observation:* the commutative-only rows are marked *partial* honestly, with one exception in form:
11.27 is *proved* although its page-45 order needs commutativity, defensible because the page
claims only « mod signes ». For 11.19 the graded case does not need `DiagonalData`: the second
projection formula holds for any ring from `(***)`, and 11.18 gives the first.
*Evidence:* `act_comp_page45`, `tr_comp`, `box_act`, `exists_push_iff`,
`two_projection_formulas` (read).
*Action:* state in Divergence 8 the rule used (« proved when the page's claim is up to sign and the
sign-free form holds in general »). For 11.19, consider a noncommutative `exists_push_iff`, which
with `two_projection_formulas` would make the graded case *proved*.

**M6 — 11.21 and 11.23: wording and status.**
*Location:* 11.21 (p. 37), 11.23 (p. 39).
*Observation:* `tensor_not_isProduct` refutes the product property for the canonical projections,
which is what the page means; the register should say so. The refuting half needs no grading. For
11.23, Book II's « ss-vectoriel » gives the stronger proposition, which is essentially 11.8 for the
category of the `X^I`.
*Evidence:* `tensor_not_isProduct`, `GHom.proj₁`, `GHom.proj₂`, `stable_iff_cond2`; Book II
scan038, scan040.
*Action:* add « with its canonical projections » to 11.21. Consider moving 11.23 to *ready*, with
Book II's reading and the slip `H^*(X^m)` for `A_m` in (i) a).

## Answers

Answered on 20 December 2026 (branch `answer-motifs-2`). New Lean in
`Folder11Correspondences.lean` and `Folder11Bivariant.lean`, compiled with the library's options
and `warningAsError`; no declaration renamed or removed.

**To correct.**

- *11.1 (M2), final object.* Recorded, not generalised. Restating pp. 2–24 over chosen binary
  products would duplicate the whole file under new names, for no new mathematics: the proofs of
  11.1–11.6 and 11.8–11.12 already use binary products only. The chapter now says so in § 2 (new
  paragraph « Final object »), in 11.1, 11.2, 11.27, 11.28, in the table (11.1, « Assumes ») and in
  Divergence 2; the module docstring of `Folder11Correspondences.lean` says the same. The row
  « 11, 2 » of `review/transcriptions.md` no longer says that no statement depends on it.
- *11.12 (M3).* Settled. `Sub.pageSet` is the page's set read with Book II's « `1` ou », no sums;
  `pageSet_counterexample` is the counterexample proposed (constant theory `ℤ[a]`, `A' = ℤ`,
  `E = {a}`: `1` and `a` are in the page's set, `1 + a` is not, and it is in `gen`). Also proved:
  `Sub.pageSet_closed`, the monoid version (without sums the page's set is stable under `f^*`,
  `f_*`, products, and contains `A'` and the `E_X`; commutative case). Status *corrected*
  (commutative case); Divergence 5 and the errata row rewritten; rows for pp. 20 and 24 added to
  `review/transcriptions.md`.

**Main comments.**

- *M1.* Done. `graphExch_one` proves the one instance page 10 uses, `λ^* λ'_*(1) = Γ_{f*}(1)`, from
  `Exch.base`; `graphClass_comp_of_exch` and `graphFunctorOfExch` (with
  `graphFunctorOfExch_comp_actFunctor`) need `Exch` alone. `graphClass_comp`, `graphFunctor`,
  `GraphExch` are kept. 11.3 (text and table), 11.15 and the docstring of `graph_exchange` now say
  that the square of graphs is not needed and that `graph_exchange` is p. 30's check.
- *M2.* See 11.1 above.
- *M3.* See 11.12 above; the row for the margin of p. 6 is added too.
- *M4.* Unlabelled mention under 11.7, not in the count, with the corollary proposed:
  `push_eq_of_gauge` (with the final object, a nondegenerate gauge pairing determines `f_*` from
  `f^*`), tagged « 11, 16 ».
- *M5.* The rule is now stated in Divergence 8: *partial* when the identity is proved only for
  commutative rings, *proved* when the page claims it only « mod signes » and a sign-free form is
  proved for all rings. 11.27 meets it (`act_comp` for all rings); 11.6 and 11.11 do not and stay
  *partial*; 11.27's row now cites the rule. The graded route for 11.19 was quick:
  `exists_push_iff_ring` and `push_unique_of_inj_ring` are the same proofs over rings (they never
  used commutativity), and `graded_push_formulas` adds the second projection formula through
  `two_projection_formulas` when `f_*` is homogeneous of even degree. No `DiagonalData`. 11.19 is
  *proved*.
- *M6.* 11.21 now says « with its canonical projections » and that the refuting half is complete
  (status stays *partial*: the positive half is commutative only). 11.23: not proved (the category
  of the `X^I` would have to be built, and it has no final object for `I ≠ ∅`); moved to *ready*
  with Book II's « ss-vectoriel » kept, the slip `H^*(X^m)` for `A_m`, and the route through
  `stable_iff_cond2`. The row « 11, 39 » of `review/transcriptions.md` is updated.

**Smaller remarks.**

- *11.2.* The slip `Δ_X ∘ u` for `Δ_Y ∘ u` is noted in 11.2 and Divergence 4; the margin difference
  has its own row in `review/transcriptions.md`.
- *11.8.* Row for p. 20 (« somme » / illegible abbreviation) added; additive subgroups kept.
- *11.10.* The remark that the `CH_0` part of `f_*(1_Y)` comes only from the 0-dimensional
  components is added; status unchanged (*not formalised*).
- *11.14.* Attributes changed (nothing else): `poincare_tensor` « 11, 28, 37, 41 », `adj_tensor`
  « 11, 28, 30, 41 ». The row mentions `Algebra.TensorProduct.productMap` for the coproduct.
- *11.27 (b), 11.28.* The `X^I` for non-empty `I` need `I = ∅` added: stated in both rows.
- *11.33.* The note on the stroke under the index of « `δ_I` » is in 11.33, Divergence 4 and the
  errata row: the page may already mean `I − {i}`; Lean's `δ_{I ∖ {i}}` is right either way.
- *Divergence 7.* « (cartésien) » is now « certain in Book II, doubtful in ours ».
- *11.5, 11.6, 11.7, 11.16–11.18, 11.22, 11.24, 11.29.* Remarks that confirm the register; no change.

New totals for folder 11: proved 13, corrected 2, partial 15, not formalised 2, ready 1 (33).
