# Review of chapter VI (folder 156-6): ateliers, second mouture

- Date: 20 December 2026.
- Reader: fresh AI reader, did not write the proofs.
- Commit reviewed: `origin/main` at `3a4bae24049b37c7859ee04892ce3e93a382c835`. The 156-6 register
  and the four Lean files (`Folder156_6.lean`, `Folder156_6Atelier.lean`, `Folder156_6Lieux.lean`,
  `Folder156_6Scholie.lean`) are the same as at `7af5089`.
- Sources read: our transcription (`transcripts/156-6/batch-01` to `batch-05`, pp. 1–93), the
  second transcription (Book V pages 156-6 scans 023, 034, 047, 063, 065, which are our pp. 22, 33,
  46, 62, 64), the modernised reading, and the Lean statements themselves, not their docstrings.
  Nothing was compiled.

These are private working notes from June 1986. Several of the gaps below are the author's own
question marks: « Proposition (?) » on p. 73, « J'espère que je n'ai pas oublié d'axiome ! » on
p. 33, « Est-ce que ça résulte des autres axiomes ? » on p. 76, « Mais impliquent-elles (iv) ? » on
p. 84.

## Statement by statement

Each line compares the Lean statement with the page.

| No. | Page | Verdict | Remark |
|---|---|---|---|
| 6.1 | 23 | *faithful* | `Atelier.prop23`: (i) ⇔ (i bis) ⇔ (ii bis) ⇔ (ii) as on the page, with `SubFam` for « sous-figure » of a set figure. At 6, which the page calls « connu », is used. |
| 6.2 | 23 | *faithful with remarks* | `multomb_sup` assumes that `F ∨ G` exists (`IsLUB {F, G} H`) where the page assumes `F ≬ G`. Under At 1 the two are the same. (*) « `Multomb F ≬ Multomb G` » is given as « both are sub-families of `Multomb (F ∨ G)` », which is compatibility in `Fig(𝓜)` once `Multomb (F ∨ G)` is a figure (`admissible_MultombM`, in the Scholie file). The NB on p. 24 is not formalised, and the register says so. |
| 6.3 | 24–27 | *faithful with remarks* | The square (1.42) is encoded as `Z ≪̊ X ⇒ Z ≪̊ f X` (`MultombLl`). I checked that this is the commutation `φ_F = f ∘ φ_G`: by `intLl_of_isLeast` and `isLeast_of_intLl` (At 5), `φ_G Z = X` holds iff `Z ≪̊ X` for `X ∈ G̃`. The converse uses neither the growth of `f` nor `Omb G ⊂ Omb F`, as p. 27 notes. |
| 6.4 | 32–33 | *faithful with remarks* | Corrected, and both halves hold up. (1) `H₀` satisfies every condition of the list of p. 33, including At\*3 for any refinement containing `SubFig`, and also for `RaffE` (`atStar3_raffE_H₀`). « Comes from no atelier » is stated for every relabelling injective on the multistrates, which is the right reading of an equivalence of categories on objects. (2) The clause « `Φ_A ∈ 𝔉_𝓜` » is on p. 31 in our transcription (the second form of At\*2, « et elle est ∈ 𝔉_𝓜 ») and missing from the list of p. 33 in both transcriptions (Book V scan 034 checked). Book V is cited neutrally, with the chapter file named. Remarks: the morphisms of the category (« (quasi-) ») are not formalised, and the register says so. The module docstring of `Folder156_6Lieux.lean` is stale (see M7). |
| 6.5 | 41 | *faithful* | `speciousEquiv`. The page itself says the proposition depends only on `≤`, and only At 2 is used. The empty part is handled correctly: it is not specious, and `Env ∅ = {⊥}`. |
| 6.6 | 45–46 | *faithful with remarks* | `le_iff_omb` gives a)–d) under At 8. The register's At 8 (`∃ x, IsLieu x ∧ x ≪̊ X`) is equivalent to the page's `x ≪ X`, `x ⋘̸ ∂X`: by At 4, `x ≪ ∂X` iff `x ≪ Y` for some `Y < X`. Not stated: that `F' ↦ multomb F'` lands in the sub-figures of `multomb F`. This takes two lines from `le_iff_omb`, but the bijection (1.53) needs it. The Corollaire of p. 46 (`F` elementary iff `multomb F` is) is a separate labelled statement folded into this row (M2). |
| 6.7 | 49 | *faithful* | `pull_injective`, `exists_pull`, `pull_iSup₂`, `pull_iInf₂`. The page says the image is « contenue dans » the maps commuting with unions and intersections, and then mentions sobriety. Lean proves equality with no sobriety, which is stronger. `topOnly_ne_pull` shows that finite unions do not suffice. |
| 6.8 | 57–58 | *faithful with remarks* | `cor57` is a bijection between sets of set figures (`IsAtensFS` and `IsAtensPair`). The ateliers themselves (At 1–At 8) are not re-derived, and the register says so. « De type fini » is read as finitely many strates (`Φ.Finite`). Atens\*3 is not a field of `IsAtensFS`; finite speciousness (`fspec`) replaces it, as p. 57 says (« cela signifie simplement que … »). |
| 6.9 | 59 | *faithful with remarks* | The page assumes only At 1–At 3 (« on n'y va pas utiliser ≪ »). The Lean structure carries At 1–At 7 and a `≪`, so the hypothesis is formally stronger. Nothing is lost: any `(𝔉, ≤)` with At 1–At 3 is an `Atelier` with `≪ := ≤`, which is the Remarque of p. 44, though that Remarque is not in Lean (M5). (1.58) is proved from At 11 (`disj_of_ll`), as on p. 70. |
| 6.10 | 62 | *to correct* | The status *proved* covers both corollaries of p. 62, and the second one is false. After « Dans le cas des ateliers quelconques », both transcriptions (Book V scan 063 checked) read: (1.58) holds if `𝔉` satisfies At 9. A six-element atelier satisfies At 1–At 9 and fails (1.58) (M1, checked by hand). `Atelier.disj_of_ll_of_atens2` proves it only with Atens 2, which the page excludes for arbitrary ateliers. The first corollary (`cor62`, set ateliers, with Atens 2 as a hypothesis) is faithful. Suggested status: *corrected* (true with Atens 2 or with At 11). Replace divergence 7 (« not settled ») by « false ». |
| 6.11 | 64 | *faithful* | `prop64`: existence, (1.60), `G' ≪ F'`, `G' ≪ G`, and the infimum property for `≪`, all as on pp. 64–65. |
| 6.12 | 65 | *faithful* | `lemma65`. Lean adds `IsMult Z`, which `Z ≪̊ X'` presupposes on the page. |
| 6.13 | 66 | *faithful* | `restr_isGLB`. |
| 6.14 | 66 | *faithful with remarks* | `restr_isGLB_of_nonempty` excludes the empty family. In `Sousfig(F)` the infimum of the empty family is `F`, and `F'.F = F'` holds trivially, so the page's « Inf » includes it and Lean could too. The page's proof through `φ⁻¹` is followed. |
| 6.15 | 66–67 | *faithful* | `cor3_66` (i)–(iii). |
| 6.16 | 71–72 | *faithful with remarks* | `cor4_72` matches the page, with `S` a set of lieux and figures identified with their strates. The page gives no proof. The proof under At 11 is ours, and it is consistent with p. 70, where the gluing comes just before. |
| 6.17 | 72 | *faithful with remarks* | `cor5_72` follows the first route of the page (At 8, At 9, At 10). At 10 is the reading's reconstruction of an oblique note on p. 64. Lean keeps the hypothesis `X ≬ Y`: ours reads it as struck, Book V as inserted. Keeping it gives the weaker axiom, which is the safe choice. |
| 6.18 | 73 | *faithful with remarks* | `prop73`. The converse holds under At 12, the axiom the page made of it (pp. 76–77). P. 77 itself says that At 12 implies « la prop. de la p. 73 », so *proved* is defensible. The analogous 7.1 is *partial* (M6). |
| 6.19 | 81 | *faithful* | `prop81` and `exists_lieu_disj`. Non-emptiness of `G` follows from `G ∦ F`. At 13 is the axiom the page introduces for this purpose. |
| 6.20 | 82 | *faithful* | `lemma82`. At 11 enters through (1.58) (« on sait par hyp. »), and the register says so. |
| 6.21 | 83–84 | *faithful with remarks* | `cor83`. (ii) is read with `omb F`, as the proof of p. 84 uses it (the page writes `omb(X)`; the register records this as a misprint). The struck (iv) and the closing question are not formalised. |

Counts: 9 *faithful*, 11 *faithful with remarks*, 1 *to correct*.

## Main comments

**M1. The second corollary of p. 62 is false.**
- *Location.* Statement 6.10, 156-6 p. 62, second « Corollaire », and divergence 7 of the
  register.
- *Observation.* In an arbitrary atelier, At 9 does not give (1.58) (`F ∥ G`, `F' ≪ F`, `G' ≪ G
  ⇒ F' ∥ G'`). Take `𝔉 = {⊥, a, b, a ∨ b, x, y}`, ordered by `⊥` below everything and `a, b <
  a ∨ b`, with `x` and `y` incomparable to the rest. Let `≪` be `≤` together with `x ≪ a`, `x ≪ a ∨
  b`, `y ≪ b`, `y ≪ a ∨ b`.
  - The multistrates are `a`, `b`, `x` and `y`. The lieux are `x` and `y`, and `x` is interior to
    `a`, `y` to `b`.
  - At 1–At 7 hold. In At 5, `F^x` for `F = a ∨ b` is `{a}`. In At 6, `x` and `a` are not
    compatible.
  - At 8 holds.
  - At 9 holds vacuously, because `x` and `y` are not compatible, so no two lieux are disjoint.
  - `a ∥ b`, yet `x ≪ a` and `y ≪ b` are not even compatible.

  The model fails At 10 and At 11. This is consistent with the page: (1.58) does follow from At 11
  (p. 70, `disj_of_ll`) and from At 9 with Atens 2 (`disj_of_ll_of_atens2`).
- *Evidence.* Checked by hand: every field of `Atelier`, `At8` and `At9` was checked on the six
  elements. Both transcriptions read « Dans le cas des ateliers quelconques » followed by « si 𝔉
  satisfait At 9 » (ours p. 62; Book V scan 063). Not in Lean.
- *Action.* Add a Lean witness, for instance a `Fin 6` atelier with `decide`, proving `At9` and `¬`
  (1.58). Change 6.10 to *corrected* or split the row. Rewrite divergence 7 as « false ». Add a row
  to `errata.md`. The third mouture repeats the statement as « Cor. Main 1 » (156-7 p. 8) and « Cor. 3 »
  (p. 9) under At CD, where it is not affected.

**M2. Labelled statements of the folder missing from the register.**
- *Location.* The status table of chapter 6, which runs from p. 23 to p. 84.
- *Observation.* Reading pp. 1–93, the following statements are labelled on the page (none of them
  struck) and have no row:
  - p. 22, Corollaires 1 and 2 (`≤` and `≪` agree on `F̃`; for `F ≬ G`, `F ≪ G` iff `F ≤ G`);
  - p. 24, Corollaire 2 (disjoint figures have disjoint multiombres);
  - p. 26, Corollaire (least elements compose; turned into At 7);
  - p. 27, « Corollaire 2 de la prop. » (refinement read on `Omb` and on the fibres of `φ`; the margin
    doubts it);
  - p. 31, Corollaire (`Φ ⊂ Ψ` in `𝔉_𝓜` gives a sub-figure; in Lean as `Ensembliste.subFig_of_subset`, cited only inside 6.4);
  - p. 46, Corollaire (`F` elementary iff `multomb F` is; folded into 6.6 as « not formalised »);
  - p. 68, « Cor. (At 11') »;
  - p. 69, Corollaire 2 (gluing of a compatible system);
  - p. 70, Cor. 3 (i)–(ii) (disjoint sums; (i) is `disj_of_ll`, (ii) the bijection `Raff F × Raff G ≅ Raff (F ⊔ G)`
    is not formalised);
  - p. 76, « Cor. Main », twice, for figures and for multistrates, followed by the page's own question
    whether it follows from the other axioms;
  - p. 78, Corollaires 1 and 2 of At 9_Σ (« ancien At 9'' », « ancien At 9' »);
  - p. 85, two Propositions (`≼` is an order; a subdivision induces subdivisions of sub-figures);
  - pp. 85–86, a Corollaire (`F' ≼ F` iff every `F'|Fᵢ ≼ Fᵢ`);
  - p. 86, Corollaire 2, which is At 14.

  The modernised reading itself labels Cor. Main, Corollaires 1–2 of p. 78 and Corollaire 2 of p. 69,
  so even under the narrowest reading of the README's counting rule these are missing.
- *Evidence.* Checked by hand against `transcripts/156-6/batch-02` to `batch-05`.
- *Action.* Add rows with letters, as was done for 8.20a–c and 8.25a: 6.2a, 6.3a, …. Several are
  immediate (p. 22, p. 24, p. 31, p. 85) and can be marked *ready* or proved at once. Cor. Main
  (p. 76) is a genuine open question of the author: is it implied by At 1–At 11? The 156-7 margin of
  p. 8 (« c'est un contre-ex. à At 11 ») suggests it is not.

**M3. 6.10 and #234.**
- *Location.* Issue #234; register 6.10.
- *Observation.* #234 lists what stays open. The second corollary of p. 62 was « not settled » in
  the register but appears nowhere in #234. With M1 it becomes an erratum, not an open item.
- *Evidence.* #234 body, 20 December.
- *Action.* None on #234 once M1 is applied. Until then the register line and #234 disagree.

**M4. The axiom At 10 is a reconstruction.**
- *Location.* 6.17, 6.19–6.21; `Atelier.At10`.
- *Observation.* Four proved statements depend on At 10, which the page writes only in an oblique,
  partly illegible note. The Lean form (lieux interior to two distinct compatible multistrates are
  disjoint) is the natural one. It is also the third-mouture At L 3 (156-7 p. 20), which supports the
  reconstruction.
- *Evidence.* `Atelier.At10`; 156-7 `Atelier.AtL3` has the same shape.
- *Action.* Cite At L 3 of 156-7 p. 20 in the register entry of At 10 as independent support.

**M5. Hypotheses of the page weaker than the structure.**
- *Location.* 6.5 (p. 41, « seulement de ≤ »), 6.9 (p. 59, At 1–At 3).
- *Observation.* These statements are stated on the page for `(𝔉, ≤)` with At 1–At 3. Every Lean
  theorem lives in `Atelier`, which also demands a `≪` with At 4–At 7. The loss is only apparent: the
  Remarque of p. 44 says that `≪ := ≤` turns any such `(𝔉, ≤)` into an atelier, and I checked At 4–At 7
  for it by hand (`X ≪̊ Y` becomes `X = Y`). The register's claim « each theorem assumes only the
  axioms it uses » holds for At 8–At 13 only.
- *Evidence.* Checked by hand; the Remarque of p. 44 is not in Lean.
- *Action.* Optional: prove `Atelier.ofLe` (the trivial atelier `≪ := ≤` of any order satisfying At
  1–At 3). Then 6.5 and 6.9 hold at the page's generality, and the Remarque of p. 44 is covered.

**M6. 6.18 against 7.1.**
- *Location.* 6.18 (proved) and 7.1 (partial).
- *Observation.* Both are the same equivalence `F' ≬ G' ⟺ F'|K ≬ G'|K`. In both drafts the converse is
  turned into an axiom (At 12 here, At CD 1 in 156-7). 6.18 is *proved* under that axiom. 7.1 is
  *partial*, proved under At L 3 and At CL instead.
- *Evidence.* `Atelier.prop73`; 156-7 `Atelier.prop1_8_mpr`.
- *Action.* Use one convention for both. For instance, keep *proved* for 6.18, since p. 77 states that At 12
  implies it. 7.1 stays *partial* because At CD 1 is not encoded.

**M7. Stale module docstrings.**
- *Location.* `Folder156_6Atelier.lean` (« Not formalised here: 6.4 …, 6.8 and 6.10 …, 6.16, 6.19 to
  6.21 »; 6.18 « the direct sense only ») and `Folder156_6Lieux.lean` (« that corrected equivalence is
  not proved here »; « Not formalised here: The corrected Théorème-Scholie … whether the At* list
  gives back At 6 and At 7 »).
- *Observation.* All of these were proved later: in `Folder156_6Lieux.lean`, and by #243 in
  `Folder156_6Scholie.lean`.
- *Evidence.* `Atelier.cor62`, `Atelier.prop73`, `Ensembliste.theoremeScholie_corrige`,
  `Ensembliste.ofAtStar_at6`, `Ensembliste.ofAtStar_at7`.
- *Action.* Update the two headers. Only docstrings change, no declaration.

**M8. No model of the axioms of lieux with `≪ ≠ ≤`.**
- *Location.* 6.17, 6.19–6.21 (At 8–At 11, At 13).
- *Observation.* The hypotheses can hold together. The discrete atelier of finite sets of points
  (`≪ = ≤`) satisfies At 1–At 13, as checked by hand. But no example in the 156-6 files has `≪`
  different from `≤` together with At 8–At 11 and At 13. `at8_iff_discrete` shows that At 8 is
  strong for `≪ = ≤`.
- *Evidence.* Checked by hand. The clique ateliers of 156-7 (`cliqueAtelier_axioms`) are the
  natural candidates, but they belong to another structure.
- *Action.* Optional: transport a set atelier (for instance the ofAtStar atelier of a simplicial
  complex) and prove At 8–At 13 for it.

## Answers (21 December 2026)

- **6.10, M1, M3.** Fixed. The six-element atelier is in Lean (`Ex62.atelier`, by `decide`): it
  satisfies At 1–At 9 and fails (1.58) (`Atelier.cor62Second_false`), and fails Atens 2, At 10,
  At 11. 6.10 is *corrected*; divergence 7 reads « False »; an errata row is added. #234 needs no
  entry.
- **M2.** Fixed: rows 6.22–6.39 added at their pages, new numbers after the existing ones (no
  letters, so that no number moves). Proved: 6.22, 6.23 (p. 22), 6.24 (p. 24), 6.25 (p. 26, from
  At 7), 6.27 (p. 31, `subFig_of_subset`), 6.28 (p. 46), 6.29 (p. 68, At 11'), 6.32, 6.33 (p. 76,
  under At 12), 6.36–6.38 (pp. 85–86, subdivisions). Partial: 6.31 (p. 70, (ii) not formalised).
  Ready: 6.30 (p. 69). Suspect: 6.26 (p. 27, the margin doubts it). Not formalised: 6.34, 6.35
  (p. 78, Σ-ateliers). Gap: 6.39 (p. 86, posited as At 14). The page's question on Cor. Main
  (do At 1–At 11 imply it?) is recorded as divergence 10, not settled.
- **M4.** Fixed: divergence 4 cites At L 3 of 156-7, p. 20.
- **M5.** Fixed: `Atelier.ofLe` (the Remarque of p. 44); 6.5 and 6.9 at the page's generality
  (`Atelier.speciousEquivOfLe`, `Atelier.disj_iff_strates_of_le`).
- **M6.** Replied: 6.18 stays *proved*, the page itself making the converse an axiom (At 12) and
  stating that At 12 implies it (p. 77). 7.1 is now *corrected*, not *partial*: its converse is
  refuted from the axioms of its own mouture (At 1–At 7, #255), and At CD 1 is not encoded. The
  convention is the same: proved under the axiom the page posits for it, unless the statement is
  refuted from the draft's axioms.
- **M7.** Fixed: the module docstrings of `Folder156_6Atelier.lean` and `Folder156_6Lieux.lean`
  are brought up to date (docstrings only).
- **M8.** Fixed in a small form: `Ex3` satisfies At 1–At 13 with `≪ ≠ ≤` (`Ex3.axiomsLieux`,
  `Ex3.ll_ne_le`). It is a three-element model (a multistrate refined by one lieu), not a
  geometric one; a transported set atelier is not done.
- **6.6 remark** (the sub-figures of `multomb F`): covered by `exists_multomb_eq`, unchanged.
  **6.14 remark** (empty family): not changed; the register keeps « non-empty families ».
