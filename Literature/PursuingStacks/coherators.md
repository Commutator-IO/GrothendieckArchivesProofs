# *Pursuing Stacks*, §§ 7–13: coherators, against Ara and lean-pool's `Model.lean`

Step 4 of [issue #412](https://github.com/Commutator-IO/GrothendieckArchivesProofs/issues/412).
The draft article `docs/homotopy-hypothesis/article.tex` of grothendieck-project compared, by
reading, the definitions of lean-pool's `GrothendieckElementaryExpansion/Model.lean` with D. Ara's
(*On the homotopy theory of Grothendieck ∞-groupoids*, J. Pure Appl. Algebra 217 (2013),
arXiv:1206.2941) and left three points unchecked: that stage 0 of a lean-pool tower is Ara's `Θ₀`;
that lean-pool's free extensions and colimit are Ara's `C[h_A]` and `lim C_n`; that lean-pool's
homotopy quotients are Ara's `π_n`. This file records the check of each point against Ara, against
lean-pool, and against *Pursuing Stacks*; what could be proved is in
[`Coherators.lean`](Coherators.lean).

## Sources

* *Pursuing Stacks*: SMF vol. I (2022) and arXiv:2111.01000v2, checked against the LaTeX source of
  the arXiv edition; cited by Grothendieck's section numbers. The coherators are built in §§ 7–10
  and named in § 13, with a P.S. dated 25.2 at the end of § 13. The homotopy groups of an
  `n`-groupoid are described in the first of the three 1975 letters printed as an appendix to
  Part I of the arXiv edition (the section on `n`-groupoids as truncated homotopy types). The SMF
  volume was not seen.
* Ara 2013: arXiv:1206.2941, LaTeX source; its paragraph numbers (1.3, 2.9, 4.11, …) are those the
  article cites (2.3, 2.5, 2.8, 2.10–2.12, 4.17–4.18), checked by recounting the numbered
  environments of the source.
* lean-pool at `107e1d5`; the files read are the same at `b3398b6`, the pin of
  `lake-manifest.json`. The article read `Model.lean` at
  `0bb22b9`; between the two revisions `Model.lean` changed only from `.1`/`.2` to
  `.val`/`.property` in three places, which does not change any definition.

## 1. Stage 0 is `Θ₀`

**lean-pool.** A `Shape` is a table of dimensions (`Table`): a first globe, then globes attached one
after the other, each along a face of the last one. Its realisation is the iterated pushout of
representable globular presheaves, and the maps of the category `Shape` are the maps of globular
presheaves between realisations. A `GlobularTheory` has the shapes for objects, a functor `base`
from `Shape`, and sends each attachment square to a pushout; a `Morphism` fixes the shapes and
commutes with `base`. A `CellularPresentation` asks of its stage 0 only that it be initial.

**Ara.** `Θ₀` is the full subcategory of globular sets on a chosen globular sum for each table of
dimensions (1.3, 1.5 (4)); it is the initial globular extension (1.6), and a defining tower starts
with `C₀ = Θ₀` (2.10).

**Proved** (`Coherators.lean`). `Shape` with `base = id` is a globular theory `theta0`
(`theta0Data_preservesGlobularSums`: the realisation functor is fully faithful, so it reflects the
pushouts of presheaves); it is initial (`theta0_initial`); every initial theory is isomorphic to
it (`exists_iso_theta0_of_initial`); so in stage 0 of every cellular presentation, `base` is a
bijection from the maps of `Θ₀` (`CellularPresentation.stage_zero_base_bijective`).

**Differences.**

1. *Order of the table.* Ara's globular sum of `(i₁, i'₁, i₂, …)` identifies the *source* face of
   `D_{i₁}` with the *target* face of `D_{i₂}` (1.3); lean-pool's `attach` identifies the *target*
   face of the last globe with the *source* face of the new one. The two conventions read a table
   in opposite directions: lean-pool's table `(i₂, i'₁, i₁)` and Ara's `(i₁, i'₁, i₂)` are the same
   pushout. The two categories are therefore isomorphic, by reversing tables; this is not proved
   in Lean, since Ara's `Θ₀` is not formalised, and lean-pool's indexing of objects by tables is
   not Ara's.
2. *Iterated versus wide pushouts.* Ara asks a model, and a globular functor, to respect the whole
   globular sum (a colimit of a zigzag); lean-pool asks it of each attachment square. By pasting of
   pushouts the two are equivalent; not proved in Lean.
3. *Theories versus globular extensions.* Ara's globular extensions under `Θ₀` need not be bijective
   on objects; lean-pool's theories are (their objects are the shapes). Ara's universal properties
   (1.6, 2.9) quantify over all globular extensions, lean-pool's over theories of the same
   universe. Since a functor under `Θ₀` into any globular extension factors through its full image
   on the shapes, which is a theory, the two universal properties define the same objects; this is
   an argument on paper, not in Lean.

**Pursuing Stacks.** § 8 takes for `C₀` the dual of a category `B₀` of « standard » finite
gluings of cells, with the empty gluing excluded, and § 7 describes the standard gluings: each new
cell is attached along a hemisphere of some earlier cell, the side (source or target) of each of
the two hemispheres being left free. Two differences with `Θ₀`:

1. *Variance.* Grothendieck's `C₀` is `B₀ᵒᵖ`, and an ∞-groupoid is a functor on `C∞` commuting with
   the fibre products of `C₀` (P.S. of § 13); Ara and lean-pool work with `Θ₀` and presheaves on
   it that send globular sums to limits. This is the same notion after dualising.
2. *Which gluings.* As we read § 7, a standard gluing may attach a cell to any earlier cell, along
   either side: two `1`-cells with a common source, for instance, seem to be standard. A globular
   sum always attaches each globe to the previous one, along a source face on one side and a
   target face on the other, so such a gluing is not in `Θ₀`. § 8 also says that `B₀` should be
   stable under amalgamated sums over a non-empty object, which `Θ₀` is not (two `1`-globes glued
   along their sources again). Grothendieck's own footnotes to §§ 7–8 call parts of this
   description mistaken, and Maltsiniotis's reformulation, which Ara follows, uses `Θ₀`. **Not
   settled here**: whether a coherator built on Grothendieck's `C₀` and one built on `Θ₀` have
   equivalent categories of models, or the same homotopy theory.

## 2. Free extensions and the colimit of the tower

**lean-pool.** `IsFreeExtension f G pair filler`: `f : C → D` carries a filler for each
`pair g`, and is universal among morphisms `C → E` with chosen fillers. `CellularPresentation`:
stages, steps that are free extensions, inclusions into `C`, and the universal property of `C` as
the colimit of the stages among theories.

**Ara.** `C[h_A]` (2.9) is defined by the same universal property, among globular extensions
under `Θ₀`, for a *set* `A` of admissible pairs; a defining tower (2.10) has
`C_{n+1} = C_n[h_{A_n}]` and `C ≅ lim C_n`; a coherator (2.11) is a globular extension with a
defining tower (free) in which every admissible pair has a lifting (contractible).

**Proved.** Two free extensions of a theory by the same family are isomorphic under it, by an
isomorphism matching the fillers (`IsFreeExtension.exists_iso`): lean-pool's free extension is
determined, as `C[h_A]` is. Two morphisms out of `C` that agree on all stages are equal
(`CellularPresentation.ext`): the uniqueness half of `C = lim C_n`.

**Differences.**

1. *Sets versus families.* lean-pool adjoins one filler for each element of a type `G`, through
   `pair : G → AdmissiblePair`, so a pair may receive several fillers at the same stage; Ara adjoins
   one lifting per element of a set. A set `A` is the family indexed by `A`, so every defining tower
   of Ara's is a cellular presentation of lean-pool's, and every coherator of Ara's (2.11) is a
   coherator of lean-pool's (`IsCoherator`), given the identifications of point 1. The converse is
   not claimed: whether a lean-pool coherator whose tower repeats pairs has a defining tower in
   Ara's sense is not settled here. The theorem of lean-pool that the article uses quantifies over
   every lean-pool coherator, so it applies in particular to Ara's.
2. *Admissibility.* Both bound the dimension of the target by `n + 1` (Ara 2.3; lean-pool's
   `AdmissiblePair.height`) and Ara's dimension of a table is lean-pool's `Shape.height` (the
   largest dimension of a globe of the table).
3. *Colimit.* Ara takes `C` isomorphic to the colimit of the tower; lean-pool states the universal
   property among theories. A sequential colimit of theories, computed on hom-sets, is again a
   theory (filtered colimits of sets commute with the pullbacks that define the globular sums), so
   the two agree; not proved in Lean.

**Pursuing Stacks.** § 9 asks two things of the tower `C₀ → C₁ → …`: (A) every pair of parallel
arrows of `C∞` into an `F_i` has a lifting, and (B) `C_{n+1}` is obtained from `C_n` by freely
adding liftings of pairs of arrows of `C_n`, as the solution of a universal problem; the footnotes
and the P.S. of § 13 correct the universal problem to functors that respect the fibre products of
`C₀` only, which is lean-pool's and Ara's notion of morphism. § 10 lists several choices for the
pairs to be filled at each stage (all pairs, one per isomorphism class, only those without a filler
yet, only those that do not factor), and declines to choose; lean-pool's families cover all of them,
and Ara 2.12 gives three such choices. Differences:

1. *No bound on the dimension.* Grothendieck's (A) asks a lifting for every parallel pair, whatever
   the dimension of its target. Ara added the bound `dim S ≤ n + 1` on purpose (2.8), and lean-pool
   follows Ara: `IsCoherator` asks liftings only of admissible pairs. **Not settled here**: whether
   every lean-pool coherator also lifts the pairs without the bound, i.e. satisfies
   Grothendieck's (A) as stated.
2. *Subcategories.* § 9 wants the `C_n` to be subcategories of `C∞` with the same objects, every
   arrow of `C∞` lying in some `C_n`. Neither Ara nor lean-pool asks the maps `C_n → C_{n+1}` to be
   faithful, and neither proves it; the colimit makes every arrow of `C` come from some stage, but
   two arrows of a stage may become equal later.
3. *Equivalence versus isomorphism.* § 13 calls coherator any category *equivalent* to some `C∞`;
   Ara asks an isomorphism of globular extensions, lean-pool a theory on the shapes themselves.
   Since the models of equivalent categories form equivalent categories, this changes nothing for
   the homotopy theory of models.

## 3. Homotopy quotients

**lean-pool.** `Components X` is `Quot` of the `0`-cells by `Joined 0`; `HomotopyGroup X hC x n` is
`Quot` of the `(n + 1)`-cells from `baseCell x n` to itself by `Joined (n + 1)`; `baseCell` iterates
`unit`, a chosen filler of the pair `(1, 1) : D_n → D_n`; `WeakEquivalence` asks bijectivity on
`Components` and on every `HomotopyGroup … n`, `n : ℕ`.

**Ara.** `u ∼_n v` iff there is an `(n + 1)`-cell `u → v` (4.2); it is an equivalence relation
(4.3); `π₀(G) = G₀/∼₀`, and for `n ≥ 1`, `π_n(G, x)` is the set of `n`-cells from `1ⁿ⁻¹_x` to
itself modulo `∼_n`, where `1_x` is given by a chosen `κ : D_{n+1} → D_n` with `κσ = κτ = 1`
(3.11), a group (4.4, 4.11); a weak equivalence induces a bijection on `π₀` and isomorphisms on all
`π_n(G, x)`, `n ≥ 1` (4.17).

**Proved.** lean-pool's `unit` is a filler of `(1, 1)` (`unit_fills`), i.e. Ara's `κ`. Since
`Joined` is an equivalence relation (`joined_equivalence`, from lean-pool's `joined_refl`,
`joined_symm`, `joined_trans`), `Quot` identifies two cells exactly when they are joined
(`components_mk_eq_iff`, `homotopyGroup_mk_eq_iff`): lean-pool's quotients are Ara's. And
`HomotopyGroup hC x n` is, by definition, the set of endomorphisms of `1ⁿ_x` in lean-pool's
groupoid `CellGroupoid X hC n` of `n`-cells and classes of `(n + 1)`-cells
(`homotopyGroup_eq_hom`), which is Ara's definition `π_{n+1}(G, x) = Hom_{Π_{n+1}(G)}(1ⁿ_x, 1ⁿ_x)`
(4.11).

**Differences.**

1. *Index.* lean-pool's `HomotopyGroup hC x n` is Ara's `π_{n+1}(G, x)`: its elements are classes
   of `(n + 1)`-cells between `n`-fold identities (`homotopyGroup_val_source`,
   `homotopyGroup_val_target`). `WeakEquivalence` ranges over all `n : ℕ`, hence over all Ara's
   `π_m`, `m ≥ 1`, and nothing is lost.
2. *Sets versus groups.* lean-pool's `WeakEquivalence` asks bijections of sets; Ara asks
   isomorphisms of groups. The induced map is a homomorphism (lean-pool's
   `HomotopyGroups.lean`, `homotopyMapHom`), and a bijective homomorphism is an isomorphism, so the
   two conditions agree. That lean-pool's group law on `HomotopyGroup` (from its `CellGroupoid`) is
   Ara's composition `∗ⁿ_{n−1}` up to the choices of composition operations is a reading, not a
   proof.
3. *Choices.* Ara chooses a pregroupoidal structure and shows that `Π_n` and weak equivalences do
   not depend on it (4.6, 4.17); lean-pool fixes `unit` once and for all by `Classical.choose`.
   Independence of the choice is not needed for the statements but is not formalised either.

**Pursuing Stacks.** The main text of Part I does not define the homotopy groups of a
`C`-groupoid: § 12 only says that the weak equivalences are to be taken in an obvious sense, that
the `Π_i` are easy to define, and that inverting them should give the homotopy category. The first
1975 letter in the appendix to Part I defines `π_i(C, x)` of an `n`-groupoid as the classes, up to
equivalence, of `i`-arrows from the `(i−1)`-fold identity of `x` to itself, starting with
`1`-arrows `x → x` for `π₁`: Ara's indexing, so lean-pool's `HomotopyGroup … n` is Grothendieck's
`π_{n+1}` as well.

## 4. A coherator exists (step 5)

Step 5 of issue #412 asked whether the hypotheses of the homotopy-hypothesis statement
(`OpenProblems/HomotopyHypothesis.lean`: a coherator `C`, a proof `hC : C.IsCoherator`, a disk
realisation `R : DiskRealization C`) can be met at all. They can, all three.

* [`FreeExtension.lean`](FreeExtension.lean): for every lean-pool globular theory `C` and every
  family of admissible pairs, the free extension `C[h_A]` of Ara 2.9 exists and satisfies
  lean-pool's `IsFreeExtension` (`FreeExt.isFreeExtension`). Arrows are classes of terms (arrows of
  `C`, fillers, composites, copairings out of attached shapes) under the smallest congruence that
  makes the attachment squares pushouts and the fillers fill; the universal property comes from a
  partial interpretation of terms. The tower `canonicalStage` (`Θ₀`, then each stage extended by
  all its admissible pairs) is Ara's canonical coherator tower (2.12, first example).
* [`CanonicalCoherator.lean`](CanonicalCoherator.lean): the sequential colimit of any tower of
  globular theories exists and has lean-pool's universal property (`Colim.colim`,
  `Colim.isColimit`); `canonicalPresentation` is a `CellularPresentation` of the colimit
  `canonicalCoherator`, which is contractible because an admissible pair of the colimit is already
  parallel at some stage and is filled at the next one (Ara's remark before 2.12).
  `canonicalCoherator_isCoherator` and `exists_isCoherator : ∃ C : GlobularTheory.{v},
  C.IsCoherator` hold in every universe, with only the three standard axioms.

So the quantification over coherators in lean-pool's `elementaryExpansion` and in
`HomotopyHypothesis` is not over an empty type. The disk realisation, and what remains:

1. *A disk realisation.* Ara obtains one from the contractibility of the globular extension of
   disks in spaces and 2.14 (a free extension maps to every contractible one).
   [`DiskShapes.lean`](DiskShapes.lean) builds the gluings of disks `D_S` (`diskShapes`, a left
   Kan extension of the disks and iterated hemisphere inclusions along Yoneda, restricted to
   shapes), proves that they send globular sums to pushouts, builds the globular theory
   `topTheory` of continuous maps between them, and proves Ara's 2.14
   (`exists_morphism_of_contractible`). [`DiskRealization.lean`](DiskRealization.lean) turns a
   morphism to `topTheory` into a `DiskRealization` (`diskRealizationOfMorphism`), gives one for
   `Θ₀` (`diskRealizationTheta0`), and proves that if `topTheory` is contractible, the canonical
   coherator has a disk realisation (`exists_coherator_diskRealization_of_contractible`).
   [`DiskContractible.lean`](DiskContractible.lean) proves that contractibility
   (`topTheory_contractible`): a pushout of a contractible space along a strong deformation
   retract is contractible, an iterated hemisphere inclusion is one, so every `D_S` is
   contractible by induction on the shape; and two maps `D^n → Y` into a contractible space that
   agree on the boundary sphere are the hemispheres of a map `D^{n+1} → Y` (the cone, through
   the closed quotient map `(ε, x, r) ↦ r (x, ±√(1 - ‖x‖²))`). Hence
   `canonicalDiskRealization` and `exists_coherator_diskRealization : ∃ C : GlobularTheory.{0},
   ∃ _ : C.IsCoherator, Nonempty (DiskRealization C)`: the hypotheses of `HomotopyHypothesis`
   are inhabited, and the statement is not vacuous.
2. *The table reversal.* Stage 0 is read in opposite orders by Ara and lean-pool (section 1); the
   isomorphism of the two categories is not formalised. It is not needed for the results above,
   which are stated in lean-pool's convention throughout.

## Summary

| Point | lean-pool vs Ara | Proved in Lean | Remaining difference |
| --- | --- | --- | --- |
| stage 0 = `Θ₀` | agree | `theta0_initial`, `exists_iso_theta0_of_initial`, `CellularPresentation.stage_zero_base_bijective` | table read in opposite order (isomorphic categories); Grothendieck's `C₀` seems larger |
| free extensions, colimit | agree for sets of pairs | `IsFreeExtension.exists_iso`, `CellularPresentation.ext` | lean-pool allows repeated pairs; no height bound in Grothendieck; faithfulness of `C_n → C_{n+1}` |
| homotopy quotients | agree | `unit_fills`, `joined_equivalence`, `components_mk_eq_iff`, `homotopyGroup_mk_eq_iff`, `homotopyGroup_eq_hom` | index shifted by one; sets versus groups (equivalent) |
| a coherator exists | agree (canonical coherator, Ara 2.12) | `FreeExt.isFreeExtension`, `Colim.isColimit`, `canonicalPresentation`, `canonicalCoherator_isCoherator`, `exists_isCoherator` | table reversal not formalised |
| a disk realisation exists | agree (Ara 2.14, contractibility of glued disks) | `diskShapes_sums`, `exists_morphism_of_contractible`, `diskRealizationOfMorphism`, `topTheory_contractible`, `canonicalDiskRealization`, `exists_coherator_diskRealization` | none |
