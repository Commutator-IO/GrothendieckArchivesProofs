# Folders 142 to 148, 67, 132, 138 and 159 (Teichmüller groups, multiplicities and maps): inventory of the statements

Pages are ours, the archivists' numbering of `\page{}` and `@[montpellier]`. Same format and same
classes as [`folder-140-inventory.md`](folder-140-inventory.md).

**Sources.** The edition's transcriptions `transcripts/<n>/batch-*.fr.tex` and modernised readings
`transcripts/<n>/<n>.modern.tex` (origin/main). The inventory
rests on them: the facsimiles were not consulted, except where a line says so, so that a « checked » line is checked
against a transcription. The
status says how far a line was verified:
* **checked**: the passage was read on the transcription and the statement is there as listed;
* **opening read**: only the first lines of the page were read on the transcription; the statement comes from the reading;
* **reading only**: located through the modernised reading, to be read on the transcription before any use.

« numerics » marks what a small script confirmed. Nothing was run in Lean for the inventory itself;
the lines marked **done** name the declarations that prove them. A page range is marked checked when the
page carrying the statement was read, not every page of the range.

**Classes.** **E** elementary, formalisable now; **Ét** étale `π₁` or Galois action; **M** missing library (moduli,
surface topology, mapping class groups, topoi, profinite automorphism groups); **R** reading-dependent (withdrawn,
struck, illegible or unfinished). « E + M » and the like: an elementary part inside a statement that needs more.

**What the packages have** (all under `.lake/packages`, located by search, declarations not elaborated).
* Mathlib: `PresentedGroup`, `Monoid.Coprod`, `Monoid.CoprodI`, `Monoid.PushoutI`, `HNNExtension`, `GroupExtension`,
  `CoxeterMatrix`, `FreeGroupoid`, `IsFreeGroupoid`, `CategoryTheory.ActionCategory`, `Subgroup.Commensurable`,
  `Graph` (multigraph), `Quiver` coverings, `ProfiniteGrp.profiniteCompletion`.
* Tau Ceti (`TauCeti/GroupTheory`): `SurfaceGroup` (`Orientable g m`, `equivFreeGroup : Orientable g (m+1) ≃* FreeGroup _`,
  `not_isFreeGroup`, `torusEquiv`, abelianisations, `not_isOfFinOrder_peripheral`, `equivPushoutI` for gluing,
  `equivHNNExtension`, `rank_eq_one_sub_index_mul_eulerChar`); `FreeGroup/Centralizer` (`center_eq_bot_of_nontrivial`,
  `centralizer_singleton_of`, `isCyclic_centralizer`); `PushoutI/DehnTwist` (`dehnTwist`); `TriangleGroup`;
  `SpecificGroups/Braid` (`BraidGroup n`, `lift`, `permHom`); `Presentation` (Tietze, Schreier rewriting, index two);
  `GroupExtension` (splittings, factor sets, cohomology); `GraphOfGroups`, `GTree`; `Combinatorics/Graph/Serre`
  (`SerreGraph`, `collapse`, `Connected.collapse`, `degree`, `Aut`, spanning trees). A `SerreGraph` has a fixed-point-free
  reversal, so the free edges (« bouts ») of an MD-graph need a leg set besides it. Its Euler–Poincaré
  formula, for a chosen orientation: `SerreGraph.finrank_ker_incidenceBoundary_add_card`.
* lean-pool: `ModularGroup.exists_mulEquiv_freeProduct_quotient_center` (`PSL₂(ℤ) ≃ ℤ/2 ∗ ℤ/3`), Kurosh, Stallings folding.
* low_dimensional_topology: `MulAut.OutAut`, Teichmüller spaces and mapping class groups of **closed** surfaces of genus `≥ 2`.
* This repository (« GAP »): `Folder79Matrices` (`pslEquiv`), `Folder140_4PSL` (`s03EquivPSL`), `Folder83Braids`
  (relations and presentations of `B₃` on pairs of generators), `Folder83SL2`, `Folder88`, `Folder88Hyperbolic`,
  `Folder140_1Groups`, `Folder140_2` (`two_g_add_nu_iff`), `Folder141` (bitorsors), and `Folder67`, `Folder138`,
  `Folder145`, `Folder146`, `Folder146Regular`, `Folder147`, `Folder148`, `Folder148Chart`.
* Before `Folder147StableGraphs`: no stable graph, no Petersen graph and no presentation of a mapping class group was found anywhere.

## Main targets, stated for Lean

Notation: an **MD-graph** is `(S, H, o : H → S, ι : H → H, g : S → ℕ)`, finite, `ι` an involution; its fixed points are the
legs (`ν` of them), its 2-cycles the edges (`s₁` of them); `ν̂ α = card (o⁻¹ α)`; connected; `genus = Σ g α + 1 − card S + s₁`;
stable when `2 g α − 2 + ν̂ α > 0` for all `α`.

| N° | Folder, page | Lean-shaped statement | Tools | Difficulty |
|---|---|---|---|---|
| A1 | 147, 15 | `G.Connected → G.Stable → 3 ≤ 2 * G.genus + G.nu` | sum `2g−2+ν = Σ(2g_α−2+ν̂_α)`, `Finset.sum`; `ι.fixedPoints` counting | easy to medium |
| A2 | 147, 26–28; 146, 128 | `∑ α, (3*(g α - 1) + νhat α) = 3*(genus - 1) + ν - s₁`, over `ℤ`; the defect is `0` iff there are no edges | same | easy |
| A3 | 147, 51 | for `G` stable connected: `modDim G = 0 ↔ s₁ = 3*(genus-1)+ν ↔ ∀ α, g α = 0 ∧ νhat α = 3` | A2 and non-negativity of each vertex term | easy; « maximal for specialisation » (c) is medium, needs A5 |
| A4 | 147, 52–54, 58 | automorphism groups of the six graphs of dimension 0 (ambient dimension ≤ 2): orders 6, 8, 8, 2, 4, 4; fixing the legs: 1, 1, 1, 2, 2, 2 | `Fintype`, `decide`, `Folder148` style | easy for each graph; medium for « these are all » |
| A5 | 147, 46–48 | contraction of a set `C` of edges: `π₀` bijective, genus preserved, `G/C` stable if `G` is; stable `↔` all fibres stable when `G` is a specialisation; sub-graphs `↔` subsets, `2 ^ s₁` of them | Tau Ceti `SerreGraph.collapse`, `Connected.collapse`; Betti number to be written | medium to hard |
| A6 | 147, 67 | on 2-subsets of `Fin 5`, adjacency = disjointness: 3-regular, 15 edges, `15 − 10 + 1 = 6`, automorphisms transitive on vertices and edges | `SimpleGraph`, `decide` | easy; `Aut ≃* Perm (Fin 5)` medium |
| A7 | 147, 71–74 | if `2 ≤ 3g−3+ν`, any two one-edge stable graphs of type `(g, ν)` are joined by a chain with two-edge common specialisations | A5, adjacent transpositions | medium |
| B1 | 146, 80 | from presentations of `A` and `Q` and lifts of generators and relators, the evident group is `E` for `1 → A → E → Q → 1` | `PresentedGroup.toGroup`, `GroupExtension` | medium |
| B2 | 144, 157 and 31 | `PresentedGroup {ρ³σ⁻², σ⁴} ≃* SL(2, ℤ)`; `PresentedGroup {braid, (ξ₁ξ₀)⁶} ≃* SL(2, ℤ)` | `s03EquivPSL` or `pslEquiv`; centre `{±1}`; B1 optional | done: `Folder144Universal` |
| B3 | 144, 157 and 31 | the three presentations of `GL(2, ℤ)`: `(ρ, σ, r₀)`, `(r₀, r₁, r_∞)`, `(r₀, ξ₀, ξ₁)` | B2, semidirect product by `r₀` | done: `Folder144Universal` |
| B4 | 144, 31 and 174 | `B₃ → SL(2, ℤ) × ℤ`, `ρ̃ ↦ (ρ, −2)`, `σ̃ ↦ (σ, 3)`, is injective; kernel of `B₃ → SL(2, ℤ)` is generated by `ρ̃⁶` | B2, `Folder83Braids.B3` | done: `Folder144Universal` |
| B5 | 145, 30 | `⟨ρ, σ₀, τ₀⟩` with the page's relations `≃* PGL(2, ℤ)` | B3 | medium |
| B6 | 145, 22 | in `⟨τ₀, τ₁, τ_∞ ∣ τᵢ²⟩` the kernel of `τᵢ ↦ −1` is free on `τ_∞τ₁, τ₀τ_∞` | Tau Ceti `Presentation/Schreier/IndexTwo` or `Monoid.CoprodI` normal forms | medium |
| B7 | 145, 4–5, 12–14 | in `Aut(F₂)`: `ρ³ = σ₀² = 1`, `σ₀σ₁ = int(l₁⁻¹)ρ`; with `εᵢ` the inverses of the page 12 maps: `εᵢ² = int(lᵢ)`, `σ₀ = ε₀ε₁²`, `ε₀ε₁ε_∞ = σ₁` | `FreeGroup.ext_hom`, `MulAut.conj` | easy |
| C1 | 146, 8–10 | for `3 ≤ card I`, `{(α, n) ∈ 𝔖_I ⋉ ℤ^I ∣ ∀ i, n i ≡ sg α mod 2} → 𝔖_I` has no section, and has one over `𝔄_I` | `SemidirectProduct`, `Equiv.Perm.sign`, `GroupExtension.Splitting` | easy to medium |
| C2 | 132, 6–8 | `G` with trivial centre, `ℓ : I → G` of infinite order with `C(ℓ i) = ⟨ℓ i⟩`: the kernel of `TS → T` is `ℤ^I`; exactness at `𝔖_I` | `MulAut`, `MulAut.OutAut` (or its own quotient), `SurfaceGroup`, `FreeGroup/Centralizer` | medium |
| C3 | 144, 95–98 | `DihedralGroup (2*n) →* DihedralGroup n` has a section iff `Odd n` | `DihedralGroup` | easy to medium |
| C4 | 142, 70–77 | cocycle rules for a group acting on a groupoid and fixing its objects | `CategoryTheory.Groupoid` | easy |
| C5 | 142, 90–92 | lifting an automorphism through a functor of connected groupoids injective on `π₁`: exists and is unique iff it preserves the image | `Groupoid`, `Aut` | medium |
| C6 | 138, 57–61 | functors between connected groupoids, and the automorphism group fixing a point as `∏ π_x` | `Groupoid`, `Aut`, `Pi` | easy to medium |
| C7 | 143, 14–18 | equivalence of the category of extensions with a `𝓔`-set on which `π` is free, and that of connected groupoids with a `G`-action | `ActionCategory`, `GroupExtension` | medium to hard |

**Two cautions found on the way.** (1) 146, 9: the non-splitting needs `card I ≥ 3`. For `card I = 2` the transposition lifts to
the involution `(1, −1)`; the page is in the case `card I = 3` (numerics). (2) 145, 12–14: with the maps written on page 12 and the
convention of page 4, `ε_∞² = int(l_∞)⁻¹`. Taking the inverse maps restores `εᵢ² = lᵢ`, `σ₀ = ε₀ε₁²`, and gives
`ε₀ε₁ε_∞ = σ₁`, which is the uncertain last line of page 14; the boxed « `= 1` » struck on the page is false (numerics).

## Folder 147 (189 pages)

| Page | Statement (in our words) | Class | Mathlib / GAP | Status |
|---|---|---|---|---|
| 11 | Prop. a): components of a standard curve and of its dual graph correspond | M | — | checked |
| 12 | `g = Σ g_α + h₁`, `h₁ = 1 − card S + card A` | E + M | definition A1; Euler formula elementary | checked; **done** for the graph: `Folder147StableGraphs` (`WeightedGraph.h1` as the rank of the group of cycles, `h1_add_card`, `Connected.totalGenus_add_card`); the cohomology of the curve not treated |
| 13–14 | equivalent forms of stability; « NB »: an MD-graph is a connected maquette other than one vertex of genus 1 and weight 0, with total weight `≥ 3` at genus 0 | E + M | — | checked; **done** for the numerical form b) and the NB: `Folder147StableGraphs` (`stable_iff`, `isMD_iff`); a), c), d) concern the curve |
| 15 | Prop.: the type of an MD-graph is anabelian, `2g + ν ≥ 3` (page much corrected, order of the text conjectural) | E | — | checked; target A1; **done**: `Folder147StableGraphs` (`IsMD.three_le`), by another proof (sum of the stability conditions) |
| 17–21 | `M_G ≃ ∏ M_{g_α, Î_α}` and the mixed multiplicity `(M_G, Aut G)` | M | — | checked; the multiplicities need stacks |
| 23 | Mumford–Deligne compactification | M | — | checked |
| 26–28 | modular dimension `Σ(3(g_α−1)+ν̂_α) = 3(g−1)+ν−s₁`; codimension `s₁`; `0` iff one vertex and no edge | E | — | checked; target A2; **done**: `Folder147StableGraphs` (`modularDim_eq_sum`, `modularDim_eq`, `modularDim_eq_ambientDim_iff_unique`) |
| 28–30 | gluing morphism `M̂_{[G]} → M̂_{g,ν}`, closed immersion of multiplicities | M | — | checked; same remark |
| 31–40 | specialisation morphisms of MD-graphs, functoriality | E + M | — | checked; **done** in part: the substitution of a family of MD-graphs in `G`, (39)–(40) of pp. 31–33, and the two definitions of a generisation, (45)–(48) of pp. 39–40: `Folder147Fibres` (`substituteGenerisation`, `IsMD.substitute`, `GraphMor.isGenerisation_iff_criterion`, `GraphMor.isGenerisation_iff_exists`); the functoriality of the multiplicities is left |
| 46–47 | Prop.: contraction of a set of edges, unique up to unique isomorphism; stability through the fibres (p. 47 changes the letter of the set) | E | `SerreGraph.collapse` | checked; target A5; **done**: `Folder147Contraction` (`contract`, `pi0Equiv`, `contract_connected_iff`, `contract_totalGenus`, `stable_iff_component_stable`, `IsMD.contract`, `Generisation.ofContract`, `Generisation.existsUnique_iso`) |
| 48 | generisations are the subsets of edges; `δ!` factorisations | E | — | checked; target A5; **done** for the `2 ^ s₁` generisations and the « écart » (p. 48): `Folder147Contraction` (`Generisation.equivalent_iff`, `Generisation.exists_list`, `Generisation.exists_iso_of_contracted_eq_empty`); the order between generisations, the composition and the `δ!` factorisations (p. 49): `Folder147Factorisation` (`Generisation.generalisationsEquiv`, `Generisation.IsComp.card_contracted`, `Generisation.Factorisation.exists_list`); the « écart » takes every value from `0` to `s₁` (p. 48): `Folder147Fibres` (`Generisation.exists_card_contracted_iff`) |
| 51 | equivalent forms of modular dimension 0 | E | — | checked; target A3; **done**: `Folder147DimensionZero` (`Stable.modularDim_eq_zero_iff`, `IsMD.modularDim_eq_zero_iff_edges`), and c) in `Folder147Contraction` (`IsMD.modularDim_eq_zero_iff_maximal`) |
| 52–54 | the six graphs of dimension 0 in ambient dimension ≤ 2, with groups | E | — | checked; target A4; **done**, with the groups and not only their orders, and « these are all »: `Folder147DimensionZero` (`type_eq`, `IsMD.classification`), `Folder147AutomorphismGroups` (`autTripod` to `autLoopTail`, `fixLegs_tripod` to `fixLegs_loopTail`); (63) of p. 52: `Folder147Fibres` (`Stable.ambientDim_eq_of_modularDim_eq_zero`) |
| 55–58 | graphs of codimension 0 and 1 and groups `𝔖₃×𝔖₂`, `𝔖₂×𝔖₂`, `𝔖₂` | E | — | checked (pp. 56–58); target A4; **done** for the three graphs with one edge and ambient dimension 2 (pp. 57–58): `Folder147AutomorphismGroups` (`IsMD.classification_one_edge`, `autThreeTwo`, `autLoopTwo`, `autGenusOneTwo`); the isolated vertices (70), the images in `𝔖₄` of the first two graphs of (73) and the types in dimensions 1 and 2 (pp. 55, 58): `Folder147DimensionOne` (`IsMD.classification_isolated`, `autFourPoints`, `range_starHom_threeTwo`, `range_starHom_loopTwo`, `Stable.modularDim_eq_one_iff`, `Stable.modularDim_eq_two_iff`); the remark of p. 57 on the subgroups of `𝔖₄`: see the next line |
| 56–57 | subgroups of `𝔖₄`, given « sauf erreur » | R | — | checked, p. 57 on the facsimile; **done**: the image in `𝔖₄` cannot be any subgroup, it is never `𝔄₄`: `Folder147ImageS4` (`range_starHom_eq_top`, `range_starHom_ne_alternatingGroup`); the ten other classes of subgroups occur: `Folder147ImagesRealised` (`exists_range_starHom_eq`, `exists_range_starHom_eq_iff`) |
| 58–60 | the strata in dimension 2 | E + M | — | reading only, p. 59 on the facsimile; last line of (74): an automorphism exchanges the two factors, `Folder147Exchange` (`genusOnePair_exchange`) |
| 60–62 | Euler characteristics `χ_!` of the strata and class of `M_{0,4}` | M | arithmetic only | checked; **done** for the arithmetic, `Folder147` (`class_M04`, `augmentation_M04`, `euler_M04`, `class_M11_eq_two_mul_class_M04`), and for the three divisors of p. 60 and their permutation, p. 61, on graphs: `Folder147GenusZero` (`exists_three_divisors`, `exists_relabel_isomorphic`) |
| 62–64 | class of `M_{1,1}` and point count, formula (80) | E + M | — | **done**: `Folder147` (`class_M11`, `class_strata`, `pointCount_M11`) |
| 67 | Prop.: dual graph of the boundary of `M̂_{0,5}` is the quotient of the dodecahedron's 1-skeleton (page heavily uncertain; p. 66 very illegible) | E + R | `SimpleGraph` | checked; clean statement A6, numerics; the proposition is left; the ten divisors and their intersections, stated clearly on p. 65, are proved in the combinatorial version: `Folder147BoundaryM05` (`BoundaryDivisor.existsUnique_cuts`, `BoundaryDivisor.Cuts.meets_iff_eq_or_disjoint`, `pairGraph_iso_petersen`) |
| 68 | transitivity on the 10 divisors and 15 points | E | — | checked; target A6; **done** on the pairs of labels: `Folder147BoundaryM05` (`exists_perm_pair`, `exists_perm_disjoint`) |
| 69–71 | strata of `M̂_{1,2}`; the page gives up the end of (88) | R | — | checked |
| 71–74 | Prop.: in dimension `≥ 2` the boundary is connected (the page writes `g′+g″=0` where `g` is needed) | E + M | — | checked; combinatorial form A7; **done** for the combinatorial version and a graph with one vertex: `Folder147BoundaryConnected` (`BoundaryDivisor.joined`, `BoundaryStratum.joined`); for every MD-graph `G`: `Folder147BoundaryVertices` (`Specialisation.Divisor.joined`, `Specialisation.Stratum.joined`); pp. 73–74 in genus 0, by chains: `Folder147GenusZero` (`exists_chain_specialises`, `exists_common_generisation`); the passage to the strata is left |
| 75–88 | tubular neighbourhoods, multinormal bundles `S_C`, equivariant factorisations | M | — | checked, pp. 86–88 on the facsimile; the functors of graphs of pp. 86–87 are in `Folder147Factorisation` (`generalisationsEquivKept`, `existsUnique_isComp_iff`); the tubular neighbourhoods and `S_C` are left |
| 89–94 | normalisation morphisms of MD-graphs | E | — | checked, on the facsimile; **done**: `Folder147Normalisation` (`Normalisation`, `strict_iff`, `Strict.exists_iso_cut`, `exists_cut_to_cut_iff`, `cut_injective`, `Strict.exists_iso_glue`) |
| 95–100 | Prop.: strict normalisations give isomorphisms of multiplicities; `M_G` contravariant | E + M | — | checked, on the facsimile; **done** for the graphs: `Folder147Normalisation` (`exists_factorisation`, `Strict.stable_iff`, `point_isMD`, `exists_iso_of_generisation_normalisation`); the proposition of p. 100, on the multiplicities, is left |
| 101–104 | operations on graphs, unfinished | R | — | checked; unfinished |
| 105–120 | unfolding of a normal crossings divisor | E + M | — | checked, on the facsimile; **done** for the combinatorics of the branches at a point: `Folder147NormalCrossings` (`Emb`, `restrict_smul`, `flagEquiv`, `card_branches`, `twistEquiv`) and for the axioms of p. 115 in categories in sets (`Unfolding.codim_le`, `Unfolding.existsUnique_comp`); `page106_fails` (the inequality of (151) is to be reversed), `arrows_not_determined` (p. 115); the smooth coverings and the sites are left |
| 121–142 | fundamental groupoids of the pieces, exact sequences | M | — | reading only |
| 143, 149–151 | van Kampen type theorem; the page corrects « topos equivalence » to homotopy equivalence; Cor. 2 (p. 150) and Cor. 4 (p. 151) struck | M | — | checked |
| 145 | `ℤ` acting on the plane `E²` by `(1 1; 0 1)`; the extension of bundles along the line `E¹` does not split (matrix partly overwritten) | E | `LinearMap` | checked, on the facsimile; **done** fibre by fibre: `Folder147Shear` (`shear_trivial`, `not_exists_splitting`); the multiplicities are not defined |
| 154, 176 | description of `Π₁` by the strata | M | `GraphOfGroups` for the one-edge case | checked |
| 161–178 | pieces `𝒱`, redundancies of flags, `K(π,1)` strata | M | — | checked; the pieces are multiplicities, the flags alone are those of pp. 180–189 |
| 180–189 | stratified spaces, flags, first-vertex map; example with 7 strata | M + E | — | checked, on the facsimile; **done** for the global stratifications: `Folder147Stratification` (`Stratification`, `finite_up`, `locallyCompact`, `proj_local_embedding`, `segal`, `first_isCoveringMap`, `coordinate_up`, `tripod_card`); the local stratifications, the sheaf of p. 181 and the comparison with normal crossings (p. 185) are left |

## Folder 146 (132 pages)

| Page | Statement (in our words) | Class | Mathlib / GAP | Status |
|---|---|---|---|---|
| 2 | `S₀𝒯_G` from `S₀𝒯_{G♭}` by change of groups `ℤ^{A⃗} → ℤ^{A}` | M | — | opening read |
| 3–7 | groupoid of a commutative extension and a torsor, `Hom(x,y) = ℰ_{y−x}` | E | `Groupoid` | checked (pp. 3–7); **done**: `Folder146TorsorGroupoid` (`arrowEquiv_comp`, `vertexEquiv`, `pullbackFullyFaithful`, `homEvenEquiv`, `homOddEquiv`); left: the link with the fundamental groupoid (7) |
| 8–10 | Prop.: `G(I)`, extension of `𝔖_I` by `ℤ^I`, by parity of the sign; not split, split over `𝔖_I⁺` | E | — | checked; target C1; **done**: `Folder146Extension` (`nonempty_splitting_iff`: split iff `card I ≤ 2`; `alternatingSplitting`, `not_exists_section_swap`); `G(I)` is defined by its explicit description, the fundamental group is not constructed; p. 8, (17), (18), the mixed group of a groupoid with operators: `Folder146OperatorGroupoid` (`MixedGroup`, `range_loop`, `proj_surjective`) |
| 10–14 | the same for a graph of dimension 0; combinatorial squares | E + M | — | checked (pp. 10–14); the map `ℤ^S → ℤ^I × ℤ` of p. 14 **done**: `Folder146Squares` (`pushSum_origin`) |
| 15–17 | `S₀𝒯_{0,I}` for `card I = 4` | M | — | opening read (p. 15) |
| 19–32 | drawings and paths on the cylinder | R | — | opening read (p. 19) |
| 35 | Lemma 1 (heavily struck): the homotopy avoids `Δ_ℂ` | E | — | checked on the facsimile; **done**: `Folder146Plane` (`segment_avoids`) |
| 37–39 | Lemmas 2 to 4: homotopies avoiding the complexified lines | E | real and imaginary parts | checked (pp. 37, 39), on the facsimile; **done**: `Folder146Plane` (`homotopy_avoids`, `halfCircle_avoids`, `rotation_avoids`) |
| 42–52 | regular `2n`-gon, `V_ℂ ≃ ∏ V_{(ω)}` | E | `Complexification`, `LinearMap` | checked on the facsimile; **done**: `Folder146Plane` (`splitEquiv`, `ker_projBar`, `ker_proj`, `eigenvector_iff`), and for the polygon and its groups `Folder146Polygon` (`card_autGroup`, `quadraticForm_unique`, `existsUnique_reflection`, `card_reflections`, `ker_toQuotient`, `card_big`, `card_range_bigAct`); left: the base points and the paths |
| 53 | (34) the kernel of `D⁺ × μ_m → μ_m^ω` has order 2 | E | `rootsOfUnity` | checked; **done**, with (36), (37) of p. 54: `Folder146Plane` (`card_ker_toMu`, `mem_range_toMu_iff`, `mem_range_toUnits_iff`) |
| 55–61 | counts for `card I = 5` | E | — | opening read (p. 55 is one line) |
| 62 | base points at infinity for a discrete valuation ring | Ét | — | opening read |
| 64, 66 | explicit functions of Belyi type, `z ↦ z²` and homographies | E | `field_simp`, `ring` | checked (pp. 64, 66), many illegible words; (26), (27) **done**: `Folder146Belyi` (`g1_eq`, `g2_eq`, `g1_mem_iff`) |
| 67 | tangential base points | M | — | reading only |
| 70, 70–73 | tables of exponents; regular subgroups | E | — | **done**: `Folder146`, `Folder146Regular` |
| 80 | Lemme 1: presentation of a group extension by relations (1), (2), (3); no proof on the page | E | `PresentedGroup`, `GroupExtension` | checked; target B1; **done**: `Folder146Presentation` (`ExtensionData.isPresentation`, `ExtensionData.mulEquiv`; `ExtensionData.ofCentral` for the NB, in the form of the displayed relation (2′)) |
| 81–86 | groupoid version (p. 81 struck by a diagonal) | E | `FreeGroupoid` | checked (p. 81), reading only for the rest; hard |
| 88–91 | `π`-fibrations of groupoids; the fundamental groupoids of a torsor | E | `Groupoid`, `FundamentalGroupoid` | checked on the facsimile; **done**: `Folder146PiFibration` (`PiFibration.exact`, `PiFibration.induced`), for the strict case, and `Folder146FundamentalGroupoid` (`PiFibration.ofExact`, `IsTorsor.exact`, `fundamentalFibration`, `pathAction`, `inducedAction`); left: the local systems of groups of the margins |
| 91–98 | conditions on `μ`-actions, unfinished comparison of extensions | E + R | — | checked on the facsimile; pp. 91, 95–98 **done** in part: `Folder146OperatorQuotient` (`pathStructure`, `smash_eq_iff`, `orbitFibration`, `quotientFibration`, `torsorFibration`, `exact_ker`); left: the comparison with `Π₁(P/μ)`; pp. 93, 94 **done** in part: `Folder146OperatorGroupoid` (`homEquiv`, `commute_loop`, `existsUnique_smul`, `mixedEquiv`: (17) of p. 94 on the objects, with a base point) |
| 99–111 | `S₀𝒯_G` for vertices of genus 0 and order ≤ 4 as a twisted product | M | — | opening read (p. 99), checked (p. 111) |
| 115–116 | groupoid generated by `u_{a,ξ}` with commuting squares and commuting twists | E | `FreeGroupoid`, quotient | checked; **done**: `Folder146Squares` (`loops_comm`, `isEquivalence_toTorsor`), for a finite set of edges; the paths `u(t)` are not treated |
| 126 | table of MD-graphs by type, with specialisations | E | A4, A5 | opening read |
| 127–128 | weighted graphs; `δ(G) + c(G) = 3g − 3 + ν` | E | — | checked; target A2; **done**: `Folder147StableGraphs` (`WeightedGraph`, `Stable`, `modularDim_eq`) |
| 130, 132 | cutting and regluing edges; unfinished | R | — | opening read (p. 130) |

## Folder 148 (71 pages)

| Page | Statement (in our words) | Class | Mathlib / GAP | Status |
|---|---|---|---|---|
| 1–2 | groups `SRT(X)`, extensions with toric boundary structure (p. 2: torsor passage illegible) | E + M | — | checked, on the facsimile; **done** for the subgroups given by a marking, `SRT(X)` being a datum: `Folder148Extensions` (`marked_mul`, `marked_inf`, `marked_mul_eq_iff`, `marked_conj`); the definition of `SRT(X)` is left |
| 3 | multi-marked version | E + M | — | checked, on the facsimile; **done** in the same setting: `Folder148Extensions` (`multimarked_iff`: the product is a subgroup if and only if the orders `n_i` are constant on the orbits; the page does not say it) |
| 4, 6 | square curve: fixed set `{e, η_S}`, cells 1, 2, 1 and 4, 8, 4 | E | `decide` on `ZMod 4 × ZMod 4` | checked; **done**: `Folder148Elliptic` (`square_fixed`, `square_torsion_fixed`, `square_cells`, `square_quotient_cells`); the subdivision is a combinatorial map, not identified with the topological one |
| 8, 10 | hexagonal curve; `₂X ∖ 0` a torsor under `ℤ/3` | E | `ZMod` | checked; **done**: `Folder148Elliptic` (`hexagon_torsor`, `hexagon_fixed_sq`, `middle_bijective`) |
| 12, 14 | cells 4, 12, 8; tetrahedron with its `ℤ/3` | E | — | checked; **done**: `Folder148Elliptic` (`hexagon_fixed`, `hexagon_cells`, `hexagon_quotient_cells`, `tetrahedron_adjacent`, `tetrahedronStabilizer_equiv`), same remark |
| 17 | counts for subdivided tetrahedra | E | — | checked, on the facsimile; **done**: `Folder148Cells` (`tetra_faces`, `tetra_hexagon`, `square_structures`, `frame_orientation`) |
| 19 | `0 → V(J) → 𝔖_I → 𝔖_J → 1`, `ρ³ = σ² = 1`, and a pencilled diagram with `𝒯_{0,4}`, `𝒯_{1,1} ≃ SL₂(ℤ)`, `𝔖̃₃ ≃ SL₂(ℤ/4)/±` (last row partly uncertain) | E + M | Klein kernel: `alternatingGroup`, `Folder140_2Klein` | checked; the first sequence is **done**: `Folder140_2AffinePlane.toThree_surjective`, `mem_ker_toThree`, and `sign_toThree` for `ω_I ≃ ω_J`; the first two rows of the diagram and their square are **partly done** (Folder148FourPoints.lean), with a group `T04 = Aut(Π_{1,1})/Π_{0,4}` and `PGL(2, ℤ)` in place of `𝒯_{0,4}` and `𝒯′_{0,4}`, and with the elements that reverse the orientation: `toPerm_surjective`, `kerToPermEquiv` (the kernel is free on two generators), `toPGL_surjective`, `kerToPGLEquiv`, `square`; `T04` acts faithfully on `Π_{0,4}` by exterior automorphisms, `out_injective`; every automorphism « à lacets » of `Π_{0,4}` comes from `Aut(Π_{1,1})`, so that `T04 ≃ Autext_lac(Π_{0,4})` (`Folder140_3FourPoints.mem_range_act`, `t04Equiv`); for `Autext_lac(Π_{0,4})` itself (Folder140_3FourPointsExtension.lean), the extension of `PGL(2, ℤ)` by the Klein group, `kerToPGL4Equiv`, which splits, `toPGL4_section4` (ours), and the free subgroup, `pure4Equiv`. Not done: the Teichmüller groups, and the last row |
| 25 | maps with vertices of order 1 or 3 ↔ oriented triangulated maps | E + M | — | checked, on the facsimile; **done** for the orders 1 or 3 of a vertex: `Folder148Cells` (`order_three_or_one`); the correspondence of the maps on surfaces is left |
| 26–27 | counts on glued spheres | E | — | checked, on the facsimile; **done** for the numbers of cells: `Folder148Cells` (`torus_quotient`, `trousers_cells`, `glued_cells`, `honeycomb_cells`) |
| 30–32 | nine special structures on five points; 542 and 1620 | E | — | **done**: `Folder148Chart` |
| 33–35 | five points with an automorphism of order `ν`; real structures `card K^σ ∈ {5, 3, 1}` (characteristic 0) | E | `Folder71Hurwitz`, `Matrix` | checked, on the facsimile; **done** for the classification of pp. 33–34: `Folder148FivePoints` (`exists_two_fixed_points`, `five_points_classification`); `antiautomorphism_fixed_point_fails` on a sentence of p. 34; the groups `𝔻₅`, `ℤ/4`, `𝔻₃` of p. 33: `Folder148FivePointGroups` (`automorphisms_five`, `automorphisms_four`, `automorphisms_three`, `five_points_groups`); the real structures of pp. 34–35: `Folder148RealStructures` (`antiaut_involutive`, `card_fixed`, `real_structures`), with a fixed point in `K` as a hypothesis, needed by `antiautomorphism_order_six`; the moduli of the real curves are left |
| 36–38 | `λ = (ξ+η)²/ξη`, `λ ≠ 4`, `μ ↦ ζ²μ` | E | `field_simp` | checked; **done**: `Folder148Elliptic` (`lambda_eq_iff`, `lambda_ne_four_iff`, `mu_roots`, `marked_points`, `mu_change`), `Folder148FivePoints` (`marked_points_sqrt`, `mu_zero_five_points`); the modular multiplicity of p. 38 is left |
| 40 | scheme of flags and arrows of a graph | E | — | checked, on the facsimile; **done** for the condition on the types: `Folder148Cells` (`anabelian_iff`, `anabelian_exception`); the scheme itself is a definition |
| 45, 47 | functor from cut surfaces to weighted graphs (no word « Proposition ») | M | — | checked |
| 48 | surface connected iff graph connected; `g = Σ g_s + h¹` (margin) | E + M | A1 | checked, on the facsimile; **done** for the graphs: `Folder148Operations` (`isolated_iff`, `isolated_type`, `isolated_exists`), with `Folder147StableGraphs` (`Connected.totalGenus_add_card`) for the margin; the surfaces are left |
| 49–55, 58 | graphs with frames, marking operations | E + M | — | checked, on the facsimile; **done** for the graphs with frames and the operations on them: `Folder148`, `Folder148Operations` (`exists_torsor`, `card_antiIso`, `frame_stable_part`, `over_isCirc`, `card_over`, `cap_type`, `cut_glue`); the groupoids of surfaces are left |
| 59–60 | list of the elementary operations 0° to 7° | E + M | — | checked, on the facsimile; **done** in part: `Folder148Operations` (`card_antiIso`, `partial_erasing`); the list of the operations is a definition |
| 61–64 | « petit théorème de dévissage », not stated completely | R | — | checked; not stated completely |
| 66 | weighted trousers ↔ triangles: `(b+c, c+a, a+b)`, even sum and triangle inequalities | E | `omega` | checked (sketch sheet, facsimile read), numerics; **done**: `Folder148Elliptic` (`exists_int_iff`, `existsUnique_nat_iff`, `faces_count`, `bigons_count_fails`); the correspondence with subdivided trousers is left |
| 71 | drawing of a decomposition into trousers | R | — | checked; a drawing |

## Folder 145 (37 pages)

| Page | Statement (in our words) | Class | Mathlib / GAP | Status |
|---|---|---|---|---|
| 1 | the commensurator of `π` in `G` | E | `Subgroup.Commensurable` | checked; **done** for the first definition: `Folder145Commensurator` (`mem_commensurator_iff`, `le_commensurator`); the `H_n` of the page, unfinished, are left |
| 2 | loop automorphisms commuting with `σ₀`, and outer with `ρ`; conditions (1), (2) | E + M | profinite exponents | checked on the facsimile; **done** for endomorphisms of the discrete group: `Folder145Presentation` (`exists_params_iff`, `relOne'_iff`, `relTwo_exponents`, `gamma_unique`, `rel_change_iff`); for the profinite group, `p ∈ ℤ̂*` and automorphisms, as on the page: `Folder145ProfiniteSigma` (`exists_params_iff`, `bijective_of_loops`) |
| 3 | struck | R | — | reading only |
| 4–5 | `ρ, σᵢ` in `Aut(π_{0,3})`; `σ₀σ₁ = int(l₁⁻¹)ρ`, so `𝔖₃` acts only outer | E | `FreeGroup` | checked, numerics; target B7; **done**: `Folder145Automorphisms` (`rho_pow_three`, `s_values`, `rho_conj_s`, `s0_mul_s1`) |
| 6 | `τ`, with `τ² = 1`, commuting with `𝔖₃` up to inner automorphisms | E | `FreeGroup` | checked (first half); **done** for that half: `Folder145Automorphisms` (`t_sq`, `t_conj_rho`, `t_conj_s0`); the normalisation of the second half for the profinite group: `Folder145Commensurator` (`Hat.exists_normalised`, `Hat.normalised_unique`) |
| 7–11 | automorphism from `(p, g)`, examples `p = −1` | E + M | — | checked, pp. 9 and 11 on the facsimile; **done** for endomorphisms of the discrete group: `Folder145OuterCommutation` (`existsUnique_comm_rho`, `comm_sInf_iff`, `rel_conj_iff`, `rel_exponents`, `rel_iff`); that `τ` is the only other discrete solution (pp. 9, 10): `Folder145DiscreteSolutions` (`solutions_iff`, `outer_eq`); for the profinite group and `p ∈ ℤ̂*`: `Folder145Profinite` (`existsUnique_aut`: `u` is always an automorphism, p. 8; `comm_sInf_iff`, `rel_iff`, `inner_iff`); the `p ∈ ℤ̂*` that occur form a closed subgroup that contains `−1`, the image of the group of the pairs `(λ, f)` with (I), (II): `Folder145Exponents` (`exponents`, `neg_one_mem_exponents`, `isClosed_exponents`, `mem_exponents_iff_finite`, `exponents_eq_range`); that every `p` occurs is not proved |
| 12–14 | the maps `εᵢ`, squares, `σ₀ = ε₀ε₁²`; boxed `ε₀ε₁ε_∞ = 1` struck, then « sans doute » `= σ₁` | E | — | checked on the facsimile; target B7; **done**: `Folder145Automorphisms` (`e0_sq`, `s0_eq`, `rho_eq`, `e0_mul_e1_mul_eInf`), and the remark of the margin of p. 13 on the relations between the expressions of `ρ` (`rho_eq_notMem_normalClosure`, ours), with the `εᵢ` that end p. 12 |
| 15 | geometric model of `Π_{0,3}` | M | — | opening read |
| 17–19 | relations (4), (5), (6) do not present `ℰ⁺` (margin of p. 17); with `ρσ₀ρ⁻¹ = σ₁`, etc. they do, and `ℰ⁺` has the generators `σ₀, ρ` with `σ₀² = ρ³ = 1` (margin of p. 19) | E | — | checked on the facsimile; **done**: `Folder145Presentation` (`relations_not_enough`, `existsUnique_hom_two`, `existsUnique_hom`, `rel_four`, `e_mul`, `existsUnique_hom_perm`) |
| 20–21 | relations (10), (13) of the lifts (exponents uncertain) | R | — | opening read |
| 22 | `ℰ_τ` generated by three involutions; kernel of the sign is `π` | E | — | checked; target B6 |
| 24 | composition of `(p, gᵢ)` | E | — | checked on the facsimile; **done** for `p = ±1`: `Folder145Rectifiers` (`Rectified.pow_mul`, `Rectified.cocycle`) |
| 26–28 | the extension by `𝔖₃ × ℤ/2`; fixed points and lifts of `τσ₁` | E + M | — | checked (pp. 26–28); **done** in part: `Folder145SemidirectProduct` (`existsUnique_hom_sigmaTilde`, `tau_rel`, `klein_lift`), and pp. 20, 26, 28 on the fixed points: `Folder145FixedPoints` (`stab_P`, `connectedComponentIn_real`, `isConnected_circle`); left: the topological part |
| 30 | presentation by `ρ, σ₀, τ₀`; `≃ PGL₂(ℤ)` | E | — | checked; target B5 |
| 31, 33 | composition law, not explicit in closed form | R | — | checked (p. 33); (9), (10) of p. 33 **done** for `p = ±1`: `Folder145Rectifiers` (`Rectified.incl_mul`, `Rectified.conj_incl`) |
| 32 | parameters `(p, σ, g₀, g₁, g_∞)` and conditions (2), (3) | E | — | checked; the group law (8) and (4)–(7) **done** for `p = ±1`: `Folder145Rectifiers` (`Rectified`, `Rectified.mul_g`, `Rectified.incl_mul_incl`, `Rectified.ker_toAut_iff`) |
| 34–35 | lifts of the elements of `Γ` and their parameters | E | — | **done**: `Folder145`; p. 35, (13) for `p = ±1`, `Folder145Rectifiers` (`rel13_iff`; the order of the factors of (13) on the page is opposite to that of (2)) |
| 36 | the 2-Sylow does not lift while centralising `L₀` | E | `FreeGroup.centralizer_of` | checked on the facsimile; **done** for the discrete group: `Folder145Automorphisms` (`lift_sq`, `lift_sq_ne_one`); (15)–(17), `Folder145Rectifiers` (`Rectified.conj_g`, `Rectified.commute_iff`) |
| 37 | formula (18) | R | — | checked |

## Folder 144 (182 pages)

| Page | Statement (in our words) | Class | Mathlib / GAP | Status |
|---|---|---|---|---|
| 12 | diagram of `M_{g,ν}` over `ℚ` | Ét | — | checked |
| 14–27 | points, Galois action, discretifications (« D-structures ») | Ét + E | — | checked, pp. 15, 19, 23, 24, 26, 27 on the facsimile; **done** for the formal part: `Folder144Discretifications` (`exists_unique_transport`, `contracted_iff`, `map_conjAut_eq`, `torsor_automorphisms`, `kerEquiv`, `sectionsEquiv`, `page27`: condition b) follows from a)); the fundamental groups, the discretifications and the conjectures of pp. 17, 24, 27 are left |
| 29–30 | formulary of `GL₂(ℤ)`: `ρ³ = σ² = −1` | E | `Matrix`, `decide` | checked, on the facsimile; **done**: `Folder144Formulary` (`rho_relations` to `closure_lam`; `eps_eq_sig_same_index_fails`, `Gam_infty_sigma_fails`); p. 30, `SL(2, ℤ)` as an amalgam of `ℤ/6` and `ℤ/4`: `Folder144Amalgam` (`amalgSL`) |
| 31 | `SL₂(ℤ)~` on `(ρ̃, σ̃)` and on two braid generators; `GL₂(ℤ)~` (one exponent doubtful) | E | `Folder83Braids` | checked, on the facsimile; **done**: `Folder144Universal` (`equivBraid`, `ker_slProj`, `ker_glProj`, `conj_kGL`, `equivGLEps`, `equivGLR`, `formulary`, `formulary_prod`) |
| 32 | action on `⟨ũ, ṽ⟩` (one formula ambiguous) | E | `FreeGroup` | checked, on the facsimile; **done**: `Folder144Lifts` (`bijOn_lifts_tau'`, `bijOn_lifts_tau`, `rhoF_apply` to `epsF₁_apply`, `actF`); the ambiguous formula is read as a conjugation |
| 33 | formulary 1981, profinite | E + M | — | checked, on the facsimile; **done** for the matrices over `ℤ`: `Folder144Formulary`, and `Folder144PeriodPairs` (`page33_tau_fails`: the signs of the matrices written for `τ₀`, `τ₁`); the profinite completions are left |
| 34 | `[ℓ₀, ℓ₁] = (σ_∞(ρ)ρ⁻¹)³` | E | — | checked, on the facsimile; **done**: `Folder144Formulary` (`page34`, `page34_iff`, `commutator_central`) |
| 35–39 | presentations of the braid group on four pairs; the « équation abracadabrante » alone is not enough | E | mostly **done** in `Folder83Braids` | checked, p. 37 on the facsimile; **done** for the « équation abracadabrante »: `Folder144Complements` (`abracadabra_iff`, `boxed_implies`, `abracadabra_not_sufficient`) |
| 41–46 | `P𝒟`, `M_{1,1}`, fundamental domain | E + M | `ModularGroup` | checked, on the facsimile; **done** for the half plane: `Folder144PeriodPairs` (`act_mem`, `act_conj_mem`, `bracketEquiv`, `act_bracket`, `exists_fixed_iff`, `page42_root`, `page42_root_fails`, `page44_rho`, `page46`); the multiplicities `M_{1,1}`, `PM_{1,1}` are left |
| 51–61 | retrospective on maps; triangulated weighted maps ↔ coverings of `ℙ¹` | E + M | — | checked, pp. 53, 54, 57–60 on the facsimile; **done** for the sets with operators: `Folder144Maps` (`involutionsEquiv`, `positive_isEquivalence`, `page60_18`, `page53_8`, `ten_frames`, `nine_frames`, `card_vertex`, `page53_fails`); the equivalences with the categories of maps on surfaces are left |
| 58 | `𝔊₂ ≃ π̃_{0,3}/⟨ρ₁²⟩` | E | `PresentedGroup`, `TriangleGroup` | checked; **done** for the presented groups: `Folder144Cartographic` (`cartoEquivT`, `cartoEquivO`) |
| 67–72 | passage to the quotient by conjugation; homomorphisms (41), (42) | E + M | — | checked, on the facsimile; **done** for the groups given by generators and relations: `Folder144Signature` (`sigIncl_range`, `sigPar_surjective`, `cyclotomic`, `caseI` to `caseIII`, `page72_41` to `page72_44`); the identification with the fundamental groups with signature, (33), (35)–(39), is left |
| 73–76 | obstruction to a weighting, class in `H¹(X, ℤ/3)`; (many illegible words) | M | holonomy version elementary | checked (p. 76) |
| 77–82 | polygons, groups `𝔻_P`, `Π_P` | E + M | `DihedralGroup` | checked, on the facsimile; **done**: `Folder144Polygon` (`polAutEquiv`, `exact46`, `prod_rhoPol`, `equiv60`, `page82_72` to `page83_81`, `equivDT`, `amalg87`); the isotopy groups of the polygons are left |
| 84, 90 | `Π_n^𝔻 ≃ Π_{0,3}/⟨ρ₁², ρ_∞ⁿ⟩ ≃ ℤ/n ∗ ℤ/2` | E + M | `TriangleGroup`, `Monoid.Coprod` | checked, p. 84 on the facsimile; **done** for the groups given by generators and relations: `Folder144Cartographic` (`page84_tau`, `page84_rho`, `equiv98`, `equiv99`) |
| 86, 91 | the map `zⁿ` and image of a path | E + M | — | checked, on the facsimile; **done**: `Folder144CyclotomicMap` (`gMap_eq_iff`, `gMap_bijOn`, `gN_eq_iff`, `gMap_eq_moebius_fails` on p. 64) and `Folder144Maps` (`page91`); the images of the paths in the fundamental groups are left |
| 95–98 | `𝔻_{2n} → 𝔻_n` splits iff `n` is odd | E | `DihedralGroup` | checked, numerics (n = 2 to 9); target C3; **done**: `Folder144Dihedral` (`nonempty_dihedral_splitting_iff`, `card_dihedral_splitting`), on Mathlib's dihedral groups |
| 100 | stops | R | — | checked |
| 102–114 | tables of matrices and of images in `ℤ/4` | E + R | — | checked, on the facsimile; **done**: `Folder144DoubleCover` (`page102_roots`, `coverEquiv`, `page106_surjective`, `page108_1`, `page108_2`, `page110_ker`, `page112`, `page112_fails`, `page114`, `page114_first_fails`), for the discrete groups in place of the profinite ones |
| 125–139 | diagrams of multiplicities, indices, cubes | R + E | — | checked, pp. 125, 130, 133 on the facsimile; **done** for the orders: `Folder144Sketches` (`page125`, `card133Plus`, `card133`); the diagrams of subgroups are left |
| 130 | `ρ̃³ = ω̃₀`, `σ̃² = ω̃₀⁻¹`, `[ũ, ṽ] = l₀⁻¹` | E | — | checked, on the facsimile; **done**: `Folder144Lifts`, `Folder144Complements` (`gamF_commutator`, `gamF_one_mul_two`), `Folder144Universal` (`equivGLR`), and for the two presentations of the whole group `Folder144PuncturedTorus` (`equivAut`, `page130_signs`, `first_presentation_fails`, `second_presentation_fails`): their signs do not agree with the first lines of the page (the leaf bears the number 131 in pencil) |
| 141–145 | cylinder and its extended special Teichmüller group | M | — | checked; (28)–(31) are in the next line |
| 146–149 | action of `(a, …)` on the cylinder (32), (33); identity on the boundary iff `a ∈ ℤ` (part struck) | E | `AddCircle` | checked; **done**, with (28)–(31) of pp. 143–146: `Folder144Cylinder` (`cover_smul`, `strip_faithful`, `finite_order_iff`, `exact31`, `twist_boundary_iff`); the invariant of p. 149 for the twists only (`boundary_invariant`) |
| 153 | is `𝒯_{1,2}` an amalgam `GL₂(ℤ) ∗_{D_∞} GL₂(ℤ)`? | R | — | checked (a question) |
| 155, 159, 165 | drawings with relations | R + E | — | checked, pp. 159, 165 on the facsimile; **done** for the relations: `Folder144Sketches` (`page159`, `page165`); the drawings are left |
| 157 | presentations of `SL₂(ℤ)` (two) and of `GL₂(ℤ)` (three); exponents overwritten | E | `s03EquivPSL` | checked, on the facsimile; **done**: `Folder144Universal` (`pres157SL`, `pres157SLeps`, `pres157GL`, `pres157GLr`, `pres157GLeps`) |
| 172 | composition of pairs (automorphism, path) | E | — | checked; **done**: `Folder144PointedExtension` (`extEquiv`, `Loop.exact`, `Loop.splitEquiv`); foot of p. 172 and p. 173: `Folder144CentralLifts` (`commutator_lifts`, `conj_lift_sigma_six`, `u_eps`) |
| 174 | `ρ̃ ↦ ρ₀·z(−2)`, `σ̃ ↦ σ₀·z(3)`, `l ↦ z(12)` | E | — | checked; **done**: `Folder144CentralLifts` (`lift_relations`) and `Folder144Universal` (`toGExt`, `toGExt_om`; `toGExt_injective`, not on the page) |
| 176 | profinite automorphisms `ũ` and multipliers | M | — | checked; **done** for the boxed condition, over a commutative ring: `Folder144CentralLifts` (`u_eps_eq_iff`) |
| 179 | towers of the groups `𝒯^{!+}_{g,ν}`, with kernels `Π_{g,ν−1}`; for `(0, 4)` the page has `SL(2, ℤ)/±1` and its subgroup `Π_{0,3}` | M | — | checked; for `T04` in place of the Teichmüller group of type `(0, 4)`, orientation included: the subgroup that fixes the classes of the four loops is free on two generators (`Folder148FourPoints.kerToPermEquiv`), and that which fixes one of them is `PGL(2, ℤ)` (`Folder140_3FourPoints.stabEquiv`), its part that respects the orientation being `PSL(2, ℤ)` (`stabPlusEquiv`); the meaning of the sign `!` is not settled; the towers not formalised |
| 181–182 | `g = Σ gᵢ + μ + 1 − s`; `μ(Σ) = 3(g − 1) + ν − μ` | E | A1 | checked; **done** for the dual graph: `Folder147StableGraphs` (`Connected.totalGenus_add_card`, `modularDim_eq`) |

## Folder 143 (32 pages)

| Page | Statement (in our words) | Class | Mathlib / GAP | Status |
|---|---|---|---|---|
| 1–8 | absolute automorphisms of a `ℚ̄`-scheme, `1 → π₁ → Σ → 𝒢 → 1`, germs of splittings; Scholie (3–4) | Ét | — | checked (pp. 3–4), opening read (pp. 1, 2, 5, 8) |
| 10–13 | system attached to `(𝔛, D, J)`; programme | Ét | — | opening read (pp. 10, 11, 12) |
| 14, 16–18 | extensions `𝓔` with a `𝓔`-set where `π` is free ↔ connected groupoids with action | E | `ActionCategory` | checked; target C7; **done**: `Folder143Extensions` (`isCovering_proj`, `act_mul`, `betaEquiv`: `α` on the objects and `β(α(𝓔)) ≃ 𝓔`); `Folder143Equivalence` (`alpha_beta`, `toG_surjective`: `β` on the objects and `α ∘ β`); the morphisms of the two categories, which the page does not describe, and the equivalence: `Folder143Categories` (`isEquivalence_alpha`, `alphaBeta`, `betaAlpha`) |
| 20–21 | the action groupoid as a `T`-groupoid (part struck) | E | `ActionCategory` | checked; **done**: `Folder143ActionGroupoid` (`ActGroupoid`, `nonempty_hom_iff`, `endEquiv`, `act_mul`); `Folder143Operators` (`Identification.conj`, `toEnd_comp`, `act_toEnd`): the identification of the stabilisers with `T`, given `Φ` and `χ` |
| 22–23 | groupoids `⟨𝒯, π⟩` and faithful functors to `π` (partly illegible) | E | `ActionCategory` | checked; **done**: `Folder143ActionGroupoid` (`toPi`, and p. 24 below) |
| 24–26 | pseudo-partition condition, `Λ ≃ ⟨𝒯, π⟩`; pp. 25–26 abandoned | E + R | — | checked (p. 24), opening read (p. 26); p. 24 **done**: `Folder143ActionGroupoid` (`isPartition_toPi`, `IsPartition.faithful`, `IsPartition.toActGroupoid_spec`); with the action of `𝓔` on `Λ`: `Folder143Operators` (`Operators.toActGroupoid_spec`, `conj_eq_of_comm`), if `π ⊂ 𝓔` acts on the objects as the partition says |
| 28–30 | modular topoi, `π₁(N_{g,ν})` | Ét | `OpenProblems/ModuliGalois` | opening read (pp. 28, 30) |
| 31 | question: is `Autext(𝒯_{g,ν})` trivial? | R | `OpenProblems/ModuliGalois` | checked (one line) |
| 32 | Birman diagram; extension with centreless kernel as a pull-back of `Aut π → Out π` | E + M | `GroupExtension` | checked; group part **done**: `Folder143Extension` (`toFibreProduct_bijective`, `conjNormal_injective_iff`, `conjNormal_surjective_iff`), statements of ours: the page has only the diagram |

## Folder 142 (121 pages)

| Page | Statement (in our words) | Class | Mathlib / GAP | Status |
|---|---|---|---|---|
| 3–8 | Prop. 1, 2, Cor. 1 to 3, Scholie: finite étale maps up to isotopy, Teichmüller torsors | M | — | checked |
| 9–11 | category with profinite automorphism groups and its completion | E + M | `ProfiniteGrp` | checked, pp. 9, 10 on the facsimile; (14), (15) **done** in part: `Folder142Profinite` (`isOpen_arrowImage_iff`, `continuous_middle`, `continuous_comp`), for compact Hausdorff groups, a closed stabiliser and a finite index; left: the completion of p. 11 |
| 12–20 | compactified isotopy category, inclusions and hole filling | M | — | opening read (pp. 12, 14, 17) |
| 23–24 | groupoid `I_J` and its automorphisms | E + M | `FreeGroupoid` | checked on the facsimile; the relations and the twisting equations **done**: `Folder142Equations` (`edge_relation_iff`, `triangle_relation_iff`, `p24_equations`); the values of p. 23 agree with `l₀l₁l_∞ = 1`, not with the relation `l_∞l₁l₀ = 1` of the page (`p23_fails`, `p23_other_order`); the groupoid of the surface is left |
| 25, 30, 34 | equations (13)–(14), (38)–(39), (56) | E | any group with `σ² = ρ³ = 1` | checked, on the facsimile; **done**: `Folder142Equations` (`isSol_twist_iff`, `isSol_rho_iff`, `isSol_coboundary`, `isSol_of_commute`) |
| 26–29 | (26), (27): `α̃ ρ⁻¹(α̃) ρ⁻²(α̃) = 1` | E | — | checked on the facsimile; **done**: `Folder142Equations` (`alpha_eq`, `beta_mul_sigma`, `isSol_alpha_iff`, `loop_image`, `isSol_reflect`, `spoke_relation_iff`) |
| 31–32 | groupoids free on graphs | E | `FreeGroupoid` | checked on the facsimile |
| 35–36 | (60), (63), equivalent to (56) (exponents overwritten; margins very uncertain) | E | — | checked on the facsimile, where the exponent of the second `ρ` is struck; **done**: `Folder142Equations` (`equation_iff`, `equation_conj`, `equation_translate`) |
| 43 | conformal sphere with three points | M | — | checked on the facsimile; needs uniformisation |
| 53–59 | frames, isomorphisms `ψ_r`, change of frame (38), (39) | E | `Groupoid` | checked on the facsimile; **done** for the group: `Folder142Equations` (`p54_formulas`, `p54_reflections`, `frame_bijective`, `frame_rho`, `frame_sigma`); the isomorphisms `ψ_r` of groupoids are left |
| 66–69 | Galois action on `Π̂₁` | Ét | — | checked, pp. 68, 69 on the facsimile; (8), (9) are in `Folder142Cocycles` |
| 70–77 | cocycle rules (10), (11), (18) (an apostrophe of (11) uncertain; paragraphs struck on 71 and 75) | E | `Groupoid` | checked; target C4; **done**: `Folder142Cocycles` (`g_comp`, `f_comp`, `g_sequence`, `gT_mul`, `gT_comp`, `g_mul`, `f_mul`), for any group acting on a groupoid and fixing its objects; pp. 69–70 and 74–76, `Folder142Generators` (`eq_of_g_eq`, `generated_star`, `eq_of_gT_eq`): that the arrows of the covering generate, a topological statement, is a hypothesis |
| 78–82 | change of cocycle, torsor; a point is determined by its class | Ét + E | — | checked; **done** for the algebraic part: `Folder142Cocycles` (`f_comp_right`, `g_comp_left`), `Folder142Classes` (`fClass_eq`, `gClass_eq_fClass`, `fClassAb`, `fClass_tfae`); left: a rational point is determined by its class (Mordell–Weil) |
| 82–89 | functoriality, reduction to `U_{0,3}` | Ét | — | checked; (40) of p. 83 **done**: `Folder142Classes` (`functor_f`, `functor_g`); pp. 87–89, `Folder142Conditions` (`action_eq_of_faithful`; `exists_pow_lift`, ours, on the powers `Θⁿ` of p. 89) |
| 90–92 | lemma on lifting actions along a functor injective on `π₁` | E | `Groupoid` | checked; target C5; **done**: `Folder142Covering` (`isCovering_proj`, `toCover_comp_proj`, `isEquivalence_toCover`, `exists_isIso_lift_iff_of_faithful`), `Folder142Lifting` (`exists_isIso_lift_iff`, `lift_unique`, `liftEquiv`); « stable » is read as `Θ(Π₀′) = Π₀′`, the fibres of (45) as homotopy fibres; top of p. 90, the passage to the quotient, `Folder142Conditions` (`kernel_stable_iff`, `exists_descent_iff`) |
| 93 | fibre `≃ Π₀/Π₀′`; the lifts correspond to `Transp(Π₀′, Θ(Π₀′))/Π₀′`, (47)–(49) | E | `MulAction` | checked; **done**: `Folder142Covering` (`fibreEquiv`, `exists_lift_iff_mem_transporter`, `exists_isIso_lift_iff_conj`, `transporterEquiv`) |
| 94–95 | conjecture, partly illegible | R | — | checked |
| 96–97 | lifts to a covering that is not connected, (50)–(52) | E | `MulAction` | checked, p. 97 on the facsimile; **done**: `Folder142Orbits` (`exists_compatible_iff_orbit`, `exists_compatible_iff_fibres`, `exists_isIso_lift_iff_fibres`) |
| 98–103 | conditions on the action, loop structure, adjacency | Ét + E | — | checked; (55) and the margin of p. 103 **done**: `Folder142Orbits` (`forall_endpoint_eq_iff`, `iInf_stabilizer`), with one path `ℓ` in place of the subset `T`; on condition 4) of p. 100, two remarks of ours: `Folder142Conditions` (`commute_iff_star`, `comp_eq_of_over`) |
| 105 | counts arrows − vertices + 1 − relations = 2 | E | `FreeGroupoid` | checked; **done** for the first and the last figure: `Folder142FreeGroupoid` (`card_vertex_sphere`, `card_arc_sphere`, `sphereEquiv`); left: the figure with 4 vertices, 6 arrows, 1 relation, and the one with 2 vertices and 3 arrows |
| 107, 111 | octahedral drawing; punctured polygons | R | — | opening read |
| 113–121 | presentations of the groupoid of a map (p. 117 relations struck and renumbered; p. 118 a drawing) | E | `FreeGroupoid` | checked, pp. 113–120 on the facsimile; **done**: `Folder142Presentations` (`Two.isEquivalence_toFull`), `Folder142Eliminations` (`Four.isEquivalence_toFull`, `One.isEquivalence_toTwo`), `Folder142FreeGroupoid` (`Two.isFree`, `One.isFree`, `isFreeGroup_end`); the groupoids are those defined by the presentations, the link with a surface is not treated; `τ₁` (and `τ₀` for `Two`) without fixed flag |

## Folder 138 (131 pages)

| Page | Statement (in our words) | Class | Mathlib / GAP | Status |
|---|---|---|---|---|
| 4–13 | descent data as splittings; `𝒢′ → 𝒢` surjective iff `N` normal | Ét + E | `Subgroup.Normal` | checked, p. 10 on the facsimile; **done** for the groups: `Folder138Descent` (`normalizer_surjective_iff`, `surjective_iff`, `centralizes_of_normal`, `normal_of_center_eq_bot`, `centralizing_exists_iff`); the equivalence of p. 10 needs a trivial centre (`centralizes_not_normal`) |
| 14–17 | maximal abelian covering of the line minus `S` | Ét | — | checked on the facsimile; **done** for the groups: `Folder138Torsors` (`act_mul`, `mem_ker_powerHom`, `powerHom_surjective`, `coordinate_values`, `coordinateField_eq`); left: the covering itself |
| 18–22 | `4(z²−z+1)³ − 27z²(z−1)² = ((z+1)(2z−1)(z−2))²` | E | `ring` | checked; **done**: `Folder138Fermat` (`g_identity`, `gFun_eq_one_iff`, `mem_E_iff`, `adjoin_E_union_R`, `fibre_torsor`, `wedge`); the sketches of pp. 19–22 are left |
| 24–41 | Fermat tower; fibres as torsors | Ét + E | `rootsOfUnity` | checked on the facsimile, except pp. 25–27, 36, 37, 41; **done** in part: `Folder138Tower` (`line_coordinate`, `ratio_mem_fibre_iff`, `piTwo_existsUnique`, `over_alpha_iff`, `cyclic_fixed_iff`, `smul_mem_cone_iff`, `invariant_line`, `over_half_iff`, `rho_sum`, `affine_action`); three formulas do not hold as written: p. 29 (`p29_quotient_fails`; the margin has another version), p. 40 (`p40_fails`), and the answer to the question of p. 35 is no (`p35_not_surjective`); left: the limits and the schemes |
| 43 | genus `(n−1)(n−2)/2`; octahedron; `𝔖₄ ≃ 𝔖₃ ⋉ (ℤ/2)²` | E + M | `SemidirectProduct` | checked; **done** in part: `Folder138Bipyramid` (`perm4_semidirect`), `Folder138Fermat` (`fermat_genus`, the arithmetic); the octahedron is left |
| 45–46 | dihedral tower | E | `DihedralGroup` | checked, p. 46 on the facsimile; **done** for p. 46: `Folder138Belyi` (`dihedral_values`, `dihedral_eq_iff`, `dihedral_pow_eq_iff`) |
| 48–54 | explicit maps preserving the conic (signs written fast; one sign of p. 54 is overwritten, read on the facsimile) | E | `ring` | checked; **done** for pp. 48, 50, 54: `Folder138Fermat` (`cubic_conic`, `critical_iff`, `conic_param`, `cayley`, `conic_square`, `conic_power`, `conic_question`); the diagrams of pp. 52–53 are left |
| 57–61 | Prop. a), b), c), corollaries: functors of groupoids and automorphisms fixing a point (p. 57 takes the product over all points) | E | `Groupoid` | checked; target C6; **done**: `Folder138Groupoids` (`nonempty_functorOver_iff`, `BasePoints.functorOverEquiv`, `BasePoints.exists_isIso_iff`, `exists_isIso_of_perm`, `ObjAut.familyEquiv`); the product of b) is taken over the objects that are not base points |
| 63 | `ρ₂⁺ρ₁⁺ρ₀⁺ = id`; `Sᵢ ≃ E⁺/ρᵢ` | E | `Equiv.Perm`, Tau Ceti `PermutationTriple` | checked; **done**: `Folder138Bipyramid` (`rho_prod`, `quotEquiv`, `quotSymm`) |
| 64–67 | Riemann–Hurwitz numerics and spherical types (p. 66 not transcribed) | E | `Folder88` (`spherique_iff`) | checked, p. 65 on the facsimile (p. 67 is struck); **done**: `Folder138Belyi` (`hurwitz_formula`, `card_two`, `card_three`, `card_ge_four`) |
| 69–74 | oriented surfaces, topological side | M | — | opening read (p. 70) |
| 76 | flags of a map | E | — | checked on the facsimile, a sketch |
| 79–90 | groups `L_ν = ⟨λ₀…λ_ν ∣ λ₀⋯λ_ν = 1⟩`, their loop automorphisms, variant with orders | E + M | `SurfaceGroup.Orientable 0` | checked, pp. 81, 83, 84, 89, 90 on the facsimile; the reversal of p. 84 **done**: `Folder138Torsors` (`partialProd_reversal`, `prod_reversal`, `reversal_reversal`, `reversal_not_involutive`); discrete part medium |
| 82, 84–87 | three questions on the profinite groups | R | — | reading only |
| 92–95 | twisting by a torsor | E | `MulAction` | checked on the facsimile; **done**: `Folder138Torsors` (`twist_smul`, `range_twist_eq`, `twist_eq_iff`) |
| 97–98 | pre-maps and count by automorphisms | E | `MulAction` | checked on the facsimile; **done**: `Folder138Premaps` (`image_cycle`, `bijective_of_premap`, `sum_degrees`, `star_unique`); the rigidity and the count of p. 98 do not hold as written (`p98_rigid_fails`, `p98_count_fails`) |
| 99–102 | `𝒞₀`-pinned coverings in families | Ét | — | opening read (p. 99) |
| 103–104 | explicit functions | E | `ring` | checked on the facsimile; **done**: `Folder138Belyi` (`deg_two_edge`, `deg_two_loop`, `deg_three_loop`, `deg_three_edge`, `deg_three_dual`, `barycentric_curve`) |
| 105–111 | tree of degree 6 (the polynomial is not written out) | R | — | checked on the facsimile; **done**: `Folder138Premaps` (`tree_classification`, `tree_distinct`), `Folder138Belyi` (`tree_derivative`, `cubic_good`, `delta_dvd_P`, `tree_solution`, `delta_roots`); the roots written on p. 110 are not those of `δ` (`p110_root_fails`) |
| 113–119 | census of maps | E | — | **done**: `Folder138` |
| 121–127 | operations on maps (p. 127 stops) | M | — | checked, p. 126 on the facsimile; the computations of p. 126 **done**: `Folder138Belyi` (`involution_iff`, `involution_fixed`, `folding`); the operations themselves are left |
| 125 | Théorème (partly uncertain, proof stops) | M | — | checked |
| 128–131 | holomorphic maps and operations; the claim on « oranges » fails for `n ≥ 2` | R | — | checked, pp. 129, 130 on the facsimile; **done** in part: `Folder138Belyi` (`fixing_two_iff`, `half_line_iff`, `p130_orange_fails`) |

## Folder 132 (31 pages, 1 to 23 manuscript)

| Page | Statement (in our words) | Class | Mathlib / GAP | Status |
|---|---|---|---|---|
| 1–3 | Prop.: `Π₁(X ×_S Y) → ` 2-fibre product is essentially surjective and full for a Serre fibration; kernel | M | — | checked (pp. 1, 3) |
| 2–3 | algebraic model: double cosets and stabilisers | E | `DoubleCoset`, `ActionCategory` | checked (pp. 2, 3); **done**: `Folder132FibreProduct` (`isoClassesEquiv`, `autEquiv`, `ker_stabSnd`, `range_stabSnd`, `fibreIsoClassesEquiv`); the topological comparison of pp. 1–3 is left |
| 5 | 2-category of the models `(𝒟, 𝒞, φ)` | E + M | `SingleObj` | checked on the facsimile; **done** for the models `Cat G`, `⊔ Cat ℤ`: `Folder132Models` (`isoEquiv`, `homEquiv`, `isEmpty_hom`); left: that every object and every `1`-arrow is equivalent to one of these |
| 6 | `π₀(End)` as the outer automorphisms permuting the classes of loops | E | `MulAut.OutAut` | checked; target C2; **done**: `Folder132Teichmuller` (`T`, `T.mem_range_outer_iff`), `Folder132Surfaces` (`outer_injective_peripheral`); the identification of `T` with `π₀(End)` is not proved |
| 7 | `π₁(End) = 0` except for one or two holes | E | `FreeGroup/Centralizer` | checked; target C2; **done** for the group: `Folder132Teichmuller` (`autIdentity_eq`), `Folder132Surfaces` (`autIdentity_peripheral`); not identified with `π₁(End)` |
| 8 | `0 → ℤ^I → TS → T → 𝔖_I → 1`, exact except for the sphere with 1 or 2 holes | E + M | `SurfaceGroup` | checked; target C2; **done** for the algebraic part, with at least one hole: `Folder132Surfaces` (`exact_sequence`, `twist_injective_iff`), `Folder132Teichmuller` (`ker_twist_cylinder`); left: the mapping class groups, the closed surfaces |
| 10–11 | combinatorial categories of surfaces | R | — | opening read (p. 10) |
| 13–15 | pull-back of a topological extension; sequence for `π₀G′` | M + E | — | checked (p. 15), opening read (pp. 13, 14) |
| 16–20 | classification of extensions by `(G̃₀, φ)` | M + E | `GroupExtension` | checked (pp. 16, 17, 19, 20); **done** for groups without topology: `Folder132Extensions` (`swapEquivalence`, `exists_quotient_hom`, `exists_central_lift`; `conj_lift_of_connected`, `lift_unique_of_connected`) |
| 18 | programme (diagram of categories) | R | — | opening read |
| 21 | statement marked « faux » in the margin | R | — | checked |
| 22–23 | base change of the classification (last sentence struck) | M + E | — | checked; **done** for groups without topology: `Folder132Extensions` (`baseChange`, `baseChangeIso`) |

## Folder 67 (100 pages)

| Page | Statement (in our words) | Class | Mathlib / GAP | Status |
|---|---|---|---|---|
| 2–13 | programme | R | — | reading only |
| 15–21 | a letter | R | — | not restated (correspondence) |
| 24–45 | canonical metrics, equivalent forms of hyperbolicity | M | low_dimensional_topology, closed case | opening read (pp. 26, 31) |
| 47–50 | arithmetic side | Ét | — | reading only |
| 52–60 | conformal surgery | M | — | opening read (pp. 53, 57) |
| 61–81 | boundary discs, admissibility | M | — | opening read (p. 65) |
| 65–69 | conjecture and questions on admissible discs | R | — | opening read (p. 65) |
| 83–85 | Klein group on the sphere, its 6 fixed points as an octahedron, `Γ(V) ≃ 𝔖_{I(V)}` | E | `Folder140_2Klein` | checked on the facsimile; **done**: `Folder67Octahedral` (`page85_ac`, `page85_ab`, and `page85_fails` in characteristic 5), `Folder67Klein` (`exists_conj_standard`, `faces`, `octahedron_symmetric`) |
| 90 | modules with a 2-regular involution ↔ triples (p. 91 is a draft) | E | — | **done**: `Folder67` |
| 92 | two classes of `(Π, σ)` for lattices of rank 2 | E | corollary of `Folder67` | checked on the facsimile, with p. 99; **done**: `Folder67Real` (`involution_classification`, `involution_distinct`, `involution_int`, `automorphism_eq`) |
| 93–97 | real structures of an elliptic curve and reflections of the lattice | E + M | `DihedralGroup` | checked on the facsimile; **done** for the lattices: `Folder67Real` (`two_orbits`, `neg_conj_iff`, `invariant_neg`, `square_case`, `hexagon_case`); p. 97 writes `√3` for the invariant `3` of the hexagonal case (`p97_fails`) |
| 98–100 | components of `X(ℝ)` in the two cases | E | `AddCircle` | checked on the facsimile; **done**: `Folder67Real` (`lattice_E`, `lattice_E'`, `real_points_E`, `real_points_E'`, `cohomology_E`, `cohomology_E'`) |

## Folder 159 (33 pages)

| Page | Statement (in our words) | Class | Mathlib / GAP | Status |
|---|---|---|---|---|
| 1–6 | projective bundles with section ↔ extensions `0 → Ω → E → 𝒪 → 0` | M | the ring case elementary | checked, pp. 1–6 on the facsimile; the split case over a ring **done**: `Folder159Riccati` (`quotient_shift`, `shift_shift`, `algebra_action`, `twisted_action`, `projection_equivariant`, `graded_action`) |
| 7–9 | definition of a projective connection | M | — | opening read (p. 7) |
| 10–11 | consequences for curves | M | — | checked, p. 10 on the facsimile; the change of splitting of p. 10 **done**: `Folder159Riccati` (`splitting_change`) |
| 12 | `g(g+1)/2 − (3g−3) = (g−2)(g−3)/2` | E | `ring` | checked on the facsimile; **done**: `Folder159Riccati` (`dimension_identity`) |
| 14–18 | rigidified moduli and de Rham dimensions (p. 15 writes a relative dimension `6g−6` where `3g−3` is expected; p. 18 partly hatched) | M | — | opening read (pp. 14, 15, 17) |
| 19–20 | period map, continued | M | — | reading only |
| 21–22 | no reduction; Zariski-dense monodromy | M | — | opening read |
| 24–33 | Th. p. 25 (characteristic 0): formal rigidity; prolongations form a torsor under `Γ(Ω^{⊗2})`; Prop. p. 33 | M + E | `PowerSeries` | checked on the facsimile; **done** for an affine `X` with a coordinate over a `ℚ`-algebra: `Folder159Riccati` (`rigidity`, `rigidity_unique`, `stabilizer_trivial`, `conn_unique`, `group_lemma`, `quotient_lemma`); left: the sheaves |

## Counts

| Folder | E | E + other | Ét | M | R | lines | done (all or part) | checked (at least one page) | opening read only |
|---|---|---|---|---|---|---|---|---|---|
| 147 | 10 | 10 | 0 | 10 | 3 | 33 | 20 | 30 | 0 |
| 146 | 15 | 2 | 1 | 4 | 2 | 24 | 14 | 15 | 7 |
| 148 | 10 | 7 | 0 | 1 | 2 | 20 | 17 | 19 | 0 |
| 145 | 11 | 3 | 0 | 1 | 4 | 19 | 13 | 15 | 2 |
| 144 | 13 | 11 | 1 | 4 | 2 | 31 | 25 | 31 | 0 |
| 143 | 3 | 2 | 3 | 0 | 1 | 9 | 5 | 7 | 2 |
| 142 | 11 | 4 | 2 | 3 | 2 | 22 | 15 | 20 | 2 |
| 138 | 11 | 4 | 2 | 3 | 3 | 23 | 18 | 19 | 2 |
| 132 | 3 | 5 | 0 | 1 | 3 | 12 | 7 | 10 | 2 |
| 67 | 4 | 1 | 1 | 3 | 3 | 12 | 5 | 4 | 4 |
| 159 | 1 | 1 | 0 | 6 | 0 | 8 | 4 | 4 | 3 |
| total | 92 | 50 | 10 | 36 | 25 | 213 | 143 | 174 | 24 |

Every line is counted in one class. « Done » lines are counted by class too, and appear in « checked » only when their status
says so. The remaining lines were located through the reading only. Lines group what a page or a run of pages states.
