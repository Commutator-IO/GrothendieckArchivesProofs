/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_5Model
public import Mathlib.Topology.AlexandrovDiscrete
import Grothendieck.Attr
import Mathlib.Tactic.FinCases

/-!
# Folder 156-5: compatibility, refinement, the figure intersection, and the axioms C 3–C 8

Chapter V of *Vers une géométrie des formes*, « Algèbre des figures » (14–18 June 1986), checks
the axioms C of the first mouture (folder 156-4, fifth start, `Folder156_4Axioms.lean`) on the
poorest model: the *set figures*, admissible families of parts of a set `L` (`Admissible`,
`SetFig` of `Folder156_5.lean` and `Folder156_5Model.lean`), ordered by sub-figure. This file
treats the statements of pages 7–46 left open there, in the order of the pages; the numbers 5.x
are those of the register `docs/registers/geometrie-des-formes/chapter-5-set-figures.md`. With them
the set model satisfies C 1, C 2, C 3, C 5, C 6 (a), (b), (c), C 7₀, C 8 (0) and C 8 of the fifth
start (`setFig_axioms`); C 4 fails (`not_C4`, `Folder156_5.lean`).

## Main results

* 5.3, Proposition (pages 7–9, completed page 11): `prop_p7`. For admissible `F`, `G`, the
  conditions a) (`CompatA`), a') (`Compatible`), b) (`CompatB`), c) (`CompatC`) and d)
  (`CompatD`, the « Remarque à prop. p. 7 » of page 11) are equivalent. The page's chain
  a') ⇔ a) ⇒ b) ⇒ c) ⇒ a) is followed step by step; d), stated without proof, is proved by
  a) ⇒ d) ⇒ c), as the reading does.
* 5.4, Corollaires 1–3 (pages 9–10): `cor1_p9`, `cor2_p9`, `cor3_p10`. The page's warning that
  the converse of Corollaire 1 is false: `compatible_strataFam_iff` (`F` and its family of open
  strata `𝔏°` have the same support and partition, and are compatible only if equal) and
  `cor1_p9_converse_false` on `F = {{p}, {p, q}}`.
* C 3 (page 11) in the set model: `setFig_c3`, from the locality of d).
* 5.5, Proposition (pages 19–22): `prop_p19`, the forms a) (`Raff`, the definition), b)
  (`RaffB`) and b') (`RaffB'`) of `F ≪ G` are equivalent, by the page's arguments (a) ⇒ b) of
  page 20, the marginal lemma of page 20 for b) ⇒ b'), page 21 for b') ⇒ a)). The margin of
  page 21, b''): `raff_iff_spec`, `F ≪ G` iff `|F| ⊂ |G|` and the preorder `specLe F` is finer
  than `specLe G`. `≪` is an order (page 22): `raff_refl`, `raff_trans`, `raff_antisymm`.
* 5.6, Proposition (pages 22–23): `prop_p22`. For `F ≪ G`: a) `F` maximal among the
  refinements of `G` (`MaxRaff`), b) `|F| = |G|`, c) every open stratum of `G` is a union of
  open strata of `F` (`StrataUnion`, margin of page 23) are equivalent. a) ⇒ b) as on page 23,
  with the Corollaire of page 23 (`raff_union`: compatible refinements have a refining union)
  applied to `F` and `{{x}}`. `Subd` (`F ≼ G`) is form b). NB of page 26: `nb_p26`.
* 5.7, Proposition (page 25): `prop_p25`, `F ≪ G` iff `F ≤ G' ≼ G` for some `G'`, with the
  page's `G' = F ∐ ∐_{x ∈ |G| ∖ |F|} {{x}}` (`pts`).
* 5.8, Proposition (page 28): `prop_p28`, `F.G` (`interFig`, page 27) is the infimum of `F` and
  `G` for `≪`, of support `|F| ∩ |G|`; `prop_p28_family`, every family has an infimum (`infFig`)
  of support `⋂ |Fᵢ|`; `interFig_eq_inter`, `F.G = F ∩ G` for compatible `F`, `G` (page 28).
* 5.9, Proposition (page 29): `prop_p29`, `F ↦ F.G` respects `≪`, `≼` and `≤`, and
  `F'.G = {C ∈ F.G | C ⊂ |F'|}` for `F' ≤ F`.
* 5.10, Corollaire (page 29), C 6: `cor_p29`. For `F' ≼ F` and `G ≤ F`, `F'.G` is the unique
  subdivision of `G` that is a sub-figure of `F'`, and it is `{A ∈ F' | A ⊂ |G|}` (margin of
  page 29). `setFig_c6a`; also `setFig_c6b`, `setFig_c6c`, which the page does not state.
* C 7 (pages 29–31): `admissible_extend`, `subd_extend`, `setFig_c7₀`. `F' = G' ∪ (F ∖ G)` is a
  figure, subdivides `F` and induces `G'` on `G`.
* C 5 (page 26) and C 8: `disj_iff` (page 15: disjoint figures are those with disjoint supports),
  `setFig_c5`; `setFig_c8₀` (from C 6 (a)); `setFig_c8`, gluing of subdivisions (page 26 says
  « C8 trivial » without stating it; the statement used is C 8 of 156-4, page 86). `≼` is an
  order: `setFig_isOrder`.
* 5.12, Lemme (page 40), for arbitrary topological spaces: `lemma_p40_a` (the set `𝔗`,
  `topSet`, has a least fine element `τ'`, `glueTop`), `lemma_p40_b` (its closed sets are those
  satisfying 1°)–3°), `GlueClosed`), `lemma_p40_c` (the pairs `(B, A_U)` of page 41),
  `lemma_p40_d` (`τ'` is an ultra-topology, `AlexandrovDiscrete`, when `τ` and `τ'₀` are). The
  description of its preorder in (d) is `glue` (`glue_admits`, `le_glue`, `Folder156_5.lean`).
  The proof of (a) is the page's (pages 42–43): a closed set of `τ'` is
  `(X ∩ T) ∪ closure_τ (X ∖ T)`.
* 5.13, Corollaire (page 46): `cor_p46`, in the preorder encoding of `Folder156_5.lean`, for any
  property of preordered parts that depends only on the induced preorder and holds when there
  is a greatest element; the page's step (over `x ∉ J` the fibre has a greatest element) is the
  proof.
  With « faiblement contractile » itself: `cor_p46_weak` (`Folder156_5Weak.lean`).

## Implementation notes

`specLe F x y` (`x` lies in every member containing `y`) is the preorder of a figure on its
support, the specialisation preorder of the ultra-topology of page 36; `downFig S r` is the
figure of a preorder `r` on `S`, and `eq_downFig` says every figure is of this form. Proofs
through these preorders replace the page's computations with members at three places: the
infimum property of `F.G` (page 28, where the page uses the diagram of page 27), c) of the
Proposition of page 29, and b) of C 7 (page 30, form a) on the page).

## Not formalised

* In 5.13, weak contractibility itself: here only the step of the page is proved, for every
  property of the stated kind. Weak contractibility of the ultra-topological spaces, and the
  passage to the ordered quotients `I`, `I'` of page 41, are in `Folder156_5Weak.lean`
  (`cor_p46_weak`).
* The corollaries of pages 44–45 for arbitrary topological spaces (the closure formula; the
  corollary of page 45 is `glue_downClosed_iff` for preorders).

## The two transcriptions

The second transcription (Book V) and ours agree on the statements formalised here, except:
Book V writes `Φ` for `𝔏`; page 7, margin, ours reads an illegible word before « genre d) »,
Book V « pg 11 »; page 8, in b) ⇒ c), ours « `Ψ` fermé dans `Ψ` », Book V « `Φ ∩ Ψ` est
`Ψ`-fermé dans `Ψ` », where the argument needs `𝔏 ∩ Ψ` closed in `𝔏`; page 9, « Corollaire ! »
(ours) against « Corollaire 1 » (Book V); page 11,
« multiplicités ensemblistes », « au sens top. », « Remarque » (ours) against « multistrates
ensemblistes », « au sens fort », « Remords » (Book V); page 19, margin, « et exiger
`|F| ⊂ |G|` » (ours) against « Cela implique `|F| ⊂ |G|` » (Book V); page 22, a) of the
Proposition, `F` « élément maximal » (ours) against « minimal » (Book V), maximal for `≤` being
what the proof uses; page 25, Book V reads « subdivision `G'` de `F` » and `x ∈ |F| ∖ |G|`,
ours `G'` « de `G` » and `x ∈ |G| ∖ |F|`, which the proof needs; page 28, « demi-treillis »
(ours) against « modération » (Book V); page 40, (b) « fermée pour `𝒯'` » (ours) against
« pour `τ` » (Book V); page 46, `φ*` « surjectif » (ours) against « submersif » (Book V).

## Cross-check with Book V

Book V, *Tame topology and finite figures*, working version of 15 December 2026, chapters
`05t_abstract_components` and `06j_l6_status` (AI-produced, no human review), takes form b) of
5.5 as the definition of the set-figure refinement and states that it is an order, as
`prop_p19` and `raff_antisymm` give. No proof here follows Book V.

## References

* A. Grothendieck, Folder 156-5, pp. 7–46 (reading `transcripts/156-5/156-5.modern.tex`)
-/

@[expose] public section


namespace Grothendieck.Folder156_5

/-! ## Preliminaries: the specialisation preorder of a family -/

section Basic

variable {L : Type*}

/-- `specLe F x y`: `x` lies in every member of `F` that contains `y`. For an admissible `F`
and `y ∈ |F|`, this says `x ∈ A_F(y)`, the least member containing `y`: it is the preorder of
`|F|` « définie par `F` » of the margin of page 21 (the specialisation preorder of the
ultra-topology of page 36). -/
def specLe (F : Set (Set L)) (x y : L) : Prop := ∀ A ∈ F, y ∈ A → x ∈ A

theorem specLe_refl (F : Set (Set L)) (x : L) : specLe F x x := fun _ _ h => h

theorem specLe_trans {F : Set (Set L)} {x y z : L} (h1 : specLe F x y) (h2 : specLe F y z) :
    specLe F x z := fun A hA hz => h1 A hA (h2 A hA hz)

theorem isPre_specLe (F : Set (Set L)) : IsPre (specLe F) :=
  ⟨specLe_refl F, fun _ _ _ => specLe_trans⟩

theorem specLe_mono {F G : Set (Set L)} (h : F ⊆ G) {x y : L} (hxy : specLe G x y) :
    specLe F x y := fun A hA => hxy A (h hA)

theorem specLe_iff_of_least {F : Set (Set L)} {A : Set L} {x y : L} (hA : A ∈ F) (hy : y ∈ A)
    (hmin : ∀ B ∈ F, y ∈ B → A ⊆ B) : specLe F x y ↔ x ∈ A :=
  ⟨fun h => h A hA hy, fun hx B hB hyB => hmin B hB hyB hx⟩

theorem mem_stratum_of_least {F : Set (Set L)} {A : Set L} {x : L} (hx : x ∈ A)
    (hmin : ∀ B ∈ F, x ∈ B → A ⊆ B) : x ∈ stratum F A := by
  refine ⟨hx, ?_⟩
  rintro ⟨B, ⟨hB, hBA⟩, hxB⟩
  exact hBA.2 (hmin B hB hxB)

/-- For `z` in the open stratum of `A`, the member `A` is the set of points below `z`. -/
theorem mem_iff_specLe_of_stratum {F : Set (Set L)} (hF : Admissible F) {A : Set L} {z : L}
    (hA : A ∈ F) (hz : z ∈ stratum F A) (x : L) : x ∈ A ↔ specLe F x z :=
  (specLe_iff_of_least hA hz.1 (least_of_mem_stratum hF.alpha hA hz)).symm

theorem specLe_mem_sUnion {F : Set (Set L)} {x y : L} (hxy : specLe F x y) (hy : y ∈ ⋃₀ F) :
    x ∈ ⋃₀ F := by
  obtain ⟨A, hA, hyA⟩ := hy
  exact ⟨A, hA, hxy A hA hyA⟩

theorem empty_not_mem {F : Set (Set L)} (hF : Admissible F) : (∅ : Set L) ∉ F := fun h => by
  obtain ⟨x, hx⟩ := hF.2 ∅ h
  exact hx.1

/-- For a sub-figure `F` of an admissible `G` and `y ∈ |F|`, the preorders of `F` and of `G`
agree below `y`. -/
theorem specLe_subFig_iff {F G : Set (Set L)} (hG : Admissible G) (h : SubFig F G) {x y : L}
    (hy : y ∈ ⋃₀ F) : specLe F x y ↔ specLe G x y := by
  refine ⟨fun hxy B hB hyB => ?_, specLe_mono h.1⟩
  obtain ⟨A, hA, hyA⟩ := hy
  obtain ⟨A₀, hA₀, hyA₀, hmin⟩ := hG.1 y A (h.1 hA) hyA
  exact hmin B hB hyB (hxy A₀ (h.2 A hA A₀ hA₀ (hmin A (h.1 hA) hyA)) hyA₀)

/-- A part `X` of `|F|` is `F`-closed (« `F`-fermé », pages 7–8 and 20) when it is a union of
members of `F`. -/
def IsClosedIn (F : Set (Set L)) (X : Set L) : Prop := ∀ x ∈ X, ∃ C ∈ F, x ∈ C ∧ C ⊆ X

end Basic

/-! ## Compatible figures (pages 7–11): 5.3 and 5.4 -/

section Compat

variable {L : Type*} {F G : Set (Set L)}

/-- Condition a) of the Proposition of page 7: `F ∪ G` is admissible, and `F`, `G` are closed
sub-families of it. -/
@[montpellier "156-5, 7"]
def CompatA (F G : Set (Set L)) : Prop :=
  Admissible (F ∪ G) ∧ SubFig F (F ∪ G) ∧ SubFig G (F ∪ G)

/-- Condition b) of the Proposition of page 7: `F ∩ G` is closed in `F` and in `G`, and
`|F| ∩ |G| = |F ∩ G|`. -/
@[montpellier "156-5, 7"]
def CompatB (F G : Set (Set L)) : Prop :=
  SubFig (F ∩ G) F ∧ SubFig (F ∩ G) G ∧ ⋃₀ F ∩ ⋃₀ G = ⋃₀ (F ∩ G)

/-- Condition c) of the Proposition of page 7: `|F| ∩ |G|` is `F`-closed and `G`-closed, and a
part of it is a member of `F` iff it is a member of `G`. -/
@[montpellier "156-5, 7"]
def CompatC (F G : Set (Set L)) : Prop :=
  IsClosedIn F (⋃₀ F ∩ ⋃₀ G) ∧ IsClosedIn G (⋃₀ F ∩ ⋃₀ G) ∧
    ∀ C ⊆ ⋃₀ F ∩ ⋃₀ G, (C ∈ F ↔ C ∈ G)

/-- Condition d) (« Remarque à prop. p. 7 », page 11): for `A ∈ F`, `B ∈ G`, `A ∩ B` is closed
for `F_A` and for `G_B` (a union of members of `F`, of `G`, contained in it), and the parts of
`A ∩ B` that are members of `F` are those that are members of `G`. -/
@[montpellier "156-5, 11"]
def CompatD (F G : Set (Set L)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ G, IsClosedIn F (A ∩ B) ∧ IsClosedIn G (A ∩ B) ∧
    ∀ C ⊆ A ∩ B, (C ∈ F ↔ C ∈ G)

/-- a') ⇒ a), « évident par les sorites précédents ». -/
theorem compatA_of_compatible (h : Compatible F G) : CompatA F G := by
  obtain ⟨H, hH, hF, hG⟩ := h
  have hU : SubFig (F ∪ G) H :=
    ⟨Set.union_subset hF.1 hG.1, fun A hA B hB hBA =>
      hA.elim (fun hA => Or.inl (hF.2 A hA B hB hBA)) fun hA => Or.inr (hG.2 A hA B hB hBA)⟩
  exact ⟨admissible_of_subFig hH hU,
    ⟨Set.subset_union_left, fun A hA B hB hBA => hF.2 A hA B (hU.1 hB) hBA⟩,
    ⟨Set.subset_union_right, fun A hA B hB hBA => hG.2 A hA B (hU.1 hB) hBA⟩⟩

theorem compatible_of_compatA (h : CompatA F G) : Compatible F G := ⟨F ∪ G, h⟩

/-- a) ⇒ b). For `x ∈ |F| ∩ |G|`, the least member of `F ∪ G` containing `x` lies in `F` and in
`G`. -/
theorem compatB_of_compatA (h : CompatA F G) : CompatB F G := by
  obtain ⟨hU, hF, hG⟩ := h
  refine ⟨⟨Set.inter_subset_left, fun A hA B hB hBA => ⟨hB, hG.2 A hA.2 B (Or.inl hB) hBA⟩⟩,
    ⟨Set.inter_subset_right, fun A hA B hB hBA => ⟨hF.2 A hA.1 B (Or.inr hB) hBA, hB⟩⟩, ?_⟩
  refine Set.Subset.antisymm ?_ fun x ⟨C, hC, hxC⟩ => ⟨⟨C, hC.1, hxC⟩, ⟨C, hC.2, hxC⟩⟩
  rintro x ⟨⟨A, hA, hxA⟩, ⟨B, hB, hxB⟩⟩
  obtain ⟨C, hC, hxC, hmin⟩ := hU.1 x A (Or.inl hA) hxA
  exact ⟨C, ⟨hF.2 A hA C hC (hmin A (Or.inl hA) hxA), hG.2 B hB C hC (hmin B (Or.inr hB) hxB)⟩,
    hxC⟩

/-- b) ⇒ c), as on pages 7–8: a member `C ∈ F` inside `|F ∩ G|` lies under a member of
`F ∩ G` (take a point of its open stratum), hence is in `F ∩ G`, `F ∩ G` being closed in `F`
(the page writes « `Ψ` fermé dans `Ψ` »). -/
theorem compatC_of_compatB (hF : Admissible F) (hG : Admissible G) (h : CompatB F G) :
    CompatC F G := by
  obtain ⟨hF', hG', hT⟩ := h
  have hcl : ∀ x ∈ ⋃₀ F ∩ ⋃₀ G, ∃ C, C ∈ F ∧ C ∈ G ∧ x ∈ C ∧ C ⊆ ⋃₀ F ∩ ⋃₀ G := by
    intro x hx
    rw [hT] at hx
    obtain ⟨C, hC, hxC⟩ := hx
    exact ⟨C, hC.1, hC.2, hxC, fun y hy => ⟨⟨C, hC.1, hy⟩, ⟨C, hC.2, hy⟩⟩⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun C hC => ⟨fun hCF => ?_, fun hCG => ?_⟩⟩
  · obtain ⟨C, hC, -, hxC, hCT⟩ := hcl x hx
    exact ⟨C, hC, hxC, hCT⟩
  · obtain ⟨C, -, hC, hxC, hCT⟩ := hcl x hx
    exact ⟨C, hC, hxC, hCT⟩
  · obtain ⟨z, hz⟩ := hF.2 C hCF
    have hzT := hC hz.1
    rw [hT] at hzT
    obtain ⟨B, hB, hzB⟩ := hzT
    exact (hF'.2 B hB C hCF (least_of_mem_stratum hF.alpha hCF hz B hB.1 hzB)).2
  · obtain ⟨z, hz⟩ := hG.2 C hCG
    have hzT := hC hz.1
    rw [hT] at hzT
    obtain ⟨B, hB, hzB⟩ := hzT
    exact (hG'.2 B hB C hCG (least_of_mem_stratum hG.alpha hCG hz B hB.2 hzB)).1

/-- c) ⇒ a), as on pages 8–9: `F` is closed in `F ∪ G` because a member of `G` inside a member
of `F` lies in `|F| ∩ |G|` (2°); the least member of `F` containing `x` is the least member of
`F ∪ G` containing `x`, because the least member of `G` containing `x` lies in the closed part
`|F| ∩ |G|`, hence in `F` (1°). -/
theorem compatA_of_compatC (hF : Admissible F) (hG : Admissible G) (h : CompatC F G) :
    CompatA F G := by
  obtain ⟨hTF, hTG, hFG⟩ := h
  have hFc : SubFig F (F ∪ G) :=
    ⟨Set.subset_union_left, fun A hA B hB hBA => hB.elim id fun hBG =>
      (hFG B fun y hy => ⟨⟨A, hA, hBA hy⟩, ⟨B, hBG, hy⟩⟩).2 hBG⟩
  have hGc : SubFig G (F ∪ G) :=
    ⟨Set.subset_union_right, fun A hA B hB hBA => hB.elim (fun hBF =>
      (hFG B fun y hy => ⟨⟨B, hBF, hy⟩, ⟨A, hA, hBA hy⟩⟩).1 hBF) id⟩
  have keyF : ∀ x, ∀ A ∈ F, x ∈ A → ∃ A₀ ∈ F ∪ G, x ∈ A₀ ∧ ∀ B ∈ F ∪ G, x ∈ B → A₀ ⊆ B := by
    intro x A hA hxA
    obtain ⟨A₀, hA₀, hxA₀, hmin⟩ := hF.1 x A hA hxA
    refine ⟨A₀, Or.inl hA₀, hxA₀, fun B hB hxB => hB.elim (fun h => hmin B h hxB) fun hBG => ?_⟩
    obtain ⟨B₀, hB₀, hxB₀, hminB⟩ := hG.1 x B hBG hxB
    obtain ⟨C, hC, hxC, hCT⟩ := hTG x ⟨⟨A, hA, hxA⟩, ⟨B, hBG, hxB⟩⟩
    have hB₀F : B₀ ∈ F := (hFG B₀ ((hminB C hC hxC).trans hCT)).2 hB₀
    exact (hmin B₀ hB₀F hxB₀).trans (hminB B hBG hxB)
  have keyG : ∀ x, ∀ A ∈ G, x ∈ A → ∃ A₀ ∈ F ∪ G, x ∈ A₀ ∧ ∀ B ∈ F ∪ G, x ∈ B → A₀ ⊆ B := by
    intro x A hA hxA
    obtain ⟨A₀, hA₀, hxA₀, hmin⟩ := hG.1 x A hA hxA
    refine ⟨A₀, Or.inr hA₀, hxA₀, fun B hB hxB => hB.elim (fun hBF => ?_) fun h => hmin B h hxB⟩
    obtain ⟨B₀, hB₀, hxB₀, hminB⟩ := hF.1 x B hBF hxB
    obtain ⟨C, hC, hxC, hCT⟩ := hTF x ⟨⟨B, hBF, hxB⟩, ⟨A, hA, hxA⟩⟩
    have hB₀G : B₀ ∈ G := (hFG B₀ ((hminB C hC hxC).trans hCT)).1 hB₀
    exact (hmin B₀ hB₀G hxB₀).trans (hminB B hBF hxB)
  refine ⟨⟨fun x A hA hxA => hA.elim (keyF x A · hxA) (keyG x A · hxA), fun A hA => ?_⟩,
    hFc, hGc⟩
  rcases hA with hA | hA
  · rw [← stratum_subFig hFc hA]
    exact hF.2 A hA
  · rw [← stratum_subFig hGc hA]
    exact hG.2 A hA

/-- a) ⇒ d), read in `F ∪ G`. -/
theorem compatD_of_compatA (h : CompatA F G) : CompatD F G := by
  obtain ⟨hU, hF, hG⟩ := h
  intro A hA B hB
  have hcl : ∀ x ∈ A ∩ B, ∃ C, C ∈ F ∧ C ∈ G ∧ x ∈ C ∧ C ⊆ A ∩ B := by
    rintro x ⟨hxA, hxB⟩
    obtain ⟨C, hC, hxC, hmin⟩ := hU.1 x A (Or.inl hA) hxA
    exact ⟨C, hF.2 A hA C hC (hmin A (Or.inl hA) hxA), hG.2 B hB C hC (hmin B (Or.inr hB) hxB),
      hxC, Set.subset_inter (hmin A (Or.inl hA) hxA) (hmin B (Or.inr hB) hxB)⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun C hC =>
    ⟨fun hCF => hG.2 B hB C (Or.inl hCF) (hC.trans Set.inter_subset_right),
      fun hCG => hF.2 A hA C (Or.inr hCG) (hC.trans Set.inter_subset_left)⟩⟩
  · obtain ⟨C, hCF, -, hxC, hCAB⟩ := hcl x hx
    exact ⟨C, hCF, hxC, hCAB⟩
  · obtain ⟨C, -, hCG, hxC, hCAB⟩ := hcl x hx
    exact ⟨C, hCG, hxC, hCAB⟩

/-- d) ⇒ c). `|F| ∩ |G|` is the union of the closed `A ∩ B`; for `C ∈ F` inside it, a point `z`
of `C°` lies in some `B ∈ G`, and the closed part `C ∩ B` of `F_C` contains `z`, hence `C`. -/
theorem compatC_of_compatD (hF : Admissible F) (hG : Admissible G) (h : CompatD F G) :
    CompatC F G := by
  refine ⟨?_, ?_, fun C hC => ⟨fun hCF => ?_, fun hCG => ?_⟩⟩
  · rintro x ⟨⟨A, hA, hxA⟩, ⟨B, hB, hxB⟩⟩
    obtain ⟨C, hC, hxC, hCAB⟩ := (h A hA B hB).1 x ⟨hxA, hxB⟩
    exact ⟨C, hC, hxC, fun y hy => ⟨⟨A, hA, (hCAB hy).1⟩, ⟨B, hB, (hCAB hy).2⟩⟩⟩
  · rintro x ⟨⟨A, hA, hxA⟩, ⟨B, hB, hxB⟩⟩
    obtain ⟨C, hC, hxC, hCAB⟩ := (h A hA B hB).2.1 x ⟨hxA, hxB⟩
    exact ⟨C, hC, hxC, fun y hy => ⟨⟨A, hA, (hCAB hy).1⟩, ⟨B, hB, (hCAB hy).2⟩⟩⟩
  · obtain ⟨z, hz⟩ := hF.2 C hCF
    obtain ⟨B, hB, hzB⟩ := (hC hz.1).2
    obtain ⟨D, hD, hzD, hDCB⟩ := (h C hCF B hB).1 z ⟨hz.1, hzB⟩
    have hCD := least_of_mem_stratum hF.alpha hCF hz D hD hzD
    exact ((h C hCF B hB).2.2 C (hCD.trans hDCB)).1 hCF
  · obtain ⟨z, hz⟩ := hG.2 C hCG
    obtain ⟨A, hA, hzA⟩ := (hC hz.1).1
    obtain ⟨D, hD, hzD, hDAC⟩ := (h A hA C hCG).2.1 z ⟨hzA, hz.1⟩
    have hCD := least_of_mem_stratum hG.alpha hCG hz D hD hzD
    exact ((h A hA C hCG).2.2 C (hCD.trans hDAC)).2 hCG

/-- **Proposition** (pages 7–9, completed page 11) (5.3): for admissible `F`, `G`, the
conditions a), a') (`Compatible`), b), c) and d) are equivalent. The page proves
a') ⇔ a) ⇒ b) ⇒ c) ⇒ a); d) is added on page 11 without proof (a) ⇒ d) ⇒ c) here). -/
@[montpellier "156-5, 7–11"]
theorem prop_p7 (hF : Admissible F) (hG : Admissible G) :
    (CompatA F G ↔ Compatible F G) ∧ (CompatA F G ↔ CompatB F G) ∧
      (CompatA F G ↔ CompatC F G) ∧ (CompatA F G ↔ CompatD F G) := by
  have hCA := compatA_of_compatC hF hG
  refine ⟨⟨compatible_of_compatA, compatA_of_compatible⟩,
    ⟨compatB_of_compatA, fun h => hCA (compatC_of_compatB hF hG h)⟩,
    ⟨fun h => compatC_of_compatB hF hG (compatB_of_compatA h), hCA⟩,
    ⟨compatD_of_compatA, fun h => hCA (compatC_of_compatD hF hG h)⟩⟩

theorem compatC_of_compatible (hF : Admissible F) (hG : Admissible G) (h : Compatible F G) :
    CompatC F G :=
  compatC_of_compatB hF hG (compatB_of_compatA (compatA_of_compatible h))

theorem Compatible.symm (h : Compatible F G) : Compatible G F := by
  obtain ⟨H, hH, hF, hG⟩ := h
  exact ⟨H, hH, hG, hF⟩

/-- **Corollaire 1** (page 9) (5.4): for compatible `F`, `G`, the part `|F| ∩ |G|` is saturated
in `|F|` for `R_F` and in `|G|` for `R_G`, and the two equivalence relations agree on it. -/
@[montpellier "156-5, 9"]
theorem cor1_p9 (hF : Admissible F) (hG : Admissible G) (h : Compatible F G) :
    (∀ x ∈ ⋃₀ F ∩ ⋃₀ G, ∀ y, Rel F x y → y ∈ ⋃₀ F ∩ ⋃₀ G) ∧
      (∀ x ∈ ⋃₀ F ∩ ⋃₀ G, ∀ y, Rel G x y → y ∈ ⋃₀ F ∩ ⋃₀ G) ∧
      ∀ x ∈ ⋃₀ F ∩ ⋃₀ G, ∀ y ∈ ⋃₀ F ∩ ⋃₀ G, (Rel F x y ↔ Rel G x y) := by
  obtain ⟨hTF, hTG, -⟩ := compatC_of_compatible hF hG h
  have hA := compatA_of_compatible h
  have hRF := ((prop_p6 hA.1).1 hA.2.1).2.2
  have hRG := ((prop_p6 hA.1).1 hA.2.2).2.2
  refine ⟨fun x hx y ⟨A, hA, hxA, hyA⟩ => ?_, fun x hx y ⟨A, hA, hxA, hyA⟩ => ?_,
    fun x hx y hy => (hRF x hx.1 y hy.1).trans (hRG x hx.2 y hy.2).symm⟩
  · obtain ⟨C, hC, hxC, hCT⟩ := hTF x hx
    exact hCT (least_of_mem_stratum hF.alpha hA hxA C hC hxC hyA.1)
  · obtain ⟨C, hC, hxC, hCT⟩ := hTG x hx
    exact hCT (least_of_mem_stratum hG.alpha hA hxA C hC hxC hyA.1)

/-- **Corollaire 2** (pages 9–10) (5.4): for compatible `F`, `G`, `|F| ⊂ |G|` iff `F ⊂ G`, and
`|F| = |G|` iff `F = G`. Proved from c) rather than through the Scholie of page 7. -/
@[montpellier "156-5, 9–10"]
theorem cor2_p9 (hF : Admissible F) (hG : Admissible G) (h : Compatible F G) :
    (⋃₀ F ⊆ ⋃₀ G ↔ F ⊆ G) ∧ (⋃₀ F = ⋃₀ G ↔ F = G) := by
  have sub : ∀ {F G : Set (Set L)}, Admissible F → Admissible G → Compatible F G →
      ⋃₀ F ⊆ ⋃₀ G → F ⊆ G := fun hF hG h hFG C hC =>
    ((compatC_of_compatible hF hG h).2.2 C fun y hy =>
      ⟨⟨C, hC, hy⟩, hFG ⟨C, hC, hy⟩⟩).1 hC
  refine ⟨⟨sub hF hG h, Set.sUnion_mono⟩, ⟨fun he => ?_, fun he => he ▸ rfl⟩⟩
  exact Set.Subset.antisymm (sub hF hG h he.le) (sub hG hF h.symm he.ge)

/-- **Cor. 3** (page 10) (5.4): for compatible `F`, `G` and closed sub-families `F' ≤ F`,
`G' ≤ G`, `F'` and `G'` are admissible and `F' ∪ G'` is a closed sub-family of `F ∪ G`. -/
@[montpellier "156-5, 10"]
theorem cor3_p10 (hF : Admissible F) (hG : Admissible G) (h : Compatible F G)
    {F' G' : Set (Set L)} (hF' : SubFig F' F) (hG' : SubFig G' G) :
    Admissible F' ∧ Admissible G' ∧ SubFig (F' ∪ G') (F ∪ G) := by
  obtain ⟨-, hFc, hGc⟩ := compatA_of_compatible h
  refine ⟨admissible_of_subFig hF hF', admissible_of_subFig hG hG',
    Set.union_subset_union hF'.1 hG'.1, fun A hA B hB hBA => ?_⟩
  rcases hA with hA | hA
  · exact Or.inl (hF'.2 A hA B (hFc.2 A (hF'.1 hA) B hB hBA) hBA)
  · exact Or.inr (hG'.2 A hA B (hGc.2 A (hG'.1 hA) B hB hBA) hBA)

/-! ### The converse of Corollaire 1 is false (page 9) -/

/-- The family `𝔏°` of the open strata of `F` (page 9). -/
def strataFam (F : Set (Set L)) : Set (Set L) := {S | ∃ A ∈ F, S = stratum F A}

theorem eq_of_mem_stratum (hF : Admissible F) {A B : Set L} (hA : A ∈ F) (hB : B ∈ F) {x : L}
    (hxA : x ∈ stratum F A) (hxB : x ∈ stratum F B) : A = B :=
  (prop1_two_three hF.alpha hF.beta).1.2 x A hA B hB hxA hxB

theorem stratum_strataFam (hF : Admissible F) {A : Set L} (hA : A ∈ F) :
    stratum (strataFam F) (stratum F A) = stratum F A := by
  refine Set.Subset.antisymm Set.sdiff_subset fun x hx => ⟨hx, ?_⟩
  rintro ⟨S, ⟨⟨A', hA', rfl⟩, hS⟩, hxS⟩
  exact hS.ne (eq_of_mem_stratum hF hA' hA hxS hx ▸ rfl)

theorem admissible_strataFam (hF : Admissible F) : Admissible (strataFam F) := by
  refine ⟨fun x S hS hxS => ?_, fun S hS => ?_⟩
  · obtain ⟨A, hA, rfl⟩ := hS
    refine ⟨stratum F A, ⟨A, hA, rfl⟩, hxS, fun S' hS' hxS' => ?_⟩
    obtain ⟨A', hA', rfl⟩ := hS'
    exact (eq_of_mem_stratum hF hA hA' hxS hxS') ▸ le_rfl
  · obtain ⟨A, hA, rfl⟩ := hS
    rw [stratum_strataFam hF hA]
    exact hF.2 A hA

theorem sUnion_strataFam (hF : Admissible F) : ⋃₀ strataFam F = ⋃₀ F := by
  refine Set.Subset.antisymm ?_ fun x hx => ?_
  · rintro x ⟨S, ⟨A, hA, rfl⟩, hx⟩
    exact ⟨A, hA, hx.1⟩
  · obtain ⟨A, hA, hxA⟩ := hF.beta x hx
    exact ⟨stratum F A, ⟨A, hA, rfl⟩, hxA⟩

theorem rel_strataFam (hF : Admissible F) (x y : L) : Rel (strataFam F) x y ↔ Rel F x y := by
  constructor
  · rintro ⟨S, ⟨A, hA, rfl⟩, hx, hy⟩
    rw [stratum_strataFam hF hA] at hx hy
    exact ⟨A, hA, hx, hy⟩
  · rintro ⟨A, hA, hx, hy⟩
    refine ⟨stratum F A, ⟨A, hA, rfl⟩, ?_, ?_⟩ <;> rw [stratum_strataFam hF hA] <;> assumption

/-- Page 9: `F` and `𝔏°` have the same support and the same equivalence relation, and are
compatible only if they are equal (by Corollaire 2). -/
@[montpellier "156-5, 9"]
theorem compatible_strataFam_iff (hF : Admissible F) :
    Compatible F (strataFam F) ↔ F = strataFam F := by
  refine ⟨fun h => ((cor2_p9 hF (admissible_strataFam hF) h).2).1
    (sUnion_strataFam hF).symm, fun h => ?_⟩
  rw [← h]
  exact ⟨F, hF, subFig_refl F, subFig_refl F⟩

/-- The two-point figure `{{p}, {p, q}}` (`p = 0`, `q = 1`). -/
def F_p9 : Set (Set (Fin 2)) := {{0}, Set.univ}

theorem admissible_F_p9 : Admissible F_p9 := by
  refine ⟨fun x A hA hxA => ?_, fun A hA => ?_⟩
  · fin_cases x
    · refine ⟨{0}, Or.inl rfl, rfl, fun B hB h0 => ?_⟩
      rintro y rfl
      exact h0
    · refine ⟨Set.univ, Or.inr rfl, trivial, fun B hB h1 => ?_⟩
      rcases hB with rfl | rfl
      · exact absurd h1 (by simp)
      · exact le_rfl
  · rcases hA with rfl | rfl
    · refine ⟨0, rfl, ?_⟩
      rintro ⟨B, ⟨hB, hBs⟩, -⟩
      rcases hB with rfl | rfl
      · exact hBs.ne rfl
      · exact hBs.2 (Set.subset_univ _)
    · refine ⟨1, trivial, ?_⟩
      rintro ⟨B, ⟨hB, hBs⟩, h1⟩
      rcases hB with rfl | rfl
      · exact absurd h1 (by simp)
      · exact hBs.ne rfl

/-- **The converse of Corollaire 1 is false** (page 9, « cette dernière condition ne suffit
nullement »): `F = {{p}, {p, q}}` and its family of open strata `{{p}, {q}}` have the same
support and the same equivalence relation, and are not compatible. -/
@[montpellier "156-5, 9"]
theorem cor1_p9_converse_false :
    ⋃₀ strataFam F_p9 = ⋃₀ F_p9 ∧ (∀ x y, Rel (strataFam F_p9) x y ↔ Rel F_p9 x y) ∧
      ¬ Compatible F_p9 (strataFam F_p9) := by
  refine ⟨sUnion_strataFam admissible_F_p9, rel_strataFam admissible_F_p9, fun h => ?_⟩
  have hu : (Set.univ : Set (Fin 2)) ∈ strataFam F_p9 :=
    (compatible_strataFam_iff admissible_F_p9).1 h ▸ Or.inr rfl
  obtain ⟨A, hA, hAu⟩ := hu
  rcases hA with rfl | rfl
  · have h1 : (1 : Fin 2) ∈ stratum F_p9 {0} := hAu ▸ Set.mem_univ 1
    exact absurd h1.1 (by simp)
  · have h0 : (0 : Fin 2) ∈ stratum F_p9 Set.univ := hAu ▸ Set.mem_univ 0
    refine h0.2 ⟨{0}, ⟨Or.inl rfl, Set.ssubset_univ_iff.2 fun he => ?_⟩, rfl⟩
    have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := he ▸ Set.mem_univ 1
    exact absurd this (by simp)

end Compat

/-! ## The axiom C 3 in the set model (page 11) -/

section C3

variable {L : Type*}

theorem compat_iff_compatible {F G : SetFig L} :
    Folder156_4.Depart5.Compat F G ↔ Compatible F.val G.val := by
  constructor
  · rintro ⟨H, hH⟩
    exact ⟨H.val, H.property, hH (Set.mem_insert F _), hH (Set.mem_insert_of_mem F rfl)⟩
  · rintro ⟨H, hH, hF, hG⟩
    refine ⟨⟨H, hH⟩, ?_⟩
    rintro K (rfl | rfl)
    exacts [hF, hG]

/-- **C 3** (page 11) holds in the set model: figures whose multiplicities `F_X`, `G_Y` are
pairwise compatible are compatible. As the reading says, it follows from condition d) of the
Proposition of page 7, which only involves the `F_A` and `G_B`. -/
@[montpellier "156-5, 11"]
theorem setFig_c3 : Folder156_4.Depart5.C3 (SetFig L) := by
  intro F G h
  rw [compat_iff_compatible]
  have hF := F.property
  have hG := G.property
  refine compatible_of_compatA (compatA_of_compatC hF hG (compatC_of_compatD hF hG ?_))
  intro A hA B hB
  have hXY := compat_iff_compatible.1 (h (restrict F A) ⟨irred_restrict F hA, restrict_le F A⟩
    (restrict G B) ⟨irred_restrict G hB, restrict_le G B⟩)
  obtain ⟨h1, h2, h3⟩ := compatD_of_compatA (compatA_of_compatible hXY) A ⟨hA, le_rfl⟩ B
    ⟨hB, le_rfl⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun C hC => ?_⟩
  · obtain ⟨C, hC, hxC, hCAB⟩ := h1 x hx
    exact ⟨C, hC.1, hxC, hCAB⟩
  · obtain ⟨C, hC, hxC, hCAB⟩ := h2 x hx
    exact ⟨C, hC.1, hxC, hCAB⟩
  · have := h3 C hC
    exact ⟨fun hCF => (this.1 ⟨hCF, hC.trans Set.inter_subset_left⟩).1,
      fun hCG => (this.2 ⟨hCG, hC.trans Set.inter_subset_right⟩).1⟩

end C3

/-! ## Refinement (pages 19–22): 5.5 -/

section Raff

variable {L : Type*} {F G H : Set (Set L)}

/-- `F ≪ G`, « `F` raffine `G` », in form a) of the Proposition of pages 19–22 (5.5), the
definition of page 22: every `A ∈ F` has a least member `φ(A)` of `G` containing it, and for
`A ∈ F`, `B ∈ G`, `A ∩ B` is a union of members of `F` (the page writes « `A ∩ F` »). -/
@[montpellier "156-5, 19–20"]
def Raff (F G : Set (Set L)) : Prop :=
  (∀ A ∈ F, ∃ B ∈ G, A ⊆ B ∧ ∀ B' ∈ G, A ⊆ B' → B ⊆ B') ∧
    ∀ A ∈ F, ∀ B ∈ G, A ∩ B = ⋃₀ {C | C ∈ F ∧ C ⊆ A ∩ B}

/-- Form b) (page 20): every `A°` lies in some `B°`, `B ∈ G`, and the map `A ↦ B` so obtained
is increasing. -/
@[montpellier "156-5, 20"]
def RaffB (F G : Set (Set L)) : Prop :=
  (∀ A ∈ F, ∃ B ∈ G, stratum F A ⊆ stratum G B) ∧
    ∀ A ∈ F, ∀ A' ∈ F, ∀ B ∈ G, ∀ B' ∈ G, stratum F A ⊆ stratum G B →
      stratum F A' ⊆ stratum G B' → A' ⊆ A → B' ⊆ B

/-- Form b') (Corollaire, page 21): every `A°` lies in some `B°`, and `A° ⊂ B` implies
`A ⊂ B`. -/
@[montpellier "156-5, 21"]
def RaffB' (F G : Set (Set L)) : Prop :=
  (∀ A ∈ F, ∃ B ∈ G, stratum F A ⊆ stratum G B) ∧
    ∀ A ∈ F, ∀ B ∈ G, stratum F A ⊆ B → A ⊆ B

/-- Form b'') (margin of page 21): `|F| ⊂ |G|`, and the preorder of `F` on `|F|` is finer than
the one induced by `G`. -/
@[montpellier "156-5, 21"]
def RaffSpec (F G : Set (Set L)) : Prop :=
  ⋃₀ F ⊆ ⋃₀ G ∧ ∀ x y, y ∈ ⋃₀ F → specLe F x y → specLe G x y

theorem stratum_subset (F : Set (Set L)) (A : Set L) : stratum F A ⊆ A := Set.sdiff_subset

/-- The margin of page 21: `F ≪ G` iff `|F| ⊂ |G|` and the preorder of `F` is finer than the one
induced by `G` (b'')). -/
@[montpellier "156-5, 21"]
theorem raff_iff_spec (hF : Admissible F) (hG : Admissible G) : Raff F G ↔ RaffSpec F G := by
  constructor
  · intro h
    refine ⟨fun y ⟨A, hA, hyA⟩ => ?_, fun x y hy hxy B hB hyB => ?_⟩
    · obtain ⟨B, hB, hAB, -⟩ := h.1 A hA
      exact ⟨B, hB, hAB hyA⟩
    · obtain ⟨A, hA, hyA⟩ := hy
      obtain ⟨A₀, hA₀, hyA₀, -⟩ := hF.1 y A hA hyA
      have hy' : y ∈ A₀ ∩ B := ⟨hyA₀, hyB⟩
      rw [h.2 A₀ hA₀ B hB] at hy'
      obtain ⟨C, ⟨hC, hCAB⟩, hyC⟩ := hy'
      exact (hCAB (hxy C hC hyC)).2
  · rintro ⟨hsupp, hspec⟩
    refine ⟨fun A hA => ?_, fun A hA B hB => Set.ext fun x => ⟨fun hx => ?_, ?_⟩⟩
    · obtain ⟨z, hz⟩ := hF.2 A hA
      obtain ⟨B₁, hB₁, hzB₁⟩ := hsupp ⟨A, hA, hz.1⟩
      obtain ⟨B, hB, hzB, hmin⟩ := hG.1 z B₁ hB₁ hzB₁
      exact ⟨B, hB, fun x hx => hspec x z ⟨A, hA, hz.1⟩
        ((mem_iff_specLe_of_stratum hF hA hz x).1 hx) B hB hzB,
        fun B' hB' hAB' => hmin B' hB' (hAB' hz.1)⟩
    · obtain ⟨C, hC, hxC, hmin⟩ := hF.1 x A hA hx.1
      refine ⟨C, ⟨hC, fun w hw => ⟨hmin A hA hx.1 hw, ?_⟩⟩, hxC⟩
      exact hspec w x ⟨C, hC, hxC⟩ ((specLe_iff_of_least hC hxC hmin).2 hw) B hB hx.2
    · rintro ⟨C, ⟨-, hC⟩, hxC⟩
      exact hC hxC

/-- In form a), `A° ⊂ φ(A)°` (page 20, proof of a) ⇒ b)). -/
theorem stratum_subset_of_raff (hF : Admissible F) (h : Raff F G) {A B : Set L} (hA : A ∈ F)
    (hAB : A ⊆ B) (hmin : ∀ B' ∈ G, A ⊆ B' → B ⊆ B') : stratum F A ⊆ stratum G B := by
  intro x hx
  refine ⟨hAB hx.1, ?_⟩
  rintro ⟨B', ⟨hB', hB'B⟩, hxB'⟩
  have hx' : x ∈ A ∩ B' := ⟨hx.1, hxB'⟩
  rw [h.2 A hA B' hB'] at hx'
  obtain ⟨A', ⟨hA', hA'AB⟩, hxA'⟩ := hx'
  have hAA' := least_of_mem_stratum hF.alpha hA hx A' hA' hxA'
  exact hB'B.2 (hmin B' hB' fun y hy => (hA'AB (hAA' hy)).2)

/-- a) ⇒ b) (page 20). -/
theorem raffB_of_raff (hF : Admissible F) (hG : Admissible G) (h : Raff F G) : RaffB F G := by
  -- a member `B` with `A° ⊂ B°` is `φ(A)`
  have hphi : ∀ A ∈ F, ∀ B ∈ G, stratum F A ⊆ stratum G B →
      A ⊆ B ∧ ∀ B' ∈ G, A ⊆ B' → B ⊆ B' := by
    intro A hA B hB hs
    obtain ⟨B₀, hB₀, hAB₀, hmin⟩ := h.1 A hA
    obtain ⟨z, hz⟩ := hF.2 A hA
    have := eq_of_mem_stratum hG hB hB₀ (hs hz) (stratum_subset_of_raff hF h hA hAB₀ hmin hz)
    subst this
    exact ⟨hAB₀, hmin⟩
  refine ⟨fun A hA => ?_, fun A hA A' hA' B hB B' hB' hs hs' hA'A => ?_⟩
  · obtain ⟨B, hB, hAB, hmin⟩ := h.1 A hA
    exact ⟨B, hB, stratum_subset_of_raff hF h hA hAB hmin⟩
  · exact (hphi A' hA' B' hB' hs').2 B hB (hA'A.trans (hphi A hA B hB hs).1)

/-- b) ⇒ b'), the lemma written in the margin of page 20: under b), `A° ⊂ B` implies `A ⊂ B`.
As on pages 20–21: `A` is the union of the `A'°`, `A' ⊂ A`, each in `φ(A') ⊂ φ(A)`, so
`A ⊂ φ(A)`; and `φ(A)° ∩ B ⊃ A° ≠ ∅` gives `φ(A) ⊂ B`. -/
theorem raffB'_of_raffB (hF : Admissible F) (hG : Admissible G) (h : RaffB F G) :
    RaffB' F G := by
  refine ⟨h.1, fun A hA B hB hAB x hx => ?_⟩
  obtain ⟨B₀, hB₀, h0⟩ := h.1 A hA
  obtain ⟨A', hA', hxA', hmin⟩ := hF.1 x A hA hx
  obtain ⟨B', hB', h'⟩ := h.1 A' hA'
  have hB'B₀ := h.2 A hA A' hA' B₀ hB₀ B' hB' h0 h' (hmin A hA hx)
  obtain ⟨z, hz⟩ := hF.2 A hA
  have hB₀B := least_of_mem_stratum hG.alpha hB₀ (h0 hz) B hB (hAB hz)
  exact hB₀B (hB'B₀ (h' (mem_stratum_of_least hxA' hmin)).1)

/-- b') ⇒ a) (page 21): the `B` with `A° ⊂ B°` is the least member of `G` containing `A`, and
in the union of the `C°` contained in `A ∩ B''`, each `C°` may be replaced by `C`. -/
theorem raff_of_raffB' (hF : Admissible F) (hG : Admissible G) (h : RaffB' F G) : Raff F G := by
  refine ⟨fun A hA => ?_, fun A hA B'' hB'' => Set.ext fun x => ⟨fun hx => ?_, ?_⟩⟩
  · obtain ⟨B, hB, hs⟩ := h.1 A hA
    obtain ⟨z, hz⟩ := hF.2 A hA
    exact ⟨B, hB, h.2 A hA B hB (hs.trans (stratum_subset G B)), fun B' hB' hAB' =>
      least_of_mem_stratum hG.alpha hB (hs hz) B' hB' (hAB' hz.1)⟩
  · obtain ⟨C, hC, hxC, hmin⟩ := hF.1 x A hA hx.1
    have hxC' := mem_stratum_of_least hxC hmin
    obtain ⟨D, hD, hsD⟩ := h.1 C hC
    have hDB'' := least_of_mem_stratum hG.alpha hD (hsD hxC') B'' hB'' hx.2
    have hCD := h.2 C hC D hD (hsD.trans (stratum_subset G D))
    exact ⟨C, ⟨hC, Set.subset_inter (hmin A hA hx.1) (hCD.trans hDB'')⟩, hxC⟩
  · rintro ⟨C, ⟨-, hC⟩, hxC⟩
    exact hC hxC

/-- **Proposition** (pages 19–22) (5.5): for admissible `F`, `G`, the forms a), b) and b') of
`F ≪ G` are equivalent. The page proves a) ⇒ b) ⇒ a) and b) ⇔ b'); here a) ⇒ b) ⇒ b') ⇒ a),
with the same arguments. -/
@[montpellier "156-5, 19–22"]
theorem prop_p19 (hF : Admissible F) (hG : Admissible G) :
    (Raff F G ↔ RaffB F G) ∧ (RaffB F G ↔ RaffB' F G) :=
  ⟨⟨raffB_of_raff hF hG, fun h => raff_of_raffB' hF hG (raffB'_of_raffB hF hG h)⟩,
    ⟨raffB'_of_raffB hF hG, fun h => raffB_of_raff hF hG (raff_of_raffB' hF hG h)⟩⟩

/-- A sub-figure is a refinement (page 22, « Toute sous-figure de `G` est un raffinement »). -/
@[montpellier "156-5, 22"]
theorem raff_of_subFig (hF : Admissible F) (hG : Admissible G) (h : SubFig F G) : Raff F G :=
  (raff_iff_spec hF hG).2
    ⟨Set.sUnion_mono h.1, fun _ _ hy hxy => (specLe_subFig_iff hG h hy).1 hxy⟩

theorem raff_refl (hF : Admissible F) : Raff F F := raff_of_subFig hF hF (subFig_refl F)

theorem raff_trans (hF : Admissible F) (hG : Admissible G) (hH : Admissible H) (h1 : Raff F G)
    (h2 : Raff G H) : Raff F H := by
  rw [raff_iff_spec hF hG] at h1
  rw [raff_iff_spec hG hH] at h2
  exact (raff_iff_spec hF hH).2 ⟨h1.1.trans h2.1, fun x y hy hxy =>
    h2.2 x y (h1.1 hy) (h1.2 x y hy hxy)⟩

/-- Two admissible families with the same support and the same preorder are equal. -/
theorem subset_of_specLe (hF : Admissible F) (hG : Admissible G) (hs : ⋃₀ F ⊆ ⋃₀ G)
    (hspec : ∀ x z, z ∈ ⋃₀ F → (specLe F x z ↔ specLe G x z)) : F ⊆ G := by
  intro A hA
  obtain ⟨z, hz⟩ := hF.2 A hA
  obtain ⟨B₁, hB₁, hzB₁⟩ := hs ⟨A, hA, hz.1⟩
  obtain ⟨B, hB, hzB, hmin⟩ := hG.1 z B₁ hB₁ hzB₁
  have : A = B := Set.ext fun x => by
    rw [mem_iff_specLe_of_stratum hF hA hz, hspec x z ⟨A, hA, hz.1⟩,
      specLe_iff_of_least hB hzB hmin]
  exact this ▸ hB

/-- `≪` is an order (page 22, « C'est une relation d'ordre »): antisymmetry. -/
@[montpellier "156-5, 22"]
theorem raff_antisymm (hF : Admissible F) (hG : Admissible G) (h1 : Raff F G) (h2 : Raff G F) :
    F = G := by
  rw [raff_iff_spec hF hG] at h1
  rw [raff_iff_spec hG hF] at h2
  exact Set.Subset.antisymm
    (subset_of_specLe hF hG h1.1 fun x z hz => ⟨h1.2 x z hz, h2.2 x z (h1.1 hz)⟩)
    (subset_of_specLe hG hF h2.1 fun x z hz => ⟨h2.2 x z hz, h1.2 x z (h2.1 hz)⟩)

end Raff

/-! ## Subdivision (pages 22–25): 5.6 and 5.7 -/

section Subd

variable {L : Type*} {F G H : Set (Set L)}

/-- The discrete figure `{{x} | x ∈ X}` (pages 23 and 25). -/
def pts (X : Set L) : Set (Set L) := {A | ∃ x ∈ X, A = {x}}

theorem sUnion_pts (X : Set L) : ⋃₀ pts X = X := by
  ext x
  constructor
  · rintro ⟨A, ⟨y, hy, rfl⟩, rfl⟩
    exact hy
  · exact fun hx => ⟨{x}, ⟨x, hx, rfl⟩, rfl⟩

theorem admissible_pts (X : Set L) : Admissible (pts X) := by
  refine ⟨fun x A hA hxA => ?_, fun A hA => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hA
    refine ⟨{y}, ⟨y, hy, rfl⟩, hxA, fun B _ hxB => ?_⟩
    exact Set.singleton_subset_iff.2 (Set.mem_singleton_iff.1 hxA ▸ hxB)
  · obtain ⟨y, -, rfl⟩ := hA
    refine ⟨y, rfl, ?_⟩
    rintro ⟨B, ⟨-, hBs⟩, hyB⟩
    exact hBs.2 (Set.singleton_subset_iff.2 hyB)

theorem specLe_pts {X : Set L} {x y : L} (hy : y ∈ X) : specLe (pts X) x y ↔ x = y :=
  ⟨fun h => h {y} ⟨y, hy, rfl⟩ rfl, fun h => h ▸ specLe_refl _ x⟩

/-- `{{x} | x ∈ X}` refines `G` when `X ⊂ |G|` (page 23, for `X = {x}`). -/
theorem raff_pts (hG : Admissible G) {X : Set L} (hX : X ⊆ ⋃₀ G) : Raff (pts X) G :=
  (raff_iff_spec (admissible_pts X) hG).2 ⟨(sUnion_pts X).symm ▸ hX, fun x y hy hxy => by
    rw [sUnion_pts] at hy
    rw [(specLe_pts hy).1 hxy]
    exact specLe_refl G y⟩

/-- A figure and points outside its support are compatible. -/
theorem compatible_pts (hF : Admissible F) {X : Set L} (hX : ∀ x ∈ X, x ∉ ⋃₀ F) :
    Compatible F (pts X) := by
  refine compatible_of_compatA (compatA_of_compatC hF (admissible_pts X) ⟨?_, ?_, ?_⟩)
  · rintro x ⟨hxF, hxX⟩
    rw [sUnion_pts] at hxX
    exact absurd hxF (hX x hxX)
  · rintro x ⟨hxF, hxX⟩
    rw [sUnion_pts] at hxX
    exact absurd hxF (hX x hxX)
  · intro C hC
    refine ⟨fun hCF => ?_, fun hCX => ?_⟩
    · obtain ⟨z, hz⟩ := hF.2 C hCF
      have := hC hz.1
      rw [sUnion_pts] at this
      exact absurd this.1 (hX z this.2)
    · obtain ⟨y, hy, rfl⟩ := hCX
      exact absurd (hC rfl).1 (hX y hy)

/-- **Corollaire** (page 23): two compatible figures refining `G` have a union refining `G`. -/
@[montpellier "156-5, 23"]
theorem raff_union (hF : Admissible F) (hG : Admissible G) (hFG : Raff F G) (hHG : Raff H G)
    (hc : Compatible F H) : Raff (F ∪ H) G := by
  have hU := (compatA_of_compatible hc).1
  have hH := admissible_of_subFig hU (compatA_of_compatible hc).2.2
  rw [raff_iff_spec hF hG] at hFG
  rw [raff_iff_spec hH hG] at hHG
  refine (raff_iff_spec hU hG).2 ⟨?_, fun x y hy hxy => ?_⟩
  · rw [Set.sUnion_union]
    exact Set.union_subset hFG.1 hHG.1
  · rw [Set.sUnion_union] at hy
    rcases hy with hy | hy
    · exact hFG.2 x y hy (specLe_mono Set.subset_union_left hxy)
    · exact hHG.2 x y hy (specLe_mono Set.subset_union_right hxy)

/-- `F ≼ G`, « `F` est une subdivision de `G` » (pages 22–24), in form b) of the Proposition of
pages 22–23: a refinement with the same support. -/
@[montpellier "156-5, 22–23"]
def Subd (F G : Set (Set L)) : Prop := Raff F G ∧ ⋃₀ F = ⋃₀ G

/-- Form a) of the Proposition of pages 22–23: `F ≪ G`, and `F` is maximal for `≤` among the
refinements of `G`. -/
@[montpellier "156-5, 22"]
def MaxRaff (F G : Set (Set L)) : Prop :=
  Raff F G ∧ ∀ H, Admissible H → Raff H G → SubFig F H → H = F

/-- Form c) (margin of page 23): every open stratum of `G` is a union of open strata of `F`. -/
@[montpellier "156-5, 23"]
def StrataUnion (F G : Set (Set L)) : Prop :=
  ∀ B ∈ G, stratum G B = ⋃₀ {S | ∃ A ∈ F, S = stratum F A ∧ S ⊆ stratum G B}

/-- A sub-figure with no more points is the whole figure. -/
theorem eq_of_subFig_of_sUnion_subset (hH : Admissible H) (h : SubFig F H)
    (hs : ⋃₀ H ⊆ ⋃₀ F) : H = F := by
  refine Set.Subset.antisymm (fun A hA => ?_) h.1
  obtain ⟨z, hz⟩ := hH.2 A hA
  obtain ⟨C, hC, hzC⟩ := hs ⟨A, hA, hz.1⟩
  exact h.2 C hC A hA (least_of_mem_stratum hH.alpha hA hz C (h.1 hC) hzC)

/-- **Proposition** (pages 22–23) (5.6): for `F ≪ G`, the forms a) (maximal refinement),
b) (`|F| = |G|`) and c) of « `F` is a subdivision of `G` » are equivalent. a) ⇒ b) as on
page 23: a point `x ∈ |G| ∖ |F|` gives the refinement `F ∪ {{x}}` (Corollaire of page 23). -/
@[montpellier "156-5, 22–23"]
theorem prop_p22 (hF : Admissible F) (hG : Admissible G) (h : Raff F G) :
    (MaxRaff F G ↔ ⋃₀ F = ⋃₀ G) ∧ (⋃₀ F = ⋃₀ G ↔ StrataUnion F G) := by
  have hsub := ((raff_iff_spec hF hG).1 h).1
  refine ⟨⟨fun hm => ?_, fun he => ⟨h, fun H hH hHG hFH => ?_⟩⟩, ⟨fun he B hB => ?_, fun hs => ?_⟩⟩
  · refine Set.Subset.antisymm hsub fun x hx => ?_
    by_contra hxF
    have hc := compatible_pts hF (X := {x}) fun y hy => (Set.mem_singleton_iff.1 hy) ▸ hxF
    have hA := compatA_of_compatible hc
    have hR := raff_union hF hG h (raff_pts hG (Set.singleton_subset_iff.2 hx)) hc
    have he := hm.2 _ hA.1 hR hA.2.1
    have : ({x} : Set L) ∈ F := he ▸ Or.inr ⟨x, rfl, rfl⟩
    exact hxF ⟨{x}, this, rfl⟩
  · have hHs := ((raff_iff_spec hH hG).1 hHG).1
    exact eq_of_subFig_of_sUnion_subset hH hFH (he ▸ hHs)
  · refine Set.Subset.antisymm (fun x hx => ?_) ?_
    swap
    · rintro x ⟨S, ⟨A, hA, rfl, hS⟩, hx⟩
      exact hS hx
    have hxF : x ∈ ⋃₀ F := by
      rw [he]
      exact ⟨B, hB, hx.1⟩
    obtain ⟨A₁, hA₁, hxA₁⟩ := hxF
    obtain ⟨A, hA, hxA, hmin⟩ := hF.1 x A₁ hA₁ hxA₁
    have hxA' := mem_stratum_of_least hxA hmin
    obtain ⟨B', hB', hs⟩ := (raffB_of_raff hF hG h).1 A hA
    have := eq_of_mem_stratum hG hB' hB (hs hxA') hx
    subst this
    exact ⟨stratum F A, ⟨A, hA, rfl, hs⟩, hxA'⟩
  · refine Set.Subset.antisymm hsub fun x ⟨B₁, hB₁, hxB₁⟩ => ?_
    obtain ⟨B, hB, hxB, hmin⟩ := hG.1 x B₁ hB₁ hxB₁
    have hx := mem_stratum_of_least hxB hmin
    rw [hs B hB] at hx
    obtain ⟨S, ⟨A, hA, rfl, -⟩, hxS⟩ := hx
    exact ⟨A, hA, hxS.1⟩

/-- NB of page 26: `F ≤ G` and `F ≼ G` imply `F = G`. -/
@[montpellier "156-5, 26"]
theorem nb_p26 (hG : Admissible G) (h1 : SubFig F G) (h2 : Subd F G) : F = G :=
  (eq_of_subFig_of_sUnion_subset hG h1 h2.2.ge).symm

/-- **Proposition** (page 25) (5.7): `F ≪ G` iff `F` is a sub-figure of a subdivision `G'` of
`G`, with the page's `G' = F ∐ ∐_{x ∈ |G| ∖ |F|} {{x}}`. -/
@[montpellier "156-5, 25"]
theorem prop_p25 (hF : Admissible F) (hG : Admissible G) :
    Raff F G ↔ ∃ G', Admissible G' ∧ SubFig F G' ∧ Subd G' G := by
  constructor
  · intro h
    have hc := compatible_pts hF (X := ⋃₀ G \ ⋃₀ F) fun x hx => hx.2
    have hA := compatA_of_compatible hc
    refine ⟨F ∪ pts (⋃₀ G \ ⋃₀ F), hA.1, hA.2.1,
      raff_union hF hG h (raff_pts hG Set.sdiff_subset) hc, ?_⟩
    rw [Set.sUnion_union, sUnion_pts, Set.union_sdiff_cancel ((raff_iff_spec hF hG).1 h).1]
  · rintro ⟨G', hG', hFG', hsub⟩
    exact raff_trans hF hG' hG (raff_of_subFig hF hG' hFG') hsub.1

end Subd

/-! ## The figure intersection (pages 27–29): 5.8, 5.9, 5.10 -/

section Inter

variable {L : Type*} {F F' G H : Set (Set L)}

/-- The figure of the principal down-sets `{x ∈ S | r x y}`, `y ∈ S`, of a preorder `r` on
`S ⊂ L`. Page 36 identifies a figure with a part `S` carrying an ultra-topology, that is a
preorder; `eq_downFig` is that identification. -/
def downFig (S : Set L) (r : L → L → Prop) : Set (Set L) :=
  {C | ∃ y ∈ S, C = {x | x ∈ S ∧ r x y}}

theorem sUnion_downFig {S : Set L} {r : L → L → Prop} (hr : IsPre r) : ⋃₀ downFig S r = S := by
  ext x
  constructor
  · rintro ⟨C, ⟨y, -, rfl⟩, hx⟩
    exact hx.1
  · exact fun hx => ⟨_, ⟨x, hx, rfl⟩, hx, hr.1 x⟩

theorem specLe_downFig {S : Set L} {r : L → L → Prop} (hr : IsPre r) {x y : L} (hy : y ∈ S) :
    specLe (downFig S r) x y ↔ x ∈ S ∧ r x y := by
  constructor
  · exact fun h => h _ ⟨y, hy, rfl⟩ ⟨hy, hr.1 y⟩
  · rintro ⟨hx, hxy⟩ C ⟨z, -, rfl⟩ ⟨-, hyz⟩
    exact ⟨hx, hr.2 _ _ _ hxy hyz⟩

theorem admissible_downFig {S : Set L} {r : L → L → Prop} (hr : IsPre r) :
    Admissible (downFig S r) := by
  refine ⟨?_, ?_⟩
  · rintro x C ⟨y, -, rfl⟩ ⟨hx, -⟩
    refine ⟨{w | w ∈ S ∧ r w x}, ⟨x, hx, rfl⟩, ⟨hx, hr.1 x⟩, ?_⟩
    rintro B ⟨z, -, rfl⟩ ⟨-, hxz⟩ w ⟨hw, hwx⟩
    exact ⟨hw, hr.2 _ _ _ hwx hxz⟩
  · rintro C ⟨y, hy, rfl⟩
    refine ⟨y, ⟨hy, hr.1 y⟩, ?_⟩
    rintro ⟨B, ⟨⟨z, -, rfl⟩, hBs⟩, ⟨-, hyz⟩⟩
    exact hBs.2 fun w ⟨hw, hwy⟩ => ⟨hw, hr.2 _ _ _ hwy hyz⟩

/-- An admissible family is the figure of its preorder on its support (page 36). -/
theorem eq_downFig (hF : Admissible F) : F = downFig (⋃₀ F) (specLe F) := by
  ext A
  constructor
  · intro hA
    obtain ⟨z, hz⟩ := hF.2 A hA
    refine ⟨z, ⟨A, hA, hz.1⟩, Set.ext fun x => ?_⟩
    rw [mem_iff_specLe_of_stratum hF hA hz]
    exact ⟨fun h => ⟨specLe_mem_sUnion h ⟨A, hA, hz.1⟩, h⟩, fun h => h.2⟩
  · rintro ⟨y, ⟨A₁, hA₁, hyA₁⟩, rfl⟩
    obtain ⟨A₀, hA₀, hyA₀, hmin⟩ := hF.1 y A₁ hA₁ hyA₁
    have : {x | x ∈ ⋃₀ F ∧ specLe F x y} = A₀ := Set.ext fun x => by
      rw [Set.mem_ofPred_eq, specLe_iff_of_least hA₀ hyA₀ hmin]
      exact ⟨fun h => h.2, fun h => ⟨⟨A₀, hA₀, h⟩, h⟩⟩
    exact this ▸ hA₀

theorem downFig_congr {S : Set L} {r r' : L → L → Prop}
    (h : ∀ x, ∀ y ∈ S, (x ∈ S ∧ r x y ↔ x ∈ S ∧ r' x y)) : downFig S r = downFig S r' := by
  ext C
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, Set.ext fun x => h x y hy⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, Set.ext fun x => (h x y hy).symm⟩

/-- `F.G`, the « figure intersection » (pages 27–28): the `A ∩ B`, `A ∈ F`, `B ∈ G`, with
`A° ∩ B° ≠ ∅`. -/
@[montpellier "156-5, 27–28"]
def interFig (F G : Set (Set L)) : Set (Set L) :=
  {C | ∃ A ∈ F, ∃ B ∈ G, C = A ∩ B ∧ (stratum F A ∩ stratum G B).Nonempty}

theorem isPre_and (F G : Set (Set L)) : IsPre fun x y => specLe F x y ∧ specLe G x y :=
  ⟨fun x => ⟨specLe_refl F x, specLe_refl G x⟩,
    fun _ _ _ h1 h2 => ⟨specLe_trans h1.1 h2.1, specLe_trans h1.2 h2.2⟩⟩

/-- `F.G` is the figure of `|F| ∩ |G|` with the intersection of the two preorders: its members
are the `A_F(y) ∩ A_G(y)`. -/
theorem interFig_eq (hF : Admissible F) (hG : Admissible G) :
    interFig F G = downFig (⋃₀ F ∩ ⋃₀ G) fun x y => specLe F x y ∧ specLe G x y := by
  ext C
  constructor
  · rintro ⟨A, hA, B, hB, rfl, z, hzA, hzB⟩
    refine ⟨z, ⟨⟨A, hA, hzA.1⟩, ⟨B, hB, hzB.1⟩⟩, Set.ext fun x => ?_⟩
    change x ∈ A ∧ x ∈ B ↔ _
    rw [mem_iff_specLe_of_stratum hF hA hzA, mem_iff_specLe_of_stratum hG hB hzB]
    exact ⟨fun h => ⟨⟨specLe_mem_sUnion h.1 ⟨A, hA, hzA.1⟩, specLe_mem_sUnion h.2 ⟨B, hB, hzB.1⟩⟩,
      h⟩, fun h => h.2⟩
  · rintro ⟨y, ⟨⟨A₁, hA₁, hyA₁⟩, ⟨B₁, hB₁, hyB₁⟩⟩, rfl⟩
    obtain ⟨A, hA, hyA, hminA⟩ := hF.1 y A₁ hA₁ hyA₁
    obtain ⟨B, hB, hyB, hminB⟩ := hG.1 y B₁ hB₁ hyB₁
    refine ⟨A, hA, B, hB, Set.ext fun x => ?_, y, mem_stratum_of_least hyA hminA,
      mem_stratum_of_least hyB hminB⟩
    change (x ∈ ⋃₀ F ∩ ⋃₀ G ∧ (specLe F x y ∧ specLe G x y)) ↔ x ∈ A ∧ x ∈ B
    rw [specLe_iff_of_least hA hyA hminA, specLe_iff_of_least hB hyB hminB]
    exact ⟨fun h => h.2, fun h => ⟨⟨⟨A, hA, h.1⟩, ⟨B, hB, h.2⟩⟩, h⟩⟩

theorem admissible_interFig (hF : Admissible F) (hG : Admissible G) :
    Admissible (interFig F G) :=
  interFig_eq hF hG ▸ admissible_downFig (isPre_and F G)

theorem sUnion_interFig (hF : Admissible F) (hG : Admissible G) :
    ⋃₀ interFig F G = ⋃₀ F ∩ ⋃₀ G := by
  rw [interFig_eq hF hG, sUnion_downFig (isPre_and F G)]

theorem specLe_interFig (hF : Admissible F) (hG : Admissible G) {x y : L}
    (hy : y ∈ ⋃₀ F ∩ ⋃₀ G) : specLe (interFig F G) x y ↔ specLe F x y ∧ specLe G x y := by
  rw [interFig_eq hF hG, specLe_downFig (isPre_and F G) hy]
  exact ⟨fun h => h.2, fun h => ⟨⟨specLe_mem_sUnion h.1 hy.1, specLe_mem_sUnion h.2 hy.2⟩, h⟩⟩

theorem interFig_comm (F G : Set (Set L)) : interFig F G = interFig G F := by
  ext C
  constructor <;> rintro ⟨A, hA, B, hB, rfl, z, h1, h2⟩ <;>
    exact ⟨B, hB, A, hA, Set.inter_comm _ _, z, h2, h1⟩

/-- **Proposition** (page 28) (5.8): `F.G` is the infimum of `F` and `G` for `≪`, with support
`|F| ∩ |G|`. The proof goes through the preorders (margin of page 21), not through the
diagram of page 27. -/
@[montpellier "156-5, 28"]
theorem prop_p28 (hF : Admissible F) (hG : Admissible G) :
    Admissible (interFig F G) ∧ ⋃₀ interFig F G = ⋃₀ F ∩ ⋃₀ G ∧ Raff (interFig F G) F ∧
      Raff (interFig F G) G ∧
      ∀ H, Admissible H → Raff H F → Raff H G → Raff H (interFig F G) := by
  have hI := admissible_interFig hF hG
  have hS := sUnion_interFig hF hG
  refine ⟨hI, hS, (raff_iff_spec hI hF).2 ⟨hS ▸ Set.inter_subset_left, fun x y hy hxy => ?_⟩,
    (raff_iff_spec hI hG).2 ⟨hS ▸ Set.inter_subset_right, fun x y hy hxy => ?_⟩,
    fun H hH h1 h2 => ?_⟩
  · rw [hS] at hy
    exact ((specLe_interFig hF hG hy).1 hxy).1
  · rw [hS] at hy
    exact ((specLe_interFig hF hG hy).1 hxy).2
  · rw [raff_iff_spec hH hF] at h1
    rw [raff_iff_spec hH hG] at h2
    refine (raff_iff_spec hH hI).2 ⟨hS ▸ Set.subset_inter h1.1 h2.1, fun x y hy hxy => ?_⟩
    exact (specLe_interFig hF hG ⟨h1.1 hy, h2.1 hy⟩).2 ⟨h1.2 x y hy hxy, h2.2 x y hy hxy⟩

/-- The infimum `⋀ Fᵢ` of any family of figures for `≪` (page 28): the figure of `⋂ |Fᵢ|` with
the intersection of the preorders. -/
@[montpellier "156-5, 28"]
def infFig {ι : Type*} (Fs : ι → Set (Set L)) : Set (Set L) :=
  downFig (⋂ i, ⋃₀ Fs i) fun x y => ∀ i, specLe (Fs i) x y

/-- **Proposition** (page 28) (5.8), for a family: every family of figures has an infimum for
`≪`, of support `⋂ |Fᵢ|`. For the empty family it is `{L}` (when `L ≠ ∅`), the largest figure
for `≪`. -/
@[montpellier "156-5, 28"]
theorem prop_p28_family {ι : Type*} {Fs : ι → Set (Set L)} (hFs : ∀ i, Admissible (Fs i)) :
    Admissible (infFig Fs) ∧ ⋃₀ infFig Fs = ⋂ i, ⋃₀ Fs i ∧ (∀ i, Raff (infFig Fs) (Fs i)) ∧
      ∀ H, Admissible H → (∀ i, Raff H (Fs i)) → Raff H (infFig Fs) := by
  have hr : IsPre fun x y => ∀ i, specLe (Fs i) x y :=
    ⟨fun x i => specLe_refl _ x, fun _ _ _ h1 h2 i => specLe_trans (h1 i) (h2 i)⟩
  have hI : Admissible (infFig Fs) := admissible_downFig hr
  have hS : ⋃₀ infFig Fs = ⋂ i, ⋃₀ Fs i := sUnion_downFig hr
  refine ⟨hI, hS, fun i => (raff_iff_spec hI (hFs i)).2 ⟨?_, fun x y hy hxy => ?_⟩,
    fun H hH h => ?_⟩
  · rw [hS]
    exact Set.iInter_subset _ i
  · rw [hS] at hy
    exact ((specLe_downFig hr hy).1 hxy).2 i
  · have h' := fun i => (raff_iff_spec hH (hFs i)).1 (h i)
    refine (raff_iff_spec hH hI).2 ⟨hS ▸ Set.subset_iInter fun i => (h' i).1,
      fun x y hy hxy => ?_⟩
    have hyI : y ∈ ⋂ i, ⋃₀ Fs i := Set.mem_iInter.2 fun i => (h' i).1 hy
    refine (specLe_downFig hr hyI).2 ⟨Set.mem_iInter.2 fun i => ?_, fun i => (h' i).2 x y hy hxy⟩
    exact specLe_mem_sUnion ((h' i).2 x y hy hxy) (Set.mem_iInter.1 hyI i)

/-- Page 28: for compatible `F`, `G`, the figure intersection `F.G` is `F ∩ G`. -/
@[montpellier "156-5, 28"]
theorem interFig_eq_inter (h : Compatible F G) : interFig F G = F ∩ G := by
  obtain ⟨hU, hFc, hGc⟩ := compatA_of_compatible h
  ext C
  constructor
  · rintro ⟨A, hA, B, hB, rfl, z, hzA, hzB⟩
    rw [stratum_subFig hFc hA] at hzA
    rw [stratum_subFig hGc hB] at hzB
    have := eq_of_mem_stratum hU (Or.inl hA) (Or.inr hB) hzA hzB
    subst this
    exact ⟨by rw [Set.inter_self]; exact hA, by rw [Set.inter_self]; exact hB⟩
  · rintro ⟨hCF, hCG⟩
    obtain ⟨z, hz⟩ := (admissible_of_subFig hU hFc).2 C hCF
    have hz' : z ∈ stratum G C := by
      rw [stratum_subFig hGc hCG, ← stratum_subFig hFc hCF]
      exact hz
    exact ⟨C, hCF, C, hCG, (Set.inter_self C).symm, z, hz, hz'⟩

/-- `F.F' = F'` for `F' ≪ F`. -/
theorem interFig_of_raff (hF' : Admissible F') (hF : Admissible F) (h : Raff F' F) :
    interFig F F' = F' := by
  rw [raff_iff_spec hF' hF] at h
  refine (interFig_eq hF hF').trans (Eq.trans ?_ (eq_downFig hF').symm)
  rw [Set.inter_eq_right.2 h.1]
  exact downFig_congr fun x y hy =>
    ⟨fun h' => ⟨h'.1, h'.2.2⟩, fun h' => ⟨h'.1, h.2 x y hy h'.2, h'.2⟩⟩

theorem interFig_of_subFig (hG : Admissible G) (hF : Admissible F) (h : SubFig G F) :
    interFig F G = G :=
  interFig_of_raff hG hF (raff_of_subFig hG hF h)

/-- For `y ∈ |F'| ∩ |G|` and `F' ≤ F`, the member of `F'.G` below `y` is the member of `F.G`
below `y`. -/
theorem down_interFig_subFig (hF : Admissible F) (h : SubFig F' F) {y : L}
    (hy : y ∈ ⋃₀ F' ∩ ⋃₀ G) :
    {x | x ∈ ⋃₀ F' ∩ ⋃₀ G ∧ specLe F' x y ∧ specLe G x y} =
      {x | x ∈ ⋃₀ F ∩ ⋃₀ G ∧ specLe F x y ∧ specLe G x y} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  rw [specLe_subFig_iff hF h hy.1]
  refine ⟨fun h' => ⟨⟨Set.sUnion_mono h.1 h'.1.1, h'.1.2⟩, h'.2⟩, fun h' => ⟨⟨?_, h'.1.2⟩, h'.2⟩⟩
  exact specLe_mem_sUnion ((specLe_subFig_iff hF h hy.1).2 h'.2.1) hy.1

/-- **Proposition** (page 29) (5.9): `F ↦ F.G` respects `≪`, `≼` and `≤`, and for `F' ≤ F`,
`F'.G = {C ∈ F.G | C ⊂ |F'|}`. a) is the monotony of an infimum, as on the page; b) follows
from a) and the supports; c) is proved through the preorders. -/
@[montpellier "156-5, 29"]
theorem prop_p29 (hF' : Admissible F') (hF : Admissible F) (hG : Admissible G) :
    (Raff F' F → Raff (interFig F' G) (interFig F G)) ∧
      (Subd F' F → Subd (interFig F' G) (interFig F G)) ∧
      (SubFig F' F → SubFig (interFig F' G) (interFig F G) ∧
        interFig F' G = {C | C ∈ interFig F G ∧ C ⊆ ⋃₀ F'}) := by
  obtain ⟨hI', -, h1', h2', -⟩ := prop_p28 hF' hG
  have ha : Raff F' F → Raff (interFig F' G) (interFig F G) := fun h =>
    (prop_p28 hF hG).2.2.2.2 _ hI' (raff_trans hI' hF' hF h1' h) h2'
  refine ⟨ha, fun h => ⟨ha h.1, ?_⟩, fun h => ?_⟩
  · rw [sUnion_interFig hF' hG, sUnion_interFig hF hG, h.2]
  have he : interFig F' G = {C | C ∈ interFig F G ∧ C ⊆ ⋃₀ F'} := by
    rw [interFig_eq hF' hG, interFig_eq hF hG]
    ext C
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [down_interFig_subFig hF h hy]
      refine ⟨⟨y, ⟨Set.sUnion_mono h.1 hy.1, hy.2⟩, rfl⟩, fun x hx => ?_⟩
      exact specLe_mem_sUnion ((specLe_subFig_iff hF h hy.1).2 hx.2.1) hy.1
    · rintro ⟨⟨y, hy, rfl⟩, hC⟩
      have hyF' : y ∈ ⋃₀ F' := hC ⟨hy, specLe_refl F y, specLe_refl G y⟩
      refine ⟨y, ⟨hyF', hy.2⟩, ?_⟩
      rw [down_interFig_subFig hF h ⟨hyF', hy.2⟩]
  refine ⟨⟨fun C hC => (he ▸ hC : C ∈ {C | C ∈ interFig F G ∧ C ⊆ ⋃₀ F'}).1,
    fun C hC D hD hDC => ?_⟩, he⟩
  rw [he] at hC ⊢
  exact ⟨hD, hDC.trans hC.2⟩

/-- A sub-figure `G''` of `F'` with support `|G|` is `{A ∈ F' | A ⊂ |G|}`. -/
theorem eq_trace {G'' : Set (Set L)} (hF' : Admissible F') (h : SubFig G'' F')
    (hs : ⋃₀ G'' = ⋃₀ G) : G'' = {A | A ∈ F' ∧ A ⊆ ⋃₀ G} := by
  ext A
  constructor
  · exact fun hA => ⟨h.1 hA, hs ▸ Set.subset_sUnion_of_mem hA⟩
  · rintro ⟨hA, hAG⟩
    obtain ⟨z, hz⟩ := hF'.2 A hA
    have hzG : z ∈ ⋃₀ G'' := hs ▸ hAG hz.1
    obtain ⟨D, hD, hzD⟩ := hzG
    exact h.2 D hD A hA (least_of_mem_stratum hF'.alpha hA hz D (h.1 hD) hzD)

/-- **Corollaire** (page 29) (5.10): the axiom C 6 holds for set figures. For `F' ≼ F` and
`G ≤ F`, `F'.G` is a subdivision of `G` and a sub-figure of `F'`, it is
`{A ∈ F' | A ⊂ |G|}` (margin of page 29), and it is the only such figure. Not detailed on the
page; derived, as the reading does, from b) and c) of the Proposition of page 29. -/
@[montpellier "156-5, 29"]
theorem cor_p29 (hF' : Admissible F') (hF : Admissible F) (hG : Admissible G) (hsd : Subd F' F)
    (hGF : SubFig G F) :
    Admissible (interFig F' G) ∧ Subd (interFig F' G) G ∧ SubFig (interFig F' G) F' ∧
      interFig F' G = {A | A ∈ F' ∧ A ⊆ ⋃₀ G} ∧
      ∀ G'', Subd G'' G → SubFig G'' F' → G'' = interFig F' G := by
  have hI := admissible_interFig hF' hG
  have hsub : Subd (interFig F' G) G := by
    have := (prop_p29 hF' hF hG).2.1 hsd
    rwa [interFig_of_subFig hG hF hGF] at this
  have hle : SubFig (interFig F' G) F' := by
    have := ((prop_p29 hG hF hF').2.2 hGF).1
    rwa [interFig_comm G F', interFig_of_raff hF' hF hsd.1] at this
  have htr := eq_trace hF' hle hsub.2
  exact ⟨hI, hsub, hle, htr, fun G'' h1 h2 => (eq_trace hF' h2 h1.2).trans htr.symm⟩

end Inter

/-! ## Extending a subdivision (pages 29–31): the axiom C 7 -/

section Extend

variable {L : Type*} {F G G' : Set (Set L)}

/-- The subdivision `F' = G' ∪ (F ∖ G)` of `F` extending the subdivision `G'` of the
sub-figure `G` (page 29). -/
@[montpellier "156-5, 29"]
def extend (F G G' : Set (Set L)) : Set (Set L) := G' ∪ (F \ G)

/-- A member of `F` contained in the support of a sub-figure `G` is a member of `G`. -/
theorem mem_of_subset_sUnion (hF : Admissible F) (hGF : SubFig G F) {B : Set L} (hB : B ∈ F)
    (hBG : B ⊆ ⋃₀ G) : B ∈ G := by
  obtain ⟨z, hz⟩ := hF.2 B hB
  obtain ⟨D, hD, hzD⟩ := hBG hz.1
  exact hGF.2 D hD B hB (least_of_mem_stratum hF.alpha hB hz D (hGF.1 hD) hzD)

theorem subFig_extend (hF : Admissible F) (hGF : SubFig G F) (hsd : Subd G' G) :
    SubFig G' (extend F G G') := by
  refine ⟨Set.subset_union_left, fun A hA B hB hBA => hB.elim id fun hB => ?_⟩
  exact absurd (mem_of_subset_sUnion hF hGF hB.1
    (hBA.trans (hsd.2 ▸ Set.subset_sUnion_of_mem hA))) hB.2

/-- The least members of `F' = G' ∪ (F ∖ G)` (page 30, a), 1° and 2°): for `x ∈ |G|` the least
member of `G'` containing `x`, for `x ∉ |G|` the least member of `F` containing `x`. In both
cases it lies below `x` for `F`. -/
theorem extend_least (hF : Admissible F) (hG' : Admissible G') (hGF : SubFig G F)
    (hsd : Subd G' G) {y : L} (hy : y ∈ ⋃₀ extend F G G') :
    ∃ A₀ ∈ extend F G G', y ∈ A₀ ∧ (∀ B ∈ extend F G G', y ∈ B → A₀ ⊆ B) ∧
      ∀ x ∈ A₀, specLe F x y := by
  have hG := admissible_of_subFig hF hGF
  have hR := (raff_iff_spec hG' hF).1
    (raff_trans hG' hG hF hsd.1 (raff_of_subFig hG hF hGF))
  by_cases hyG : y ∈ ⋃₀ G
  · rw [← hsd.2] at hyG
    obtain ⟨A₁, hA₁, hyA₁⟩ := hyG
    obtain ⟨A₀, hA₀, hyA₀, hmin⟩ := hG'.1 y A₁ hA₁ hyA₁
    have hsp : ∀ x ∈ A₀, specLe F x y := fun x hx =>
      hR.2 x y ⟨A₀, hA₀, hyA₀⟩ ((specLe_iff_of_least hA₀ hyA₀ hmin).2 hx)
    refine ⟨A₀, Or.inl hA₀, hyA₀, fun B hB hyB => ?_, hsp⟩
    rcases hB with hB | hB
    · exact hmin B hB hyB
    · exact fun x hx => hsp x hx B hB.1 hyB
  · obtain ⟨A₁, hA₁, hyA₁⟩ := hy
    have hA₁F : A₁ ∈ F := by
      rcases hA₁ with hA₁ | hA₁
      · exact absurd (hsd.2 ▸ ⟨A₁, hA₁, hyA₁⟩ : y ∈ ⋃₀ G) hyG
      · exact hA₁.1
    obtain ⟨A₀, hA₀, hyA₀, hmin⟩ := hF.1 y A₁ hA₁F hyA₁
    refine ⟨A₀, Or.inr ⟨hA₀, fun h => hyG ⟨A₀, h, hyA₀⟩⟩, hyA₀, fun B hB hyB => ?_,
      fun x hx => (specLe_iff_of_least hA₀ hyA₀ hmin).2 hx⟩
    rcases hB with hB | hB
    · exact absurd (hsd.2 ▸ ⟨B, hB, hyB⟩ : y ∈ ⋃₀ G) hyG
    · exact hmin B hB.1 hyB

/-- Page 30, a): `F' = G' ∪ (F ∖ G)` is a figure. -/
@[montpellier "156-5, 30"]
theorem admissible_extend (hF : Admissible F) (hG' : Admissible G') (hGF : SubFig G F)
    (hsd : Subd G' G) : Admissible (extend F G G') := by
  refine ⟨fun x A hA hxA => ?_, fun A hA => ?_⟩
  · obtain ⟨A₀, hA₀, hxA₀, hmin, -⟩ := extend_least hF hG' hGF hsd ⟨A, hA, hxA⟩
    exact ⟨A₀, hA₀, hxA₀, hmin⟩
  rcases hA with hA | hA
  · rw [← stratum_subFig (subFig_extend hF hGF hsd) hA]
    exact hG'.2 A hA
  · obtain ⟨z, hz⟩ := hF.2 A hA.1
    refine ⟨z, hz.1, ?_⟩
    rintro ⟨B, ⟨hB, hBA⟩, hzB⟩
    rcases hB with hB | hB
    · obtain ⟨D, hD, hzD⟩ := (hsd.2 ▸ ⟨B, hB, hzB⟩ : z ∈ ⋃₀ G)
      exact hA.2 (hGF.2 D hD A hA.1 (least_of_mem_stratum hF.alpha hA.1 hz D (hGF.1 hD) hzD))
    · exact hz.2 ⟨B, ⟨hB.1, hBA⟩, hzB⟩

/-- Pages 30–31, b) and c): `F' = G' ∪ (F ∖ G)` subdivides `F` and induces `G'` on `G`. The
refinement is checked on the preorders (form b'') of the margin of page 21) rather than in
form a) as on the page. -/
@[montpellier "156-5, 30–31"]
theorem subd_extend (hF : Admissible F) (hG' : Admissible G') (hGF : SubFig G F)
    (hsd : Subd G' G) : Subd (extend F G G') F ∧ SubFig G' (extend F G G') := by
  have hE := admissible_extend hF hG' hGF hsd
  have hS : ⋃₀ extend F G G' = ⋃₀ F := by
    rw [extend, Set.sUnion_union, hsd.2, ← Set.sUnion_union, Set.union_sdiff_cancel hGF.1]
  refine ⟨⟨(raff_iff_spec hE hF).2 ⟨hS.le, fun x y hy hxy => ?_⟩, hS⟩, subFig_extend hF hGF hsd⟩
  obtain ⟨A₀, hA₀, hyA₀, -, hsp⟩ := extend_least hF hG' hGF hsd hy
  exact hsp x (hxy A₀ hA₀ hyA₀)

end Extend

/-! ## The axioms C 5 to C 8 in the set model (pages 15, 26, 29–31) -/

section Axioms

variable {L : Type*}

/-- The subdivision order `≼` on set figures. -/
def sdFig (F G : SetFig L) : Prop := Subd F.val G.val

/-- The empty figure, least element of `(𝔉, ≤)`. -/
def botFig : SetFig L := ⟨∅, admissible_empty⟩

/-- `≼` is an order (page 24, « C'est encore une relation d'ordre »). -/
@[montpellier "156-5, 24"]
theorem setFig_isOrder : Folder156_4.Depart5.IsOrder (sdFig (L := L)) :=
  ⟨fun F => ⟨raff_refl F.property, rfl⟩,
    fun F G H h1 h2 => ⟨raff_trans F.property G.property H.property h1.1 h2.1, h1.2.trans h2.2⟩,
    fun F G h1 h2 => Subtype.ext (raff_antisymm F.property G.property h1.1 h2.1)⟩

/-- Page 15: two set figures are disjoint (compatible, with infimum the empty figure) iff their
supports are disjoint. -/
@[montpellier "156-5, 15"]
theorem disj_iff {F G : SetFig L} :
    Folder156_4.Depart5.Disj F G ↔ ⋃₀ F.val ∩ ⋃₀ G.val = ∅ := by
  have hF := F.property
  have hG := G.property
  constructor
  · rintro ⟨hc, hlow⟩
    obtain ⟨hB1, hB2, hB3⟩ :=
      compatB_of_compatA (compatA_of_compatible (compat_iff_compatible.1 hc))
    have hle := hlow ⟨F.val ∩ G.val, admissible_of_subFig hF hB1⟩ hB1 hB2 botFig
    have he : F.val ∩ G.val = ∅ := Set.subset_empty_iff.1 hle.1
    rw [hB3, he, Set.sUnion_empty]
  · intro he
    have hT : ∀ x, x ∉ ⋃₀ F.val ∩ ⋃₀ G.val := fun x hx => by
      rw [he] at hx
      exact hx
    have hempty : ∀ C ⊆ ⋃₀ F.val ∩ ⋃₀ G.val, C = ∅ := fun C hC =>
      Set.eq_empty_of_forall_notMem fun x hx => hT x (hC hx)
    refine ⟨compat_iff_compatible.2 (compatible_of_compatA (compatA_of_compatC hF hG
      ⟨fun x hx => absurd hx (hT x), fun x hx => absurd hx (hT x), fun C hC => ?_⟩)),
      fun H h1 h2 K => ?_⟩
    · rw [hempty C hC]
      exact ⟨fun h => absurd h (empty_not_mem hF), fun h => absurd h (empty_not_mem hG)⟩
    · have hH : H.val = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun A hA => ?_
        have hA0 : A = ∅ := hempty A fun x hx => ⟨⟨A, h1.1 hA, hx⟩, ⟨A, h2.1 hA, hx⟩⟩
        exact empty_not_mem H.property (hA0 ▸ hA)
      refine ⟨fun A hA => ?_, fun A hA => ?_⟩ <;> rw [hH] at hA <;>
        exact absurd hA (Set.notMem_empty A)

/-- **C 5** (page 26) holds in the set model, « trivial, car `|F| = |G|` »: a subdivision has
the same disjoint figures. -/
@[montpellier "156-5, 26"]
theorem setFig_c5 : Folder156_4.Depart5.C5 (sdFig (L := L)) := by
  intro F' F hsd G
  rw [disj_iff, disj_iff, hsd.2]

/-- **C 6 (a)** holds in the set model (5.10, Corollaire of page 29). -/
@[montpellier "156-5, 29"]
theorem setFig_c6a : Folder156_4.Depart5.C6a (sdFig (L := L)) := by
  intro F' F G hsd hGF
  obtain ⟨hI, hsub, hle, -, huniq⟩ := cor_p29 F'.property F.property G.property hsd hGF
  exact ⟨⟨_, hI⟩, ⟨hsub, hle⟩, fun G'' ⟨h1, h2⟩ => Subtype.ext (huniq G''.val h1 h2)⟩

/-- **C 6 (b)** holds in the set model: the strata of the induced subdivision `G'` are the
strata of `F'` refining `G`. Not on the page (its C 6 is not detailed). -/
theorem setFig_c6b : Folder156_4.Depart5.C6b (sdFig (L := L)) := by
  intro F' F G G' hsd hGF hG'G hG'F' X
  have htr := eq_trace F'.property hG'F' hG'G.2
  constructor
  · rintro ⟨hirr, hXG'⟩
    exact ⟨⟨hirr, le_trans hXG' hG'F'⟩, ⟨G', hXG', hG'G⟩⟩
  · rintro ⟨⟨hirr, hXF'⟩, ⟨K, hXK, hKG⟩⟩
    refine ⟨hirr, fun A hA => ?_, fun A hA B hB hBA => hXF'.2 A hA B (hG'F'.1 hB) hBA⟩
    rw [htr]
    exact ⟨hXF'.1 hA, fun x hx => hKG.2 ▸ ⟨A, hXK.1 hA, hx⟩⟩

/-- **C 6 (c)** holds in the set model: for a fixed `F' ≼ F`, the induced subdivision commutes
with suprema. Not on the page. -/
theorem setFig_c6c : Folder156_4.Depart5.C6c (sdFig (L := L)) := by
  intro F' F S G G' hF'F hSF hG hG'G hG'F'
  have hbd : F' ∈ upperBounds {H' : SetFig L | ∃ H ∈ S, sdFig H' H ∧ H' ≤ F'} :=
    fun H' ⟨_, _, _, h⟩ => h
  obtain ⟨hU, hlub⟩ := isLUB_union hbd
  suffices e : G'.val = unionFig {H' : SetFig L | ∃ H ∈ S, sdFig H' H ∧ H' ≤ F'} by
    have : G' = ⟨_, hU⟩ := Subtype.ext e
    rw [this]
    exact hlub
  have hGval := val_eq_union hG
  rw [eq_trace F'.property hG'F' hG'G.2]
  ext A
  constructor
  · rintro ⟨hA, hAG⟩
    obtain ⟨z, hz⟩ := F'.property.2 A hA
    have hzG : z ∈ ⋃₀ G.val := hAG hz.1
    rw [hGval] at hzG
    obtain ⟨B, ⟨H, hH, hBH⟩, hzB⟩ := hzG
    obtain ⟨H', ⟨hH'1, hH'2⟩, -⟩ := setFig_c6a F' F H hF'F (hSF H hH)
    refine ⟨H', ⟨H, hH, hH'1, hH'2⟩, ?_⟩
    rw [eq_trace F'.property hH'2 hH'1.2]
    refine ⟨hA, fun x hx => ⟨B, hBH, ?_⟩⟩
    have hsp := (mem_iff_specLe_of_stratum F'.property hA hz x).1 hx
    exact ((raff_iff_spec F'.property F.property).1 hF'F.1).2 x z ⟨A, hA, hz.1⟩ hsp B
      ((hSF H hH).1 hBH) hzB
  · rintro ⟨H', ⟨H, hH, hH'1, hH'2⟩, hAH'⟩
    refine ⟨hH'2.1 hAH', fun x hx => ?_⟩
    have : x ∈ ⋃₀ H.val := hH'1.2 ▸ ⟨A, hAH', hx⟩
    obtain ⟨B, hB, hxB⟩ := this
    exact ⟨B, (hG.1 hH).1 hB, hxB⟩

/-- **C 7₀** holds in the set model (pages 29–31, « Vérifions … C7 »): for `G ≤ F` and
`G' ≼ G`, the subdivision `G' ∪ (F ∖ G)` of `F` induces `G'`. -/
@[montpellier "156-5, 29–31"]
theorem setFig_c7₀ : Folder156_4.Depart5.C7₀ (sdFig (L := L)) := by
  intro F G G' hGF hsd
  obtain ⟨h1, h2⟩ := subd_extend F.property G'.property hGF hsd
  exact ⟨⟨_, admissible_extend F.property G'.property hGF hsd⟩, h1, h2⟩

/-- **C 8 (0)** holds in the set model, by C 6 (a) (`Folder156_4.Depart5.c8₀_of_c6a`). -/
theorem setFig_c8₀ : Folder156_4.Depart5.C8₀ (sdFig (L := L)) :=
  Folder156_4.Depart5.c8₀_of_c6a setFig_c6a fun F => setFig_isOrder.1 F

/-- **C 8** (gluing of subdivisions, 156-4 page 86) holds in the set model: subdivisions of the
`Fᵢ` that agree on the infima `Fᵢ ∧ Fⱼ` glue to their union, a subdivision of `F = Sup Fᵢ`.
Page 26 says « C8 trivial » without stating it. -/
theorem setFig_c8 : Folder156_4.Depart5.C8 (sdFig (L := L)) := by
  intro S sub F hF hsub hagree
  have hSF : ∀ H ∈ S, H ≤ F := fun H hH => hF.1 hH
  have hFval := val_eq_union hF
  -- a member of `sub H` inside `|H₁|` is a member of `sub H₁`
  have key : ∀ H ∈ S, ∀ H₁ ∈ S, ∀ A ∈ (sub H).val, A ⊆ ⋃₀ H₁.val → A ∈ (sub H₁).val := by
    intro H hH H₁ hH₁ A hA hAH₁
    have hc : Compatible H.val H₁.val := ⟨F.val, F.property, hSF H hH, hSF H₁ hH₁⟩
    obtain ⟨hB1, hB2, hB3⟩ := compatB_of_compatA (compatA_of_compatible hc)
    let K : SetFig L := ⟨H.val ∩ H₁.val, admissible_of_subFig H.property hB1⟩
    have hKv : K.val = H.val ∩ H₁.val := rfl
    have hK : IsGLB {H, H₁} K := by
      refine ⟨?_, fun M hM => ?_⟩
      · rintro X (rfl | rfl)
        exacts [hB1, hB2]
      · have h1 : M ≤ H := hM (Set.mem_insert _ _)
        have h2 : M ≤ H₁ := hM (Set.mem_insert_of_mem _ rfl)
        exact ⟨fun A hA => ⟨h1.1 hA, h2.1 hA⟩, fun A hA B hB hBA => h1.2 A hA B hB.1 hBA⟩
    obtain ⟨K', ⟨hK'1, hK'2⟩, -⟩ := setFig_c6a (sub H) H K (hsub H hH) hB1
    have hK'3 := ((hagree H hH H₁ hH₁ K hK K').1 ⟨hK'1, hK'2⟩).2
    have hAK' : A ∈ K'.val := by
      rw [eq_trace (sub H).property hK'2 hK'1.2, hKv, ← hB3]
      refine ⟨hA, fun x hx => ⟨?_, hAH₁ hx⟩⟩
      rw [← (hsub H hH).2]
      exact ⟨A, hA, hx⟩
    exact hK'3.1 hAK'
  have hraffF : ∀ H ∈ S, Raff (sub H).val F.val := fun H hH =>
    raff_trans (sub H).property H.property F.property (hsub H hH).1
      (raff_of_subFig H.property F.property (hSF H hH))
  have leastsub : ∀ H ∈ S, ∀ x, ∀ A₀ ∈ (sub H).val, x ∈ A₀ →
      (∀ B ∈ (sub H).val, x ∈ B → A₀ ⊆ B) → ∀ C ∈ F.val, x ∈ C → A₀ ⊆ C := by
    intro H hH x A₀ hA₀ hx hmin C hC hxC w hw
    exact ((raff_iff_spec (sub H).property F.property).1 (hraffF H hH)).2 w x ⟨A₀, hA₀, hx⟩
      ((specLe_iff_of_least hA₀ hx hmin).2 hw) C hC hxC
  have hsubU : ∀ H ∈ S, SubFig (sub H).val (unionFig (sub '' S)) := by
    intro H hH
    refine ⟨fun A hA => ⟨sub H, ⟨H, hH, rfl⟩, hA⟩, ?_⟩
    rintro A hA B ⟨X, ⟨H₁, hH₁, rfl⟩, hB⟩ hBA
    refine key H₁ hH₁ H hH B hB fun x hx => ?_
    rw [← (hsub H hH).2]
    exact ⟨A, hA, hBA hx⟩
  have hU : Admissible (unionFig (sub '' S)) := by
    refine ⟨?_, ?_⟩
    · rintro x A ⟨X, ⟨H, hH, rfl⟩, hA⟩ hxA
      obtain ⟨A₀, hA₀, hxA₀, hmin⟩ := (sub H).property.1 x A hA hxA
      refine ⟨A₀, ⟨sub H, ⟨H, hH, rfl⟩, hA₀⟩, hxA₀, ?_⟩
      rintro B ⟨Y, ⟨H₁, hH₁, rfl⟩, hB⟩ hxB
      obtain ⟨B₀, hB₀, hxB₀, hminB⟩ := (sub H₁).property.1 x B hB hxB
      have hxH : x ∈ ⋃₀ H.val := by
        rw [← (hsub H hH).2]
        exact ⟨A, hA, hxA⟩
      obtain ⟨C, hC, hxC⟩ := hxH
      have hB₀C := leastsub H₁ hH₁ x B₀ hB₀ hxB₀ hminB C ((hSF H hH).1 hC) hxC
      have hB₀H : B₀ ∈ (sub H).val :=
        key H₁ hH₁ H hH B₀ hB₀ (hB₀C.trans (Set.subset_sUnion_of_mem hC))
      exact (hmin B₀ hB₀H hxB₀).trans (hminB B hB hxB)
    · rintro A ⟨X, ⟨H, hH, rfl⟩, hA⟩
      rw [← stratum_subFig (hsubU H hH) hA]
      exact (sub H).property.2 A hA
  have hS : ⋃₀ unionFig (sub '' S) = ⋃₀ F.val := by
    refine Set.Subset.antisymm ?_ fun x hx => ?_
    · rintro x ⟨A, ⟨X, ⟨H, hH, rfl⟩, hA⟩, hxA⟩
      have : x ∈ ⋃₀ H.val := by
        rw [← (hsub H hH).2]
        exact ⟨A, hA, hxA⟩
      exact Set.sUnion_mono (hSF H hH).1 this
    · rw [hFval] at hx
      obtain ⟨B, ⟨H, hH, hB⟩, hxB⟩ := hx
      have : x ∈ ⋃₀ (sub H).val := by
        rw [(hsub H hH).2]
        exact ⟨B, hB, hxB⟩
      obtain ⟨A, hA, hxA⟩ := this
      exact ⟨A, ⟨sub H, ⟨H, hH, rfl⟩, hA⟩, hxA⟩
  refine ⟨⟨_, hU⟩, ⟨?_, fun K hK => ?_⟩, ⟨(raff_iff_spec hU F.property).2 ⟨hS.le, ?_⟩, hS⟩⟩
  · rintro X ⟨H, hH, rfl⟩
    exact hsubU H hH
  · exact ⟨fun A ⟨X, hX, hA⟩ => (hK hX).1 hA,
      fun A ⟨X, hX, hA⟩ B hB hBA => ⟨X, hX, (hK hX).2 A hA B hB hBA⟩⟩
  · rintro x y ⟨A, ⟨X, ⟨H, hH, rfl⟩, hA⟩, hyA⟩ hxy
    exact ((raff_iff_spec (sub H).property F.property).1 (hraffF H hH)).2 x y ⟨A, hA, hyA⟩
      (specLe_mono (hsubU H hH).1 hxy)

/-- The set model (pages 10–31): the set figures, ordered by sub-figure and by subdivision,
satisfy the axioms C 1, C 2, C 3, C 5, C 6 (a), (b), (c), C 7₀, C 8 (0) and C 8 of the fifth
start of folder 156-4, and `≼` is an order. C 4 fails (`not_C4`). -/
theorem setFig_axioms :
    Folder156_4.Depart5.IsOrder (sdFig (L := L)) ∧ Folder156_4.Depart5.C1 (SetFig L) ∧
      Folder156_4.Depart5.C2 (SetFig L) ∧ Folder156_4.Depart5.C3 (SetFig L) ∧
      Folder156_4.Depart5.C5 (sdFig (L := L)) ∧ Folder156_4.Depart5.C6a (sdFig (L := L)) ∧
      Folder156_4.Depart5.C6b (sdFig (L := L)) ∧ Folder156_4.Depart5.C6c (sdFig (L := L)) ∧
      Folder156_4.Depart5.C7₀ (sdFig (L := L)) ∧ Folder156_4.Depart5.C8₀ (sdFig (L := L)) ∧
      Folder156_4.Depart5.C8 (sdFig (L := L)) :=
  ⟨setFig_isOrder, setFig_c1, setFig_c2, setFig_c3, setFig_c5, setFig_c6a, setFig_c6b,
    setFig_c6c, setFig_c7₀, setFig_c8₀, setFig_c8⟩

end Axioms

/-! ## The Lemma of page 40 for arbitrary topological spaces (5.12) -/

section GlueTop

open Topology

variable {S : Type*} (τ : TopologicalSpace S) (T : Set S) (τ₀ : TopologicalSpace T)

/-- Point (b) of the Lemma of page 40: the conditions 1°) `X ∩ U` is closed in `(U, τ|U)`,
`U = S ∖ T`; 2°) `X ∩ T` is closed in `(T, τ'₀)`; 3°) `closure_τ (X ∩ U) ∩ T ⊂ X ∩ T`. -/
@[montpellier "156-5, 40"]
def GlueClosed (X : Set S) : Prop :=
  IsClosed[τ.induced ((↑) : ↥Tᶜ → S)] ((↑) ⁻¹' X : Set ↥Tᶜ) ∧
    IsClosed[τ₀] ((↑) ⁻¹' X : Set T) ∧ closure[τ] (X ∩ Tᶜ) ∩ T ⊆ X ∩ T

/-- The set `𝔗` of the Lemma of page 40: the topologies on `S` finer than `τ` inducing `τ'₀`
on `T`. In Mathlib's order on topologies, finer is smaller. -/
@[montpellier "156-5, 40"]
def topSet : Set (TopologicalSpace S) :=
  {t | t ≤ τ ∧ t.induced ((↑) : T → S) = τ₀}

/-- The topology `τ'` of the Lemma of page 40, given by its closed sets: `X ∩ T` closed for
`τ'₀` and `closure_τ (X ∖ T) ⊂ X` (equivalent to 1°)–3°) of (b), `lemma_p40_b`). -/
@[instance_reducible]
def glueTop : TopologicalSpace S :=
  TopologicalSpace.ofClosed
    {X | IsClosed[τ₀] ((↑) ⁻¹' X : Set T) ∧ closure[τ] (X ∩ Tᶜ) ⊆ X}
    ⟨by
      let _ := τ₀
      rw [Set.preimage_empty]
      exact isClosed_empty, by
      let _ := τ
      rw [Set.empty_inter, closure_empty]⟩
    (fun A hA => ⟨by
      let _ := τ₀
      rw [Set.preimage_sInter]
      exact isClosed_biInter fun X hX => (hA hX).1, by
      let _ := τ
      exact Set.subset_sInter fun X hX =>
        (closure_mono (Set.inter_subset_inter_left _ (Set.sInter_subset_of_mem hX))).trans
          (hA hX).2⟩)
    (fun X hX Y hY => ⟨by
      let _ := τ₀
      rw [Set.preimage_union]
      exact hX.1.union hY.1, by
      let _ := τ
      rw [Set.union_inter_distrib_right, closure_union]
      exact Set.union_subset_union hX.2 hY.2⟩)

variable {τ T τ₀}

theorem isClosed_glueTop_iff {X : Set S} :
    IsClosed[glueTop τ T τ₀] X ↔
      IsClosed[τ₀] ((↑) ⁻¹' X : Set T) ∧ closure[τ] (X ∩ Tᶜ) ⊆ X := by
  let _ := glueTop τ T τ₀
  rw [← isOpen_compl_iff]
  change Xᶜᶜ ∈ {X | IsClosed[τ₀] ((↑) ⁻¹' X : Set T) ∧ closure[τ] (X ∩ Tᶜ) ⊆ X} ↔ _
  rw [compl_compl]
  rfl

theorem le_of_isClosed {t s : TopologicalSpace S} (h : ∀ X, IsClosed[s] X → IsClosed[t] X) :
    t ≤ s :=
  TopologicalSpace.le_def.2 fun U hU => by
    have hc : IsClosed[s] Uᶜ := by
      let _ := s
      exact isClosed_compl_iff.2 hU
    have := h _ hc
    let _ := t
    exact isClosed_compl_iff.1 this

/-- **Lemme** (page 40) (5.12), point (b): for `T` closed in `(S, τ)`, a part `X` is closed for
`τ'` iff it satisfies 1°), 2°), 3°). (The hypothesis that `T` is closed is not needed for
this equivalence.) -/
@[montpellier "156-5, 40"]
theorem lemma_p40_b (X : Set S) : IsClosed[glueTop τ T τ₀] X ↔ GlueClosed τ T τ₀ X := by
  rw [isClosed_glueTop_iff]
  let _ := τ
  constructor
  · rintro ⟨h2, h3⟩
    refine ⟨isClosed_induced_iff.2 ⟨closure (X ∩ Tᶜ), isClosed_closure,
      Set.ext fun q => ⟨fun hq => h3 hq, fun hq => subset_closure ⟨hq, q.property⟩⟩⟩, h2,
      fun p hp => ⟨h3 hp.1, hp.2⟩⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h2, fun p hp => ?_⟩
    by_cases hpT : p ∈ T
    · exact (h3 ⟨hp, hpT⟩).1
    obtain ⟨Z, hZ, hZe⟩ := isClosed_induced_iff.1 h1
    have hXZ : X ∩ Tᶜ ⊆ Z := fun q hq => by
      have : (⟨q, hq.right⟩ : ↥Tᶜ) ∈ (↑) ⁻¹' Z := hZe ▸ hq.1
      exact this
    have hpZ : p ∈ Z := closure_minimal hXZ hZ hp
    have : (⟨p, hpT⟩ : ↥Tᶜ) ∈ (↑) ⁻¹' X := hZe ▸ hpZ
    exact this

/-- **Lemme** (page 40) (5.12), point (a): for `T` closed in `(S, τ)` and `τ'₀` finer than the
topology induced on `T`, `τ'` belongs to `𝔗` and is the least fine element of `𝔗` (the
greatest for Mathlib's order). As on pages 42–43: a closed set of `τ'` is
`(X ∩ T) ∪ closure_τ (X ∖ T)`, closed for every topology of `𝔗`. -/
@[montpellier "156-5, 40"]
theorem lemma_p40_a (hT : IsClosed[τ] T) (h₀ : τ₀ ≤ τ.induced ((↑) : T → S)) :
    IsGreatest (topSet τ T τ₀) (glueTop τ T τ₀) := by
  refine ⟨⟨le_of_isClosed fun X hX => ?_, TopologicalSpace.ext_isClosed fun s => ?_⟩,
    fun t ht => le_of_isClosed fun X hX => ?_⟩
  · refine isClosed_glueTop_iff.2 ⟨IsClosed.mono ?_ h₀, ?_⟩
    · let _ := τ
      exact isClosed_induced_iff.2 ⟨X, hX, rfl⟩
    · let _ := τ
      exact closure_minimal Set.inter_subset_left hX
  · have e : IsClosed[(glueTop τ T τ₀).induced ((↑) : T → S)] s ↔
        ∃ Z, IsClosed[glueTop τ T τ₀] Z ∧ (↑) ⁻¹' Z = s := by
      let _ := glueTop τ T τ₀
      exact isClosed_induced_iff
    rw [e]
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      exact (isClosed_glueTop_iff.1 hZ).1
    · intro hs
      refine ⟨(↑) '' s, isClosed_glueTop_iff.2 ⟨?_, ?_⟩, Subtype.val_injective.preimage_image s⟩
      · rwa [Subtype.val_injective.preimage_image]
      · have : ((↑) '' s : Set S) ∩ Tᶜ = ∅ := by
          ext p
          simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_compl_iff, Set.mem_empty_iff_false,
            iff_false, not_and]
          rintro ⟨q, -, rfl⟩
          exact not_not.2 q.property
        rw [this]
        let _ := τ
        rw [closure_empty]
        exact Set.empty_subset _
  · obtain ⟨hX2, hX3⟩ := isClosed_glueTop_iff.1 hX
    obtain ⟨htτ, ht₀⟩ := ht
    have hX2' : IsClosed[t.induced ((↑) : T → S)] ((↑) ⁻¹' X : Set T) := ht₀ ▸ hX2
    have hcl : IsClosed[τ] (closure[τ] (X ∩ Tᶜ)) := by
      let _ := τ
      exact isClosed_closure
    have hsub : X ∩ Tᶜ ⊆ closure[τ] (X ∩ Tᶜ) := by
      let _ := τ
      exact subset_closure
    have hTt : IsClosed[t] T := IsClosed.mono hT htτ
    have hclt : IsClosed[t] (closure[τ] (X ∩ Tᶜ)) := IsClosed.mono hcl htτ
    let _ := t
    obtain ⟨Z, hZ, hZe⟩ := isClosed_induced_iff.1 hX2'
    have : X = (Z ∩ T) ∪ closure[τ] (X ∩ Tᶜ) := by
      ext p
      constructor
      · intro hp
        by_cases hpT : p ∈ T
        · left
          have : (⟨p, hpT⟩ : T) ∈ (↑) ⁻¹' X := hp
          rw [← hZe] at this
          exact ⟨this, hpT⟩
        · exact Or.inr (hsub ⟨hp, hpT⟩)
      · rintro (⟨hpZ, hpT⟩ | hp)
        · have : (⟨p, hpT⟩ : T) ∈ (↑) ⁻¹' Z := hpZ
          rw [hZe] at this
          exact this
        · exact hX3 hp
    rw [this]
    exact (hZ.inter hTt).union hclt

/-- **Lemme** (page 40) (5.12), point (c) (top of page 41): the closed sets of `τ'` correspond
to the pairs `(B, A_U)`, `B` closed in `(T, τ'₀)`, `A_U` closed in `(U, τ|U)`, with
`closure_τ A_U ∩ T ⊂ B`, by `X ↦ (X ∩ T, X ∩ U)` and `(B, A_U) ↦ B ∪ A_U`. -/
@[montpellier "156-5, 40–41"]
theorem lemma_p40_c {B A : Set S} (hB : B ⊆ T) (hA : A ⊆ Tᶜ) :
    IsClosed[glueTop τ T τ₀] (B ∪ A) ↔
      IsClosed[τ₀] ((↑) ⁻¹' B : Set T) ∧
        IsClosed[τ.induced ((↑) : ↥Tᶜ → S)] ((↑) ⁻¹' A : Set ↥Tᶜ) ∧ closure[τ] A ∩ T ⊆ B := by
  have e1 : (B ∪ A) ∩ Tᶜ = A := by
    ext p
    constructor
    · rintro ⟨hp | hp, hpT⟩
      · exact absurd (hB hp) hpT
      · exact hp
    · exact fun hp => ⟨Or.inr hp, hA hp⟩
  have e2 : (B ∪ A) ∩ T = B := by
    ext p
    constructor
    · rintro ⟨hp | hp, hpT⟩
      · exact hp
      · exact absurd hpT (hA hp)
    · exact fun hp => ⟨Or.inl hp, hB hp⟩
  have e3 : ((↑) ⁻¹' (B ∪ A) : Set T) = (↑) ⁻¹' B := by
    ext q
    exact ⟨fun h => h.resolve_right fun h' => hA h' q.property, Or.inl⟩
  have e4 : ((↑) ⁻¹' (B ∪ A) : Set ↥Tᶜ) = (↑) ⁻¹' A := by
    ext q
    exact ⟨fun h => h.resolve_left fun h' => q.property (hB h'), Or.inr⟩
  rw [lemma_p40_b, GlueClosed, e1, e2, e3, e4]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- Every closed set of `τ'` is `(X ∩ T) ∪ (X ∩ U)`: the map of point (c) is injective. -/
theorem lemma_p40_c_decomp (X : Set S) : X = (X ∩ T) ∪ (X ∩ Tᶜ) :=
  (Set.inter_union_compl X T).symm

theorem isClosed_preimage_sUnion_of_alexandrov (hτ₀ : @AlexandrovDiscrete T τ₀)
    (𝒞 : Set (Set S)) (h : ∀ X ∈ 𝒞, IsClosed[τ₀] ((↑) ⁻¹' X : Set T)) :
    IsClosed[τ₀] ((↑) ⁻¹' ⋃₀ 𝒞 : Set T) := by
  let _ := τ₀
  rw [Set.preimage_sUnion]
  exact isClosed_iUnion₂ h

theorem closure_subset_sUnion_of_alexandrov (hτ : @AlexandrovDiscrete S τ) (𝒞 : Set (Set S))
    (h : ∀ X ∈ 𝒞, closure[τ] (X ∩ Tᶜ) ⊆ X) : closure[τ] (⋃₀ 𝒞 ∩ Tᶜ) ⊆ ⋃₀ 𝒞 := by
  let _ := τ
  refine (closure_minimal (t := ⋃ X ∈ 𝒞, closure (X ∩ Tᶜ)) ?_
    (isClosed_iUnion₂ fun X _ => isClosed_closure)).trans ?_
  · rintro p ⟨⟨X, hX, hpX⟩, hpT⟩
    exact Set.mem_biUnion hX (subset_closure ⟨hpX, hpT⟩)
  · exact Set.iUnion₂_subset fun X hX => (h X hX).trans (Set.subset_sUnion_of_mem hX)

/-- **Lemme** (page 40) (5.12), the first assertion of point (d) (page 41): if `τ` and `τ'₀`
are ultra-topologies (Alexandrov topologies), so is `τ'`. The description of its preorder is
`glue` (`glue_admits`, `le_glue`). -/
@[montpellier "156-5, 41"]
theorem lemma_p40_d (hτ : @AlexandrovDiscrete S τ) (hτ₀ : @AlexandrovDiscrete T τ₀) :
    @AlexandrovDiscrete S (glueTop τ T τ₀) := by
  have hcl : ∀ 𝒞 : Set (Set S), (∀ X ∈ 𝒞, IsClosed[glueTop τ T τ₀] X) →
      IsClosed[glueTop τ T τ₀] (⋃₀ 𝒞) := fun 𝒞 h𝒞 => isClosed_glueTop_iff.2
    ⟨isClosed_preimage_sUnion_of_alexandrov hτ₀ _ fun X hX => (isClosed_glueTop_iff.1 (h𝒞 X hX)).1,
      closure_subset_sUnion_of_alexandrov hτ _ fun X hX => (isClosed_glueTop_iff.1 (h𝒞 X hX)).2⟩
  let _ := glueTop τ T τ₀
  refine ⟨fun 𝒰 h𝒰 => ?_⟩
  rw [← compl_compl (⋂₀ 𝒰), isOpen_compl_iff, Set.compl_sInter]
  refine hcl _ ?_
  rintro X ⟨U, hU, rfl⟩
  exact isClosed_compl_iff.2 (h𝒰 U hU)

end GlueTop

/-! ## The homotopical Corollaire of page 46 (5.13) -/

section Cor46

variable {α : Type*} {r r₀ : α → α → Prop} {T : Set α}

/-- **Corollaire** (page 46) (5.13), in the preorder encoding of `Folder156_5.lean`
(ultra-topologies as preorders on `S`, so that `I`, `I'` are replaced by `S` with the preorders
`r` of `τ` and `glue r T r₀` of `τ'`): the fibre `φ⁻¹(I_{≤x})` is `{s | r s x}` with the
preorder of `τ'`, and `φ*⁻¹(J_{≤x})`, `x ∈ J`, is `{s ∈ T | r s x}` with `r₀`. For any property
`P` of a part with a preorder that depends only on the preorder induced on the part and holds
when the part has a greatest element (« faiblement contractile » is such a property), if the
fibres of `φ*` have `P`, so do those of `φ`. As on the page: over `x ∉ T` the fibre has the
greatest element `x`. Weak contractibility itself is in `Folder156_5Weak.lean`
(`cor_p46_weak`). -/
@[montpellier "156-5, 46"]
theorem cor_p46 (hr : IsPre r) (hT : DownClosed r T) (P : (α → α → Prop) → Set α → Prop)
    (hP : ∀ p q Z, (∀ x ∈ Z, ∀ y ∈ Z, (p x y ↔ q x y)) → P p Z → P q Z)
    (htop : ∀ p Z, ∀ z ∈ Z, (∀ x ∈ Z, p x z) → P p Z)
    (h : ∀ x ∈ T, P r₀ {s | s ∈ T ∧ r s x}) (x : α) : P (glue r T r₀) {s | r s x} := by
  by_cases hx : x ∈ T
  · have e : {s | r s x} = {s | s ∈ T ∧ r s x} :=
      Set.ext fun s => ⟨fun hs => ⟨hT s x hs hx, hs⟩, fun hs => hs.2⟩
    rw [e]
    refine hP r₀ _ _ (fun s hs s' hs' => ⟨fun h' => Or.inl ⟨hs.1, hs'.1, h'⟩, ?_⟩) (h x hx)
    rintro (⟨-, -, h'⟩ | ⟨h', -⟩)
    · exact h'
    · exact absurd hs'.1 h'
  · exact htop _ _ x (hr.1 x) fun s hs => (glue_of_not_mem hx s).2 hs

end Cor46

end Grothendieck.Folder156_5
