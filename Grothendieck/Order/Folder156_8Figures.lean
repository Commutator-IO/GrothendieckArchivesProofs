/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_8Magasin
public import Mathlib.Data.Set.Lattice.Indexed
import Grothendieck.Attr

/-!
# Folder 156-8, pages 8–39: figures, refinements, indexed figures, morphisms of magasins

Chapter VIII of *Vers une géométrie des formes* (« Analysis situs, quatrième mouture »,
26 June – 4 July 1986) works in a magasin `(𝓜, ≤, ≪, |∘|)` subject to Mag 1 – Mag 4 of page 7
(`IsMagasin`, in `Folder156_8`). Page 8 defines the *figures* (parts closed for `≤` formed of
pairwise compatible elements, today: subcomplexes), pages 11–13 the restriction and the gluing
of refinements of figures, pages 33–35 the trivial magasins and the figures indexed by an
ordered set, pages 35–37 the morphisms of magasins, page 39 the magasins in which `|∘|` comes
from `≪̊` (the « faithful » magasins of the table of page 2).

**What the formalisation finds.** Every statement of these pages that we treat holds in
`Fig(𝓜)` under Mag 1 – Mag 4, as stated.

* The gluing of refinements (page 12, Proposition 4), marked *suspect* in the inventory: the
  union of a compatible family of refinements *is* a figure. No axiom is missing: two faces
  `Y₁ ∈ Gᵢ`, `Y₂ ∈ Gⱼ` lie interiorly in `X₁ ∈ Fᵢ`, `X₂ ∈ Fⱼ` (Mag 2); if `X₁ ≠ X₂` they are
  compatible elements of the figure `F`, hence interiorly disjoint (Proposition 2), and Mag 3
  separates `Y₁`, `Y₂`; if `X₁ = X₂ ∈ Fᵢ ∩ Fⱼ`, the gluing condition puts `Y₂` in `Gᵢ` and the
  figure `Gᵢ` separates them. The further axiom that page 19 asks for concerns an *atelier*
  (a family of figures stable only under finite unions), not `Fig(𝓜)`.
* Proposition 5 (page 12), without proof on the page, follows by the same case split; the
  marginal arrow « demande prop. 4 » is right about the method.
* Proposition 3 (page 11): the restriction `G | F' = G ∩ Omb(F')` is the infimum of `G` and `F'`
  for `≪` among *all* figures (`figRef_restr_of_figRef`; `≪` is an order on figures,
  `figRef_antisymm`), which is what the page's name `Inf^≪(F', G)` says and more than the reading
  establishes. Its commutation with intersections needs neither `G ≪ F` nor anything else than
  Corollary 2 of page 9.

## Main results

* Page 8: `IsFigure`, `FigCompat` (`F ≶ G`), `FigRef` (`G ≪ F`), `Par`, `FigPar` (`∥`, page 7 and
  11); `figCompat_iff_isFigure_union` (`F ≶ G ⇔ F ∪ G ∈ Fig`).
* Page 10, Proposition `2_F`: `figRef_iff_subset_of_figCompat`. Page 11, Proposition 2 b):
  `figCompat_iUnion_iff`; the equivalence of page 11 for `∥`: `figPar_iff`.
* **8.7**, page 11, Proposition 3: `restr` (`G | F'`), `isFigure_restr`, `figRef_restr`,
  `subset_restr` (the largest subfigure of `G` refining `F'`), `figRef_restr_of_figRef`
  (`G | F' = Inf^≪(F', G)`), `figRef_antisymm`, `restr_mono`, `restr_iUnion`, `restr_iInter`
  (commutation with Sup and with non-empty Inf); page 12, Corollary 1: `restr_of_subset`.
* **8.8**, page 12, Proposition 4: `restr_mem_raff`, `eq_of_restr_eq` (injectivity),
  `raff_glue` (exactness); Corollary 1, `Raff F = lim_{X ∈ F} Raff (X̃)`: `raff_eq_of_restr_tilde`,
  `raff_glue_tilde`.
* **8.9**, page 12, Proposition 5: `figCompat_iff_restr` (a), `figPar_iff_restr` (b); its two
  corollaries `figPar_of_restr_eq_empty` and `figPar_raff` (the case `L = ∅`).
* Page 33, trivial magasins: `trivial_isMagasin`, `trivial_isMagasin'`, `trivial_intLe_iff`,
  `trivial_compat`, `trivial_par_iff`.
* **8.10**, pages 33–35: `IsIndexedFigure`, `isIndexedFigure_iff` (the proposition: a), b), c)).
* **8.11**, pages 35–37: `IsMorphism` (conditions a) – d)); `morphism_map_ref` (`≪` is
  preserved); `morphism_cor1` … `morphism_cor6` (Corollaries 1 – 6); `injective_of_trivial` (the
  NB of page 35).
* Page 38: `not_exists_intLe_of_dis` (`X |∘| Y` ⇒ no common `≪̊`-minorant).
* **8.12**, page 39: `disOf` (the relation (*)), `isMagasin'_disOf_iff` (the proposition: these
  are exactly the `(𝓜, ≤, ≪̊)` with Mag 1′, Mag 2′), `isFidele_disOf`, `dis_iff_disOf`.

## What differs from the page

* Page 11, Proposition 3: the page first asks `F ≶ G` and strikes it; nothing of it is used.
  The commutation with Inf is stated for non-empty families (for the empty family the infimum
  of the subfigures of `F` is `F`, not `⋂ ∅`).
* Page 12, the corollary of Proposition 5 reads « for every `G' ≤ G` » (our transcription;
  the second transcription has « `G ≤ G` », a slip); we prove it for every refinement `G' ≪ G`,
  which contains the case `G' ≤ G`.
* Pages 36–37, Corollaries 1 and 2: proved directly from a), c), d), not by way of the
  proposition of page 34 (Corollary 1) or of the figure `X̃ ∪ Ỹ` (Corollary 2); Corollary 2 needs
  no axiom at all. Corollary 5: the horizontal arrows of the square are read as
  `X ↦ the element of G̃ in which X is interior` (Mag 2), and the commutativity as: `φ Y` is the
  only element of `φ(G)` in which `φ X` is interior. Corollary 6 (« compatibility with the
  induced refinement ») is read as `φ (G | F') = φ G | φ F'`.
* Page 39: the proposition is stated with `IsMagasin'` (Mag 1′ – Mag 4′ of page 30), the
  primitive relations being `≤` and `≪̊`.

## Where the two transcriptions differ

* Page 12, margin by Proposition 5: « demande prop. 4 » (ours) / « descend après prop 4 »
  (the second transcription, Book V). Proposition 4 is used in neither direction by our proof
  of Proposition 5, which only repeats its case split.
* Page 11, Proposition 3: our transcription has « est croissante et » struck and « commutant
  aux » added; the second keeps « est croissant et » as an insertion. `restr_mono` covers both.
* Page 35: « Morphismes de magasins » / « Morphismes de maquettes »; the section before it
  « Variantes polyidéales » / « Variante polyédrale ». The NB of page 35: « signifient que φ
  injective » (ours, uncertain) / « impliquent φ injective » (second); `injective_of_trivial`.
* Page 37, margin: « on devrait plutôt supposer » / « on n'a pas supposé pourtant » that
  `φ X |∘| φ Y ⇒ X |∘| Y`: same formula, opposite tone; not formalised.
* Page 39: « Mag 4′ résulte de Mag 2′ a) ! » is struck in ours and inserted in the second;
  `isMagasin'_disOf_iff` proves it (field `mag4'`).
* Page 9, Corollary 1 (`X ≪ Y` / `X ≤ Y`) is in `Folder156_8` (`le_of_compat_of_intLe` gives the
  form with `≤`, `ref_iff_of_compat_of_intLe` the form with `≪`).

## Not formalised

* Page 11, Proposition 1 (formal properties of `Fig(𝓜)`, mostly illegible) and page 13,
  Corollary 2 (tests on the restrictions `G | Fᵢ`).
* Page 38, the remark that two distinct lieux need not be disjoint (no model given).

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter VIII, « Analysis situs (quatrième
  mouture) », Folder 156-8, pp. 7–13, 30, 33–39 (transcription
  `transcripts/156-8/batch-01.fr.tex`, `batch-02.fr.tex`; reading
  `transcripts/156-8/156-8.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_8

/-! ## Figures (pages 7, 8, 10 and 11) -/

section Figures

variable {M : Type*} {le ref dis : M → M → Prop}

/-- A part of `𝓜` closed for `≤` (« fermé dans `𝓜` pour `≤` », page 8). -/
def IsFerme (le : M → M → Prop) (F : Set M) : Prop := ∀ X ∈ F, ∀ Y, le Y X → Y ∈ F

/-- A *figure* (page 8): a part closed for `≤` whose elements are pairwise compatible. -/
@[montpellier "156-8, 8"]
def IsFigure (le dis : M → M → Prop) (F : Set M) : Prop :=
  IsFerme le F ∧ ∀ X ∈ F, ∀ Y ∈ F, Compat le dis X Y

/-- `X ∥ Y` (page 7): every face of `X` is interiorly disjoint from every face of `Y`. -/
@[montpellier "156-8, 7"]
def Par (le dis : M → M → Prop) (X Y : M) : Prop := ∀ X' Y', le X' X → le Y' Y → dis X' Y'

/-- `F ≶ G` for figures (page 8): `X ≶ Y` for all `X ∈ F`, `Y ∈ G`. -/
@[montpellier "156-8, 8"]
def FigCompat (le dis : M → M → Prop) (F G : Set M) : Prop := ∀ X ∈ F, ∀ Y ∈ G, Compat le dis X Y

/-- `F ∥ G` for figures (page 11): `X ∥ Y` for all `X ∈ F`, `Y ∈ G`. -/
@[montpellier "156-8, 11"]
def FigPar (le dis : M → M → Prop) (F G : Set M) : Prop := ∀ X ∈ F, ∀ Y ∈ G, Par le dis X Y

/-- `G ≪ F` for figures (page 8): every element of `G` refines an element of `F`. -/
@[montpellier "156-8, 8"]
def FigRef (ref : M → M → Prop) (G F : Set M) : Prop := ∀ Y ∈ G, ∃ X ∈ F, ref Y X

/-- Mag 2 inside a closed part: `Y ≪ X ∈ F` gives `X₀ ∈ F` with `Y ≪̊ X₀`. -/
theorem exists_intLe_mem (h : IsMagasin le ref dis) {F : Set M} (hF : IsFerme le F) {X Y : M}
    (hX : X ∈ F) (hYX : ref Y X) : ∃ X₀ ∈ F, IntLe le ref Y X₀ := by
  obtain ⟨X₀, hle, hint⟩ := exists_intLe h hYX
  exact ⟨X₀, hF X hX X₀ hle, hint⟩

/-- In a figure, the element in which a given `Y` is interior is unique (Corollary 2 of
page 9). -/
theorem eq_of_intLe_mem (h : IsMagasin le ref dis) {F : Set M} (hF : IsFigure le dis F)
    {X₁ X₂ Y : M} (h1 : X₁ ∈ F) (h2 : X₂ ∈ F) (hY1 : IntLe le ref Y X₁)
    (hY2 : IntLe le ref Y X₂) : X₁ = X₂ :=
  eq_of_compat_of_intLe h hY1 hY2 (hF.2 X₁ h1 X₂ h2)

/-- Elements interior to two distinct elements of a figure are interiorly disjoint
(Proposition 2 of page 9 and Mag 3). -/
theorem dis_of_intLe_of_ne (h : IsMagasin le ref dis) {F : Set M} (hF : IsFigure le dis F)
    {X₁ X₂ Y₁ Y₂ : M} (h1 : X₁ ∈ F) (h2 : X₂ ∈ F) (hne : X₁ ≠ X₂) (hY1 : IntLe le ref Y₁ X₁)
    (hY2 : IntLe le ref Y₂ X₂) : dis Y₁ Y₂ :=
  h.mag3 X₁ X₂ Y₁ Y₂ (dis_of_compat h hne (hF.2 X₁ h1 X₂ h2)) hY1 hY2

theorem isFigure_union (h : IsMagasin le ref dis) {F G : Set M} (hF : IsFigure le dis F)
    (hG : IsFigure le dis G) (hFG : FigCompat le dis F G) : IsFigure le dis (F ∪ G) := by
  refine ⟨fun X hX Y hY => ?_, fun X hX Y hY => ?_⟩
  · rcases hX with hX | hX
    · exact Or.inl (hF.1 X hX Y hY)
    · exact Or.inr (hG.1 X hX Y hY)
  · rcases hX with hX | hX <;> rcases hY with hY | hY
    · exact hF.2 X hX Y hY
    · exact hFG X hX Y hY
    · exact compat_symm h (hFG Y hY X hX)
    · exact hG.2 X hX Y hY

/-- Page 8: for figures, `F ≶ G ⇔ F ∪ G ∈ Fig(𝓜)`. -/
@[montpellier "156-8, 8"]
theorem figCompat_iff_isFigure_union (h : IsMagasin le ref dis) {F G : Set M}
    (hF : IsFigure le dis F) (hG : IsFigure le dis G) :
    FigCompat le dis F G ↔ IsFigure le dis (F ∪ G) :=
  ⟨isFigure_union h hF hG, fun hU X hX Y hY => hU.2 X (Or.inl hX) Y (Or.inr hY)⟩

/-- **Proposition `2_F`** (page 10): between compatible figures, `F ≪ G ⇔ F ≤ G`. -/
@[montpellier "156-8, 10"]
theorem figRef_iff_subset_of_figCompat (h : IsMagasin le ref dis) {F G : Set M}
    (hG : IsFerme le G) (hFG : FigCompat le dis F G) : FigRef ref F G ↔ F ⊆ G := by
  constructor
  · intro hr X hX
    obtain ⟨Y, hY, hXY⟩ := hr X hX
    exact hG Y hY X ((ref_iff_le_of_compat h (hFG X hX Y hY)).1 hXY)
  · intro hs X hX
    exact ⟨X, hs hX, h.ref_refl X⟩

/-- **Proposition 2 b)** (page 11): `G ≶ ⋃ Fᵢ ⇔ ∀ i, G ≶ Fᵢ`. -/
@[montpellier "156-8, 11"]
theorem figCompat_iUnion_iff {ι : Type*} {G : Set M} {F : ι → Set M} :
    FigCompat le dis G (⋃ i, F i) ↔ ∀ i, FigCompat le dis G (F i) := by
  constructor
  · intro hc i X hX Y hY
    exact hc X hX Y (Set.mem_iUnion.2 ⟨i, hY⟩)
  · intro hc X hX Y hY
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hY
    exact hc i X hX Y hi

/-- Page 11: for closed parts, `F ∥ G ⇔ F ≶ G` and `F ∩ G = ∅`. -/
@[montpellier "156-8, 11"]
theorem figPar_iff (h : IsMagasin le ref dis) {F G : Set M} (hF : IsFerme le F)
    (hG : IsFerme le G) : FigPar le dis F G ↔ FigCompat le dis F G ∧ Disjoint F G := by
  constructor
  · intro hP
    refine ⟨fun X hX Y hY X' Y' h1 _ h3 _ => hP X hX Y hY X' Y' h1 h3,
      Set.disjoint_left.2 fun X hX hXG => ?_⟩
    exact h.dis_irrefl X (hP X hX X hXG X X (h.le_refl X) (h.le_refl X))
  · rintro ⟨hc, hd⟩ X hX Y hY X' Y' h1 h2
    have hX' : X' ∈ F := hF X hX X' h1
    have hY' : Y' ∈ G := hG Y hY Y' h2
    have hne : X' ≠ Y' := fun he => Set.disjoint_left.1 hd hX' (he ▸ hY')
    exact dis_of_compat h hne (hc X' hX' Y' hY')

end Figures

/-! ## Restriction of refinements (page 11, Proposition 3; page 12, Corollary 1) -/

section Restriction

variable {M : Type*} {le ref dis : M → M → Prop}

/-- The restriction `G | F' = G ∩ Omb(F')` of a refinement `G` to `F'` (page 11), written
there `G_{F'}`, `F' | G` or `Inf^≪(F', G)`. -/
@[montpellier "156-8, 11"]
def restr (ref : M → M → Prop) (G F' : Set M) : Set M := {Y | Y ∈ G ∧ ∃ X ∈ F', ref Y X}

/-- `Raff(F) = {G ∈ Fig(𝓜) | G ≪ F}` (margin of page 12). -/
@[montpellier "156-8, 12"]
def Raff (le ref dis : M → M → Prop) (F : Set M) : Set (Set M) :=
  {G | IsFigure le dis G ∧ FigRef ref G F}

theorem mem_restr {G F' : Set M} {Y : M} : Y ∈ restr ref G F' ↔ Y ∈ G ∧ ∃ X ∈ F', ref Y X :=
  Iff.rfl

theorem restr_subset {G F' : Set M} : restr ref G F' ⊆ G := fun _ hY => hY.1

/-- Proposition 3 (page 11): `G | F'` is a figure. -/
@[montpellier "156-8, 11"]
theorem isFigure_restr (h : IsMagasin le ref dis) {G F' : Set M} (hG : IsFigure le dis G) :
    IsFigure le dis (restr ref G F') := by
  refine ⟨fun X hX Y hYX => ?_, fun X hX Y hY => hG.2 X hX.1 Y hY.1⟩
  obtain ⟨Z, hZ, hXZ⟩ := hX.2
  exact ⟨hG.1 X hX.1 Y hYX, Z, hZ, h.ref_trans _ _ _ (h.le_ref _ _ hYX) hXZ⟩

/-- Proposition 3 (page 11): `G | F' ≪ F'`. -/
@[montpellier "156-8, 11"]
theorem figRef_restr {G F' : Set M} : FigRef ref (restr ref G F') F' := fun _ hY => hY.2

/-- Proposition 3 (page 11): `G | F'` is the largest subfigure of `G` refining `F'`. -/
@[montpellier "156-8, 11"]
theorem subset_restr {G F' H : Set M} (hHG : H ⊆ G) (hHF : FigRef ref H F') :
    H ⊆ restr ref G F' :=
  fun Y hY => ⟨hHG hY, hHF Y hY⟩

/-- **Proposition 3** (page 11), `G | F' = Inf^≪(F', G)`: if `G ≪ F` and `F' ≤ F`, every figure
`H` with `H ≪ F'` and `H ≪ G` satisfies `H ≪ G | F'`. -/
@[montpellier "156-8, 11"]
theorem figRef_restr_of_figRef (h : IsMagasin le ref dis) {F F' G H : Set M}
    (hF : IsFigure le dis F) (hF' : IsFerme le F') (hF'F : F' ⊆ F) (hG : IsFerme le G)
    (hGF : FigRef ref G F) (hHF' : FigRef ref H F') (hHG : FigRef ref H G) :
    FigRef ref H (restr ref G F') := by
  intro Y hY
  obtain ⟨X', hX', hYX'⟩ := hHF' Y hY
  obtain ⟨Z, hZ, hYZ⟩ := hHG Y hY
  obtain ⟨Z₀, hZ₀Z, hYZ₀⟩ := exists_intLe h hYZ
  have hZ₀ : Z₀ ∈ G := hG Z hZ Z₀ hZ₀Z
  obtain ⟨X, hX, hZ₀X⟩ := hGF Z₀ hZ₀
  obtain ⟨X₀, hX₀, hZ₀X₀⟩ := exists_intLe_mem h hF.1 hX hZ₀X
  obtain ⟨X₁, hX₁, hYX₁⟩ := exists_intLe_mem h hF' hX' hYX'
  have he : X₀ = X₁ :=
    eq_of_intLe_mem h hF hX₀ (hF'F hX₁) (intLe_trans h hYZ₀ hZ₀X₀) hYX₁
  refine ⟨Z₀, ⟨hZ₀, X₁, hX₁, ?_⟩, hYZ₀.1⟩
  rw [← he]
  exact hZ₀X₀.1

theorem subset_of_figRef_of_figRef (h : IsMagasin le ref dis) {F G : Set M}
    (hF : IsFigure le dis F) (hG : IsFerme le G) (hFG : FigRef ref F G)
    (hGF : FigRef ref G F) : F ⊆ G := by
  intro Y hY
  obtain ⟨Z, hZ, hYZ⟩ := hFG Y hY
  obtain ⟨Y₀, hY₀Z, hYY₀⟩ := exists_intLe h hYZ
  have hY₀ : Y₀ ∈ G := hG Z hZ Y₀ hY₀Z
  obtain ⟨X, hX, hY₀X⟩ := hGF Y₀ hY₀
  obtain ⟨X₀, hX₀, hY₀X₀⟩ := exists_intLe_mem h hF.1 hX hY₀X
  have he : Y = X₀ :=
    eq_of_intLe_mem h hF hY hX₀ (intLe_refl h Y) (intLe_trans h hYY₀ hY₀X₀)
  have hY₀Y : ref Y₀ Y := by
    rw [he]
    exact hY₀X₀.1
  rw [h.ref_antisymm _ _ hY₀Y hYY₀.1] at hY₀
  exact hY₀

/-- `≪` is antisymmetric on figures, so that the `Inf^≪` of page 11 is an infimum for an order. -/
theorem figRef_antisymm (h : IsMagasin le ref dis) {F G : Set M} (hF : IsFigure le dis F)
    (hG : IsFigure le dis G) (hFG : FigRef ref F G) (hGF : FigRef ref G F) : F = G :=
  Set.Subset.antisymm (subset_of_figRef_of_figRef h hF hG.1 hFG hGF)
    (subset_of_figRef_of_figRef h hG hF.1 hGF hFG)

/-- Proposition 3 (page 11): `F' ↦ G | F'` is increasing. -/
@[montpellier "156-8, 11"]
theorem restr_mono {G F₁ F₂ : Set M} (h12 : F₁ ⊆ F₂) : restr ref G F₁ ⊆ restr ref G F₂ :=
  fun _ hY => ⟨hY.1, let ⟨X, hX, hYX⟩ := hY.2; ⟨X, h12 hX, hYX⟩⟩

/-- Proposition 3 (page 11): `F' ↦ G | F'` commutes with Sup. -/
@[montpellier "156-8, 11"]
theorem restr_iUnion {ι : Type*} (G : Set M) (F' : ι → Set M) :
    restr ref G (⋃ k, F' k) = ⋃ k, restr ref G (F' k) := by
  ext Y
  simp only [restr, Set.mem_ofPred_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨hY, X, ⟨k, hk⟩, hYX⟩
    exact ⟨k, hY, X, hk, hYX⟩
  · rintro ⟨k, hY, X, hk, hYX⟩
    exact ⟨hY, X, ⟨k, hk⟩, hYX⟩

/-- Proposition 3 (page 11): `F' ↦ G | F'` commutes with the Inf of non-empty families of
subfigures of a figure `F`. Only Corollary 2 of page 9 is used, not `G ≪ F`. -/
@[montpellier "156-8, 11"]
theorem restr_iInter (h : IsMagasin le ref dis) {ι : Type*} [Nonempty ι] {F : Set M}
    (hF : IsFigure le dis F) (G : Set M) {F' : ι → Set M} (hF' : ∀ k, IsFerme le (F' k))
    (hF'F : ∀ k, F' k ⊆ F) : restr ref G (⋂ k, F' k) = ⋂ k, restr ref G (F' k) := by
  ext Y
  simp only [restr, Set.mem_ofPred_eq, Set.mem_iInter]
  constructor
  · rintro ⟨hY, X, hX, hYX⟩ k
    exact ⟨hY, X, hX k, hYX⟩
  · intro hk
    obtain ⟨k₀⟩ := ‹Nonempty ι›
    obtain ⟨hY, X, hX, hYX⟩ := hk k₀
    obtain ⟨X₀, hX₀, hYX₀⟩ := exists_intLe_mem h (hF' k₀) hX hYX
    refine ⟨hY, X₀, fun k => ?_, hYX₀.1⟩
    obtain ⟨-, X', hX', hYX'⟩ := hk k
    obtain ⟨X₁, hX₁, hYX₁⟩ := exists_intLe_mem h (hF' k) hX' hYX'
    rw [eq_of_intLe_mem h hF (hF'F k₀ hX₀) (hF'F k hX₁) hYX₀ hYX₁]
    exact hX₁

/-- **Corollary 1** (page 12): if `G ≤ F`, then `G | F' = G ∩ F'`, i.e. `Inf^≪ = Inf^≤`. -/
@[montpellier "156-8, 12"]
theorem restr_of_subset (h : IsMagasin le ref dis) {F F' G : Set M} (hF : IsFigure le dis F)
    (hF' : IsFerme le F') (hF'F : F' ⊆ F) (hGF : G ⊆ F) : restr ref G F' = G ∩ F' := by
  ext Y
  constructor
  · rintro ⟨hY, X, hX, hYX⟩
    exact ⟨hY, hF' X hX Y ((ref_iff_le_of_compat h (hF.2 Y (hGF hY) X (hF'F hX))).1 hYX)⟩
  · rintro ⟨hY, hY'⟩
    exact ⟨hY, Y, hY', h.ref_refl Y⟩

end Restriction

/-! ## Gluing of refinements (page 12, Proposition 4 and Corollary 1) -/

section Gluing

variable {M : Type*} {le ref dis : M → M → Prop}

/-- Proposition 4 (page 12): restriction maps `Raff(F)` to `Raff(F')`. -/
@[montpellier "156-8, 12"]
theorem restr_mem_raff (h : IsMagasin le ref dis) {F F' G : Set M}
    (hG : G ∈ Raff le ref dis F) : restr ref G F' ∈ Raff le ref dis F' :=
  ⟨isFigure_restr h hG.1, figRef_restr⟩

/-- A refinement of `⋃ Fᵢ` is the union of its restrictions. -/
theorem eq_iUnion_restr {ι : Type*} {F : ι → Set M} {G : Set M}
    (hGF : FigRef ref G (⋃ i, F i)) : G = ⋃ i, restr ref G (F i) := by
  ext Y
  simp only [Set.mem_iUnion, restr, Set.mem_ofPred_eq]
  constructor
  · intro hY
    obtain ⟨X, hX, hYX⟩ := hGF Y hY
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hX
    exact ⟨i, hY, X, hi, hYX⟩
  · rintro ⟨i, hY, -⟩
    exact hY

/-- **Proposition 4** (page 12), injectivity: `Raff(F) → ∏ Raff(Fᵢ)` is injective. -/
@[montpellier "156-8, 12"]
theorem eq_of_restr_eq {ι : Type*} {F : ι → Set M} {G G' : Set M}
    (hG : FigRef ref G (⋃ i, F i)) (hG' : FigRef ref G' (⋃ i, F i))
    (he : ∀ i, restr ref G (F i) = restr ref G' (F i)) : G = G' := by
  rw [eq_iUnion_restr hG, eq_iUnion_restr hG']
  simp only [he]

/-- **Proposition 4** (page 12), exactness: a family of refinements `Gᵢ ≪ Fᵢ` whose
restrictions to the `Fᵢ ∩ Fⱼ` agree glues to a refinement `G = ⋃ Gᵢ` of `F = ⋃ Fᵢ`, with
`G | Fᵢ = Gᵢ`. No axiom beyond Mag 1 – Mag 4 is needed. -/
@[montpellier "156-8, 12"]
theorem raff_glue (h : IsMagasin le ref dis) {ι : Type*} {F : ι → Set M}
    (hF : ∀ i, IsFerme le (F i)) (hU : IsFigure le dis (⋃ i, F i)) {G : ι → Set M}
    (hG : ∀ i, G i ∈ Raff le ref dis (F i))
    (hGij : ∀ i j, restr ref (G i) (F i ∩ F j) = restr ref (G j) (F i ∩ F j)) :
    (⋃ i, G i) ∈ Raff le ref dis (⋃ i, F i) ∧ ∀ i, restr ref (⋃ j, G j) (F i) = G i := by
  have key : ∀ i j Y X₀, Y ∈ G j → X₀ ∈ F i → IntLe le ref Y X₀ → Y ∈ G i := by
    intro i j Y X₀ hY hX₀ hYX₀
    obtain ⟨X, hX, hYX⟩ := (hG j).2 Y hY
    obtain ⟨X₁, hX₁, hYX₁⟩ := exists_intLe_mem h (hF j) hX hYX
    have he : X₀ = X₁ := eq_of_intLe_mem h hU (Set.mem_iUnion.2 ⟨i, hX₀⟩)
      (Set.mem_iUnion.2 ⟨j, hX₁⟩) hYX₀ hYX₁
    have hm : Y ∈ restr ref (G j) (F i ∩ F j) := ⟨hY, X₀, ⟨hX₀, he ▸ hX₁⟩, hYX₀.1⟩
    rw [← hGij i j] at hm
    exact hm.1
  refine ⟨⟨⟨fun Y hY Z hZY => ?_, fun Y hY Y' hY' Y₁ Y₂ h1 h2 h3 _ => ?_⟩, fun Y hY => ?_⟩,
    fun i => ?_⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hY
    exact Set.mem_iUnion.2 ⟨i, (hG i).1.1 Y hi Z hZY⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hY
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hY'
    have hY₁ : Y₁ ∈ G i := (hG i).1.1 Y hi Y₁ h1
    have hY₂ : Y₂ ∈ G j := (hG j).1.1 Y' hj Y₂ h3
    obtain ⟨X, hX, hY₁X⟩ := (hG i).2 Y₁ hY₁
    obtain ⟨X₁, hX₁, hint1⟩ := exists_intLe_mem h (hF i) hX hY₁X
    obtain ⟨X', hX', hY₂X'⟩ := (hG j).2 Y₂ hY₂
    obtain ⟨X₂, hX₂, hint2⟩ := exists_intLe_mem h (hF j) hX' hY₂X'
    have hne : Y₁ ≠ Y₂ := fun he => h2 (he ▸ h3)
    by_cases he : X₁ = X₂
    · have hY₂i : Y₂ ∈ G i := key i j Y₂ X₂ hY₂ (he ▸ hX₁) hint2
      exact dis_of_compat h hne ((hG i).1.2 Y₁ hY₁ Y₂ hY₂i)
    · exact dis_of_intLe_of_ne h hU (Set.mem_iUnion.2 ⟨i, hX₁⟩) (Set.mem_iUnion.2 ⟨j, hX₂⟩) he
        hint1 hint2
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hY
    obtain ⟨X, hX, hYX⟩ := (hG i).2 Y hi
    exact ⟨X, Set.mem_iUnion.2 ⟨i, hX⟩, hYX⟩
  · ext Y
    constructor
    · rintro ⟨hY, X, hX, hYX⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hY
      obtain ⟨X₀, hX₀, hYX₀⟩ := exists_intLe_mem h (hF i) hX hYX
      exact key i j Y X₀ hj hX₀ hYX₀
    · intro hY
      exact ⟨Set.mem_iUnion.2 ⟨i, hY⟩, (hG i).2 Y hY⟩

theorem iUnion_tilde (h : IsMagasin le ref dis) {F : Set M} (hF : IsFerme le F) :
    (⋃ X : F, {Y | le Y X.val}) = F := by
  ext Y
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Subtype.exists, exists_prop]
  exact ⟨fun ⟨X, hX, hYX⟩ => hF X hX Y hYX, fun hY => ⟨Y, hY, h.le_refl Y⟩⟩

/-- **Corollary 1** of Proposition 4 (page 12), injectivity: a refinement of a figure `F` is
determined by its restrictions to the elementary figures `X̃`, `X ∈ F`. -/
@[montpellier "156-8, 12"]
theorem raff_eq_of_restr_tilde (h : IsMagasin le ref dis) {F G G' : Set M} (hF : IsFerme le F)
    (hG : FigRef ref G F) (hG' : FigRef ref G' F)
    (he : ∀ X ∈ F, restr ref G {Y | le Y X} = restr ref G' {Y | le Y X}) : G = G' := by
  rw [← iUnion_tilde h hF] at hG hG'
  exact eq_of_restr_eq hG hG' fun X => he X.val X.property

/-- **Corollary 1** of Proposition 4 (page 12), `Raff F = lim_{X ∈ F} Raff(X̃)`: a family of
refinements `G_X ≪ X̃` with `G_Y = G_X | Y` for `Y ≤ X` comes from a refinement of `F`. -/
@[montpellier "156-8, 12"]
theorem raff_glue_tilde (h : IsMagasin le ref dis) {F : Set M} (hF : IsFigure le dis F)
    {G : M → Set M} (hG : ∀ X ∈ F, G X ∈ Raff le ref dis {Y | le Y X})
    (hGXY : ∀ X ∈ F, ∀ Y, le Y X → G Y = restr ref (G X) {Z | le Z Y}) :
    ∃ G₀ ∈ Raff le ref dis F, ∀ X ∈ F, restr ref G₀ {Y | le Y X} = G X := by
  have one : ∀ X Y : F, ∀ Z W, Z ∈ G X.val → le W X.val → le W Y.val → ref Z W →
      Z ∈ G Y.val := by
    intro X Y Z W hZ hWX hWY hZW
    have hZW' : Z ∈ G W := by
      rw [hGXY X.val X.property W hWX]
      exact ⟨hZ, W, h.le_refl W, hZW⟩
    rw [hGXY Y.val Y.property W hWY] at hZW'
    exact hZW'.1
  have hcov := iUnion_tilde h hF.1
  obtain ⟨hR, hres⟩ := raff_glue h (F := fun X : F => {Y | le Y X.val}) (G := fun X => G X.val)
    (fun X Y hY Z hZY => h.le_trans _ _ _ hZY hY) (by rw [hcov]; exact hF)
    (fun X => hG X.val X.property) (fun X Y => by
      ext Z
      constructor
      · rintro ⟨hZ, W, ⟨hWX, hWY⟩, hZW⟩
        exact ⟨one X Y Z W hZ hWX hWY hZW, W, ⟨hWX, hWY⟩, hZW⟩
      · rintro ⟨hZ, W, ⟨hWX, hWY⟩, hZW⟩
        exact ⟨one Y X Z W hZ hWY hWX hZW, W, ⟨hWX, hWY⟩, hZW⟩)
  rw [hcov] at hR
  exact ⟨_, hR, fun X hX => hres ⟨X, hX⟩⟩

end Gluing

/-! ## Proposition 5 (page 12) -/

section Prop5

variable {M : Type*} {le ref dis : M → M → Prop}

/-- **Proposition 5 a)** (page 12): if `F ≶ G`, `L = F ∩ G`, `F' ≪ F`, `G' ≪ G`, then
`F' ≶ G' ⇔ F'_L ≶ G'_L`. -/
@[montpellier "156-8, 12"]
theorem figCompat_iff_restr (h : IsMagasin le ref dis) {F G F' G' : Set M}
    (hF : IsFigure le dis F) (hG : IsFigure le dis G) (hFG : FigCompat le dis F G)
    (hF' : F' ∈ Raff le ref dis F) (hG' : G' ∈ Raff le ref dis G) :
    FigCompat le dis F' G' ↔
      FigCompat le dis (restr ref F' (F ∩ G)) (restr ref G' (F ∩ G)) := by
  constructor
  · intro hc X hX Y hY
    exact hc X hX.1 Y hY.1
  · intro hL Y hY Y' hY' Y₁ Y₂ h1 h2 h3 _
    have hU := isFigure_union h hF hG hFG
    have hY₁ : Y₁ ∈ F' := hF'.1.1 Y hY Y₁ h1
    have hY₂ : Y₂ ∈ G' := hG'.1.1 Y' hY' Y₂ h3
    obtain ⟨X, hX, hY₁X⟩ := hF'.2 Y₁ hY₁
    obtain ⟨X₁, hX₁, hint1⟩ := exists_intLe_mem h hF.1 hX hY₁X
    obtain ⟨X', hX', hY₂X'⟩ := hG'.2 Y₂ hY₂
    obtain ⟨X₂, hX₂, hint2⟩ := exists_intLe_mem h hG.1 hX' hY₂X'
    have hne : Y₁ ≠ Y₂ := fun he => h2 (he ▸ h3)
    by_cases he : X₁ = X₂
    · have hL₁ : Y₁ ∈ restr ref F' (F ∩ G) := ⟨hY₁, X₁, ⟨hX₁, he ▸ hX₂⟩, hint1.1⟩
      have hL₂ : Y₂ ∈ restr ref G' (F ∩ G) := ⟨hY₂, X₂, ⟨he ▸ hX₁, hX₂⟩, hint2.1⟩
      exact dis_of_compat h hne (hL Y₁ hL₁ Y₂ hL₂)
    · exact dis_of_intLe_of_ne h hU (Or.inl hX₁) (Or.inr hX₂) he hint1 hint2

/-- **Proposition 5 b)** (page 12): under the same hypotheses, `F' ∥ G' ⇔ F'_L ∥ G'_L`. -/
@[montpellier "156-8, 12"]
theorem figPar_iff_restr (h : IsMagasin le ref dis) {F G F' G' : Set M}
    (hF : IsFigure le dis F) (hG : IsFigure le dis G) (hFG : FigCompat le dis F G)
    (hF' : F' ∈ Raff le ref dis F) (hG' : G' ∈ Raff le ref dis G) :
    FigPar le dis F' G' ↔ FigPar le dis (restr ref F' (F ∩ G)) (restr ref G' (F ∩ G)) := by
  constructor
  · intro hp X hX Y hY
    exact hp X hX.1 Y hY.1
  · intro hp
    have hF'L := isFigure_restr (F' := F ∩ G) h hF'.1
    have hG'L := isFigure_restr (F' := F ∩ G) h hG'.1
    obtain ⟨hc, hd⟩ := (figPar_iff h hF'L.1 hG'L.1).1 hp
    refine (figPar_iff h hF'.1.1 hG'.1.1).2
      ⟨(figCompat_iff_restr h hF hG hFG hF' hG').2 hc, Set.disjoint_left.2 fun Y hY hY' => ?_⟩
    have hU := isFigure_union h hF hG hFG
    obtain ⟨X, hX, hYX⟩ := hF'.2 Y hY
    obtain ⟨X₁, hX₁, hint1⟩ := exists_intLe_mem h hF.1 hX hYX
    obtain ⟨X', hX', hYX'⟩ := hG'.2 Y hY'
    obtain ⟨X₂, hX₂, hint2⟩ := exists_intLe_mem h hG.1 hX' hYX'
    have he : X₁ = X₂ := eq_of_intLe_mem h hU (Or.inl hX₁) (Or.inr hX₂) hint1 hint2
    have hL : Y ∈ restr ref F' (F ∩ G) := ⟨hY, X₁, ⟨hX₁, he ▸ hX₂⟩, hint1.1⟩
    exact Set.disjoint_left.1 hd hL ⟨hY', X₁, ⟨hX₁, he ▸ hX₂⟩, hint1.1⟩

/-- **Corollary** of Proposition 5 (page 12): if `F'_L = ∅`, then `F' ∥ G'` for every
refinement `G'` of `G` (the page: for every `G' ≤ G`). -/
@[montpellier "156-8, 12"]
theorem figPar_of_restr_eq_empty (h : IsMagasin le ref dis) {F G F' G' : Set M}
    (hF : IsFigure le dis F) (hG : IsFigure le dis G) (hFG : FigCompat le dis F G)
    (hF' : F' ∈ Raff le ref dis F) (hG' : G' ∈ Raff le ref dis G)
    (hL : restr ref F' (F ∩ G) = ∅) : FigPar le dis F' G' := by
  refine (figPar_iff_restr h hF hG hFG hF' hG').2 ?_
  rw [hL]
  intro X hX
  exact hX.elim

/-- **Corollary** of Proposition 5 for `L = ∅` (page 12): `F ∥ G`, `F' ≪ F`, `G' ≪ G` give
`F' ∥ G'`. Elementary, by Mag 2 and Mag 3. -/
@[montpellier "156-8, 12"]
theorem figPar_raff (h : IsMagasin le ref dis) {F G F' G' : Set M} (hF : IsFerme le F)
    (hG : IsFerme le G) (hFG : FigPar le dis F G) (hF' : IsFerme le F') (hG' : IsFerme le G')
    (hF'F : FigRef ref F' F) (hG'G : FigRef ref G' G) : FigPar le dis F' G' := by
  intro Y hY Y' hY' Y₁ Y₂ h1 h2
  obtain ⟨X, hX, hY₁X⟩ := hF'F Y₁ (hF' Y hY Y₁ h1)
  obtain ⟨X₁, hX₁, hint1⟩ := exists_intLe_mem h hF hX hY₁X
  obtain ⟨X', hX', hY₂X'⟩ := hG'G Y₂ (hG' Y' hY' Y₂ h2)
  obtain ⟨X₂, hX₂, hint2⟩ := exists_intLe_mem h hG hX' hY₂X'
  exact h.mag3 X₁ X₂ Y₁ Y₂ (hFG X₁ hX₁ X₂ hX₂ X₁ X₂ (h.le_refl _) (h.le_refl _)) hint1 hint2

end Prop5

/-! ## Trivial magasins (page 33) -/

section Trivial

variable {M : Type*} [PartialOrder M]

/-- A trivial magasin (page 33), in the form of page 7: `≪ = ≤`, `|∘| = ≠`. -/
@[montpellier "156-8, 33"]
theorem trivial_isMagasin :
    IsMagasin (M := M) (· ≤ ·) (· ≤ ·) (· ≠ ·) where
  le_refl := le_refl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ := le_antisymm
  ref_refl := le_refl
  ref_trans _ _ _ := le_trans
  ref_antisymm _ _ := le_antisymm
  le_ref _ _ hXY := hXY
  mag2 X _ hXY := ⟨X, hXY, le_refl X, fun _ _ hW => hW⟩
  dis_symm _ _ := Ne.symm
  dis_irrefl _ hX := hX rfl
  mag3 _ _ X' Y' hXY hX hY := by
    rw [hX.2 X' hX.1 (le_refl X'), hY.2 Y' hY.1 (le_refl Y')]
    exact hXY
  mag4 _ _ _ _ _ hYZ := hYZ

/-- In a trivial magasin, `X ≪̊ Y ⇔ X = Y` (page 33). -/
@[montpellier "156-8, 33"]
theorem trivial_intLe_iff {X Y : M} : IntLe (· ≤ ·) (· ≤ ·) X Y ↔ X = Y := by
  constructor
  · intro hXY
    exact hXY.2 X hXY.1 (le_refl X)
  · rintro rfl
    exact intLe_refl trivial_isMagasin X

/-- A trivial magasin (page 33), with `≪̊` primitive: `≪̊` is the equality, `|∘|` the
difference. -/
@[montpellier "156-8, 33"]
theorem trivial_isMagasin' : IsMagasin' (M := M) (· ≤ ·) (· = ·) (· ≠ ·) where
  le_refl := le_refl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ := le_antisymm
  intLe_refl _ := rfl
  intLe_trans _ _ _ := Eq.trans
  intLe_antisymm _ _ hXY _ := hXY
  dis_symm _ _ := Ne.symm
  dis_irrefl _ hX := hX rfl
  mag2'a _ _ _ _ h1 _ h2 _ := h1.symm.trans h2
  mag2'b _ _ X' hXY hX' := ⟨X', hXY ▸ hX', rfl⟩
  mag3' _ _ _ _ hXY hX hY := by
    rw [hX, hY]
    exact hXY
  mag4' _ _ _ hne := hne

/-- In a trivial magasin `X ≶ Y` always holds (page 33). -/
@[montpellier "156-8, 33"]
theorem trivial_compat (X Y : M) : Compat (· ≤ ·) (· ≠ ·) X Y := by
  intro X' Y' _ h2 h3 _ he
  exact h2 (he ▸ h3)

/-- In a trivial magasin `X ∥ Y` iff `{X, Y}` has no lower bound (page 33). -/
@[montpellier "156-8, 33"]
theorem trivial_par_iff {X Y : M} : Par (· ≤ ·) (· ≠ ·) X Y ↔ ¬ ∃ Z, Z ≤ X ∧ Z ≤ Y := by
  constructor
  · rintro hp ⟨Z, hZX, hZY⟩
    exact hp Z Z hZX hZY rfl
  · intro hn X' Y' h1 h2 he
    exact hn ⟨X', h1, he ▸ h2⟩

end Trivial

/-! ## Indexed figures (pages 33 to 35) -/

section Indexed

variable {M : Type*} {le ref dis : M → M → Prop} {I : Type*} [PartialOrder I]

/-- A *figure indexed by `I`* (page 33): `φ(I)` is a figure and `φ` is an isomorphism of
ordered sets `I ≃ φ(I)`. -/
@[montpellier "156-8, 33"]
def IsIndexedFigure (le dis : M → M → Prop) (φ : I → M) : Prop :=
  IsFigure le dis (Set.range φ) ∧ ∀ i j, le (φ i) (φ j) ↔ i ≤ j

/-- **Proposition** (pages 34–35): `φ : I → 𝓜` defines a figure indexed by `I` iff a) `φ` is
increasing and injective, b) `φ` induces a bijection `I_{≤ i} → X̃ᵢ` for every `i`, and c)
`i ≠ j` implies `Xᵢ |∘| Xⱼ`. -/
@[montpellier "156-8, 34"]
theorem isIndexedFigure_iff (h : IsMagasin le ref dis) (φ : I → M) :
    IsIndexedFigure le dis φ ↔
      ((∀ i j, i ≤ j → le (φ i) (φ j)) ∧ Function.Injective φ) ∧
        (∀ i, Set.BijOn φ (Set.Iic i) {Y | le Y (φ i)}) ∧
        (∀ i j, i ≠ j → dis (φ i) (φ j)) := by
  constructor
  · rintro ⟨hF, hle⟩
    have hinj : Function.Injective φ := fun i j he =>
      le_antisymm ((hle i j).1 (he ▸ h.le_refl _)) ((hle j i).1 (he ▸ h.le_refl _))
    refine ⟨⟨fun i j hij => (hle i j).2 hij, hinj⟩, fun i => ⟨fun j hj => (hle j i).2 hj,
      hinj.injOn, fun Y hY => ?_⟩, fun i j hij => ?_⟩
    · obtain ⟨j, rfl⟩ := hF.1 (φ i) ⟨i, rfl⟩ Y hY
      exact ⟨j, (hle j i).1 hY, rfl⟩
    · exact dis_of_compat h (hinj.ne hij) (hF.2 _ ⟨i, rfl⟩ _ ⟨j, rfl⟩)
  · rintro ⟨⟨hmono, hinj⟩, hb, hc⟩
    refine ⟨⟨?_, ?_⟩, fun i j => ⟨fun hij => ?_, hmono i j⟩⟩
    · rintro _ ⟨i, rfl⟩ Y hY
      obtain ⟨j, -, rfl⟩ := (hb i).2.2 hY
      exact ⟨j, rfl⟩
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ X' Y' h1 h2 h3 _
      obtain ⟨i', -, rfl⟩ := (hb i).2.2 h1
      obtain ⟨j', -, rfl⟩ := (hb j).2.2 h3
      exact hc i' j' fun he => h2 (he ▸ h3)
    · obtain ⟨k, hk, he⟩ := (hb j).2.2 hij
      rw [← hinj he]
      exact hk

end Indexed

/-! ## Morphisms of magasins (pages 35 to 37) -/

section Morphisms

variable {M N : Type*} {le ref dis : M → M → Prop} {le' ref' dis' : N → N → Prop}

/-- A *morphism of magasins* `φ : 𝓜 → 𝓜'` (pages 35–36): a) it preserves `≤`, b) `≪̊`,
c) `|∘|`, and d) it induces a bijection `X̃ → (φ X)~` for every `X`. -/
@[montpellier "156-8, 35"]
structure IsMorphism (le ref dis : M → M → Prop) (le' ref' dis' : N → N → Prop)
    (φ : M → N) : Prop where
  a_le : ∀ X Y, le X Y → le' (φ X) (φ Y)
  b_intLe : ∀ X Y, IntLe le ref X Y → IntLe le' ref' (φ X) (φ Y)
  c_dis : ∀ X Y, dis X Y → dis' (φ X) (φ Y)
  d_bij : ∀ X, Set.BijOn φ {Y | le Y X} {Y' | le' Y' (φ X)}

/-- Page 35: a) and b) give `X ≪ Y ⇒ φ X ≪ φ Y`. -/
@[montpellier "156-8, 35"]
theorem morphism_map_ref (h : IsMagasin le ref dis) (h' : IsMagasin le' ref' dis')
    {φ : M → N} (ha : ∀ X Y, le X Y → le' (φ X) (φ Y))
    (hb : ∀ X Y, IntLe le ref X Y → IntLe le' ref' (φ X) (φ Y)) {X Y : M} (hXY : ref X Y) :
    ref' (φ X) (φ Y) := by
  obtain ⟨Y₀, hY₀Y, hXY₀⟩ := exists_intLe h hXY
  exact h'.ref_trans _ _ _ (hb X Y₀ hXY₀).1 (h'.le_ref _ _ (ha Y₀ Y hY₀Y))

/-- **Corollary 1** (page 36): under a), c), d), the image of a figure is a figure, and `φ` is
injective on it and an isomorphism of ordered sets onto its image. -/
@[montpellier "156-8, 36"]
theorem morphism_cor1 (h : IsMagasin le ref dis) (h' : IsMagasin le' ref' dis') {φ : M → N}
    (ha : ∀ X Y, le X Y → le' (φ X) (φ Y)) (hc : ∀ X Y, dis X Y → dis' (φ X) (φ Y))
    (hd : ∀ X, Set.BijOn φ {Y | le Y X} {Y' | le' Y' (φ X)}) {F : Set M}
    (hF : IsFigure le dis F) :
    IsFigure le' dis' (φ '' F) ∧ Set.InjOn φ F ∧
      ∀ X ∈ F, ∀ Y ∈ F, (le' (φ X) (φ Y) ↔ le X Y) := by
  have hinj : Set.InjOn φ F := fun X hX Y hY he => by
    by_contra hne
    exact h'.dis_irrefl (φ X) (he ▸ hc X Y (dis_of_compat h hne (hF.2 X hX Y hY)))
  refine ⟨⟨?_, ?_⟩, hinj, fun X hX Y hY => ⟨fun hXY => ?_, ha X Y⟩⟩
  · rintro _ ⟨X, hX, rfl⟩ Y' hY'
    obtain ⟨Y, hYX, rfl⟩ := (hd X).2.2 hY'
    exact ⟨Y, hF.1 X hX Y hYX, rfl⟩
  · rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ X' Y' h1 h2 h3 h4
    obtain ⟨X₁, hX₁, rfl⟩ := (hd X).2.2 h1
    obtain ⟨Y₁, hY₁, rfl⟩ := (hd Y).2.2 h3
    exact hc X₁ Y₁ (hF.2 X hX Y hY X₁ Y₁ hX₁ (fun h' => h2 (ha _ _ h'))
      hY₁ (fun h' => h4 (ha _ _ h')))
  · obtain ⟨Z, hZY, he⟩ := (hd Y).2.2 hXY
    rw [← hinj (hF.1 Y hY Z hZY) hX he]
    exact hZY

/-- **Corollary 2** (page 36): under a), c), d), `X ≶ Y ⇒ φ X ≶ φ Y`. -/
@[montpellier "156-8, 36"]
theorem morphism_cor2_compat {φ : M → N} (ha : ∀ X Y, le X Y → le' (φ X) (φ Y))
    (hc : ∀ X Y, dis X Y → dis' (φ X) (φ Y))
    (hd : ∀ X, Set.BijOn φ {Y | le Y X} {Y' | le' Y' (φ X)}) {X Y : M}
    (hXY : Compat le dis X Y) : Compat le' dis' (φ X) (φ Y) := by
  intro X' Y' h1 h2 h3 h4
  obtain ⟨X₁, hX₁, rfl⟩ := (hd X).2.2 h1
  obtain ⟨Y₁, hY₁, rfl⟩ := (hd Y).2.2 h3
  exact hc X₁ Y₁ (hXY X₁ Y₁ hX₁ (fun h => h2 (ha _ _ h)) hY₁ (fun h => h4 (ha _ _ h)))

/-- **Corollary 2** (page 36): under a), c), d), `X ∥ Y ⇒ φ X ∥ φ Y`. -/
@[montpellier "156-8, 36"]
theorem morphism_cor2_par {φ : M → N} (hc : ∀ X Y, dis X Y → dis' (φ X) (φ Y))
    (hd : ∀ X, Set.BijOn φ {Y | le Y X} {Y' | le' Y' (φ X)}) {X Y : M}
    (hXY : Par le dis X Y) : Par le' dis' (φ X) (φ Y) := by
  intro X' Y' h1 h2
  obtain ⟨X₁, hX₁, rfl⟩ := (hd X).2.2 h1
  obtain ⟨Y₁, hY₁, rfl⟩ := (hd Y).2.2 h2
  exact hc X₁ Y₁ (hXY X₁ Y₁ hX₁ hY₁)

/-- **Corollary 3** (page 36): on a figure `F`, `φ` reflects `≤` and `∥`. -/
@[montpellier "156-8, 36"]
theorem morphism_cor3 (h : IsMagasin le ref dis) (h' : IsMagasin le' ref' dis') {φ : M → N}
    (ha : ∀ X Y, le X Y → le' (φ X) (φ Y)) (hc : ∀ X Y, dis X Y → dis' (φ X) (φ Y))
    (hd : ∀ X, Set.BijOn φ {Y | le Y X} {Y' | le' Y' (φ X)}) {F : Set M}
    (hF : IsFigure le dis F) {X Y : M} (hX : X ∈ F) (hY : Y ∈ F) :
    (le X Y ↔ le' (φ X) (φ Y)) ∧ (Par le dis X Y ↔ Par le' dis' (φ X) (φ Y)) := by
  refine ⟨((morphism_cor1 h h' ha hc hd hF).2.2 X hX Y hY).symm,
    morphism_cor2_par hc hd, fun hp X₁ Y₁ h1 h2 => ?_⟩
  have hne : X₁ ≠ Y₁ := by
    rintro rfl
    exact h'.dis_irrefl _ (hp (φ X₁) (φ X₁) (ha _ _ h1) (ha _ _ h2))
  exact dis_of_compat h hne (hF.2 X₁ (hF.1 X hX X₁ h1) Y₁ (hF.1 Y hY Y₁ h2))

/-- **Corollary 4** (page 37): for compatible figures, `φ F ≶ φ G`, and `φ` commutes with the
union and the intersection of `F` and `G`. -/
@[montpellier "156-8, 37"]
theorem morphism_cor4 (h : IsMagasin le ref dis) (h' : IsMagasin le' ref' dis') {φ : M → N}
    (ha : ∀ X Y, le X Y → le' (φ X) (φ Y)) (hc : ∀ X Y, dis X Y → dis' (φ X) (φ Y))
    (hd : ∀ X, Set.BijOn φ {Y | le Y X} {Y' | le' Y' (φ X)}) {F G : Set M}
    (hF : IsFigure le dis F) (hG : IsFigure le dis G) (hFG : FigCompat le dis F G) :
    FigCompat le' dis' (φ '' F) (φ '' G) ∧ φ '' (F ∪ G) = φ '' F ∪ φ '' G ∧
      φ '' (F ∩ G) = φ '' F ∩ φ '' G := by
  obtain ⟨hU, hinj, -⟩ := morphism_cor1 h h' ha hc hd (isFigure_union h hF hG hFG)
  refine ⟨?_, Set.image_union φ F G,
    hinj.image_inter Set.subset_union_left Set.subset_union_right⟩
  rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
  exact hU.2 _ ⟨X, Or.inl hX, rfl⟩ _ ⟨Y, Or.inr hY, rfl⟩

/-- **Corollary 5** (page 37): a morphism preserves the refinement of figures, and the square
`F̃ → G̃`, `φ F̃ → φ G̃` commutes: if `X ∈ F` is interior to `Y ∈ G`, then `φ Y` is the only
element of `φ G` to which `φ X` is interior. -/
@[montpellier "156-8, 37"]
theorem morphism_cor5 (h : IsMagasin le ref dis) (h' : IsMagasin le' ref' dis') {φ : M → N}
    (hφ : IsMorphism le ref dis le' ref' dis' φ) {F G : Set M} (hG : IsFigure le dis G)
    (hFG : FigRef ref F G) :
    FigRef ref' (φ '' F) (φ '' G) ∧
      ∀ X ∈ F, ∀ Y ∈ G, IntLe le ref X Y →
        IntLe le' ref' (φ X) (φ Y) ∧ ∀ Y' ∈ φ '' G, IntLe le' ref' (φ X) Y' → Y' = φ Y := by
  refine ⟨?_, fun X _ Y hY hXY => ⟨hφ.b_intLe X Y hXY, fun Y' hY' hXY' => ?_⟩⟩
  · rintro _ ⟨X, hX, rfl⟩
    obtain ⟨Y, hY, hXY⟩ := hFG X hX
    exact ⟨φ Y, ⟨Y, hY, rfl⟩, morphism_map_ref h h' hφ.a_le hφ.b_intLe hXY⟩
  · have hG' := (morphism_cor1 h h' hφ.a_le hφ.c_dis hφ.d_bij hG).1
    exact eq_of_intLe_mem h' hG' hY' ⟨Y, hY, rfl⟩ hXY' (hφ.b_intLe X Y hXY)

/-- **Corollary 6** (page 37), compatibility with the induced refinement:
`φ (G | F') = φ G | φ F'` for `G ≪ F` and `F' ≤ F`. -/
@[montpellier "156-8, 37"]
theorem morphism_cor6 (h : IsMagasin le ref dis) (h' : IsMagasin le' ref' dis') {φ : M → N}
    (hφ : IsMorphism le ref dis le' ref' dis' φ) {F F' G : Set M} (hF : IsFigure le dis F)
    (hF' : IsFerme le F') (hF'F : F' ⊆ F) (hGF : FigRef ref G F) :
    φ '' restr ref G F' = restr ref' (φ '' G) (φ '' F') := by
  have hF'fig : IsFigure le dis F' := ⟨hF', fun X hX Y hY => hF.2 X (hF'F hX) Y (hF'F hY)⟩
  obtain ⟨hφF, hinj, -⟩ := morphism_cor1 h h' hφ.a_le hφ.c_dis hφ.d_bij hF
  have hφF' := (morphism_cor1 h h' hφ.a_le hφ.c_dis hφ.d_bij hF'fig).1
  ext Y'
  constructor
  · rintro ⟨Y, ⟨hY, X, hX, hYX⟩, rfl⟩
    exact ⟨⟨Y, hY, rfl⟩, φ X, ⟨X, hX, rfl⟩, morphism_map_ref h h' hφ.a_le hφ.b_intLe hYX⟩
  · rintro ⟨⟨Y, hY, rfl⟩, _, ⟨X, hX, rfl⟩, hYX⟩
    refine ⟨Y, ⟨hY, ?_⟩, rfl⟩
    obtain ⟨X₀, hX₀, hYX₀⟩ := hGF Y hY
    obtain ⟨Y₀, hY₀, hYY₀⟩ := exists_intLe_mem h hF.1 hX₀ hYX₀
    obtain ⟨_, ⟨Z, hZ, rfl⟩, hYZ⟩ := exists_intLe_mem h' hφF'.1 ⟨X, hX, rfl⟩ hYX
    have he : φ Y₀ = φ Z := eq_of_intLe_mem h' hφF ⟨Y₀, hY₀, rfl⟩ ⟨Z, hF'F hZ, rfl⟩
      (hφ.b_intLe Y Y₀ hYY₀) hYZ
    refine ⟨Z, hZ, ?_⟩
    rw [← hinj hY₀ (hF'F hZ) he]
    exact hYY₀.1

/-- The NB of page 35: if `𝓜` is a trivial magasin (`|∘|` is `≠`), c) makes `φ` injective. -/
@[montpellier "156-8, 35"]
theorem injective_of_trivial (h' : IsMagasin le' ref' dis') {φ : M → N}
    (hc : ∀ X Y : M, X ≠ Y → dis' (φ X) (φ Y)) : Function.Injective φ := fun X Y he => by
  by_contra hne
  exact h'.dis_irrefl (φ X) (he ▸ hc X Y hne)

end Morphisms

/-! ## Magasins in which `|∘|` comes from `≪̊` (pages 38 and 39) -/

section Faithful

variable {M : Type*}

/-- Page 38: in a magasin, interiorly disjoint elements have no common `≪̊`-minorant. -/
@[montpellier "156-8, 38"]
theorem not_exists_intLe_of_dis {le ref dis : M → M → Prop} (h : IsMagasin le ref dis)
    {X Y : M} (hXY : dis X Y) : ¬ ∃ Z, IntLe le ref Z X ∧ IntLe le ref Z Y := by
  rintro ⟨Z, hZX, hZY⟩
  exact h.dis_irrefl Z (h.mag3 X Y Z Z hXY hZX hZY)

/-- The relation (*) of page 39: `X |∘| Y` iff `{X, Y}` has no lower bound for `≪̊`. -/
@[montpellier "156-8, 39"]
def disOf (intLe : M → M → Prop) (X Y : M) : Prop := ¬ ∃ Z, intLe Z X ∧ intLe Z Y

/-- **Proposition** (page 39): with `|∘|` defined by (*), `(𝓜, ≤, ≪̊)` is a magasin (Mag 1′ –
Mag 4′ of page 30) iff Mag 1′ (two orders) and Mag 2′ hold; Mag 3′ is automatic and Mag 4′
follows from Mag 2′ a). -/
@[montpellier "156-8, 39"]
theorem isMagasin'_disOf_iff {le intLe : M → M → Prop} :
    IsMagasin' le intLe (disOf intLe) ↔
      ((∀ X, le X X) ∧ (∀ X Y Z, le X Y → le Y Z → le X Z) ∧
          (∀ X Y, le X Y → le Y X → X = Y) ∧ (∀ X, intLe X X) ∧
          (∀ X Y Z, intLe X Y → intLe Y Z → intLe X Z) ∧
          (∀ X Y, intLe X Y → intLe Y X → X = Y)) ∧
        (∀ X Y Y₁ Y₂, intLe X Y₁ → le Y₁ Y → intLe X Y₂ → le Y₂ Y → Y₁ = Y₂) ∧
        (∀ X Y X', intLe X Y → le X' X → ∃ Y', le Y' Y ∧ intLe X' Y') := by
  constructor
  · intro h
    exact ⟨⟨h.le_refl, h.le_trans, h.le_antisymm, h.intLe_refl, h.intLe_trans,
      h.intLe_antisymm⟩, h.mag2'a, h.mag2'b⟩
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6⟩, ha, hb⟩
    exact {
      le_refl := h1
      le_trans := h2
      le_antisymm := h3
      intLe_refl := h4
      intLe_trans := h5
      intLe_antisymm := h6
      dis_symm := fun _ _ hd ⟨Z, hZX, hZY⟩ => hd ⟨Z, hZY, hZX⟩
      dis_irrefl := fun X hd => hd ⟨X, h4 X, h4 X⟩
      mag2'a := ha
      mag2'b := hb
      mag3' := fun _ _ _ _ hd hX hY ⟨Z, hZX, hZY⟩ => hd ⟨Z, h5 _ _ _ hZX hX, h5 _ _ _ hZY hY⟩
      mag4' := fun X Y hXY hne ⟨Z, hZX, hZY⟩ => hne (ha Z Y X Y hZX hXY hZY (h1 Y)) }

/-- The magasins of page 39 are faithful (`IsFidele`, page 93; « fidèles » in the table of
page 2). -/
theorem isFidele_disOf (intLe : M → M → Prop) : IsFidele intLe (disOf intLe) :=
  fun _ _ h ⟨Z, hZX, hZY⟩ => h Z hZX hZY

/-- Conversely, in a faithful magasin (Mag 1′ – Mag 4′), `|∘|` is the relation (*) of page 39. -/
theorem dis_iff_disOf {le intLe dis : M → M → Prop} (h : IsMagasin' le intLe dis)
    (hf : IsFidele intLe dis) (X Y : M) : dis X Y ↔ disOf intLe X Y := by
  constructor
  · rintro hXY ⟨Z, hZX, hZY⟩
    exact h.dis_irrefl Z (h.mag3' X Y Z Z hXY hZX hZY)
  · intro hd
    exact hf X Y fun Z hZX hZY => hd ⟨Z, hZX, hZY⟩

end Faithful

end Grothendieck.Folder156_8
