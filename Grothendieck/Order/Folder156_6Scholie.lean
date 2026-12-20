/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Order.Folder156_6Lieux
import Grothendieck.Attr

/-!
# Folder 156-6, pages 25–33: the Théorème-Scholie, corrected

The modernised reading `transcripts/156-6/156-6.modern.tex` (chapter VI, « Analysis situs
(deuxième mouture) », 18–22 June 1986). Page 28 says that, through `F ↦ Multomb F`, an
atelier `(𝔉, ≤, ≪)` (At 1 to At 7, the structure `Atelier` of `Folder156_6Atelier.lean`) is the
same as a set `𝓜` with a part `𝔉_𝓜` of the set figures in `𝓜`; pages 29–33 list the conditions
At*1 to At*5 on `𝔉_𝓜`, and pages 32–33 state the equivalence as a Théorème-Scholie. As listed
on page 33 it is false (`Ensembliste.theoremeScholie_false` in `Folder156_6Lieux.lean`): the
list drops the clause « `Φ_A ∈ 𝔉_𝓜` » that At*2 carries on page 31 (`Ensembliste.PrinMem`).
This file proves the equivalence with that clause restored.

## The refinement of set figures

At*3 needs a refinement `≪` of set figures. The one used is page 25's (`RaffE`): `Ψ ≪ Φ` when
`|Ψ| ⊂ |Φ|` and an increasing `f : Ψ → Φ` makes the square (1.42) commute, i.e. sends the open
stratum of each `A ∈ Ψ` into the open stratum of `f A`. For admissible figures it says: every
`A ∈ Ψ` lies in some `B ∈ Φ` whose open stratum contains that of `A` (`raffE_iff`); `f A` is
then the least member of `Φ` containing `A`. It is a partial order on set figures
(`raffE_refl`, `raffE_trans`, `raffE_antisymm`), and a sub-figure is a refinement
(`raffE_of_subFig`).

## Main results (number 6.4 of `docs/registers/geometrie-des-formes/chapter-6-ateliers.md`)

The corrected conditions are gathered in `Ensembliste.IsAtStarPair`: every member of `𝔉_𝓜` is a
set figure, At*1, At*2 with its membership clause of page 31, At*3 for `RaffE`, At*4, At*5.

* (1) `Ensembliste.isAtStarPair_range_MultombM`: for an atelier, the pair
  `(𝓜, {Multomb F})` satisfies them. The points are the multistrates, as on pages 28–29
  (`Atelier.OmbM`, `Atelier.MultombM`: `Omb X` and `Multomb F` as parts of the subtype of
  multistrates; `relabel_val_range_MultombM` links them to `Atelier.Multomb`). At*3 is the
  Proposition of pages 24–27 read on set figures, `Atelier.ll_iff_raffE`, proved by the page's
  route: `f X` is the least element of `F^X`, the square commutes by At 7, the converse uses only
  `Omb G ⊂ Omb F` and At 4 (page 27).
* (2) `Ensembliste.ofAtStar`: conversely, such a pair gives an atelier on `𝔉_𝓜`, ordered by
  inclusion, with `RaffE` as refinement; At 1 to At 7 are checked one by one
  (`ofAtStar_at1` … `ofAtStar_at7`). The multistrates are the `Φ_A` (`isMult_iff`, the bracket of
  page 32), and inclusion inside `𝔉_𝓜` is the sub-figure relation (`subFig_of_subset`, the
  Corollaire of page 31).
* (3) The two round trips. `Ensembliste.unitIso`: `F ↦ Multomb F` is an isomorphism of `𝔉` onto
  the atelier rebuilt from its pair, for `≤` (an `OrderIso`) and for `≪` (`unitIso_ll`).
  `Ensembliste.counit`: for a pair, the map `p ↦ Φ_{A(p)}`, `A(p)` the least strate of `𝓜*`
  containing `p` (page 29), is a bijection of `𝓜` onto the multistrates of the rebuilt atelier
  that carries `𝔉_𝓜` onto the pair of that atelier (`relabel e 𝔉_𝓜 = {Multomb F}`); it is the
  injection `𝓜 ↪ 𝔉̃` of page 32, which the page says is an isomorphism onto the strictly
  irreducible elements.
* `Ensembliste.theoremeScholie_corrige` puts (1), (2), (3) together.

**At 6 and At 7 (open in the register).** The corrected list gives them back: in
`ofAtStar_at6` and `ofAtStar_at7` they follow from the set figures being admissible, At*2 and its
membership clause, with At*3 not used. At*3 and At*5 serve only the second round trip, to
recover the points of `𝓜` (`raffE_prin_iff_subset`, `counit`). At*4 gives At 3, At*1 gives
At 1 and identifies the suprema. Conversely At*3, read with the refinement of page 25, already
contains the equality part of At*2 (`atStar2_of_atStar3`), as a margin of page 33 proposes in the
second transcription's reading; the membership clause is not contained in it (the pair `H₀` of
`Folder156_6Lieux.lean` satisfies At*3 for every refinement containing the sub-figures,
`atStar3_raffE_H₀`).

## What is not done

The category of page 32 is not specified there (« (quasi-) » ateliers, read with doubt). Here
the two constructions and the two round-trip isomorphisms are given explicitly; the functoriality
on isomorphisms and the naturality squares are not formalised. The first list of pages 29–31
(At*1 = separation of the points, At*3 = bounded unions) is not formalised separately: its
conditions are the same as those of page 33 plus the clause.

## How the proof relates to the sources

The forward direction follows the page: the Scholie of page 28, the map (*) of page 29, the
Proposition of pages 24–27 for At*3, the Corollaire of page 31 and the bracket of page 32 for the
order. The converse (At 1 to At 7 from the list) is not on the page; its route, through the
open strata of the set figures (`raffE_iff`), is the one of Book V, *Tame topology and finite
figures*, working version of 15 December 2026, chapter `06k_atstar_representation.tex`
(AI-produced, no human review), adapted: here At 6 and At 7 are proved without At*3.

## Where the two transcriptions differ

On pages 25–33 our transcription and the second one (Book V) agree on the statements used: both
read the definition of `≪` on page 25 with an increasing `f`, and At*2 with its membership clause
on page 31 and without it on page 33. They differ on two margins of page 33: the NB on At*4
(« il suffit » in ours, « il ne suffit pas » in Book V), not used here; and the long NB at the
foot of the page, read by fragments in ours, which Book V reads as proposing to merge At*2 and
At*3 into « `A ⊂ B ⇒ Φ_A ≪ Ψ_B` », with the corollary `Φ_A = Ψ_A` for `A = B`
(`atStar2_of_atStar3` proves that corollary). On page 31 Book V writes `Φ_A ∪ Φ_B` in At*4 where
ours has `Φ_A ∪ Ψ_B`, which the statement of page 33 confirms.

## References

* A. Grothendieck, *Vers une géométrie des formes*, chapter VI, « Analysis situs (deuxième
  mouture) » (18–22 June 1986), Folder 156-6, pp. 24–33 (reading
  `transcripts/156-6/156-6.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder156_6

open Grothendieck.Folder156_5

namespace Ensembliste

variable {L : Type*}

/-! ## Set figures: open strata and the refinement of page 25 -/

section RaffE

/-- Page 25: the refinement `Ψ ≪ Φ` of set figures: `|Ψ| ⊂ |Φ|` and an increasing
`f : Ψ → Φ` making (1.42) commute, i.e. sending the open stratum of each `A ∈ Ψ` into the open
stratum of `f A`. -/
@[montpellier "156-6, 25"]
def RaffE (Ψ Φ : Set (Set L)) : Prop :=
  ⋃₀ Ψ ⊆ ⋃₀ Φ ∧ ∃ f : Set L → Set L, (∀ A ∈ Ψ, f A ∈ Φ) ∧
    (∀ A ∈ Ψ, ∀ A' ∈ Ψ, A' ⊆ A → f A' ⊆ f A) ∧ ∀ A ∈ Ψ, stratum Ψ A ⊆ stratum Φ (f A)

theorem stratum_subset_self (Φ : Set (Set L)) (A : Set L) : stratum Φ A ⊆ A :=
  Set.sdiff_subset

/-- In an admissible figure, a member whose open stratum contains `a` is the least member
containing `a`. -/
theorem subset_of_mem_stratum {Φ : Set (Set L)} (hΦ : Admissible Φ) {A B : Set L} {a : L}
    (hA : A ∈ Φ) (ha : a ∈ stratum Φ A) (hB : B ∈ Φ) (haB : a ∈ B) : A ⊆ B := by
  obtain ⟨A₀, hA₀, haA₀, hmin⟩ := hΦ.1 a A hA ha.1
  have h1 : A₀ ⊆ A := hmin A hA ha.1
  by_cases h : A₀ = A
  · exact h ▸ hmin B hB haB
  · exact (ha.2 (Set.mem_sUnion.2 ⟨A₀, ⟨hA₀, Set.ssubset_iff_subset_ne.2 ⟨h1, h⟩⟩, haA₀⟩)).elim

/-- The open strata of distinct members are disjoint. -/
theorem eq_of_mem_stratum {Φ : Set (Set L)} (hΦ : Admissible Φ) {A B : Set L} {a : L}
    (hA : A ∈ Φ) (hB : B ∈ Φ) (haA : a ∈ stratum Φ A) (haB : a ∈ stratum Φ B) : A = B :=
  (subset_of_mem_stratum hΦ hA haA hB haB.1).antisymm (subset_of_mem_stratum hΦ hB haB hA haA.1)

/-- Every point of the support lies in an open stratum. -/
theorem exists_mem_stratum {Φ : Set (Set L)} (hΦ : Admissible Φ) {p : L} (hp : p ∈ ⋃₀ Φ) :
    ∃ A ∈ Φ, p ∈ stratum Φ A := by
  obtain ⟨A, hA, hpA⟩ := Set.mem_sUnion.1 hp
  obtain ⟨A₀, hA₀, hpA₀, hmin⟩ := hΦ.1 p A hA hpA
  refine ⟨A₀, hA₀, hpA₀, fun h => ?_⟩
  obtain ⟨B, ⟨hB, hBA⟩, hpB⟩ := Set.mem_sUnion.1 h
  exact hBA.not_subset (hmin B hB hpB)

theorem stratum_anti {Φ Φ' : Set (Set L)} (h : Φ' ⊆ Φ) (A : Set L) :
    stratum Φ A ⊆ stratum Φ' A := by
  have hsub : {B | B ∈ Φ' ∧ B ⊂ A} ⊆ {B | B ∈ Φ ∧ B ⊂ A} := fun _ hB => ⟨h hB.1, hB.2⟩
  exact fun _ hp => ⟨hp.1, fun h' => hp.2 (Set.sUnion_mono hsub h')⟩

/-- The open stratum of a member of a sub-figure is the same in the figure. -/
theorem stratum_subFig {Φ Ψ : Set (Set L)} (h : SubFig Ψ Φ) {A : Set L} (hA : A ∈ Ψ) :
    stratum Ψ A = stratum Φ A := by
  refine Set.Subset.antisymm (fun p hp => ⟨hp.1, fun h' => hp.2 ?_⟩) (stratum_anti h.1 A)
  obtain ⟨B, ⟨hB, hBA⟩, hpB⟩ := Set.mem_sUnion.1 h'
  exact Set.mem_sUnion.2 ⟨B, ⟨h.2 A hA B hB hBA.subset, hBA⟩, hpB⟩

/-- For admissible figures, `Ψ ≪ Φ` iff every `A ∈ Ψ` lies in a `B ∈ Φ` whose open stratum
contains that of `A`. -/
theorem raffE_iff {Ψ Φ : Set (Set L)} (hΨ : Admissible Ψ) (hΦ : Admissible Φ) :
    RaffE Ψ Φ ↔ ∀ A ∈ Ψ, ∃ B ∈ Φ, A ⊆ B ∧ stratum Ψ A ⊆ stratum Φ B := by
  constructor
  · rintro ⟨-, f, hf, hmono, hst⟩ A hA
    refine ⟨f A, hf A hA, fun p hp => ?_, hst A hA⟩
    obtain ⟨C, hC, hpC⟩ := exists_mem_stratum hΨ (Set.mem_sUnion.2 ⟨A, hA, hp⟩)
    have hCA : C ⊆ A := subset_of_mem_stratum hΨ hC hpC hA hp
    exact hmono A hA C hC hCA ((hst C hC hpC).1)
  · intro h
    have hex : ∀ A, ∃ B, A ∈ Ψ → B ∈ Φ ∧ A ⊆ B ∧ stratum Ψ A ⊆ stratum Φ B := by
      intro A
      by_cases hA : A ∈ Ψ
      · obtain ⟨B, hB⟩ := h A hA
        exact ⟨B, fun _ => hB⟩
      · exact ⟨A, fun h' => absurd h' hA⟩
    choose f hf using hex
    refine ⟨fun p hp => ?_, f, fun A hA => (hf A hA).1, fun A hA A' hA' hA'A => ?_,
      fun A hA => (hf A hA).2.2⟩
    · obtain ⟨A, hA, hpA⟩ := exists_mem_stratum hΨ hp
      exact Set.mem_sUnion.2 ⟨f A, (hf A hA).1, ((hf A hA).2.2 hpA).1⟩
    · obtain ⟨a, ha⟩ := hΨ.2 A' hA'
      exact subset_of_mem_stratum hΦ (hf A' hA').1 ((hf A' hA').2.2 ha) (hf A hA).1
        ((hf A hA).2.1 (hA'A ha.1))

theorem raffE_refl (Φ : Set (Set L)) : RaffE Φ Φ :=
  ⟨subset_rfl, id, fun _ hA => hA, fun _ _ _ _ h => h, fun _ _ => subset_rfl⟩

theorem raffE_trans {Φ Ψ Θ : Set (Set L)} (h₁ : RaffE Φ Ψ) (h₂ : RaffE Ψ Θ) : RaffE Φ Θ := by
  obtain ⟨hs₁, f, hf, hfm, hfs⟩ := h₁
  obtain ⟨hs₂, g, hg, hgm, hgs⟩ := h₂
  exact ⟨hs₁.trans hs₂, g ∘ f, fun A hA => hg _ (hf A hA),
    fun A hA A' hA' h => hgm _ (hf A hA) _ (hf A' hA') (hfm A hA A' hA' h),
    fun A hA => (hfs A hA).trans (hgs _ (hf A hA))⟩

theorem subset_of_raffE_of_raffE {Φ Ψ : Set (Set L)} (hΦ : Admissible Φ) (hΨ : Admissible Ψ)
    (h : RaffE Φ Ψ) (h' : RaffE Ψ Φ) : Φ ⊆ Ψ := by
  intro A hA
  obtain ⟨B, hB, hAB, hsAB⟩ := (raffE_iff hΦ hΨ).1 h A hA
  obtain ⟨C, hC, hBC, hsBC⟩ := (raffE_iff hΨ hΦ).1 h' B hB
  obtain ⟨a, ha⟩ := hΦ.2 A hA
  have hAC : A = C := eq_of_mem_stratum hΦ hA hC ha (hsBC (hsAB ha))
  have hBA : B ⊆ A := hAC ▸ hBC
  exact (hAB.antisymm hBA) ▸ hB

theorem raffE_antisymm {Φ Ψ : Set (Set L)} (hΦ : Admissible Φ) (hΨ : Admissible Ψ)
    (h : RaffE Φ Ψ) (h' : RaffE Ψ Φ) : Φ = Ψ :=
  (subset_of_raffE_of_raffE hΦ hΨ h h').antisymm (subset_of_raffE_of_raffE hΨ hΦ h' h)

/-- A sub-figure is a refinement. -/
theorem raffE_of_subFig {Φ Ψ : Set (Set L)} (h : SubFig Ψ Φ) : RaffE Ψ Φ :=
  ⟨Set.sUnion_mono h.1, id, fun _ hA => h.1 hA, fun _ _ _ _ h' => h',
    fun _ hA => (stratum_subFig h hA).le⟩

/-- A refinement `Ψ ≪ Φ` restricts to `Ψ_A ≪ Φ_B` for `B ∈ Φ`, `A ⊂ B`. -/
theorem raffE_prin {Ψ Φ : Set (Set L)} (hΨ : Admissible Ψ) (hΦ : Admissible Φ)
    (h : RaffE Ψ Φ) {A B : Set L} (hB : B ∈ Φ) (hAB : A ⊆ B) :
    RaffE (prin Ψ A) (prin Φ B) := by
  refine (raffE_iff (admissible_of_subFig hΨ subFig_prin)
    (admissible_of_subFig hΦ subFig_prin)).2 fun C hC => ?_
  obtain ⟨D, hD, hCD, hsCD⟩ := (raffE_iff hΨ hΦ).1 h C hC.1
  obtain ⟨a, ha⟩ := hΨ.2 C hC.1
  have hDB : D ⊆ B := subset_of_mem_stratum hΦ hD (hsCD ha) hB (hAB (hC.2 ha.1))
  refine ⟨D, ⟨hD, hDB⟩, hCD, ?_⟩
  rw [stratum_subFig subFig_prin hC, stratum_subFig subFig_prin ⟨hD, hDB⟩]
  exact hsCD

end RaffE

/-! ## The corrected conditions -/

/-- The conditions of the Théorème-Scholie (pages 32–33) with the membership clause of At*2
restored from page 31: the members of `𝔉_𝓜` are set figures, At*1, At*2 with « `Φ_A ∈ 𝔉_𝓜` »,
At*3 for the refinement `RaffE` of page 25, At*4, At*5. -/
structure IsAtStarPair (H : Set (Set (Set L))) : Prop where
  /-- `𝔉_𝓜 ⊂ Fig(𝓜)`. -/
  fig : ∀ Φ ∈ H, Admissible Φ
  /-- At*1. -/
  star1 : AtStar1 H
  /-- At*2. -/
  star2 : AtStar2 H
  /-- The membership clause of At*2 (page 31). -/
  mem : PrinMem H
  /-- At*3. -/
  star3 : AtStar3 RaffE H
  /-- At*4. -/
  star4 : AtStar4 H
  /-- At*5. -/
  star5 : AtStar5 H

/-- The margin NB of page 33, as the second transcription (Book V) reads it: At*3 contains the
equality part of At*2, since for `A = B` it gives `Φ_A ≪ Ψ_A ≪ Φ_A`. -/
theorem atStar2_of_atStar3 {H : Set (Set (Set L))} (hfig : ∀ Φ ∈ H, Admissible Φ)
    (h3 : AtStar3 RaffE H) : AtStar2 H := fun Φ hΦ Ψ hΨ A hAΦ hAΨ =>
  raffE_antisymm (admissible_of_subFig (hfig Φ hΦ) subFig_prin)
    (admissible_of_subFig (hfig Ψ hΨ) subFig_prin) (h3 Φ hΦ Ψ hΨ A hAΦ A hAΨ subset_rfl)
    (h3 Ψ hΨ Φ hΦ A hAΨ A hAΦ subset_rfl)

/-- The pair `H₀` of `Folder156_6Lieux.lean` satisfies At*3 for the refinement of page 25, yet not
the corrected conditions: the membership clause is independent of the list of page 33. -/
theorem atStar3_raffE_H₀ : AtStar3 RaffE H₀ ∧ ¬ IsAtStarPair H₀ :=
  ⟨atStar3_H₀ RaffE fun _ _ h => raffE_of_subFig h, fun h => not_prinMem_H₀ h.mem⟩

end Ensembliste

/-! ## (1) The pair of an atelier -/

namespace Atelier

variable {𝔉 : Type*} [PartialOrder 𝔉] (A : Atelier 𝔉)

/-- `Omb X` as a part of the set `𝓜` of multistrates (page 29: `𝓜_{≪X}`). -/
def OmbM (X : 𝔉) : Set {Y : 𝔉 // IsMult Y} := {Y | A.ll Y.val X}

/-- `Multomb F` as a set figure in `𝓜` (page 28). -/
def MultombM (F : 𝔉) : Set (Set {Y : 𝔉 // IsMult Y}) := A.OmbM '' depl F

variable {A}

theorem mem_OmbM {X : 𝔉} {Y : {Y : 𝔉 // IsMult Y}} : Y ∈ A.OmbM X ↔ A.ll Y.val X := Iff.rfl

theorem image_val_OmbM (X : 𝔉) : Subtype.val '' A.OmbM X = A.Omb X := by
  ext Y
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨Y.property, hY⟩
  · intro hY
    exact ⟨⟨Y, hY.1⟩, hY.2, rfl⟩

/-- Relabelled along the inclusion `𝓜 ⊂ 𝔉`, the pair `{MultombM F}` is `{Multomb F}`. -/
theorem relabel_val_range_MultombM :
    Ensembliste.relabel Subtype.val (Set.range A.MultombM) = Set.range A.Multomb := by
  ext Φ
  constructor
  · rintro ⟨_, ⟨F, rfl⟩, rfl⟩
    refine ⟨F, ?_⟩
    change A.Omb '' depl F = Set.image Subtype.val '' (A.OmbM '' depl F)
    rw [Set.image_image]
    exact Set.image_congr fun X _ => (image_val_OmbM X).symm
  · rintro ⟨F, rfl⟩
    refine ⟨A.MultombM F, ⟨F, rfl⟩, ?_⟩
    change Set.image Subtype.val '' (A.OmbM '' depl F) = A.Omb '' depl F
    rw [Set.image_image]
    exact Set.image_congr fun X _ => image_val_OmbM X

theorem OmbM_subset_iff {X Y : 𝔉} (hX : IsMult X) : A.OmbM X ⊆ A.OmbM Y ↔ A.ll X Y :=
  ⟨fun h => mem_OmbM.1 (h (show (⟨X, hX⟩ : {Y : 𝔉 // IsMult Y}) ∈ A.OmbM X from A.ll_refl X)),
    fun h _ hZ => A.ll_trans _ _ _ hZ h⟩

theorem OmbM_inj {X Y : 𝔉} (hX : IsMult X) (hY : IsMult Y) (h : A.OmbM X = A.OmbM Y) :
    X = Y :=
  A.ll_antisymm _ _ ((OmbM_subset_iff hX).1 h.le) ((OmbM_subset_iff hY).1 h.ge)

theorem depl_subset_of_MultombM_subset {F G : 𝔉} (h : A.MultombM F ⊆ A.MultombM G) :
    depl F ⊆ depl G := by
  intro X hX
  obtain ⟨Y, hY, hYX⟩ := h (Set.mem_image_of_mem A.OmbM hX)
  exact OmbM_inj (mem_depl.1 hY).1 (mem_depl.1 hX).1 hYX ▸ hY

/-- `F ≤ G` iff `MultombM F ⊂ MultombM G` (page 23). -/
theorem le_iff_MultombM {F G : 𝔉} : F ≤ G ↔ A.MultombM F ⊆ A.MultombM G :=
  ⟨fun h => Set.image_mono (depl_mono h),
    fun h => A.le_iff_depl_subset.2 (depl_subset_of_MultombM_subset h)⟩

theorem MultombM_injective : Function.Injective A.MultombM := fun _ _ h =>
  le_antisymm (le_iff_MultombM.2 h.le) (le_iff_MultombM.2 h.ge)

/-- Inside one figure, inclusion of shadows is the order (At 6). -/
theorem OmbM_subset_iff_le {F X Y : 𝔉} (hX : X ∈ depl F) (hY : Y ∈ depl F) :
    A.OmbM X ⊆ A.OmbM Y ↔ X ≤ Y := by
  rw [OmbM_subset_iff (mem_depl.1 hX).1]
  exact ⟨A.at6 X Y (mem_depl.1 hX).1 (mem_depl.1 hY).1
    (compat_of_le (mem_depl.1 hX).2 (mem_depl.1 hY).2), A.ll_of_le X Y⟩

/-- The open stratum of `Omb X` in `Multomb F` is `Omb(X)°` (page 26, (1.43)). -/
theorem mem_stratum_MultombM {F X : 𝔉} (hX : X ∈ depl F) {Z : {Y : 𝔉 // IsMult Y}} :
    Z ∈ stratum (A.MultombM F) (A.OmbM X) ↔ IntLl A.ll Z.val X := by
  constructor
  · rintro ⟨hZX, hZ⟩
    refine ⟨hZX, fun Y' hY' hZY' hY'X => by_contra fun hne => hZ ?_⟩
    have hY'F : Y' ∈ depl F := mem_depl.2 ⟨hY', hY'X.trans (mem_depl.1 hX).2⟩
    refine Set.mem_sUnion.2 ⟨A.OmbM Y', ⟨Set.mem_image_of_mem _ hY'F, ?_⟩, hZY'⟩
    exact Set.ssubset_iff_subset_ne.2 ⟨(OmbM_subset_iff_le hY'F hX).2 hY'X,
      fun h => hne (OmbM_inj hY' (mem_depl.1 hX).1 h)⟩
  · intro h
    refine ⟨h.1, fun h' => ?_⟩
    obtain ⟨B, ⟨⟨Y, hY, rfl⟩, hYX⟩, hZY⟩ := Set.mem_sUnion.1 h'
    have hle : Y ≤ X := (OmbM_subset_iff_le hY hX).1 hYX.subset
    exact hYX.ne (congrArg A.OmbM (h.2 Y (mem_depl.1 hY).1 hZY hle))

/-- `Multomb F` is a set figure in `𝓜` (pages 25 and 28). -/
theorem admissible_MultombM (F : 𝔉) : Admissible (A.MultombM F) := by
  refine ⟨fun Z B hB hZB => ?_, fun B hB => ?_⟩
  · obtain ⟨X, hX, rfl⟩ := hB
    obtain ⟨Y, hY⟩ := A.at5 Z.val F Z.property (A.ll_of_ll_of_le hZB (mem_depl.1 hX).2)
    refine ⟨A.OmbM Y, Set.mem_image_of_mem _ hY.1.1, hY.1.2, fun B' hB' hZB' => ?_⟩
    obtain ⟨X', hX', rfl⟩ := hB'
    exact fun W hW => A.ll_of_ll_of_le hW (hY.2 ⟨hX', hZB'⟩)
  · obtain ⟨X, hX, rfl⟩ := hB
    exact ⟨⟨X, (mem_depl.1 hX).1⟩, (mem_stratum_MultombM hX).2 A.intLl_self⟩

/-- The support of `Multomb F` is `Omb F` (At 4, page 25). -/
theorem sUnion_MultombM (F : 𝔉) : ⋃₀ A.MultombM F = A.OmbM F := by
  ext Z
  constructor
  · intro h
    obtain ⟨_, ⟨X, hX, rfl⟩, hZX⟩ := Set.mem_sUnion.1 h
    exact A.ll_of_ll_of_le hZX (mem_depl.1 hX).2
  · intro h
    obtain ⟨Y, hY, hZY⟩ := (A.at4 F Z.val).1 h Z.val (mem_depl_self Z.property)
    exact Set.mem_sUnion.2 ⟨A.OmbM Y, Set.mem_image_of_mem _ hY, hZY⟩

/-- Pages 24–27, Proposition, read on set figures: `G ≪ F` iff `Multomb G ≪ Multomb F` for the
refinement of page 25. As on the page, `f X` is the least element of `F^X`, the square (1.42)
commutes by At 7, and the converse uses only `Omb G ⊂ Omb F` and At 4 (page 27). -/
theorem ll_iff_raffE {F G : 𝔉} :
    A.ll G F ↔ Ensembliste.RaffE (A.MultombM G) (A.MultombM F) := by
  constructor
  · intro h
    refine (Ensembliste.raffE_iff (admissible_MultombM G) (admissible_MultombM F)).2 ?_
    rintro _ ⟨X, hX, rfl⟩
    have hXm := (mem_depl.1 hX).1
    obtain ⟨Y, hY⟩ := A.at5 X F hXm (A.ll_of_le_of_ll (mem_depl.1 hX).2 h)
    refine ⟨A.OmbM Y, Set.mem_image_of_mem _ hY.1.1, (OmbM_subset_iff hXm).2 hY.1.2,
      fun Z hZ => ?_⟩
    refine (mem_stratum_MultombM hY.1.1).2 ?_
    exact A.at7 Z.val X Y Z.property hXm (mem_depl.1 hY.1.1).1
      ((mem_stratum_MultombM hX).1 hZ) (intLl_of_isLeast hY)
  · rintro ⟨hs, -⟩
    rw [sUnion_MultombM, sUnion_MultombM] at hs
    refine (A.at4 F G).2 fun X hX => ?_
    have hXF : A.ll X F := mem_OmbM.1 (hs (show (⟨X, (mem_depl.1 hX).1⟩ : {Y : 𝔉 // IsMult Y}) ∈
      A.OmbM G from A.ll_of_le X G (mem_depl.1 hX).2))
    exact (A.at4 F X).1 hXF X (mem_depl_self (mem_depl.1 hX).1)

/-- For a strate `X` of `F`, the multistrate `(Multomb F)_{Omb X}` is `Multomb X`. -/
theorem prin_MultombM {F X : 𝔉} (hX : X ∈ depl F) :
    Ensembliste.prin (A.MultombM F) (A.OmbM X) = A.MultombM X := by
  ext B
  constructor
  · rintro ⟨⟨Y, hY, rfl⟩, hYX⟩
    exact ⟨Y, mem_depl.2 ⟨(mem_depl.1 hY).1, (OmbM_subset_iff_le hY hX).1 hYX⟩, rfl⟩
  · rintro ⟨Y, hY, rfl⟩
    refine ⟨⟨Y, depl_mono (mem_depl.1 hX).2 hY, rfl⟩, fun Z hZ => ?_⟩
    exact A.ll_of_ll_of_le hZ (mem_depl.1 hY).2

theorem sUnion_range_MultombM :
    ⋃₀ Set.range A.MultombM = Set.range fun X : {Y : 𝔉 // IsMult Y} => A.OmbM X.val := by
  ext B
  constructor
  · intro h
    obtain ⟨_, ⟨F, rfl⟩, X, hX, rfl⟩ := Set.mem_sUnion.1 h
    exact ⟨⟨X, (mem_depl.1 hX).1⟩, rfl⟩
  · rintro ⟨X, rfl⟩
    exact Set.mem_sUnion.2 ⟨_, ⟨X.val, rfl⟩, Set.mem_image_of_mem _ (mem_depl_self X.property)⟩

end Atelier

namespace Ensembliste

variable {L : Type*}

section Forward

variable {𝔉 : Type*} [PartialOrder 𝔉] (A : Atelier 𝔉)

open Atelier

theorem atStar1_range_MultombM : AtStar1 (Set.range A.MultombM) := by
  have := A.at1.1
  refine ⟨?_, fun S hS Φ hΦ hSΦ => ?_⟩
  · obtain ⟨b, hb⟩ := A.at1.2 ∅ bddAbove_empty
    refine ⟨b, ?_⟩
    rw [MultombM, A.isBot_iff_depl_eq_empty.1 (isLUB_empty_iff.1 hb), Set.image_empty]
  · obtain ⟨G, rfl⟩ := hΦ
    set T : Set 𝔉 := {F | A.MultombM F ∈ S}
    have hT : BddAbove T := ⟨G, fun F hF => le_iff_MultombM.2 (hSΦ _ hF)⟩
    obtain ⟨t, ht⟩ := A.at1.2 T hT
    refine ⟨t, ?_⟩
    rw [MultombM, depl_of_isLUB ht, Set.image_iUnion₂]
    ext B
    simp only [Set.mem_iUnion, exists_prop, Set.mem_sUnion]
    constructor
    · rintro ⟨F, hF, hB⟩
      exact ⟨_, hF, hB⟩
    · rintro ⟨Ψ, hΨ, hB⟩
      obtain ⟨F, rfl⟩ := hS hΨ
      exact ⟨F, hΨ, hB⟩

theorem atStar2_prinMem_range_MultombM :
    AtStar2 (Set.range A.MultombM) ∧ PrinMem (Set.range A.MultombM) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨F, rfl⟩ _ ⟨G, rfl⟩ _ ⟨X, hX, rfl⟩ ⟨Y, hY, hYX⟩
    have hXY : Y = X := OmbM_inj (mem_depl.1 hY).1 (mem_depl.1 hX).1 hYX
    subst hXY
    rw [prin_MultombM hX, prin_MultombM hY]
  · rintro _ ⟨F, rfl⟩ _ ⟨X, hX, rfl⟩
    exact ⟨X, (prin_MultombM hX).symm⟩

theorem atStar3_range_MultombM : AtStar3 RaffE (Set.range A.MultombM) := by
  rintro _ ⟨F, rfl⟩ _ ⟨G, rfl⟩ _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩ hXY
  rw [prin_MultombM hX, prin_MultombM hY]
  exact ll_iff_raffE.1 ((OmbM_subset_iff (mem_depl.1 hX).1).1 hXY)

theorem atStar4_range_MultombM : AtStar4 (Set.range A.MultombM) := by
  rintro _ ⟨F, rfl⟩ _ ⟨G, rfl⟩ h
  have hc : Compat F G := A.at3 F G fun X hX Y hY => by
    obtain ⟨K, hK⟩ := h _ (Set.mem_image_of_mem _ hX) _ (Set.mem_image_of_mem _ hY)
    rw [prin_MultombM hX, prin_MultombM hY] at hK
    exact compat_of_le (le_iff_MultombM.2 (hK ▸ Set.subset_union_left))
      (le_iff_MultombM.2 (hK ▸ Set.subset_union_right))
  obtain ⟨s, hs⟩ := A.at1.2 _ hc
  refine ⟨s, ?_⟩
  rw [MultombM, depl_of_isLUB hs, Set.biUnion_insert, Set.biUnion_singleton, Set.image_union]
  rfl

theorem atStar5_range_MultombM : AtStar5 (Set.range A.MultombM) := by
  rw [AtStar5, sUnion_range_MultombM]
  refine ⟨⟨fun Z B hB hZB => ?_, fun B hB => ?_⟩, ?_, fun x y hxy => ?_⟩
  · refine ⟨A.OmbM Z.val, ⟨Z, rfl⟩, A.ll_refl _, ?_⟩
    rintro _ ⟨X', rfl⟩ hZX'
    exact (OmbM_subset_iff Z.property).2 hZX'
  · obtain ⟨X, rfl⟩ := hB
    refine ⟨X, A.ll_refl _, fun h => ?_⟩
    obtain ⟨_, ⟨⟨Y, rfl⟩, hYX⟩, hXY⟩ := Set.mem_sUnion.1 h
    exact hYX.not_subset ((OmbM_subset_iff X.property).2 hXY)
  · refine Set.eq_univ_of_forall fun Z => Set.mem_sUnion.2 ⟨_, ⟨Z, rfl⟩, A.ll_refl _⟩
  · by_cases h : A.ll x.val y.val
    · refine ⟨A.OmbM x.val, ⟨x, rfl⟩, Or.inl ⟨A.ll_refl _, fun h' => hxy ?_⟩⟩
      exact Subtype.ext (A.ll_antisymm _ _ h h')
    · exact ⟨A.OmbM y.val, ⟨y, rfl⟩, Or.inr ⟨A.ll_refl _, h⟩⟩

/-- (1) For an atelier (At 1 to At 7), the pair `(𝓜, {Multomb F})` satisfies the corrected
conditions: At*1 to At*5, At*2 with its membership clause, At*3 for the refinement of page 25. -/
theorem isAtStarPair_range_MultombM : IsAtStarPair (Set.range A.MultombM) :=
  ⟨fun _ ⟨F, hF⟩ => hF ▸ admissible_MultombM F, atStar1_range_MultombM A,
    (atStar2_prinMem_range_MultombM A).1, (atStar2_prinMem_range_MultombM A).2,
    atStar3_range_MultombM A, atStar4_range_MultombM A, atStar5_range_MultombM A⟩

end Forward

/-! ## (2) The atelier of a pair -/

section Converse

variable {H : Set (Set (Set L))}

/-- Page 31, Corollaire (from At*2): if `Φ ⊂ Ψ` in `𝔉_𝓜`, then `Φ` is closed in `Ψ`, a
sub-figure. -/
@[montpellier "156-6, 31"]
theorem subFig_of_subset (h2 : AtStar2 H) {Φ Ψ : Set (Set L)} (hΦ : Φ ∈ H) (hΨ : Ψ ∈ H)
    (h : Φ ⊆ Ψ) : SubFig Φ Ψ := by
  refine ⟨h, fun A hA C hC hCA => ?_⟩
  have : C ∈ prin Ψ A := ⟨hC, hCA⟩
  rw [← h2 Φ hΦ Ψ hΨ A hA (h hA)] at this
  exact this.1

/-- A part `X` of `𝔉_𝓜` with a largest member `A` is `Φ_A` in every `Φ ∈ 𝔉_𝓜` containing `A`. -/
theorem eq_prin_of_top (h2 : AtStar2 H) {X Φ : Set (Set L)} (hX : X ∈ H) (hΦ : Φ ∈ H)
    {A : Set L} (hAX : A ∈ X) (hAΦ : A ∈ Φ) (htop : ∀ C ∈ X, C ⊆ A) : X = prin Φ A := by
  rw [← h2 X hX Φ hΦ A hAX hAΦ, prin_eq_self htop]

/-- The order of `𝔉_𝓜` is inclusion. -/
theorem le_iff_subset {X Y : {Φ : Set (Set L) // Φ ∈ H}} : X ≤ Y ↔ X.val ⊆ Y.val := Iff.rfl

theorem isLUB_sUnion (h1 : AtStar1 H) {S : Set {Φ : Set (Set L) // Φ ∈ H}} (hS : BddAbove S) :
    ∃ hu : ⋃₀ (Subtype.val '' S) ∈ H, IsLUB S ⟨⋃₀ (Subtype.val '' S), hu⟩ := by
  obtain ⟨Θ, hΘ⟩ := hS
  have hu : ⋃₀ (Subtype.val '' S) ∈ H := h1.2 _ (by rintro _ ⟨X, -, rfl⟩; exact X.property)
    Θ.val Θ.property (by rintro _ ⟨X, hX, rfl⟩; exact hΘ hX)
  refine ⟨hu, fun X hX => Set.subset_sUnion_of_mem ⟨X, hX, rfl⟩, fun U hU => ?_⟩
  exact Set.sUnion_subset (by rintro _ ⟨X, hX, rfl⟩; exact hU hX)

/-- At*1: suprema in `𝔉_𝓜` are unions. -/
theorem val_of_isLUB (h1 : AtStar1 H) {S : Set {Φ : Set (Set L) // Φ ∈ H}}
    {s : {Φ : Set (Set L) // Φ ∈ H}} (hs : IsLUB S s) : s.val = ⋃₀ (Subtype.val '' S) := by
  obtain ⟨hu, hl⟩ := isLUB_sUnion h1 ⟨s, hs.1⟩
  exact congrArg Subtype.val (hs.unique hl)

/-- The strictly irreducible elements of `𝔉_𝓜` are the members with a largest strate, the `Φ_A`
(the bracket of page 32). -/
theorem isMult_iff (h1 : AtStar1 H) (h2 : AtStar2 H) (hP : PrinMem H)
    {X : {Φ : Set (Set L) // Φ ∈ H}} : Atelier.IsMult X ↔ ∃ A ∈ X.val, ∀ C ∈ X.val, C ⊆ A := by
  constructor
  · intro hX
    set S : Set {Φ : Set (Set L) // Φ ∈ H} := {Y | ∃ A ∈ X.val, Y.val = prin X.val A}
    have hS : IsLUB S X := by
      refine ⟨fun Y ⟨A, _, hY⟩ => by rw [le_iff_subset, hY]; exact subFig_prin.1,
      fun U hU A hA => ?_⟩
      exact hU (show (⟨prin X.val A, hP _ X.property A hA⟩ : {Φ // Φ ∈ H}) ∈ S from
        ⟨A, hA, rfl⟩) (mem_prin_self hA)
    obtain ⟨Y, ⟨A, hA, hY⟩, hXY⟩ := hX S X hS le_rfl
    refine ⟨A, hA, fun C hC => ?_⟩
    have : C ∈ Y.val := hXY hC
    rw [hY] at this
    exact this.2
  · rintro ⟨A, hA, htop⟩ S s hs hXs
    rw [le_iff_subset, val_of_isLUB h1 hs] at hXs
    obtain ⟨_, ⟨Y, hY, rfl⟩, hAY⟩ := Set.mem_sUnion.1 (hXs hA)
    refine ⟨Y, hY, ?_⟩
    rw [le_iff_subset, eq_prin_of_top h2 X.property Y.property hA hAY htop]
    exact subFig_prin.1

/-- The multistrate `Φ_A` of `𝔉_𝓜`, as an element. -/
def prinElt (hP : PrinMem H) {Φ : Set (Set L)} (hΦ : Φ ∈ H) {A : Set L} (hA : A ∈ Φ) :
    {Φ : Set (Set L) // Φ ∈ H} :=
  ⟨prin Φ A, hP Φ hΦ A hA⟩

theorem prinElt_mem_depl (h1 : AtStar1 H) (h2 : AtStar2 H) (hP : PrinMem H)
    {Φ : {Φ : Set (Set L) // Φ ∈ H}} {A : Set L} (hA : A ∈ Φ.val) :
    prinElt hP Φ.property hA ∈ Atelier.depl Φ :=
  Atelier.mem_depl.2 ⟨(isMult_iff h1 h2 hP).2 ⟨A, mem_prin_self hA, fun _ hC => hC.2⟩,
    subFig_prin.1⟩

/-- At 1 for `𝔉_𝓜` (At*1). -/
theorem ofAtStar_at1 (h1 : AtStar1 H) :
    Nonempty {Φ : Set (Set L) // Φ ∈ H} ∧
      ∀ S : Set {Φ : Set (Set L) // Φ ∈ H}, BddAbove S → ∃ s, IsLUB S s :=
  ⟨⟨⟨∅, h1.1⟩⟩, fun _ hS => let ⟨_, hl⟩ := isLUB_sUnion h1 hS; ⟨_, hl⟩⟩

/-- At 2 for `𝔉_𝓜` (At*1, At*2 and its clause). -/
theorem ofAtStar_at2 (h1 : AtStar1 H) (h2 : AtStar2 H) (hP : PrinMem H)
    (F : {Φ : Set (Set L) // Φ ∈ H}) : IsLUB (Atelier.depl F) F :=
  ⟨fun _ hX => (Atelier.mem_depl.1 hX).2, fun _ hU _ hA =>
    hU (prinElt_mem_depl h1 h2 hP hA) (mem_prin_self hA)⟩

/-- Compatibility in `𝔉_𝓜` (At*1). -/
theorem compat_iff (h1 : AtStar1 H) {X Y : {Φ : Set (Set L) // Φ ∈ H}} :
    Atelier.Compat X Y ↔ X.val ∪ Y.val ∈ H := by
  constructor
  · rintro ⟨Θ, hΘ⟩
    have := h1.2 {X.val, Y.val} (by
      rintro _ (rfl | rfl)
      exacts [X.property, Y.property]) Θ.val Θ.property (by
      rintro _ (rfl | rfl)
      exacts [hΘ (by simp), hΘ (by simp)])
    rwa [Set.sUnion_pair] at this
  · intro h
    refine ⟨⟨_, h⟩, fun Z hZ => ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hZ
    rcases hZ with rfl | rfl
    exacts [Set.subset_union_left, Set.subset_union_right]

/-- At 3 for `𝔉_𝓜` (At*1, At*2 and its clause, At*4). -/
theorem ofAtStar_at3 (h1 : AtStar1 H) (h2 : AtStar2 H) (hP : PrinMem H) (h4 : AtStar4 H)
    (F G : {Φ : Set (Set L) // Φ ∈ H}) :
    (∀ X ∈ Atelier.depl F, ∀ Y ∈ Atelier.depl G, Atelier.Compat X Y) → Atelier.Compat F G := by
  intro h
  refine (compat_iff h1).2 (h4 F.val F.property G.val G.property fun A hA B hB => ?_)
  exact (compat_iff h1).1 (h _ (prinElt_mem_depl h1 h2 hP hA) _ (prinElt_mem_depl h1 h2 hP hB))

/-- At 4 for `𝔉_𝓜` (set figures, At*1, At*2 and its clause). -/
theorem ofAtStar_at4 (hfig : ∀ Φ ∈ H, Admissible Φ) (h1 : AtStar1 H) (h2 : AtStar2 H)
    (hP : PrinMem H) (F G : {Φ : Set (Set L) // Φ ∈ H}) :
    RaffE G.val F.val ↔ ∀ X ∈ Atelier.depl G, ∃ Y ∈ Atelier.depl F, RaffE X.val Y.val := by
  have hF := hfig _ F.property
  have hG := hfig _ G.property
  constructor
  · intro h X hX
    obtain ⟨A, hA, htop⟩ := (isMult_iff h1 h2 hP).1 (Atelier.mem_depl.1 hX).1
    have hAG : A ∈ G.val := (Atelier.mem_depl.1 hX).2 hA
    obtain ⟨B, hB, hAB, -⟩ := (raffE_iff hG hF).1 h A hAG
    refine ⟨prinElt hP F.property hB, prinElt_mem_depl h1 h2 hP hB, ?_⟩
    change RaffE X.val (prin F.val B)
    rw [eq_prin_of_top h2 X.property G.property hA hAG htop]
    exact raffE_prin hG hF h hB hAB
  · intro h
    refine (raffE_iff hG hF).2 fun A hA => ?_
    obtain ⟨Y, hY, hXY⟩ := h _ (prinElt_mem_depl h1 h2 hP hA)
    have hYF := subFig_of_subset h2 Y.property F.property (Atelier.mem_depl.1 hY).2
    obtain ⟨B, hB, hAB, hst⟩ := (raffE_iff (hfig _ (hP _ G.property A hA)) (hfig _ Y.property)).1
      hXY A (mem_prin_self hA)
    refine ⟨B, hYF.1 hB, hAB, ?_⟩
    rw [← stratum_subFig hYF hB, ← stratum_subFig subFig_prin (mem_prin_self hA)]
    exact hst

/-- At 5 for `𝔉_𝓜` (set figures, At*1, At*2 and its clause). -/
theorem ofAtStar_at5 (hfig : ∀ Φ ∈ H, Admissible Φ) (h1 : AtStar1 H) (h2 : AtStar2 H)
    (hP : PrinMem H) (X F : {Φ : Set (Set L) // Φ ∈ H}) (hX : Atelier.IsMult X)
    (hXF : RaffE X.val F.val) :
    ∃ Y, IsLeast {Y | Y ∈ Atelier.depl F ∧ RaffE X.val Y.val} Y := by
  have hFa := hfig _ F.property
  have hXa := hfig _ X.property
  obtain ⟨A, hA, htop⟩ := (isMult_iff h1 h2 hP).1 hX
  obtain ⟨B, hB, hAB, hst⟩ := (raffE_iff hXa hFa).1 hXF A hA
  refine ⟨prinElt hP F.property hB, ⟨prinElt_mem_depl h1 h2 hP hB, ?_⟩, ?_⟩
  · change RaffE X.val (prin F.val B)
    rw [eq_prin_of_top h2 X.property X.property hA hA htop]
    exact raffE_prin hXa hFa hXF hB hAB
  · rintro Y ⟨hY, hXY⟩
    have hYF := subFig_of_subset h2 Y.property F.property (Atelier.mem_depl.1 hY).2
    obtain ⟨B', hB', -, hst'⟩ := (raffE_iff hXa (hfig _ Y.property)).1 hXY A hA
    obtain ⟨a, ha⟩ := hXa.2 A hA
    have hBB' : B = B' := eq_of_mem_stratum hFa hB (hYF.1 hB') (hst ha)
      ((stratum_subFig hYF hB') ▸ hst' ha)
    subst hBB'
    exact fun C hC => hYF.2 B hB' C hC.1 hC.2

/-- At 6 for `𝔉_𝓜`: compatible multistrates, `X ≪ Y ⇒ X ⊂ Y` (set figures, At*1, At*2 and its
clause; At*3 is not used). -/
theorem ofAtStar_at6 (hfig : ∀ Φ ∈ H, Admissible Φ) (h1 : AtStar1 H) (h2 : AtStar2 H)
    (hP : PrinMem H) (X Y : {Φ : Set (Set L) // Φ ∈ H}) (hX : Atelier.IsMult X)
    (hY : Atelier.IsMult Y) (hc : Atelier.Compat X Y) (hXY : RaffE X.val Y.val) : X ≤ Y := by
  obtain ⟨A, hA, htopA⟩ := (isMult_iff h1 h2 hP).1 hX
  obtain ⟨B, hB, htopB⟩ := (isMult_iff h1 h2 hP).1 hY
  obtain ⟨B', hB', hAB', -⟩ := (raffE_iff (hfig _ X.property) (hfig _ Y.property)).1 hXY A hA
  have hΘ := (compat_iff h1).1 hc
  have hYΘ := subFig_of_subset h2 Y.property hΘ Set.subset_union_right
  have hAY : A ∈ Y.val :=
    hYΘ.2 B hB A (Or.inl hA) (hAB'.trans (htopB B' hB'))
  exact fun C hC => hYΘ.2 A hAY C (Or.inl hC) (htopA C hC)

/-- Interior refinement of two multistrates `X = Φ_A`, `Y = Φ_B` of `𝔉_𝓜`: `X ≪ Y` and the
open stratum of `A` lies in that of `B`. -/
theorem intLl_iff (hfig : ∀ Φ ∈ H, Admissible Φ) (h1 : AtStar1 H) (h2 : AtStar2 H)
    (hP : PrinMem H) {X Y : {Φ : Set (Set L) // Φ ∈ H}} {A B : Set L} (hA : A ∈ X.val)
    (htopA : ∀ C ∈ X.val, C ⊆ A) (hB : B ∈ Y.val) (htopB : ∀ C ∈ Y.val, C ⊆ B) :
    Atelier.IntLl (fun U V => RaffE U.val V.val) X Y ↔
      RaffE X.val Y.val ∧ stratum X.val A ⊆ stratum Y.val B := by
  have hXa := hfig _ X.property
  have hYa := hfig _ Y.property
  constructor
  · rintro ⟨hXY, hint⟩
    refine ⟨hXY, ?_⟩
    obtain ⟨B₁, hB₁, hAB₁, hst⟩ := (raffE_iff hXa hYa).1 hXY A hA
    have hY' : Atelier.IsMult (prinElt hP Y.property hB₁) :=
      (isMult_iff h1 h2 hP).2 ⟨B₁, mem_prin_self hB₁, fun _ hC => hC.2⟩
    have hXY' : RaffE X.val (prin Y.val B₁) := by
      rw [eq_prin_of_top h2 X.property X.property hA hA htopA]
      exact raffE_prin hXa hYa hXY hB₁ hAB₁
    have heq := hint _ hY' hXY' subFig_prin.1
    have hBB₁ : B ⊆ B₁ := by
      have : B ∈ (prinElt hP Y.property hB₁).val := by rw [heq]; exact hB
      exact this.2
    rwa [(htopB B₁ hB₁).antisymm hBB₁] at hst
  · rintro ⟨hXY, hst⟩
    refine ⟨hXY, fun Y' hY' hXY' hY'Y => ?_⟩
    have hY'Y' := subFig_of_subset h2 Y'.property Y.property hY'Y
    obtain ⟨B₁, hB₁, -, hst₁⟩ := (raffE_iff hXa (hfig _ Y'.property)).1 hXY' A hA
    obtain ⟨a, ha⟩ := hXa.2 A hA
    have hB₁B : B₁ = B := eq_of_mem_stratum hYa (hY'Y'.1 hB₁) hB
      ((stratum_subFig hY'Y' hB₁) ▸ hst₁ ha) (hst ha)
    subst hB₁B
    exact le_antisymm hY'Y fun C hC => hY'Y'.2 B₁ hB₁ C hC (htopB C hC)

/-- At 7 for `𝔉_𝓜`: the interior refinement of multistrates is transitive (set figures, At*1,
At*2 and its clause; At*3 is not used). -/
theorem ofAtStar_at7 (hfig : ∀ Φ ∈ H, Admissible Φ) (h1 : AtStar1 H) (h2 : AtStar2 H)
    (hP : PrinMem H) (X Y Z : {Φ : Set (Set L) // Φ ∈ H}) (hX : Atelier.IsMult X)
    (hY : Atelier.IsMult Y) (hZ : Atelier.IsMult Z)
    (hXY : Atelier.IntLl (fun U V => RaffE U.val V.val) X Y)
    (hYZ : Atelier.IntLl (fun U V => RaffE U.val V.val) Y Z) :
    Atelier.IntLl (fun U V => RaffE U.val V.val) X Z := by
  obtain ⟨A, hA, htopA⟩ := (isMult_iff h1 h2 hP).1 hX
  obtain ⟨B, hB, htopB⟩ := (isMult_iff h1 h2 hP).1 hY
  obtain ⟨C, hC, htopC⟩ := (isMult_iff h1 h2 hP).1 hZ
  rw [intLl_iff hfig h1 h2 hP hA htopA hB htopB] at hXY
  rw [intLl_iff hfig h1 h2 hP hB htopB hC htopC] at hYZ
  rw [intLl_iff hfig h1 h2 hP hA htopA hC htopC]
  exact ⟨raffE_trans hXY.1 hYZ.1, hXY.2.trans hYZ.2⟩

/-- (2) The atelier of a pair `(𝓜, 𝔉_𝓜)` with the corrected conditions: the figures are the
members of `𝔉_𝓜`, `≤` is inclusion, `≪` is the refinement of page 25. -/
def ofAtStar (hH : IsAtStarPair H) : Atelier {Φ : Set (Set L) // Φ ∈ H} where
  ll X Y := RaffE X.val Y.val
  ll_refl X := raffE_refl X.val
  ll_trans _ _ _ := raffE_trans
  ll_antisymm X Y h h' :=
    Subtype.ext (raffE_antisymm (hH.fig _ X.property) (hH.fig _ Y.property) h h')
  ll_of_le X Y h := raffE_of_subFig (subFig_of_subset hH.star2 X.property Y.property h)
  at1 := ofAtStar_at1 hH.star1
  at2 := ofAtStar_at2 hH.star1 hH.star2 hH.mem
  at3 := ofAtStar_at3 hH.star1 hH.star2 hH.mem hH.star4
  at4 := ofAtStar_at4 hH.fig hH.star1 hH.star2 hH.mem
  at5 X F hX hXF := ofAtStar_at5 hH.fig hH.star1 hH.star2 hH.mem X F hX hXF
  at6 X Y hX hY hc hXY := ofAtStar_at6 hH.fig hH.star1 hH.star2 hH.mem X Y hX hY hc hXY
  at7 := ofAtStar_at7 hH.fig hH.star1 hH.star2 hH.mem

@[simp] theorem ofAtStar_ll (hH : IsAtStarPair H) (X Y : {Φ : Set (Set L) // Φ ∈ H}) :
    (ofAtStar hH).ll X Y ↔ RaffE X.val Y.val := Iff.rfl

end Converse

/-! ## (3) The two round trips -/

section RoundTrips

/-- The first round trip: `F ↦ Multomb F` is an isomorphism of `𝔉` onto the atelier of its pair,
for `≤` (this `OrderIso`) and for `≪` (`unitIso_ll`). -/
noncomputable def unitIso {𝔉 : Type*} [PartialOrder 𝔉] (A : Atelier 𝔉) :
    𝔉 ≃o {Φ : Set (Set {Y : 𝔉 // Atelier.IsMult Y}) // Φ ∈ Set.range A.MultombM} where
  toFun F := ⟨A.MultombM F, F, rfl⟩
  invFun Φ := Φ.property.choose
  left_inv F := Atelier.MultombM_injective (Exists.choose_spec (⟨F, rfl⟩ :
    ∃ G, A.MultombM G = A.MultombM F))
  right_inv Φ := Subtype.ext Φ.property.choose_spec
  map_rel_iff' := Atelier.le_iff_MultombM.symm

theorem unitIso_apply {𝔉 : Type*} [PartialOrder 𝔉] (A : Atelier 𝔉) (F : 𝔉) :
    (unitIso A F).val = A.MultombM F := rfl

theorem unitIso_ll {𝔉 : Type*} [PartialOrder 𝔉] (A : Atelier 𝔉) (F G : 𝔉) :
    A.ll F G ↔ (ofAtStar (isAtStarPair_range_MultombM A)).ll (unitIso A F) (unitIso A G) :=
  Atelier.ll_iff_raffE

variable {H : Set (Set (Set L))}

/-- At*3 and the refinement of page 25: for strates `C ∈ Ψ`, `A ∈ Φ` of `𝔉_𝓜`, `Ψ_C ≪ Φ_A` iff
`C ⊂ A`. -/
theorem raffE_prin_iff_subset (hH : IsAtStarPair H) {Ψ Φ : Set (Set L)} (hΨ : Ψ ∈ H)
    (hΦ : Φ ∈ H) {C A : Set L} (hC : C ∈ Ψ) (hA : A ∈ Φ) :
    RaffE (prin Ψ C) (prin Φ A) ↔ C ⊆ A := by
  refine ⟨fun h => ?_, hH.star3 Ψ hΨ Φ hΦ C hC A hA⟩
  obtain ⟨B, hB, hCB, -⟩ := (raffE_iff (hH.fig _ (hH.mem Ψ hΨ C hC))
    (hH.fig _ (hH.mem Φ hΦ A hA))).1 h C (mem_prin_self hC)
  exact hCB.trans hB.2

/-- The least strate `A(p)` of `𝓜*` containing `p` (page 29), with a member of `𝔉_𝓜` where it
occurs. -/
theorem exists_cell (hH : IsAtStarPair H) (p : L) :
    ∃ A Ψ, Ψ ∈ H ∧ A ∈ Ψ ∧ p ∈ stratum (⋃₀ H) A := by
  have hp : p ∈ ⋃₀ ⋃₀ H := hH.star5.2.1 ▸ Set.mem_univ p
  obtain ⟨A, hA, hpA⟩ := exists_mem_stratum hH.star5.1 hp
  obtain ⟨Ψ, hΨ, hAΨ⟩ := Set.mem_sUnion.1 hA
  exact ⟨A, Ψ, hΨ, hAΨ, hpA⟩

/-- The map of page 32, `p ↦ Φ_{A(p)}`, from `𝓜` to the multistrates of the atelier of the
pair. -/
noncomputable def counitFun (hH : IsAtStarPair H) (p : L) :
    {X : {Φ : Set (Set L) // Φ ∈ H} // Atelier.IsMult X} :=
  ⟨prinElt hH.mem (exists_cell hH p).choose_spec.choose_spec.1
      (exists_cell hH p).choose_spec.choose_spec.2.1,
    (isMult_iff hH.star1 hH.star2 hH.mem).2 ⟨_, mem_prin_self
      (exists_cell hH p).choose_spec.choose_spec.2.1, fun _ hC => hC.2⟩⟩

/-- `counitFun p` is `Φ_A` for any strate `A` of `𝓜*` whose open stratum contains `p`, taken in
any `Φ ∈ 𝔉_𝓜` where `A` occurs. -/
theorem counitFun_eq (hH : IsAtStarPair H) {p : L} {Φ : Set (Set L)} (hΦ : Φ ∈ H) {A : Set L}
    (hA : A ∈ Φ) (hp : p ∈ stratum (⋃₀ H) A) : (counitFun hH p).val.val = prin Φ A := by
  obtain ⟨hΨ, hAΨ, hpA⟩ := (exists_cell hH p).choose_spec.choose_spec
  have hU := hH.star5.1
  have heq : (exists_cell hH p).choose = A :=
    eq_of_mem_stratum hU (Set.mem_sUnion.2 ⟨_, hΨ, hAΨ⟩) (Set.mem_sUnion.2 ⟨Φ, hΦ, hA⟩) hpA hp
  change prin _ (exists_cell hH p).choose = prin Φ A
  rw [hH.star2 _ hΨ Φ hΦ _ hAΨ (heq ▸ hA), heq]

theorem counitFun_injective (hH : IsAtStarPair H) : Function.Injective (counitFun hH) := by
  intro p q h
  obtain ⟨A, Φ, hΦ, hA, hpA⟩ := exists_cell hH p
  obtain ⟨B, Ψ, hΨ, hB, hqB⟩ := exists_cell hH q
  have h' : prin Φ A = prin Ψ B := by
    rw [← counitFun_eq hH hΦ hA hpA, ← counitFun_eq hH hΨ hB hqB, h]
  have hAB : A = B := by
    have h1 : A ∈ prin Ψ B := h' ▸ mem_prin_self hA
    have h2 : B ∈ prin Φ A := h' ▸ mem_prin_self hB
    exact h1.2.antisymm h2.2
  subst hAB
  by_contra hpq
  have hU := hH.star5.1
  have hAU : A ∈ ⋃₀ H := Set.mem_sUnion.2 ⟨Φ, hΦ, hA⟩
  obtain ⟨C, hC, hsep⟩ := hH.star5.2.2 p q hpq
  rcases hsep with ⟨hpC, hqC⟩ | ⟨hqC, hpC⟩
  · exact hqC (subset_of_mem_stratum hU hAU hpA hC hpC hqB.1)
  · exact hpC (subset_of_mem_stratum hU hAU hqB hC hqC hpA.1)

theorem counitFun_surjective (hH : IsAtStarPair H) : Function.Surjective (counitFun hH) := by
  rintro ⟨X, hX⟩
  obtain ⟨A, hA, htop⟩ := (isMult_iff hH.star1 hH.star2 hH.mem).1 hX
  have hAU : A ∈ ⋃₀ H := Set.mem_sUnion.2 ⟨X.val, X.property, hA⟩
  obtain ⟨p, hp⟩ := hH.star5.1.2 A hAU
  refine ⟨p, Subtype.ext (Subtype.ext ?_)⟩
  rw [counitFun_eq hH X.property hA hp, prin_eq_self htop]

/-- The image under `counitFun` of a strate `A ∈ Φ` is the shadow `Omb Φ_A` in the atelier of the
pair (At*3, At*5). -/
theorem image_counitFun (hH : IsAtStarPair H) {Φ : Set (Set L)} (hΦ : Φ ∈ H) {A : Set L}
    (hA : A ∈ Φ) : counitFun hH '' A = (ofAtStar hH).OmbM (prinElt hH.mem hΦ hA) := by
  have hU := hH.star5.1
  ext Y
  obtain ⟨q, rfl⟩ := counitFun_surjective hH Y
  obtain ⟨C, Ψ, hΨ, hC, hqC⟩ := exists_cell hH q
  have hCU : C ∈ ⋃₀ H := Set.mem_sUnion.2 ⟨Ψ, hΨ, hC⟩
  have hAU : A ∈ ⋃₀ H := Set.mem_sUnion.2 ⟨Φ, hΦ, hA⟩
  rw [Set.mem_image, Atelier.mem_OmbM, ofAtStar_ll, counitFun_eq hH hΨ hC hqC]
  change _ ↔ RaffE (prin Ψ C) (prin Φ A)
  rw [raffE_prin_iff_subset hH hΨ hΦ hC hA]
  constructor
  · rintro ⟨p, hpA, hpq⟩
    rw [counitFun_injective hH hpq] at hpA
    exact subset_of_mem_stratum hU hCU hqC hAU hpA
  · exact fun h => ⟨q, h hqC.1, rfl⟩

/-- The multiombre of `Φ` in the atelier of the pair is the image of `Φ` under `counitFun`. -/
theorem MultombM_ofAtStar (hH : IsAtStarPair H) (Φ : {Φ : Set (Set L) // Φ ∈ H}) :
    (ofAtStar hH).MultombM Φ = Set.image (counitFun hH) '' Φ.val := by
  ext B
  constructor
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨A, hA, htop⟩ := (isMult_iff hH.star1 hH.star2 hH.mem).1 (Atelier.mem_depl.1 hX).1
    have hAΦ : A ∈ Φ.val := (Atelier.mem_depl.1 hX).2 hA
    have hXeq : X = prinElt hH.mem Φ.property hAΦ :=
      Subtype.ext (eq_prin_of_top hH.star2 X.property Φ.property hA hAΦ htop)
    refine ⟨A, hAΦ, ?_⟩
    rw [hXeq, image_counitFun hH Φ.property hAΦ]
  · rintro ⟨A, hA, rfl⟩
    rw [image_counitFun hH Φ.property hA]
    exact Set.mem_image_of_mem _ (prinElt_mem_depl hH.star1 hH.star2 hH.mem hA)

/-- The second round trip: for a pair `(𝓜, 𝔉_𝓜)` with the corrected conditions, the map
`p ↦ Φ_{A(p)}` of page 32 is a bijection of `𝓜` onto the multistrates of the atelier of the pair,
and relabelling `𝔉_𝓜` along it gives the pair `{Multomb F}` of that atelier. -/
noncomputable def counit (hH : IsAtStarPair H) :
    L ≃ {X : {Φ : Set (Set L) // Φ ∈ H} // Atelier.IsMult X} :=
  Equiv.ofBijective (counitFun hH) ⟨counitFun_injective hH, counitFun_surjective hH⟩

theorem relabel_counit (hH : IsAtStarPair H) :
    relabel (counit hH) H = Set.range (ofAtStar hH).MultombM := by
  ext Θ
  constructor
  · rintro ⟨Φ, hΦ, rfl⟩
    exact ⟨⟨Φ, hΦ⟩, MultombM_ofAtStar hH ⟨Φ, hΦ⟩⟩
  · rintro ⟨Φ, rfl⟩
    exact ⟨Φ.val, Φ.property, (MultombM_ofAtStar hH Φ).symm⟩

end RoundTrips

/-- Pages 32–33, the Théorème-Scholie, corrected: with the membership clause « `Φ_A ∈ 𝔉_𝓜` »
of page 31 restored in At*2 and At*3 read with the refinement of page 25, (1) the pair
`(𝓜, {Multomb F})` of an atelier satisfies the conditions, (2) a pair satisfying them is the
pair of an atelier (`ofAtStar`), and (3) the two round trips are isomorphisms: `F ↦ Multomb F`
for `≤` and `≪`, and `p ↦ Φ_{A(p)}` on the points. -/
theorem theoremeScholie_corrige :
    (∀ {𝔉 : Type*} [PartialOrder 𝔉] (A : Atelier 𝔉), IsAtStarPair (Set.range A.MultombM) ∧
      ∃ e : 𝔉 ≃o {Φ // Φ ∈ Set.range A.MultombM},
        ∀ F G, A.ll F G ↔ (ofAtStar (isAtStarPair_range_MultombM A)).ll (e F) (e G)) ∧
    ∀ (H : Set (Set (Set L))) (hH : IsAtStarPair H),
      ∃ e : L ≃ {X : {Φ : Set (Set L) // Φ ∈ H} // Atelier.IsMult X},
        relabel e H = Set.range (ofAtStar hH).MultombM :=
  ⟨fun A => ⟨isAtStarPair_range_MultombM A, unitIso A, unitIso_ll A⟩,
    fun _ hH => ⟨counit hH, relabel_counit hH⟩⟩

end Ensembliste

end Grothendieck.Folder156_6
