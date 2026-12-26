/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import LeanPool.HomotopyTheoryOfCategories.Localizer

/-!
# *Pursuing Stacks*, §§ 72 and 81: the axioms Loc 1)–4) on a basic localizer

Step 3 of issue #412. The statements are those of the published text, A. Grothendieck, *Pursuing
Stacks* (SMF, vol. I, ed. G. Maltsiniotis, 2022; arXiv:2111.01000v2), cited by section number and
checked against the arXiv source (the SMF volume was not seen). `W` is a class of functors between
small categories, a `MorphismProperty Cat.{u, u}` as in lean-pool.

**The axioms, as the text states them.** § 72 lists the properties of `W` used in the asphericity
game, « with a labelling which, hopefully, will not have to be changed again »:

* Loc 1) mild saturation: the text explains it as the saturation of § 48 (identities,
  two-out-of-three, and `g f, f g ∈ W ⇒ f, g ∈ W`) with the last condition only when `g f` is an
  identity (`Loc1`);
* Loc 2) homotopy condition: `Δ₁ × X → X` is in `W` for every `X` (`Loc2`, with `Δ₁ = Fin 2`);
* Loc 3) localisation condition: for `u : X → Y` over a base `A`, if every `X/a → Y/a` is in `W`,
  so is `u` (`Loc3`). The text adds that for the time being it uses Loc 3) only when `Y → A` is
  the identity, and that it does not know whether that case implies the general one (`Loc3Id`).

§ 81 adds Loc 4): every functor in `W` induces a bijection on connected components (`Loc4`).

**Comparison with LA–LC.** lean-pool's `IsBasicLocalizer` (and `LocalisateurFondamental` in
`Grothendieck/CategoryTheory/Folder114.lean`) takes the axioms LA weak saturation, LB final
object, LC localisation over a base, in Maltsiniotis's form. Loc 1) is LA word for word and Loc 3)
is LC; the text replaces the final-object axiom by the homotopy condition. We prove
`IsBasicLocalizer W ↔ Loc 1) ∧ Loc 2) ∧ Loc 3)` (`isBasicLocalizer_iff_loc`): LB gives Loc 2)
because `Δ₁ × X → X` has a right adjoint, and Loc 2) gives LB by contracting a category with a
final object along the cylinder of `𝟭 ⟶ const ⊤` (the argument of § 64 for L 2) ⇒ L 3), written
out here). Loc 3) implies its special case `Loc3Id` (`loc3Id_of_loc3`); the converse, which the
text leaves open, is not settled here.

**Loc 4).** It is the inclusion `W ⊆ W₀` (`loc4_iff_le_W₀`), as the text itself glosses it in
§ 95. `W₀` is the coarsest basic localizer satisfying Loc 4) and `W_∞` satisfies it (§ 81;
`isBasicLocalizer_W₀`, `loc4_W₀`, `le_W₀_of_loc4`, `loc4_Winfty`). Loc 4) excludes `W₋₁` and the
class of all functors (`not_loc4_WNeg₁`, `not_loc4_top`): the functor from the two-point discrete
category to the point is in both and is not bijective on `π₀`. So Loc 1)–3) do not imply Loc 4)
(`exists_isBasicLocalizer_not_loc4`). The restatement of the Proposition of folder 114 with Loc 4)
is `Grothendieck.Folder114.proposition4_loc4`.

## References

* A. Grothendieck, *Pursuing Stacks*, §§ 37, 48, 64, 72, 81, 95 (arXiv:2111.01000v2)
* G. Maltsiniotis, *La théorie de l'homotopie de Grothendieck*, Astérisque 301 (2005)
* D.-C. Cisinski, « Le localisateur fondamental minimal », Cahiers Top. Géom. Diff. Catég. 45 (2004)
-/

@[expose] public section

namespace Literature.PursuingStacks

open CategoryTheory CategoryTheory.Limits LeanPool.HomotopyTheoryOfCategories

universe u

/-- *Pursuing Stacks*, § 72, Loc 1) « mild saturation », as § 72 explains it: identities,
two-out-of-three, and the retract case of `g f, f g ∈ W ⇒ f, g ∈ W` (§ 48 c′) with `g f = 1`). -/
structure Loc1 (W : MorphismProperty Cat.{u, u}) : Prop where
  /-- Identities are in `W`. -/
  containsIdentities : W.ContainsIdentities
  /-- Two among `f`, `g`, `g f` in `W` give the third. -/
  twoOutOfThree : W.HasTwoOutOfThreeProperty
  /-- A retraction `r` of `i` with `i r` in `W` is in `W`. -/
  retract : ∀ {X Y : Cat.{u, u}} (i : X ⟶ Y) (r : Y ⟶ X), i ≫ r = 𝟙 X → W (r ≫ i) → W r

/-- *Pursuing Stacks*, § 72, Loc 2) « homotopy condition »: `Δ₁ × X → X` is in `W`. -/
def Loc2 (W : MorphismProperty Cat.{u, u}) : Prop :=
  ∀ (X : Type u) [SmallCategory X], W (CategoryTheory.Prod.snd (Fin 2) X).toCatHom

/-- *Pursuing Stacks*, § 72, Loc 3) « localization condition »: for `F : A → B` over `G : B → C`,
if every induced `A/c → B/c` is in `W`, so is `F`. -/
def Loc3 (W : MorphismProperty Cat.{u, u}) : Prop :=
  ∀ {A B C : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory C] (F : A ⥤ B)
    (G : B ⥤ C), (∀ c : C, W (CostructuredArrow.pre F G c).toCatHom) → W F.toCatHom

/-- The case of Loc 3) that § 72 uses « for the time being »: the base is the target. -/
def Loc3Id (W : MorphismProperty Cat.{u, u}) : Prop :=
  ∀ {A B : Type u} [SmallCategory A] [SmallCategory B] (F : A ⥤ B),
    (∀ b : B, W (CostructuredArrow.pre F (𝟭 B) b).toCatHom) → W F.toCatHom

/-- *Pursuing Stacks*, § 81, Loc 4): every functor in `W` is bijective on connected components. -/
def Loc4 (W : MorphismProperty Cat.{u, u}) : Prop :=
  ∀ ⦃X Y : Cat.{u, u}⦄ (F : X ⟶ Y), W F → Function.Bijective F.toFunctor.mapConnectedComponents

variable {W : MorphismProperty Cat.{u, u}}

/-- Loc 3) contains its special case over the target. -/
theorem loc3Id_of_loc3 (h : Loc3 W) : Loc3Id W := fun F hF ↦ h F (𝟭 _) hF

/-- A basic localizer (LA–LC) satisfies Loc 1). -/
theorem loc1_of_isBasicLocalizer (hW : IsBasicLocalizer W) : Loc1 W :=
  ⟨hW.containsIdentities, hW.twoOutOfThree, hW.retract⟩

/-- A basic localizer (LA–LC) satisfies Loc 2): `Δ₁ × X → X` has a right adjoint. -/
theorem loc2_of_isBasicLocalizer (hW : IsBasicLocalizer W) : Loc2 W := fun X _ ↦ by
  have := (sndAdjunctionSectROne X).isLeftAdjoint
  exact mem_of_isLeftAdjoint hW _

/-- A basic localizer (LA–LC) satisfies Loc 3), which is LC. -/
theorem loc3_of_isBasicLocalizer (hW : IsBasicLocalizer W) : Loc3 W :=
  fun F G h ↦ hW.of_slices F G h

/-- Loc 1)–3) give the final-object axiom LB: a category with a final object is contracted to it
by the cylinder of `𝟭 ⟶ const ⊤`. -/
theorem aspherical_of_loc (h1 : Loc1 W) (h2 : Loc2 W) (A : Type u) [SmallCategory A]
    [HasTerminal A] : IsAspherical W A := by
  let p : A ⥤ Discrete PUnit.{u + 1} := Functor.star A
  let s : Discrete PUnit.{u + 1} ⥤ A := (Functor.const _).obj (⊤_ A)
  let α : 𝟭 A ⟶ p ⋙ s :=
    { app := fun a ↦ terminal.from a
      naturality := fun _ _ _ ↦ terminal.hom_ext _ _ }
  have hsec : ∀ i : Fin 2, W (Prod.sectR i A).toCatHom := fun i ↦
    h1.twoOutOfThree.of_postcomp _ (CategoryTheory.Prod.snd (Fin 2) A).toCatHom (h2 A)
      (h1.containsIdentities.id_mem (Cat.of A))
  have e₀ : (Prod.sectR 0 A).toCatHom ≫ (cylinder α).toCatHom = (𝟭 A).toCatHom :=
    congrArg Functor.toCatHom (sectR_zero_comp_cylinder α)
  have e₁ : (Prod.sectR 1 A).toCatHom ≫ (cylinder α).toCatHom = (p ⋙ s).toCatHom :=
    congrArg Functor.toCatHom (sectR_one_comp_cylinder α)
  have hcyl : W (cylinder α).toCatHom :=
    h1.twoOutOfThree.of_precomp _ _ (hsec 0)
      (e₀ ▸ h1.containsIdentities.id_mem (Cat.of A))
  have hps : W (p ⋙ s).toCatHom := e₁ ▸ h1.twoOutOfThree.comp_mem _ _ (hsec 1) hcyl
  have hsp : s.toCatHom ≫ p.toCatHom = 𝟙 (Cat.of (Discrete PUnit.{u + 1})) :=
    congrArg Functor.toCatHom (Functor.punit_ext' (s ⋙ p) (𝟭 _))
  exact h1.retract s.toCatHom p.toCatHom hsp hps

/-- *Pursuing Stacks*, § 72 against LA–LC: Loc 1)–3) are equivalent to the axioms of a basic
localizer as lean-pool states them (Maltsiniotis's LA–LC). -/
theorem isBasicLocalizer_iff_loc :
    IsBasicLocalizer W ↔ Loc1 W ∧ Loc2 W ∧ Loc3 W :=
  ⟨fun hW ↦ ⟨loc1_of_isBasicLocalizer hW, loc2_of_isBasicLocalizer hW,
      loc3_of_isBasicLocalizer hW⟩,
    fun ⟨h1, h2, h3⟩ ↦
      { containsIdentities := h1.containsIdentities
        twoOutOfThree := h1.twoOutOfThree
        retract := h1.retract
        aspherical_of_hasTerminal := fun A _ _ ↦ aspherical_of_loc h1 h2 A
        of_slices := fun F G h ↦ h3 F G h }⟩

/-- Loc 4) is the inclusion `W ⊆ W₀` (the text's gloss in § 95). -/
theorem loc4_iff_le_W₀ : Loc4 W ↔ W ≤ W₀ := Iff.rfl

/-- *Pursuing Stacks*, § 81: `W₀` satisfies Loc 4). -/
theorem loc4_W₀ : Loc4 W₀.{u} := fun _ _ _ h ↦ h

/-- *Pursuing Stacks*, § 81: every basic localizer satisfying Loc 4) is contained in `W₀`, which
is one (`isBasicLocalizer_W₀`): `W₀` is the coarsest of them. -/
theorem le_W₀_of_loc4 (h : Loc4 W) : W ≤ W₀ := h

/-- *Pursuing Stacks*, § 81: `W_∞` satisfies Loc 4). -/
theorem loc4_Winfty : Loc4 Winfty.{u} := fun _ _ _ h ↦ h W₀ isBasicLocalizer_W₀

/-- The functor from the two-point discrete category to the point is not bijective on `π₀`. -/
theorem star_two_not_W₀ : ¬ W₀ (Functor.star (Discrete (ULift.{u} Bool))).toCatHom := by
  rintro ⟨hinj, -⟩
  have := Quotient.exact (hinj (a₁ := Quotient.mk _ ⟨⟨true⟩⟩) (a₂ := Quotient.mk _ ⟨⟨false⟩⟩) rfl)
  simpa using eq_of_zigzag _ this

/-- *Pursuing Stacks*, § 81: Loc 4) excludes `W₋₁`. -/
theorem not_loc4_WNeg₁ : ¬ Loc4 WNeg₁.{u} := fun h ↦
  star_two_not_W₀ (h _ ⟨fun _ ↦ ⟨⟨⟨⟩⟩⟩, fun _ ↦ ⟨⟨⟨true⟩⟩⟩⟩)

/-- Loc 4) excludes the class of all functors. -/
theorem not_loc4_top : ¬ Loc4 (⊤ : MorphismProperty Cat.{u, u}) := fun h ↦
  star_two_not_W₀ (h _ trivial)

/-- Loc 1)–3) do not imply Loc 4): `W₋₁` is a basic localizer without it. -/
theorem exists_isBasicLocalizer_not_loc4 :
    ∃ W : MorphismProperty Cat.{u, u}, IsBasicLocalizer W ∧ ¬ Loc4 W :=
  ⟨WNeg₁, isBasicLocalizer_WNeg₁, not_loc4_WNeg₁⟩

end Literature.PursuingStacks
