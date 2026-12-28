/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart07NotLocalStacks
public import Grothendieck.Attr
public import StacksFrontier.AlgebraicGeometry.Examples.ProjectivityNotLocalOnBase

/-!
# Buffalo, algebraic geometry, part 07: consequences of the morphism over the projective line

The morphism of `Buffalo.AG.Part07.exists_locally_projective` is proper, projective over each of
two open sets which cover the projective line, and neither projective nor quasi-projective.

## Main results

* `Buffalo.AG.Part07.cex_25477`, `cex_33188`, `cex_13514`: the notions of projective and of
  quasi-projective morphism are not local on the base.
* `Buffalo.AG.Part07.rem_25603`: composites of locally projective morphisms.
* `Buffalo.AG.Part07.prop_28411_exists`: a proper scheme over a field which is not projective.

## References

* the Buffalo lectures on algebraic geometry (1973), videos `Oqhr-Gt66es` and `vuys5SNs2eQ`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Examples.ProjectivityNotLocalOnBase

universe u

namespace Buffalo.AG.Part07

/-- The two charts of the projective line. -/
def lineOpens (k : Type u) [Field k] (i : ULift.{u} (Fin 2)) :
    (projectiveSpaceOver 1 (Spec (.of k))).Opens :=
  (lineChart k i.down).opensRange

theorem iSup_lineOpens (k : Type u) [Field k] : ⨆ i, lineOpens k i = ⊤ :=
  (Equiv.ulift.iSup_congr fun _ => rfl).trans (iSup_opensRange_lineChart k)

/-- A projective morphism is locally projective. -/
theorem isLocallyProjective_of_isProjective' {X Y : Scheme.{u}} {f : X ⟶ Y}
    (hf : IsProjective f) : IsLocallyProjective f :=
  ⟨PUnit.{u + 1}, fun _ => ⊤, iSup_const, fun _ =>
    IsProjective.of_isPullback (isPullback_morphismRestrict f ⊤) hf⟩

/-- A locally projective morphism is proper. -/
theorem isProper_of_isLocallyProjective {X Y : Scheme.{u}} {f : X ⟶ Y}
    (hf : IsLocallyProjective f) : IsProper f := by
  obtain ⟨ι, U, hU, h⟩ := hf
  exact IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsProper) U hU fun i => (h i).isProper

/-- Over the spectrum of a field a locally projective morphism is projective. -/
theorem isProjective_of_isLocallyProjective_field {k : Type u} [Field k] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} (hf : IsLocallyProjective f) : IsProjective f := by
  obtain ⟨ι, U, hU, h⟩ := hf
  have hsub : Subsingleton (Spec (.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hy : (default : Spec (.of k)) ∈ ⨆ i, U i := hU ▸ trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hy
  have hUi : U i = ⊤ := eq_top_iff.2 fun y _ => Subsingleton.elim default y ▸ hi
  have h₁ := h i
  rw [hUi] at h₁
  have h₂ : IsIso (⊤ : (Spec (.of k)).Opens).ι := inferInstanceAs (IsIso (Scheme.topIso _).hom)
  have h₃ : IsIso (f ⁻¹ᵁ ⊤).ι := inferInstanceAs (IsIso (Scheme.topIso X).hom)
  have h₄ : IsPullback f (inv (f ⁻¹ᵁ ⊤).ι) (inv (⊤ : (Spec (.of k)).Opens).ι) (f ∣_ ⊤) :=
    IsPullback.of_vert_isIso ⟨by
      rw [IsIso.comp_inv_eq, Category.assoc, morphismRestrict_ι, IsIso.inv_hom_id_assoc]⟩
  exact IsProjective.of_isPullback h₄ h₁

/-- The morphism over the projective line, with its properties: it is proper and locally
projective, and neither projective nor quasi-projective. -/
theorem exists_locally_projective' (k : Type u) [Field k] :
    ∃ (X : Scheme.{u}) (f : X ⟶ projectiveSpaceOver 1 (Spec (.of k))), IsProper f ∧
      (∀ i, IsProjective (f ∣_ lineOpens k i)) ∧ ¬ IsProjective f ∧ ¬ IsQuasiProjective f := by
  obtain ⟨X, f, h₀, h₂⟩ := exists_locally_projective k
  have h : ∀ i, IsProjective (f ∣_ lineOpens k i) := fun i => h₀ i.down
  have hq : ¬ IsQuasiProjective f := by
    rintro ⟨-, L, hL, hA⟩
    exact h₂ L hA
  exact ⟨X, f, isProper_of_isLocallyProjective ⟨_, _, iSup_lineOpens k, h⟩, h,
    fun hf => hq hf.isQuasiProjective, hq⟩

/-- Oqhr-Gt66es-25477 (7:04:37) [cex] The notion of projective morphism, in the sense of closed
subschemes of some `ℙ(E)`, is not local on the base: over any field there is a morphism to a
quasi-compact scheme which is projective over each of two open sets covering the base and which is
not projective. -/
@[buffalo "Oqhr-Gt66es-25477"]
theorem cex_25477 (k : Type u) [Field k] :
    ∃ (X Y : Scheme.{u}) (f : X ⟶ Y) (U : ULift.{u} (Fin 2) → Y.Opens), CompactSpace Y ∧
      ⨆ i, U i = ⊤ ∧ (∀ i, IsProjective (f ∣_ U i)) ∧ ¬ IsProjective f := by
  obtain ⟨X, f, -, h₁, h₂, -⟩ := exists_locally_projective' k
  exact ⟨X, _, f, lineOpens k,
    QuasiCompact.compactSpace_of_compactSpace (projSpaceToBase 1 (Spec (.of k))),
    iSup_lineOpens k, h₁, h₂⟩

/-- Oqhr-Gt66es-33188 (9:13:08) [cex] The notions of quasi-projective morphism and of projective
morphism are not local on the base. -/
@[buffalo "Oqhr-Gt66es-33188"]
theorem cex_33188 :
    ¬ IsZariskiLocalAtTarget projectiveProperty.{u} ∧
      ¬ IsZariskiLocalAtTarget quasiProjectiveProperty.{u} := by
  obtain ⟨X, f, -, h₁, h₂, h₃⟩ := exists_locally_projective' (ULift.{u} ℚ)
  refine ⟨fun h => h₂ ?_, fun h => h₃ ?_⟩
  · exact isProjective_of_isLocallyProjective h ⟨_, _, iSup_lineOpens _, h₁⟩
  · exact isQuasiProjective_of_iSup_eq_top h _ (iSup_lineOpens _) fun i =>
      (h₁ i).isQuasiProjective

/-- vuys5SNs2eQ-13514 (3:45:14) [cex] The properties of being projective and of being
quasi-projective do not descend: they are not local on the base for the Zariski topology, nor for
the faithfully flat quasi-compact topology. -/
@[buffalo "vuys5SNs2eQ-13514"]
theorem cex_13514 :
    (¬ projectiveProperty.{u}.IsLocalAtTarget Scheme.zariskiPrecoverage ∧
      ¬ quasiProjectiveProperty.{u}.IsLocalAtTarget Scheme.zariskiPrecoverage) ∧
    ¬ projectiveProperty.{u}.IsLocalAtTarget Scheme.fpqcPrecoverage ∧
      ¬ quasiProjectiveProperty.{u}.IsLocalAtTarget Scheme.fpqcPrecoverage :=
  ⟨cex_33188, fun h => cex_33188.1 (isZariskiLocalAtTarget_of_isLocalAtTarget_fpqc _ h),
    fun h => cex_33188.2 (isZariskiLocalAtTarget_of_isLocalAtTarget_fpqc _ h)⟩

/-- Oqhr-Gt66es-25603 (7:06:43) [rem] Morphisms which are projective locally on the base are not
stable under composition. -/
@[buffalo "Oqhr-Gt66es-25603"]
theorem rem_25603 (k : Type u) [Field k] :
    ∃ (X Y Z : Scheme.{u}) (f : X ⟶ Y) (g : Y ⟶ Z), IsLocallyProjective f ∧
      IsLocallyProjective g ∧ ¬ IsLocallyProjective (f ≫ g) := by
  obtain ⟨X, f, -, h₁, h₂, -⟩ := exists_locally_projective' k
  exact ⟨X, _, _, f, projSpaceToBase 1 (Spec (.of k)), ⟨_, _, iSup_lineOpens k, h₁⟩,
    isLocallyProjective_of_isProjective' (isProjective_projSpaceToBase 1), fun h =>
      h₂ (IsProjective.of_comp f _ (isProjective_of_isLocallyProjective_field h))⟩

/-- Oqhr-Gt66es-28411 (7:53:31) [prop] Projective morphisms are proper; over a field, algebraically
closed or not, there are proper schemes which are not projective. -/
@[buffalo "Oqhr-Gt66es-28411"]
theorem prop_28411_exists :
    (∀ {X Y : Scheme.{u}} (f : X ⟶ Y), IsProjective f → IsProper f) ∧
      ∀ (k : Type u) [Field k], ∃ (X : Scheme.{u}) (p : X ⟶ Spec (.of k)),
        IsProper p ∧ ¬ IsProjective p := by
  refine ⟨fun f hf => hf.isProper, fun k _ => ?_⟩
  obtain ⟨X, f, h₀, -, h₂, -⟩ := exists_locally_projective' k
  exact ⟨X, f ≫ (projSpaceToBase 1 (Spec (.of k))), inferInstance,
    fun h => h₂ (IsProjective.of_comp f _ h)⟩

end Buffalo.AG.Part07

end
