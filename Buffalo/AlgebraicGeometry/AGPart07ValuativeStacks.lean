/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import StacksFrontier.AlgebraicGeometry.Limits.NoetherianValuativeCriterion.Properness
public import StacksFrontier.AlgebraicGeometry.Limits.NoetherianValuativeCriterion.Separatedness
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 07: the valuative criteria with discrete valuation rings

Let `f : X ⟶ Y` be a morphism of finite type, `Y` locally noetherian. The valuative criteria of
properness and of separatedness in the form of the lectures: discrete valuation rings `A`, with
fraction field `K`, and the comparison of the sections of `X` over `Spec A` and over `Spec K`.

## Main results

* `Buffalo.AG.Part07.thm_28743_dvr`: `f` is proper if and only if the restriction of sections is
  bijective.
* `Buffalo.AG.Part07.prop_28870_dvr`: `f` is separated if and only if it is injective.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es` (7:59:03, 8:01:10)
* Stacks Project, tags 0207 and 0208
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace Buffalo.AG.Part07

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The sections of `X` over a `Y`-scheme `y : T ⟶ Y`. -/
def SectionsOver {T : Scheme.{u}} (y : T ⟶ Y) : Type u := {s : T ⟶ X // s ≫ f = y}

/-- The restriction of the sections along a morphism `T' ⟶ T`. -/
def SectionsOver.res {T T' : Scheme.{u}} (j : T' ⟶ T) (y : T ⟶ Y) (s : SectionsOver f y) :
    SectionsOver f (j ≫ y) :=
  ⟨j ≫ s.val, by rw [Category.assoc, s.property]⟩

/-- The morphism `Spec K ⟶ Spec A` defined by the fraction field `K` of `A`. -/
noncomputable abbrev specFrac (A K : Type u) [CommRing A] [Field K] [Algebra A K] :
    Spec (.of K) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A K))

/-- The property of the restriction of sections asked for by the valuative criteria, for the
discrete valuation rings. -/
def ForallDVR (Q : ∀ {α β : Type u}, (α → β) → Prop) : Prop :=
  ∀ (A K : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field K] [Algebra A K]
    [IsFractionRing A K] (y : Spec (.of A) ⟶ Y), Q (SectionsOver.res f (specFrac A K) y)

/-- Oqhr-Gt66es-28743 (7:59:03) [thm] Valuative criterion of properness: for `Y` locally noetherian
and `f` of finite type, `f` is proper if and only if, for every discrete valuation ring `A` with
fraction field `K` and every `Spec A ⟶ Y`, the sections of `X` over `Spec A` correspond bijectively
to those over `Spec K`. -/
@[buffalo "Oqhr-Gt66es-28743"]
theorem thm_28743_dvr [IsLocallyNoetherian Y] [LocallyOfFiniteType f] [QuasiCompact f] :
    IsProper f ↔ ForallDVR f Function.Bijective := by
  refine ((isProper_tfae_of_isFiniteType f).out 1 3).trans ?_
  constructor
  · intro H A K _ _ _ _ _ _ y
    refine ⟨fun s s' h => ?_, fun t => ?_⟩
    · let D : ValuativeCommSq f :=
        { R := A, K := K, i₁ := specFrac A K ≫ s.val, i₂ := y
          commSq := ⟨by rw [Category.assoc, s.property]⟩ }
      obtain ⟨hu⟩ := H D ‹_›
      have h' : specFrac A K ≫ s'.val = specFrac A K ≫ s.val := (congrArg Subtype.val h).symm
      have := hu.instSubsingleton.elim (⟨s.val, rfl, s.property⟩ : D.commSq.LiftStruct)
        ⟨s'.val, h', s'.property⟩
      exact Subtype.ext (congrArg CommSq.LiftStruct.l this)
    · let D : ValuativeCommSq f := { R := A, K := K, i₁ := t.val, i₂ := y, commSq := ⟨t.property⟩ }
      obtain ⟨hu⟩ := H D ‹_›
      exact ⟨⟨hu.default.l, hu.default.fac_right⟩, Subtype.ext hu.default.fac_left⟩
  · intro H D hD
    obtain ⟨hi, hs⟩ := H D.R D.K D.i₂
    obtain ⟨s, hs⟩ := hs ⟨D.i₁, D.commSq.w⟩
    refine ⟨⟨⟨s.val, congrArg Subtype.val hs, s.property⟩⟩, fun l => ?_⟩
    have : (⟨l.l, l.fac_right⟩ : SectionsOver f D.i₂) = s :=
      hi ((Subtype.ext l.fac_left).trans hs.symm)
    exact CommSq.LiftStruct.ext (congrArg Subtype.val this)

/-- Oqhr-Gt66es-28870 (8:01:10) [prop] Valuative criterion of separatedness: under the same
hypotheses, `f` is separated if and only if the restriction of sections is injective. -/
@[buffalo "Oqhr-Gt66es-28870"]
theorem prop_28870_dvr [IsLocallyNoetherian Y] [LocallyOfFiniteType f] :
    IsSeparated f ↔ ForallDVR f Function.Injective := by
  refine ((isSeparated_tfae_of_locallyOfFiniteType f).out 1 3).trans ?_
  constructor
  · intro H A K _ _ _ _ _ _ y s s' h
    let D : ValuativeCommSq f :=
      { R := A, K := K, i₁ := specFrac A K ≫ s.val, i₂ := y
        commSq := ⟨by rw [Category.assoc, s.property]⟩ }
    have h' : specFrac A K ≫ s'.val = specFrac A K ≫ s.val := (congrArg Subtype.val h).symm
    have := (H D ‹_›).elim (⟨s.val, rfl, s.property⟩ : D.commSq.LiftStruct)
      ⟨s'.val, h', s'.property⟩
    exact Subtype.ext (congrArg CommSq.LiftStruct.l this)
  · intro H D hD
    refine ⟨fun l l' => CommSq.LiftStruct.ext ?_⟩
    have : (⟨l.l, l.fac_right⟩ : SectionsOver f D.i₂) = ⟨l'.l, l'.fac_right⟩ :=
      H D.R D.K D.i₂ (Subtype.ext (l.fac_left.trans l'.fac_left.symm))
    exact congrArg Subtype.val this

end Buffalo.AG.Part07
