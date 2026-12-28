/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.FieldObjects
public import Mathlib.Data.ZMod.Basic
import Grothendieck.Attr

/-!
# Buffalo, topos theory: structures defined by limits, sections and stalks

A kind of structure defined by limits is given by a category `J` with some distinguished cones; a
structure of this kind in a category `C` is a functor `M : J ⥤ C` which sends the distinguished
cones to limit cones. For example a group object is a functor from the opposite of the category of
the free groups of finite rank. With this definition, the entries on the structures on a sheaf
become statements on cones.

## Main results

* `isLimit_iff_evaluation`, `isColimit_iff_evaluation`: limits and colimits of presheaves are
  computed argumentwise;
* `isLimit_iff_sections`: a cone of sheaves is a limit iff its cones of sections are limits;
* `sectionsModel`: a functor `J ⥤ Sh(X)` is a presheaf of functors `J ⥤ Set`, with sheaves as
  components;
* `isLimit_iff_stalks`: a finite cone of sheaves is a limit iff its cones of stalks are limits;
* `stalkGrp`: the stalks of a sheaf of groups are groups;
* `isField_not_finiteLimit`, `isDomain_not_finiteLimit`: the category of fields (of integral
  domains) is not the category of models of a structure defined by finite limits.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

universe w v₁ u₁ u

namespace Buffalo.Topos.Structure

open Buffalo.Topos Buffalo.Topos.Torsor Buffalo.Topos.Field

/-! ### Presheaves -/

section Presheaves

variable {C : Type u₁} [Category.{v₁} C] {K : Type u} [SmallCategory K]

/-- URU5jgTvjhU-7960 (2:12:40) [prop] Limits of presheaves of sets are computed argumentwise. -/
@[buffalo "URU5jgTvjhU-7960"]
theorem isLimit_iff_evaluation {D : K ⥤ Cᵒᵖ ⥤ Type u} (c : Cone D) :
    Nonempty (IsLimit c) ↔
      ∀ X : Cᵒᵖ, Nonempty (IsLimit (((evaluation Cᵒᵖ (Type u)).obj X).mapCone c)) :=
  ⟨fun ⟨h⟩ _ => ⟨isLimitOfPreserves _ h⟩,
    fun h => ⟨evaluationJointlyReflectsLimits _ fun X => (h X).some⟩⟩

/-- URU5jgTvjhU-7960 (2:12:40) [prop] Colimits of presheaves of sets are computed
argumentwise. -/
@[buffalo "URU5jgTvjhU-7960"]
theorem isColimit_iff_evaluation {D : K ⥤ Cᵒᵖ ⥤ Type u} (c : Cocone D) :
    Nonempty (IsColimit c) ↔
      ∀ X : Cᵒᵖ, Nonempty (IsColimit (((evaluation Cᵒᵖ (Type u)).obj X).mapCocone c)) :=
  ⟨fun ⟨h⟩ _ => ⟨isColimitOfPreserves _ h⟩,
    fun h => ⟨evaluationJointlyReflectsColimits _ fun X => (h X).some⟩⟩

end Presheaves

/-! ### Sheaves -/

section Sheaves

variable {X : TopCat.{u}} {J : Type u₁} [Category.{v₁} J] {K : Type u} [SmallCategory K]

/-- The functor `F ↦ F(U)` on the sheaves of sets. -/
abbrev secAt (X : TopCat.{u}) (U : Opens X) : TopCat.Sheaf (Type u) X ⥤ Type u :=
  TopCat.Sheaf.forget (Type u) X ⋙ (evaluation _ _).obj (op U)

instance : PreservesLimitsOfSize.{u, u} (TopCat.Sheaf.forget (Type u) X) :=
  inferInstanceAs (PreservesLimitsOfSize.{u, u}
    (sheafToPresheaf (Opens.grothendieckTopology X) (Type u)))

instance preservesLimits_secAt (U : Opens X) : PreservesLimitsOfSize.{u, u} (secAt X U) :=
  have : PreservesLimitsOfSize.{u, u} ((evaluation (Opens X)ᵒᵖ (Type u)).obj (op U)) :=
    inferInstance
  comp_preservesLimits (TopCat.Sheaf.forget (Type u) X)
    ((evaluation (Opens X)ᵒᵖ (Type u)).obj (op U))

/-- URU5jgTvjhU-18945 (5:15:45) [prop] A functor `M : J ⥤ Sh(X)` sends a cone `c` to a limit cone
if and only if, for each open set `U`, the functor `j ↦ M(j)(U)` does: a structure defined by
limits on a sheaf amounts to the same structure on the sets of sections. -/
@[buffalo "URU5jgTvjhU-18945"]
theorem isLimit_iff_sections (M : J ⥤ TopCat.Sheaf (Type u) X) {D : K ⥤ J} (c : Cone D) :
    Nonempty (IsLimit (M.mapCone c)) ↔
      ∀ U : Opens X, Nonempty (IsLimit ((M ⋙ secAt X U).mapCone c)) := by
  constructor
  · rintro ⟨h⟩ U
    exact ⟨isLimitOfPreserves (secAt X U) h⟩
  · intro h
    have h1 := (isLimit_iff_evaluation ((TopCat.Sheaf.forget (Type u) X).mapCone (M.mapCone c))).2
      fun U => h U.unop
    exact ⟨isLimitOfReflects (TopCat.Sheaf.forget (Type u) X) h1.some⟩

/-- A functor `M : J ⥤ Sh(X)` seen as the functor `U ↦ (j ↦ M(j)(U))`. -/
def sectionsModel (X : TopCat.{u}) (J : Type u₁) [Category.{v₁} J] :
    (J ⥤ TopCat.Sheaf (Type u) X) ⥤ ((Opens X)ᵒᵖ ⥤ J ⥤ Type u) :=
  (Functor.whiskeringRight J _ _).obj (TopCat.Sheaf.forget (Type u) X) ⋙ flipFunctor _ _ _

/-- URU5jgTvjhU-18945 (5:15:45) [prop] The functors `J ⥤ Sh(X)` are the functors
`U ↦ (N(U) : J ⥤ Set)` such that `U ↦ N(U)(j)` is a sheaf for each `j`. With
`isLimit_iff_sections`, a structure defined by limits in `Sh(X)` is the same structure on the
sets of sections, functorial in the open set. -/
@[buffalo "URU5jgTvjhU-18945"]
theorem sectionsModel_fullyFaithful : (sectionsModel X J).Full ∧ (sectionsModel X J).Faithful ∧
    ∀ N : (Opens X)ᵒᵖ ⥤ J ⥤ Type u, (sectionsModel X J).essImage N ↔
      ∀ j : J, TopCat.Presheaf.IsSheaf (N.flip.obj j) := by
  have h1 : ((Functor.whiskeringRight J _ _).obj (TopCat.Sheaf.forget (Type u) X)).FullyFaithful :=
    (Functor.FullyFaithful.ofFullyFaithful (TopCat.Sheaf.forget (Type u) X)).whiskeringRight J
  have h2 := h1.full
  have h3 := h1.faithful
  have h4 : (flipFunctor J (Opens X)ᵒᵖ (Type u)).IsEquivalence :=
    (Functor.flipping (C := J) (D := (Opens X)ᵒᵖ) (E := Type u)).isEquivalence_functor
  refine ⟨Functor.Full.comp _ _, Functor.Faithful.comp _ _, fun N => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨M, ⟨e⟩⟩ j
    exact TopCat.Presheaf.isSheaf_of_iso (((flipFunctor _ _ _).mapIso e).app j)
      (M.obj j).property
  · let M : J ⥤ TopCat.Sheaf (Type u) X :=
      { obj j := ⟨N.flip.obj j, h j⟩
        map f := ObjectProperty.homMk (N.flip.map f) }
    exact ⟨M, ⟨Iso.refl _⟩⟩

variable {K' : Type} [SmallCategory K'] [FinCategory K']

/-- URU5jgTvjhU-19341 (5:22:21) [prop] A functor `M : J ⥤ Sh(X)` sends a finite cone `c` to a limit
cone if and only if the functors `j ↦ M(j)_x` do: a structure defined by finite limits is
checked stalkwise. (For the equality of two arrows see `Part01`.) -/
@[buffalo "URU5jgTvjhU-19341"]
theorem isLimit_iff_stalks (M : J ⥤ TopCat.Sheaf (Type u) X) {D : K' ⥤ J} (c : Cone D) :
    Nonempty (IsLimit (M.mapCone c)) ↔
      ∀ x : X, Nonempty (IsLimit ((M ⋙ stalkAt X x).mapCone c)) := by
  constructor
  · rintro ⟨h⟩ x
    exact ⟨isLimitOfPreserves (stalkAt X x) h⟩
  · intro h
    let φ := limit.lift (D ⋙ M) (M.mapCone c)
    have : IsIso φ := isIso_of_stalks _ fun x => by
      have h1 := isLimitOfPreserves (stalkAt X x) (limit.isLimit (D ⋙ M))
      have h2 : (stalkAt X x).map φ = ((h x).some.conePointUniqueUpToIso h1).hom := by
        refine h1.hom_ext fun j => ?_
        refine Eq.trans ?_ ((h x).some.conePointUniqueUpToIso_hom_comp h1 j).symm
        exact ((stalkAt X x).map_comp _ _).symm.trans
          (congrArg (stalkAt X x).map (limit.lift_π (M.mapCone c) j))
      rw [h2]
      infer_instance
    have h2 : IsIso ((limit.isLimit (D ⋙ M)).lift (M.mapCone c)) := this
    exact ⟨IsLimit.ofPointIso (limit.isLimit (D ⋙ M))⟩

/-- URU5jgTvjhU-19532 (5:25:32) [prop] The stalks of a structure defined by finite limits in
`Sh(X)` are structures of the same kind. -/
@[buffalo "URU5jgTvjhU-19532"]
theorem stalk_model (M : J ⥤ TopCat.Sheaf (Type u) X) {D : K' ⥤ J} {c : Cone D}
    (h : IsLimit (M.mapCone c)) (x : X) : Nonempty (IsLimit ((M ⋙ stalkAt X x).mapCone c)) :=
  (isLimit_iff_stalks M c).1 ⟨h⟩ x

-- On sheaves of sets, only the monoidal structure given by finite products is used.
attribute [-instance] ObjectProperty.fullMonoidalSubcategory

/-- URU5jgTvjhU-19532 (5:25:32) [prop] The stalks of a sheaf of groups are groups. (For the sheaves
of rings, see `Field.RingObj.map` and `Part01.ring_stalk`.) -/
@[buffalo "URU5jgTvjhU-19532"]
def stalkGrp (x : X) : Grp (TopCat.Sheaf (Type u) X) ⥤ Grp (Type u) :=
  (stalkAt X x).mapGrp

end Sheaves

/-! ### Fields are not defined by finite limits -/

section NotFiniteLimits

/-- The category of the functors `J ⥤ Set` which commute with finite limits. -/
abbrev LexModels (J : Type u₁) [Category.{v₁} J] : Type _ :=
  ObjectProperty.FullSubcategory fun F : J ⥤ Type w => Nonempty (PreservesFiniteLimits F)

/-- The category of models of a structure defined by finite limits has a terminal object. -/
lemma hasTerminal_lexModels (J : Type u₁) [Category.{v₁} J] : HasTerminal (LexModels.{w} J) := by
  let T : LexModels.{w} J := ⟨(Functor.const J).obj PUnit, ⟨⟨fun K _ _ => ⟨fun {D} => ⟨fun {c} _ =>
    ⟨{ lift _ := ↾fun _ => PUnit.unit, fac _ _ := rfl, uniq _ _ _ := rfl }⟩⟩⟩⟩⟩⟩
  exact (IsTerminal.ofUniqueHom (X := T)
    (fun _ => ObjectProperty.homMk { app _ := ↾fun _ => PUnit.unit, naturality _ _ _ := rfl })
    fun _ _ => rfl).hasTerminal

lemma no_common_target {R : Type u} [CommRing R] [Nontrivial R] (f : ULift.{u} (ZMod 2) →+* R)
    (g : ULift.{u} (ZMod 3) →+* R) : False := by
  have h2 : (2 : R) = 0 := by
    have : (2 : ULift.{u} (ZMod 2)) = 0 := by ext; rfl
    exact (map_ofNat f 2).symm.trans ((congrArg f this).trans (map_zero f))
  have h3 : (3 : R) = 0 := by
    have : (3 : ULift.{u} (ZMod 3)) = 0 := by ext; rfl
    exact (map_ofNat g 3).symm.trans ((congrArg g this).trans (map_zero g))
  exact one_ne_zero (α := R) (by linear_combination h3 - h2)

variable (J : Type u₁) [Category.{v₁} J]

lemma not_lexModels (P : ObjectProperty CommRingCat.{u}) (hP : ∀ R, P R → Nontrivial R)
    (h2 : P (CommRingCat.of (ULift.{u} (ZMod 2)))) (h3 : P (CommRingCat.of (ULift.{u} (ZMod 3)))) :
    IsEmpty (P.FullSubcategory ≌ LexModels.{w} J) := by
  refine ⟨fun e => ?_⟩
  have := hasTerminal_lexModels.{w} J
  have : HasTerminal P.FullSubcategory :=
    Adjunction.hasLimitsOfShape_of_equivalence e.functor
  let T : P.FullSubcategory := ⊤_ _
  have := hP T.obj T.property
  exact no_common_target (terminal.from (⟨_, h2⟩ : P.FullSubcategory)).hom.hom
    (terminal.from (⟨_, h3⟩ : P.FullSubcategory)).hom.hom

/-- URU5jgTvjhU-9900 (2:45:00) [cex] The category of fields is not equivalent to a category of
functors `J ⥤ Set` commuting with finite limits: the structure of field is not defined by finite
limits. -/
@[buffalo "URU5jgTvjhU-9900"]
theorem isField_not_finiteLimit : IsEmpty
    (ObjectProperty.FullSubcategory (fun R : CommRingCat.{u} => IsField R) ≌ LexModels.{w} J) := by
  have := Fact.mk Nat.prime_two
  have := Fact.mk Nat.prime_three
  exact not_lexModels J _ (fun R h => h.nontrivial) (Field.toIsField (ULift (ZMod 2)))
    (Field.toIsField (ULift (ZMod 3)))

/-- URU5jgTvjhU-9900 (2:45:00) [cex] The category of integral domains is not equivalent to a
category of functors `J ⥤ Set` commuting with finite limits: the structure of integral domain is
not defined by finite limits. -/
@[buffalo "URU5jgTvjhU-9900"]
theorem isDomain_not_finiteLimit : IsEmpty
    (ObjectProperty.FullSubcategory (fun R : CommRingCat.{u} => IsDomain R) ≌ LexModels.{w} J) := by
  have := Fact.mk Nat.prime_two
  have := Fact.mk Nat.prime_three
  exact not_lexModels J _ (fun R h => h.toNontrivial)
    (inferInstanceAs (IsDomain (ULift (ZMod 2)))) (inferInstanceAs (IsDomain (ULift (ZMod 3))))

end NotFiniteLimits

end Buffalo.Topos.Structure
