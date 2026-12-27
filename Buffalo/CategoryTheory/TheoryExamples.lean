/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Buffalo.CategoryTheory.ToposPart05a
public import Buffalo.CategoryTheory.ToposPart05c
public import Buffalo.CategoryTheory.ToposPart05d
import Grothendieck.Attr

/-!
# Buffalo, topos theory: examples of theories and of free structures

* `powerset_isEquivalence`: `Setᵒᵖ` is equivalent to the category of complete atomic Boolean
  algebras (4gynb9uTEE4-13577);
* `localizationTop_isGroupoid`, `connectedComponents_bijective`: `I[I⁻¹]` is a groupoid with the
  same connected components as `I` (4gynb9uTEE4-9256);
* `existsUnique_mul`, `existsUnique_comul`: the unique monoid and comonoid structures of an object
  of a semi-additive category (PqCQM3Pcl6Q-36465);
* `envelopingGroupAdj`: the enveloping group of a monoid (4gynb9uTEE4-6306).

## References

* the Buffalo lectures on topos theory (1973), videos `PqCQM3Pcl6Q` and `4gynb9uTEE4`
-/

@[expose] public section

universe v u

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

open Buffalo.Topos.Part05

noncomputable section

/-! ## Complete atomic Boolean algebras -/

/-- The category of complete atomic Boolean algebras and of the maps commuting with all infima and
suprema. -/
structure CABA : Type (u + 1) where
  /-- The underlying type. -/
  carrier : Type u
  /-- The structure. -/
  [str : CompleteAtomicBooleanAlgebra carrier]

attribute [instance] CABA.str

instance : Category.{u} CABA.{u} where
  Hom A B := CompleteLatticeHom A.carrier B.carrier
  id A := CompleteLatticeHom.id A.carrier
  comp f g := g.comp f

/-- The functor `X ↦ 𝒫(X)`. -/
def powerset : (Type u)ᵒᵖ ⥤ CABA.{u} where
  obj X := ⟨Set X.unop⟩
  map f := CompleteLatticeHom.setPreimage f.unop

/-- 4gynb9uTEE4-13577 (3:46:17) [prop] `Setᵒᵖ` is equivalent to the category of complete atomic
Boolean algebras, by `X ↦ 𝒫(X)`. -/
@[buffalo "4gynb9uTEE4-13577"]
instance powerset_isEquivalence : powerset.{u}.IsEquivalence where
  faithful := ⟨fun {X Y f g} h => Quiver.Hom.unop_inj (by
    ext x
    exact congrFun ((setPreimage_bijective Y.unop X.unop).1 h) x)⟩
  full := ⟨fun {X Y} φ => by
    obtain ⟨f, hf⟩ := (setPreimage_bijective Y.unop X.unop).2 φ
    exact ⟨Quiver.Hom.op (↾f), hf⟩⟩
  essSurj := ⟨fun A => by
    let e := CompleteAtomicBooleanAlgebra.toSetOfIsAtom (α := A.carrier)
    refine ⟨op {a : A.carrier // IsAtom a}, ⟨?_⟩⟩
    exact
      { hom := (e.symm : CompleteLatticeHom _ _)
        inv := (e : CompleteLatticeHom _ _)
        hom_inv_id := by ext x; simp
        inv_hom_id := by ext x; simp }⟩

/-! ## The fundamental groupoid of a category -/

section Groupoid

variable (I : Type u) [Category.{v} I]

/-- 4gynb9uTEE4-9256 (2:34:16) [ex] For groupoids, the envelope of `I` is `I[I⁻¹]`, by
`groupoid_lift`; `I[I⁻¹]` is a groupoid ... -/
@[buffalo "4gynb9uTEE4-9256"]
theorem localizationTop_isIso {X Y : (⊤ : MorphismProperty I).Localization} (f : X ⟶ Y) :
    IsIso f := by
  have h := Localization.Construction.morphismProperty_is_top
    (MorphismProperty.isomorphisms (⊤ : MorphismProperty I).Localization) (W := ⊤)
    (fun X Y f => Localization.inverts (⊤ : MorphismProperty I).Q ⊤ f trivial)
    (fun X Y w hw => inferInstanceAs (IsIso (Localization.isoOfHom _ ⊤ w hw).inv))
  have : MorphismProperty.isomorphisms _ f := by rw [h]; trivial
  exact this

/-- ... with the same connected components as `I`. -/
@[buffalo "4gynb9uTEE4-9256"]
theorem connectedComponents_bijective :
    Function.Bijective (mapConnectedComponents (⊤ : MorphismProperty I).Q) := by
  constructor
  · intro x y h
    sorry
  · sorry

end Groupoid

/-! ## Semi-additive categories -/

section Semiadditive

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]

attribute [local instance] SemiadditiveOfBinaryBiproducts.addCommMonoidHomOfHasBinaryBiproducts

/-- PqCQM3Pcl6Q-36465 (10:07:45) [prop] In a semi-additive category every object `X` carries a unique
monoid structure: there is a unique `m : X ⊞ X ⟶ X` having the zero arrow as a unit on both sides
(this is the only possible unit), it is the sum of the two projections ... -/
@[buffalo "PqCQM3Pcl6Q-36465"]
theorem existsUnique_mul (X : C) :
    ∃! m : X ⊞ X ⟶ X, biprod.lift (𝟙 X) 0 ≫ m = 𝟙 X ∧ biprod.lift 0 (𝟙 X) ≫ m = 𝟙 X := by
  refine ⟨biprod.desc (𝟙 X) (𝟙 X), by simp, fun m hm => ?_⟩
  ext
  · simpa [biprod.inl_eq_lift] using hm.1
  · simpa [biprod.inr_eq_lift] using hm.2

end Semiadditive

/-! ## The enveloping group of a monoid -/

section Enveloping

/-- The enveloping group of a monoid `M`: generators `[a]`, `a ∈ M`, relations `[a][b] = [ab]`. -/
abbrev EnvelopingGroup (M : Type u) [Monoid M] : Type u :=
  PresentedGroup {r : FreeGroup M | ∃ a b, r = .of a * .of b * (.of (a * b))⁻¹}

/-- The canonical homomorphism. -/
def EnvelopingGroup.of (M : Type u) [Monoid M] : M →* EnvelopingGroup M := by
  sorry

end Enveloping

end

end Buffalo.Topos.Envelope
