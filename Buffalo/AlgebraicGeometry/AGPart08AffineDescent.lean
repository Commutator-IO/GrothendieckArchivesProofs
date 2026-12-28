/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart09EffectiveDescentStacks
public import Buffalo.AlgebraicGeometry.SchemeDescent
public import StacksFrontier.AlgebraicGeometry.Descent.FpqcAffine
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 08: descent of affine schemes

For `g : S' ⟶ S` faithfully flat and quasi-compact, the category of the schemes affine over `S` is
equivalent to the category of the schemes affine over `S'` with a descent datum relative to `g`.
The full faithfulness is the descent of morphisms, the essential surjectivity is Stacks 0245.

## Main results

* `Buffalo.AG.Part08.thm_12211`: the equivalence.
* `Buffalo.AG.Part08.prop_14416_affine`: the case of affine schemes of the descent of algebras.

## References

* the Buffalo lectures on algebraic geometry (1973), video `vuys5SNs2eQ` (3:23:31 and 4:00:16)
* [SGA 1] exposé VIII, 2.1
* Stacks Project, tag 0245
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace Buffalo.AG.Part08

variable {S S' : Scheme.{u}} (g : S' ⟶ S)

/-- The schemes over `S` which are affine over `S`. -/
def affineOver (S : Scheme.{u}) : ObjectProperty (Over S) := fun X => IsAffineHom X.hom

/-- The descent data relative to `g` on the schemes which are affine over `S'`. -/
def affineDatum : ObjectProperty (DescentDatum g) := fun D => IsAffineHom D.over.hom

/-- The inverse image of a scheme affine over `S` is affine over `S'`. -/
theorem affineDatum_canonical (X : (affineOver S).FullSubcategory) :
    affineDatum g ((DescentDatum.canonical g).obj X.obj) := by
  let Q := DescentDatum.Descended.ofIso (U := X.obj)
    (Iso.refl ((DescentDatum.canonical g).obj X.obj))
  have : IsAffineHom X.obj.hom := X.property
  exact MorphismProperty.of_isPullback (P := @IsAffineHom) Q.isPullback.flip this

/-- The functor which sends a scheme affine over `S` to its inverse image over `S'`, with the
canonical descent datum. -/
noncomputable def affineCanonical :
    (affineOver S).FullSubcategory ⥤ (affineDatum g).FullSubcategory :=
  (affineDatum g).lift ((affineOver S).ι ⋙ DescentDatum.canonical g) (affineDatum_canonical g)

/-- vuys5SNs2eQ-12211 (3:23:31) [prop] If `g : S' ⟶ S` is faithfully flat and quasi-compact, the
inverse image functor from the schemes affine over `S` to the schemes affine over `S'` with a
descent datum relative to `g` is an equivalence of categories. -/
@[buffalo "vuys5SNs2eQ-12211"]
theorem thm_12211 [Flat g] [Surjective g] [QuasiCompact g] : (affineCanonical g).IsEquivalence := by
  obtain ⟨h⟩ := canonical_fullyFaithful g
  have : (DescentDatum.canonical g).Full := h.full
  have : (DescentDatum.canonical g).Faithful := h.faithful
  have := Stacks.Descent.isAffineHom_descendsAlong_surjective_inf_flat_inf_quasiCompact.{u}
  have hess : (affineCanonical g).EssSurj := ⟨fun D => by
    obtain ⟨X, ⟨e⟩⟩ := Part09.prop_17552_affine D.obj D.property
    let Q := DescentDatum.Descended.ofIso e
    have hX : IsAffineHom X.hom :=
      MorphismProperty.of_isPullback_of_descendsAlong (P := @IsAffineHom)
        (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) Q.isPullback
        ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ D.property
    exact ⟨⟨X, hX⟩, ⟨(affineDatum g).isoMk e⟩⟩⟩
  have hfull : (affineCanonical g).Full :=
    inferInstanceAs ((affineDatum g).lift ((affineOver S).ι ⋙ DescentDatum.canonical g) _).Full
  have hfaith : (affineCanonical g).Faithful :=
    inferInstanceAs ((affineDatum g).lift ((affineOver S).ι ⋙ DescentDatum.canonical g) _).Faithful
  exact { }

/-- vuys5SNs2eQ-14416 (4:00:16) [prop] The case of `g` faithfully flat and quasi-compact, the
quasi-coherent algebras being read as affine schemes: the morphisms of algebras compatible with the
descent data descend uniquely (rank 1), and every algebra with a descent datum descends (rank 2).
The product, the unit and the identities are those of the descended algebra. -/
@[buffalo "vuys5SNs2eQ-14416"]
theorem prop_14416_affine [Flat g] [Surjective g] [QuasiCompact g] :
    (affineCanonical g).Faithful ∧ (affineCanonical g).Full ∧ (affineCanonical g).EssSurj :=
  have := thm_12211 g
  ⟨inferInstance, inferInstance, inferInstance⟩

end Buffalo.AG.Part08
