/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

import Grothendieck.Attr
public import Buffalo.AlgebraicGeometry.FlatQuotientDense

/-!
# Algebraic geometry, part 9: quotients by flat equivalence relations over a field

Over a field, a flat equivalence relation of finite type on a scheme of finite type has a quotient
on a dense stable open set.

The quotient of `U` by the relation induced on `U` is a scheme `Y` with a morphism `q : U ⟶ Y`
which is flat, locally of finite presentation and surjective, the induced relation being
`U ×_Y U`. So `Y` represents the quotient sheaf for the fppf topology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace Buffalo.AG.Part09

open Buffalo.FlatQuotient

/-- In an equivalence relation, `t` is flat as soon as `s` is. -/
theorem flat_target {S : Scheme.{u}} {R X : Over S} (t s : R ⟶ X) [h : IsEquivalenceRelation t s]
    [Flat s.left] : Flat t.left := by
  obtain ⟨⟨e⟩⟩ := h
  have hσ : e.s ≫ e.s = 𝟙 R := e.right_cancellation _ _
    (by rw [Category.assoc, e.symmetry₁, e.symmetry₂, Category.id_comp])
    (by rw [Category.assoc, e.symmetry₂, e.symmetry₁, Category.id_comp])
  let σ : R ≅ R := ⟨e.s, e.s, hσ, hσ⟩
  have : IsIso e.s := σ.isIso_hom
  have ht : t.left = e.s.left ≫ s.left := (congrArg CommaMorphism.left e.symmetry₂).symm
  rw [ht]
  infer_instance

/-- 3ULFIl_2Wis-24930 (6:55:30) [thm] Over a field `k`, let `(t, s) : R ⟶ X ×_k X` be an
equivalence relation on a scheme `X` of finite type, with `R` of finite type and `s` flat. There is
a dense open set `U` of `X`, stable under `R` (`s⁻¹ U = t⁻¹ U`), whose quotient by the induced
relation exists as a scheme `Y`: there is a flat surjective morphism `q : U ⟶ Y`, locally of finite
presentation, for which the relation induced by `R` on `U` is `U ×_Y U`. Thus `Y` represents the
quotient of the fppf sheaf `U` by the induced relation.

The morphism `R ⟶ X ×_k X` is a monomorphism, not assumed to be an immersion. -/
@[buffalo "3ULFIl_2Wis-24930"]
theorem thm_24930 {k : Type u} [Field k] {R X : Over (Spec (.of k))} (t s : R ⟶ X)
    [IsEquivalenceRelation t s] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [LocallyOfFiniteType R.hom] [QuasiCompact R.hom] [Flat s.left] :
    ∃ (U : X.left.Opens) (hU : s.left ⁻¹ᵁ U = t.left ⁻¹ᵁ U) (Y : Over (Spec (.of k)))
      (q : U.toScheme ⟶ Y.left), Dense (U : Set X.left) ∧ q ≫ Y.hom = U.ι ≫ X.hom ∧
      Flat q ∧ LocallyOfFinitePresentation q ∧ Surjective q ∧
      IsPullback (t.left.resLE U (t.left ⁻¹ᵁ U) le_rfl) (s.left.resLE U (t.left ⁻¹ᵁ U) hU.ge)
        q q := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsLocallyNoetherian (pullback X.hom X.hom) := inferInstance
  have ht : t.left ≫ X.hom = R.hom := Over.w t
  have hs : s.left ≫ X.hom = R.hom := Over.w s
  have : LocallyOfFiniteType t.left :=
    have : LocallyOfFiniteType (t.left ≫ X.hom) := by rwa [ht]
    locallyOfFiniteType_of_comp _ X.hom
  have : LocallyOfFiniteType s.left :=
    have : LocallyOfFiniteType (s.left ≫ X.hom) := by rwa [hs]
    locallyOfFiniteType_of_comp _ X.hom
  have := flat_target t s
  refine exists_dense_open_quotient t s ?_
  have : QuasiCompact (pullback.lift t.left s.left (ht.trans hs.symm) ≫
      pullback.fst X.hom X.hom ≫ X.hom) := by
    rwa [pullback.lift_fst_assoc, ht]
  exact .of_comp _ (pullback.fst X.hom X.hom ≫ X.hom)

/-- 3ULFIl_2Wis-24930 (6:55:30) [thm] The same statement when `R` is a subscheme of `X ×_k X`,
that is when `R ⟶ X ×_k X` is an immersion: `R` is then of finite type. -/
@[buffalo "3ULFIl_2Wis-24930"]
theorem thm_24930_subscheme {k : Type u} [Field k] {R X : Over (Spec (.of k))} (t s : R ⟶ X)
    [IsEquivalenceRelation t s] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [hR : IsImmersion (pullback.lift t.left s.left ((Over.w t).trans (Over.w s).symm))]
    [Flat s.left] :
    ∃ (U : X.left.Opens) (hU : s.left ⁻¹ᵁ U = t.left ⁻¹ᵁ U) (Y : Over (Spec (.of k)))
      (q : U.toScheme ⟶ Y.left), Dense (U : Set X.left) ∧ q ≫ Y.hom = U.ι ≫ X.hom ∧
      Flat q ∧ LocallyOfFinitePresentation q ∧ Surjective q ∧
      IsPullback (t.left.resLE U (t.left ⁻¹ᵁ U) le_rfl) (s.left.resLE U (t.left ⁻¹ᵁ U) hU.ge)
        q q := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsLocallyNoetherian (pullback X.hom X.hom) := inferInstance
  have : CompactSpace (pullback X.hom X.hom : Scheme.{u}) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst X.hom X.hom ≫ X.hom)
  have : IsNoetherian (pullback X.hom X.hom) := {}
  have hR' : pullback.lift t.left s.left ((Over.w t).trans (Over.w s).symm) ≫
      pullback.fst X.hom X.hom ≫ X.hom = R.hom := by
    rw [pullback.lift_fst_assoc, Over.w]
  have : LocallyOfFiniteType R.hom := by rw [← hR']; infer_instance
  have : NoetherianSpace R.left :=
    (pullback.lift t.left s.left
      ((Over.w t).trans (Over.w s).symm)).isEmbedding.isInducing.noetherianSpace
  have : QuasiCompact R.hom := inferInstance
  exact thm_24930 t s

end Buffalo.AG.Part09
