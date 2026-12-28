/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.SchemeDescent
public import StacksFrontier.AlgebraicGeometry.Descent.DescentDatumCocycleDiagram
public import StacksFrontier.AlgebraicGeometry.BoundedFibreDescent.Effective
public import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Defs.Integral
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 09: stable open sets and radicial descent

Let `g : S' ⟶ S` be a morphism of schemes and `D` a descent datum relative to `g`, with underlying
scheme `X'` over `S'`. Write `X'' = X' ×_S S'`, with its two projections `q₁`, `q₂` to `X'`: the
first is the projection of the product and the second is the gluing isomorphism `X' ×_S S' ≅
S' ×_S X'` followed by the projection.

## Main results

* `Buffalo.AG.Part09.prop_16510_scheme`: an open subscheme of `X'` carries an induced descent datum
  if and only if its underlying set has the same inverse image under `q₁` and `q₂`.
* `Buffalo.AG.Part09.q₁_apply_eq_q₂_apply`: if `g` is radicial, `q₁` and `q₂` agree on points.
* `Buffalo.AG.Part09.isIntegralHom_of_radicial`: a faithfully flat quasi-compact radicial morphism
  is integral, in particular affine.
* `Buffalo.AG.Part09.prop_18155_scheme`: every descent datum relative to such a morphism is
  effective.

The effectivity criteria are those of the Stacks development (tags 0H8K and 04DF).

## References

* the Buffalo lectures on algebraic geometry (1973), video `vuys5SNs2eQ` (4:35:10 to 5:02:35)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.DescentDatum

universe u

namespace Buffalo.AG.Part09

variable {S S' : Scheme.{u}} {g : S' ⟶ S} (D : DescentDatum g)

/-- The first projection `X'' = X' ×_S S' ⟶ X'` of a descent datum. -/
noncomputable def q₁ : pullback (D.over.hom ≫ g) g ⟶ D.over.left :=
  pullback.fst (D.over.hom ≫ g) g

/-- The second projection `X'' ⟶ X'` of a descent datum: the gluing isomorphism
`X' ×_S S' ≅ S' ×_S X'` followed by the projection. -/
noncomputable def q₂ : pullback (D.over.hom ≫ g) g ⟶ D.over.left :=
  D.transitionPullbackIso.hom ≫ pullback.snd g (D.over.hom ≫ g)

/-- An open subset of the scheme underlying a descent datum is invariant in the sense of the Stacks
development if and only if it has the same inverse image under `q₁` and `q₂`. -/
theorem isTransitionInvariant_iff (W : D.over.left.Opens) :
    D.IsTransitionInvariant W ↔ q₁ D ⁻¹' (W : Set D.over.left) = q₂ D ⁻¹' W := by
  constructor
  · intro hW
    ext z
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · exact D.mem_of_isTransitionInvariant W hW z hz
    · have h := D.mem_of_isTransitionInvariant' W hW (D.transitionPullbackIso.hom z) hz
      have h' : (D.transitionPullbackIso.hom ≫ D.transitionPullbackIso.inv ≫
          pullback.fst (D.over.hom ≫ g) g) z ∈ W := by
        rw [Scheme.Hom.comp_apply]
        exact h
      rw [Iso.hom_inv_id_assoc] at h'
      exact h'
  · intro h
    refine TopologicalSpace.Opens.ext (Set.ext fun y => ⟨?_, fun hy => ?_⟩)
    · rintro ⟨z, hz, rfl⟩
      exact (Set.ext_iff.1 h z).1 hz
    · have e : D.transitionPullbackIso.hom (D.transitionPullbackIso.inv y) = y := by
        rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
        rfl
      refine ⟨D.transitionPullbackIso.inv y, (Set.ext_iff.1 h _).2 ?_, e⟩
      change pullback.snd g (D.over.hom ≫ g)
        (D.transitionPullbackIso.hom (D.transitionPullbackIso.inv y)) ∈ W
      rw [e]
      exact hy

/-- vuys5SNs2eQ-16510 (4:35:10) [prop] An open subscheme `W` of `X'` is stable under the descent
datum, that is, it carries a descent datum for which the inclusion is compatible with the data, if
and only if the underlying subset of `X'` has the same inverse image under `q₁` and `q₂`. -/
@[buffalo "vuys5SNs2eQ-16510"]
theorem prop_16510_scheme (W : D.over.left.Opens) :
    (∃ (E : DescentDatum g) (i : E ⟶ D), IsOpenImmersion (i.hom ()).left ∧
      Set.range (i.hom ()).left = (W : Set D.over.left)) ↔
      q₁ D ⁻¹' (W : Set D.over.left) = q₂ D ⁻¹' W := by
  rw [← isTransitionInvariant_iff]
  constructor
  · rintro ⟨E, i, hi, hr⟩
    have h := isTransitionInvariant_opensRange i
    have e : (i.hom ()).left.opensRange = W := TopologicalSpace.Opens.ext hr
    rwa [e] at h
  · intro hW
    refine ⟨D.restrictOpen W hW, D.restrictOpenHom W hW, inferInstance, ?_⟩
    rw [D.restrictOpenHom_hom_left W hW]
    exact W.range_ι

/-- The point `x' ↦ (x', f' x')` of `X''` over a point of `X'` is sent to `x'` by `q₂`. -/
theorem lift_q₂ : pullback.lift (𝟙 D.over.left) D.over.hom (Category.id_comp _) ≫ q₂ D = 𝟙 _ := by
  have h := congrArg Over.Hom.left (D.act_self (𝟙 ((Over.map g).obj D.over)))
  rw [D.act_left_eq_pullbackLift (α := 𝟙 D.over.left) (β := D.over.hom) _ _ rfl
    (Category.id_comp _) (Category.id_comp _)] at h
  exact h

/-- If `g` is radicial, the two projections of `X''` agree on points. -/
theorem q₁_apply_eq_q₂_apply [UniversallyInjective g] (z : ↥(pullback (D.over.hom ≫ g) g)) :
    q₁ D z = q₂ D z := by
  have : UniversallyInjective (q₁ D) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (D.over.hom ≫ g) g).flip ‹_›
  let s := pullback.lift (𝟙 D.over.left) D.over.hom (Category.id_comp (D.over.hom ≫ g))
  have hs : s ≫ q₁ D = 𝟙 _ := pullback.lift_fst _ _ _
  have hz : s (q₁ D z) = z := (q₁ D).injective (by
    rw [← Scheme.Hom.comp_apply, hs]
    rfl)
  conv_rhs => rw [← hz, ← Scheme.Hom.comp_apply, lift_q₂]
  rfl

/-- If `g` is radicial, every subset of `X'` is stable under a descent datum. -/
theorem preimage_q₁_eq_preimage_q₂ [UniversallyInjective g] (U : Set D.over.left) :
    q₁ D ⁻¹' U = q₂ D ⁻¹' U :=
  Set.ext fun z => by rw [Set.mem_preimage, Set.mem_preimage, q₁_apply_eq_q₂_apply D z]

/-- A faithfully flat quasi-compact radicial morphism is a universal homeomorphism, hence an
integral morphism. -/
theorem isIntegralHom_of_radicial {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] [Surjective f]
    [QuasiCompact f] [UniversallyInjective f] : IsIntegralHom f := by
  refine ((universalHomeomorphism_iff_integral_universallyInjective_surjective f).1
    ⟨fun X' Y' i₁ i₂ f' H => ?_⟩).1
  have h₁ : Flat f' := MorphismProperty.of_isPullback H.flip ‹_›
  have h₂ : Surjective f' := MorphismProperty.of_isPullback H.flip ‹_›
  have h₃ : QuasiCompact f' := MorphismProperty.of_isPullback H.flip ‹_›
  have h₄ : UniversallyInjective f' := MorphismProperty.of_isPullback H.flip ‹_›
  exact isHomeomorph_iff_isQuotientMap_injective.2
    ⟨Flat.isQuotientMap_of_surjective f', f'.injective⟩

/-- vuys5SNs2eQ-18155 (5:02:35) [prop] If `g : S' ⟶ S` is faithfully flat, quasi-compact and
radicial, every subset of `X'` is stable under a descent datum relative to `g`, and every descent
datum relative to `g` is effective. -/
@[buffalo "vuys5SNs2eQ-18155"]
theorem prop_18155_scheme [Flat g] [Surjective g] [QuasiCompact g] [UniversallyInjective g] :
    (∀ U : Set D.over.left, q₁ D ⁻¹' U = q₂ D ⁻¹' U) ∧ DescentData.IsEffective D := by
  refine ⟨preimage_q₁_eq_preimage_q₂ D, ?_⟩
  have : IsIntegralHom g := isIntegralHom_of_radicial g
  refine isEffective_of_forall_exists_restrictOpen D fun v => ?_
  obtain ⟨Y₀, hY₀, hvY₀, -⟩ :=
    exists_isAffineOpen_mem_and_subset (X := S) (x := (D.over.hom ≫ g) v) (U := ⊤) trivial
  obtain ⟨W, hW, hvW, hWle⟩ :=
    exists_isAffineOpen_mem_and_subset (X := D.over.left) (x := v)
      (U := (D.over.hom ≫ g) ⁻¹ᵁ Y₀) hvY₀
  have hinv : D.IsTransitionInvariant W :=
    (isTransitionInvariant_iff D W).2 (preimage_q₁_eq_preimage_q₂ D _)
  refine ⟨W, hinv, hvW, ?_⟩
  have : IsAffine (D.restrictOpen W hinv).over.left := hW
  exact isEffective_of_isAffine_of_le_preimage ‹Surjective g› ‹Flat g› (D.restrictOpen W hinv) Y₀
    hY₀ (top_le_iff.mp fun z _ => hWle z.property)

/-- vuys5SNs2eQ-18155 (5:02:35) [prop] (the example) Every descent datum relative to a purely
inseparable field extension is effective. -/
@[buffalo "vuys5SNs2eQ-18155"]
theorem prop_18155_field (k K : Type u) [Field k] [Field K] [Algebra k K] [IsPurelyInseparable k K]
    (D : DescentDatum (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :
    DescentData.IsEffective D := by
  have h₁ : Flat (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)
  have h₂ : Surjective (Spec.map (CommRingCat.ofHom (algebraMap k K))) :=
    ⟨fun x => ⟨IsLocalRing.closedPoint K, Subsingleton.elim (α := PrimeSpectrum k) _ x⟩⟩
  have h₃ : UniversallyInjective (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
    refine ((tfae_universallyInjective _).out 1 2).2 ?_
    intro L instL a b H
    obtain ⟨φ, rfl⟩ := Spec.map_surjective a
    obtain ⟨ψ, rfl⟩ := Spec.map_surjective b
    simp only [← Spec.map_comp] at H
    have H' := congrArg CommRingCat.Hom.hom (Spec.map_injective H)
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    obtain ⟨n, y, hy⟩ := IsPurelyInseparable.pow_mem k (ringExpChar k) x
    have := expChar_of_injective_algebraMap (algebraMap k K).injective (ringExpChar k)
    have hL : ExpChar L (ringExpChar k) :=
      expChar_of_injective_ringHom φ.hom.injective (ringExpChar k)
    apply iterateFrobenius_inj L (ringExpChar k) n
    rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← map_pow, ← hy]
    exact RingHom.congr_fun H' y
  exact (prop_18155_scheme D).2

end Buffalo.AG.Part09
