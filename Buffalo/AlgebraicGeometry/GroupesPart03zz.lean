/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart03Stacks
public import Buffalo.AlgebraicGeometry.GroupesPart03m
public import Buffalo.AlgebraicGeometry.GroupesPart03p
public import Buffalo.AlgebraicGeometry.GroupesPart03x
public import Buffalo.AlgebraicGeometry.GroupesPart03y
import Grothendieck.Attr
import StacksFrontier.AlgebraicGeometry.Pullback.StalkFromSpecStalk

/-!
# Buffalo, algebraic groups, Part 03 (zz): normality of groups and of homogeneous spaces

Entries `3ULFIl_2Wis-13091`, `-13544` and `-13739` of `docs/buffalo-groupes/index.tex`, for group
schemes and homogeneous spaces over a field `k`, without any finiteness hypothesis.

## Main results

* `geomNormal_of_transitive`, `smooth_of_transitive`: a geometrically reduced scheme on which a
  group scheme acts transitively is geometrically normal, and smooth if it is locally of finite
  type.
* `grp_geomNormal_iff`: a group scheme is geometrically reduced iff it is geometrically normal.
* `reduced_geomNormal`: over a perfect field, `G_red` is geometrically normal.

## Implementation notes

Let `k` be perfect, let `x` and `ξ` be two points of `X`, and let `g` be a point of `G` such that
`g ξ = x`. If `V → X` is flat and reaches `ξ`, the morphism `Spec κ(g) × V → X`, `v ↦ g v`, is flat
and reaches `x` (`exists_flat_translate`). Normality and regularity descend along flat morphisms.
One takes for `V` the spectrum of the local ring of a maximal point, which is a field, or the smooth
locus.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  TopologicalSpace TensorProduct

universe u

variable {k : Type u} [Field k]

/-! ## Translates of flat neighbourhoods -/

/-- The data of a transitive action used below: a morphism `a : G × X → X` such that
`(g, x) ↦ (g, a (g, x))` is an isomorphism and `(g, x) ↦ (a (g, x), x)` is surjective. -/
structure IsTransitiveMap {G X : Over (Spec (.of k))} (a : G ⊗ X ⟶ X) : Prop where
  isIso : IsIso (lift (fst G X) a)
  surjective : Surjective (lift a (snd G X)).left

variable {G X : Over (Spec (.of k))} {a : G ⊗ X ⟶ X}

theorem IsTransitiveMap.exists_point (h : IsTransitiveMap a) (x ξ : X.left) :
    ∃ z : (G ⊗ X).left, a.left z = x ∧ (snd G X).left z = ξ := by
  obtain ⟨w, hw1, hw2⟩ := Scheme.Pullback.exists_preimage_pullback (f := X.hom) (g := X.hom) x ξ
    (Subsingleton.elim (α := PrimeSpectrum k) _ _)
  obtain ⟨z, hz⟩ := h.surjective.surj w
  refine ⟨z, ?_, ?_⟩
  · rw [← lift_fst a (snd G X), Over.comp_left, Scheme.Hom.comp_apply, hz]
    exact hw1
  · rw [← hw2, ← hz, ← Scheme.Hom.comp_apply]
    exact congrArg (fun f : (G ⊗ X) ⟶ X ↦ f.left z) (lift_snd a (snd G X)).symm

/-- The two projections of `G × X`, the second one twisted by the action, form a product. -/
theorem IsTransitiveMap.isPullback (h : IsTransitiveMap a) :
    IsPullback a.left (fst G X).left X.hom G.hom := by
  have := h.isIso
  have h1 : IsIso (lift (fst G X) a).left :=
    inferInstanceAs (IsIso ((Over.forget (Spec (.of k))).map (lift (fst G X) a)))
  have h2 : IsPullback (lift (fst G X) a).left (fst G X).left (fst G X).left (𝟙 G.left) :=
    .of_horiz_isIso ⟨by rw [Category.comp_id, ← Over.comp_left, lift_fst]⟩
  have h3 : IsPullback (snd G X).left (fst G X).left X.hom G.hom :=
    (IsPullback.of_hasPullback G.hom X.hom).flip
  have h4 := h2.paste_horiz h3
  rwa [Category.id_comp, ← Over.comp_left, lift_snd] at h4

/-- A translate of a flat morphism which reaches `ξ` reaches any point `x`. -/
theorem IsTransitiveMap.exists_flat_translate (h : IsTransitiveMap a) (x ξ : X.left)
    {V : Scheme.{u}} (j : V ⟶ X.left) [Flat j] (hξ : ξ ∈ Set.range j) :
    ∃ (K : Type u) (_ : Field K) (s : Spec (.of K) ⟶ Spec (.of k))
      (φ : pullback s (j ≫ X.hom) ⟶ X.left), Flat φ ∧ x ∈ Set.range φ := by
  obtain ⟨z, hz, hz'⟩ := h.exists_point x ξ
  let g := (fst G X).left z
  let i := G.left.fromSpecResidueField g
  let ν : pullback (i ≫ G.hom) (j ≫ X.hom) ⟶ pullback G.hom X.hom :=
    pullback.map _ _ _ _ i j (𝟙 _) (Category.comp_id _) (Category.comp_id _)
  let ν₁ : pullback (i ≫ G.hom) (j ≫ X.hom) ⟶ pullback (i ≫ G.hom) X.hom :=
    pullback.map _ _ _ _ (𝟙 _) j (𝟙 _) (by simp) (Category.comp_id _)
  let ν₂ : pullback (i ≫ G.hom) X.hom ⟶ pullback G.hom X.hom :=
    pullback.map _ _ _ _ i (𝟙 _) (𝟙 _) (Category.comp_id _) (by simp)
  have hν : ν₁ ≫ ν₂ = ν := by
    apply pullback.hom_ext <;> simp [ν, ν₁, ν₂]
  have h₁ : Flat ν₁ := by
    refine MorphismProperty.of_isPullback (P := @Flat) (f' := pullback.snd _ _)
      (f := pullback.snd (i ≫ G.hom) X.hom) (g := j) ?_ inferInstance
    refine (IsPullback.of_right (h₁₂ := pullback.fst (i ≫ G.hom) X.hom) (h₂₂ := X.hom)
      (v₁₃ := i ≫ G.hom) ?_ (by simp [ν₁]) (IsPullback.of_hasPullback (i ≫ G.hom) X.hom)).flip
    simpa [ν₁] using IsPullback.of_hasPullback (i ≫ G.hom) (j ≫ X.hom)
  have h₂ : IsPullback ν₂ (pullback.fst _ _) (fst G X).left i := by
    refine IsPullback.of_right (h₁₂ := pullback.snd G.hom X.hom) (h₂₂ := G.hom) (v₁₃ := X.hom) ?_
      (by simp [ν₂, fst]) (IsPullback.of_hasPullback G.hom X.hom).flip
    simpa [ν₂] using (IsPullback.of_hasPullback (i ≫ G.hom) X.hom).flip
  have h₃ : Flat (ν₂ ≫ a.left) := by
    have h4 := h₂.paste_horiz h.isPullback
    exact MorphismProperty.of_isPullback (P := @Flat) h4.flip inferInstance
  refine ⟨G.left.residueField g, inferInstance, i ≫ G.hom, ν ≫ a.left, ?_, ?_⟩
  · rw [← hν, Category.assoc]
    infer_instance
  · have h4 : z ∈ Set.range ν := by
      rw [Scheme.Pullback.range_map]
      exact ⟨⟨IsLocalRing.closedPoint _, G.left.fromSpecResidueField_apply g _⟩,
        (show (snd G X).left z ∈ Set.range j by rwa [hz'])⟩
    obtain ⟨w, hw⟩ := h4
    exact ⟨w, by rw [Scheme.Hom.comp_apply, hw, hz]⟩

/-! ## Maximal points -/

theorem exists_maximal_point (X : Scheme.{u}) [Nonempty X] : ∃ ξ : X, ∀ y, y ⤳ ξ → y = ξ := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober (isIrreducible_irreducibleComponent (x := x))
    isClosed_irreducibleComponent
  refine ⟨ξ, fun y hy ↦ ?_⟩
  have h1 : irreducibleComponent x ⊆ closure {y} := by
    rw [← hξ]
    exact hy.closure_subset
  have h2 := (irreducibleComponent_mem_irreducibleComponents x).2
    (isIrreducible_singleton (x := y)).closure h1
  exact (hy.antisymm (specializes_iff_mem_closure.2 (by
    rw [hξ]; exact h2 (subset_closure rfl)))).eq

theorem isNormalRing_stalk_of_maximal {X : Scheme.{u}} [IsReduced X] (ξ : X)
    (h : ∀ y, y ⤳ ξ → y = ξ) : IsNormalRing (X.presheaf.stalk ξ) := by
  have h1 : Subsingleton (PrimeSpectrum (X.presheaf.stalk ξ)) := by
    refine ⟨fun p q ↦ (X.fromSpecStalk ξ).isEmbedding.injective ?_⟩
    have h2 : ∀ p : Spec (X.presheaf.stalk ξ), X.fromSpecStalk ξ p = ξ := fun p ↦
      h _ (by
        have : X.fromSpecStalk ξ p ∈ Set.range (X.fromSpecStalk ξ) := ⟨p, rfl⟩
        rwa [Scheme.range_fromSpecStalk] at this)
    exact (h2 p).trans (h2 q).symm
  have h3 : IsField (X.presheaf.stalk ξ) := PrimeSpectrum.subsingleton_iff_isField_of_isReduced.1 h1
  let := h3.toField
  exact isNormalRing_field _

/-! ## Descent along flat morphisms -/

theorem isNormal_stalk_of_flat {A B : Scheme.{u}} (r : A ⟶ B) [Flat r] (hA : IsNormalScheme A)
    (z : A) : IsDomain (B.presheaf.stalk (r z)) ∧ IsIntegrallyClosed (B.presheaf.stalk (r z)) := by
  have h1 : (r.stalkMap z).hom.Flat := Flat.stalkMap r z
  have := (hA z).1
  have := (hA z).2
  algebraize [(r.stalkMap z).hom]
  have : IsLocalHom (algebraMap (B.presheaf.stalk (r z)) (A.presheaf.stalk z)) :=
    inferInstanceAs (IsLocalHom (r.stalkMap z).hom)
  have : Module.FaithfullyFlat (B.presheaf.stalk (r z)) (A.presheaf.stalk z) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  exact IsNormalRing.of_isLocalRing (isDomain_and_isIntegrallyClosed_atPrime_of_faithfullyFlat
    (IsNormalRing.of_isIntegrallyClosed (A.presheaf.stalk z)))

theorem isRegular_stalk_of_flat {A B : Scheme.{u}} [IsLocallyNoetherian B] (r : A ⟶ B) [Flat r]
    (hA : IsRegularScheme A) (z : A) : IsRegularLocalRing (B.presheaf.stalk (r z)) := by
  have h1 : (r.stalkMap z).hom.Flat := Flat.stalkMap r z
  have := hA z
  algebraize [(r.stalkMap z).hom]
  have : IsLocalHom (algebraMap (B.presheaf.stalk (r z)) (A.presheaf.stalk z)) :=
    inferInstanceAs (IsLocalHom (r.stalkMap z).hom)
  exact isRegularLocalRing_of_flat_descent _ (A.presheaf.stalk z)

/-! ## Over a perfect field -/

theorem IsTransitiveMap.isNormalScheme [PerfectField k] [IsReduced X.left]
    (h : IsTransitiveMap a) : IsNormalScheme X.left := fun x ↦ by
  have : Nonempty X.left := ⟨x⟩
  obtain ⟨ξ, hξ⟩ := exists_maximal_point X.left
  have hf : Flat (X.left.fromSpecStalk ξ) := flat_fromSpecStalk _ _
  obtain ⟨K, _, s, φ, _, w, rfl⟩ := h.exists_flat_translate x ξ (X.left.fromSpecStalk ξ)
    ⟨_, Scheme.fromSpecStalk_closedPoint⟩
  exact isNormal_stalk_of_flat φ (isNormal_pullback_of_perfectField
    (isNormalScheme_spec (isNormalRing_field K))
    (isNormalScheme_spec (isNormalRing_stalk_of_maximal ξ hξ))) w

theorem IsTransitiveMap.isRegularScheme [PerfectField k] [IsReduced X.left]
    [LocallyOfFiniteType X.hom] (h : IsTransitiveMap a) : IsRegularScheme X.left := fun x ↦ by
  have : Nonempty X.left := ⟨x⟩
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : LocallyOfFinitePresentation X.hom := inferInstance
  obtain ⟨ξ, hξ⟩ := X.hom.dense_smoothLocus_of_perfectField.nonempty
  let U := X.hom.smoothLocus
  have hU : IsRegularScheme U := by
    have h1 : Smooth (U.ι ≫ X.hom) := by
      rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
      exact U.ι_preimage_self
    have := (flat_surjective_str k k).1
    have := (flat_surjective_str k k).2
    exact isRegularScheme_of_flat (pullback.fst (U.ι ≫ X.hom) (str k k))
      ((smooth_iff_geomRegular _).1 h1 k)
  obtain ⟨K, _, s, φ, _, w, rfl⟩ := h.exists_flat_translate x ξ U.ι ⟨⟨ξ, hξ⟩, rfl⟩
  exact isRegular_stalk_of_flat φ (isRegular_pullback_of_perfectField (isRegularScheme_spec K) hU
    (Or.inr (locallyEssFiniteType_of_finiteType _))) w

/-! ## Change of base field -/

theorem IsTransitiveMap.baseChange (h : IsTransitiveMap a) {K : Type u} [Field K]
    (g : Spec (.of K) ⟶ Spec (.of k)) :
    IsTransitiveMap (Functor.LaxMonoidal.μ (Over.pullback g) G X ≫ (Over.pullback g).map a) := by
  have := h.isIso
  constructor
  · have h1 : lift (fst _ _) (Functor.LaxMonoidal.μ (Over.pullback g) G X ≫
        (Over.pullback g).map a) = Functor.LaxMonoidal.μ (Over.pullback g) G X ≫
          (Over.pullback g).map (lift (fst G X) a) ≫
            Functor.OplaxMonoidal.δ (Over.pullback g) G X := by
      rw [Functor.OplaxMonoidal.lift_δ, comp_lift, Functor.Monoidal.μ_fst]
    rw [h1]
    infer_instance
  · have h1 : lift (Functor.LaxMonoidal.μ (Over.pullback g) G X ≫ (Over.pullback g).map a)
        (snd _ _) = Functor.LaxMonoidal.μ (Over.pullback g) G X ≫
          (Over.pullback g).map (lift a (snd G X)) ≫
            Functor.OplaxMonoidal.δ (Over.pullback g) X X := by
      rw [Functor.OplaxMonoidal.lift_δ, comp_lift, Functor.Monoidal.μ_snd]
    rw [h1, Over.comp_left, Over.comp_left]
    have h2 : Surjective ((Over.pullback g).map (lift a (snd G X))).left :=
      MorphismProperty.of_isPullback (P := @Surjective) (isPullback_baseChange _ g) h.surjective
    have h3 : IsIso (Functor.LaxMonoidal.μ (Over.pullback g) G X).left :=
      inferInstanceAs (IsIso ((Over.forget _).map (Functor.LaxMonoidal.μ (Over.pullback g) G X)))
    have h4 : IsIso (Functor.OplaxMonoidal.δ (Over.pullback g) X X).left :=
      inferInstanceAs (IsIso ((Over.forget _).map (Functor.OplaxMonoidal.δ (Over.pullback g) X X)))
    infer_instance

theorem IsTransitiveMap.geomNormal [GeometricallyReduced X.hom] (h : IsTransitiveMap a) :
    GeomNormal X.hom := by
  let g := str k (AlgebraicClosure k)
  have : IsReduced ((Over.pullback g).obj X).left :=
    inferInstanceAs (IsReduced (pullback X.hom g))
  have h1 := (h.baseChange g).isNormalScheme
  exact ((isNormal_tfae X.hom (AlgebraicClosure k)).out 3 4).1 h1

theorem IsTransitiveMap.smooth [GeometricallyReduced X.hom] [LocallyOfFiniteType X.hom]
    (h : IsTransitiveMap a) : Smooth X.hom := by
  let g := str k (AlgebraicClosure k)
  have : IsReduced ((Over.pullback g).obj X).left :=
    inferInstanceAs (IsReduced (pullback X.hom g))
  have : LocallyOfFiniteType ((Over.pullback g).obj X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd X.hom g))
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have h1 := (h.baseChange g).isRegularScheme
  exact (smooth_iff_geomRegular X.hom).2 (((isRegular_tfae_essFiniteType X.hom
    (locallyEssFiniteType_of_finiteType _) (AlgebraicClosure k)).out 3 5).1 h1)

/-! ## Homogeneous spaces -/

section Action

variable (G : Over (Spec (.of k))) [GrpObj G] (X : Over (Spec (.of k))) [ModObj G X]

theorem isTransitiveMap_smul (h : IsTransitive G X) :
    IsTransitiveMap (γ[G, X] : G ⊗ X ⟶ X) := by
  have hγ : (γ[G, X] : G ⊗ X ⟶ X) = fst G X • snd G X := by simp [Hom.smul_def]
  refine ⟨⟨lift (fst G X) ((fst G X)⁻¹ • snd G X), ?_, ?_⟩, h⟩
  · rw [comp_lift, lift_fst, ModObj.comp_smul, GrpObj.comp_inv, lift_fst, lift_snd, hγ,
      inv_smul_smul, lift_fst_snd]
  · rw [comp_lift, lift_fst, hγ, ModObj.comp_smul, lift_fst, lift_snd, smul_inv_smul, lift_fst_snd]

/-- 3ULFIl_2Wis-13544 (3:45:44) [prop] **If a group scheme `G` acts on `X`, with `(g, x) ↦ (g x, x)`
surjective, and if `X` is separable (geometrically reduced), then `X` is geometrically normal.** No
finiteness is assumed on `G` or `X`. -/
@[buffalo "3ULFIl_2Wis-13544"]
theorem geomNormal_of_transitive [GeometricallyReduced X.hom] (h : IsTransitive G X) :
    GeometricallyNormal X.hom :=
  (geometricallyNormal_iff _).2 (isTransitiveMap_smul G X h).geomNormal

/-- 3ULFIl_2Wis-13544 (3:45:44) [prop] **If moreover `X` is locally of finite type, it is smooth.**
No finiteness is assumed on `G`. -/
@[buffalo "3ULFIl_2Wis-13544"]
theorem smooth_of_transitive [GeometricallyReduced X.hom] [LocallyOfFiniteType X.hom]
    (h : IsTransitive G X) : Smooth X.hom :=
  (isTransitiveMap_smul G X h).smooth

/-- 3ULFIl_2Wis-13091 (3:38:11) [prop] **A group scheme over a field, without any finiteness
hypothesis, is separable (geometrically reduced) if and only if it is geometrically normal.** (If it
is locally of finite type, these conditions mean that it is smooth: `grp_smooth_tfae`.) -/
@[buffalo "3ULFIl_2Wis-13091"]
theorem grp_geomNormal_iff : GeometricallyReduced G.hom ↔ GeometricallyNormal G.hom := by
  let := ModObj.regular G
  refine ⟨fun _ ↦ geomNormal_of_transitive G G (isTransitive_regular G), fun h ↦
    ⟨fun K _ y Z fst snd hZ ↦ ?_⟩⟩
  have (z : Z) : _root_.IsReduced (Z.presheaf.stalk z) := by
    have := (h y fst snd hZ z).1
    infer_instance
  exact isReduced_of_isReduced_stalk _

end Action

/-- 3ULFIl_2Wis-13739 (3:48:59) [prop] **If `k` is perfect, `G_red` is a closed subgroup scheme of
`G`, geometrically normal, and smooth if `G` is locally of finite type.** No finiteness is assumed
for the normality. -/
@[buffalo "3ULFIl_2Wis-13739"]
theorem reduced_geomNormal [PerfectField k] (G : Grp (Over (Spec (.of k)))) :
    ∃ H : ClosedSubgroupScheme G,
      (∃ e : Over.mk ((Scheme.IdealSheafData.vanishingIdeal
          (⊤ : Closeds G.X.left)).subschemeι ≫ G.X.hom) ≅ H.carrier.X,
        Over.homMk (Scheme.IdealSheafData.vanishingIdeal (⊤ : Closeds G.X.left)).subschemeι =
          e.hom ≫ H.ι.hom.hom) ∧
      GeometricallyNormal H.carrier.X.hom ∧
      (LocallyOfFiniteType G.X.hom → Smooth H.carrier.X.hom) := by
  obtain ⟨H, he, h, h'⟩ := reduced_smooth G
  exact ⟨H, he, (grp_geomNormal_iff H.carrier.X).1 h, h'⟩

end Buffalo.Groupes.Part03
