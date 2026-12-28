/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Buffalo.AlgebraicGeometry.AGPart06o
public import Buffalo.AlgebraicGeometry.AGPart07NodalCurve
import Grothendieck.Attr

/-!
# Buffalo lectures, algebraic geometry, part 7: cuspidal and nodal curves in general

Entries `Oqhr-Gt66es-35209` and `Oqhr-Gt66es-35272` of `docs/buffalo-ag/index.tex`, treated for the
model curves in `AGPart07NodalCurve`. Here `X` is any integral curve locally of finite type over a
field and `ν : X' ⟶ X` its normalization.

* The curve is *cuspidal* (or unibranch) if `ν` is injective. Over an algebraically closed field `ν`
  is then integral, radicial and surjective, so it is a universal homeomorphism.
* The curve has one *double point* if `ν` identifies two points `x₀ ≠ x₁` and nothing else. The
  restriction `f` of `ν` to the complement of `x₁` is a homeomorphism onto `X`. Its base change
  along `ν` contains the graph of the inclusion of `X' ∖ {x₁}`, which is closed, and whose image in
  `X'` is `X' ∖ {x₁}`, which is not closed: so the base change is not closed, and `f` is not a
  universal homeomorphism.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es` (9:46:49 and 9:47:52)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Polynomial

universe u

namespace Buffalo.AG.Part07

open Buffalo.AG.Part06

/-- The hypothesis that an irreducible scheme has dimension at most one: a point is closed or
generic. -/
def IsCurveLike (X : Scheme.{u}) [IrreducibleSpace X] : Prop :=
  ∀ x : X, x = genericPoint X ∨ IsClosed ({x} : Set X)

section Base

variable {U X' X : Scheme.{u}} (j : U ⟶ X') (ν : X' ⟶ X) [IsSeparated ν]

/-- If `j : U ⟶ X'` has a non-closed image and `ν : X' ⟶ X` is separated, the base change of
`U ⟶ X' ⟶ X` along `ν` is not closed: it sends the graph of `j` to the image of `j`. -/
theorem not_isClosedMap_snd (hj : ¬ IsClosed (Set.range j)) :
    ¬ IsClosedMap (pullback.snd (j ≫ ν) ν) := fun h ↦ by
  let s : U ⟶ pullback (j ≫ ν) ν := pullback.lift (𝟙 U) j (Category.id_comp _)
  have hs : s ≫ pullback.fst (j ≫ ν) ν = 𝟙 U := pullback.lift_fst _ _ _
  have : IsClosedImmersion (s ≫ pullback.fst (j ≫ ν) ν) := by
    rw [hs]
    infer_instance
  have hsc : IsClosedImmersion s := .of_comp s (pullback.fst (j ≫ ν) ν)
  have h1 : s ≫ pullback.snd (j ≫ ν) ν = j := pullback.lift_snd _ _ _
  refine hj ?_
  rw [← h1, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  exact h _ s.isClosedEmbedding.isClosed_range

end Base

variable {X' X : Scheme.{u}} (ν : X' ⟶ X)

/-- In a fibre of a finite morphism there are no specializations. -/
theorem eq_of_specializes [LocallyQuasiFinite ν] {a b : X'} (h : a ⤳ b) (hab : ν a = ν b) :
    a = b := by
  have h1 := (ν.isDiscrete_preimage_singleton (ν b)).to_subtype
  let a' : ν ⁻¹' {ν b} := ⟨a, hab⟩
  let b' : ν ⁻¹' {ν b} := ⟨b, rfl⟩
  have h2 : a' ⤳ b' := Topology.IsInducing.subtypeVal.specializes_iff.1 h
  exact congrArg Subtype.val h2.eq

/-- A point over a closed point is closed. -/
theorem isClosed_singleton [LocallyQuasiFinite ν] {a : X'} (h : IsClosed ({ν a} : Set X)) :
    IsClosed ({a} : Set X') := by
  refine isClosed_of_closure_subset fun b hb ↦ ?_
  have h1 : a ⤳ b := specializes_iff_mem_closure.2 hb
  have h2 : ν b ∈ ({ν a} : Set X) := (h1.map ν.continuous).mem_closed h rfl
  exact (eq_of_specializes ν h1 (Set.mem_singleton_iff.1 h2).symm).symm

variable [AlgebraicGeometry.IsIntegral X'] [AlgebraicGeometry.IsIntegral X]

theorem isCurveLike [LocallyQuasiFinite ν] (hν : IsBirationalHom ν) (hX : IsCurveLike X) :
    IsCurveLike X' := fun a ↦ by
  rcases hX (ν a) with h | h
  · exact .inl (eq_of_specializes ν (genericPoint_specializes a)
      (hν.map_genericPoint.trans h.symm)).symm
  · exact .inr (isClosed_singleton ν h)

/-- On an integral locally noetherian curve, a nonempty open set with one point added is open. -/
theorem isOpen_union_singleton [IsLocallyNoetherian X'] (hX : IsCurveLike X') {V : Set X'}
    (hV : IsOpen V) (hne : V.Nonempty) (x : X') : IsOpen (V ∪ {x}) := by
  have hg : genericPoint X' ∈ V := by
    obtain ⟨v, hv⟩ := hne
    exact (genericPoint_specializes v).mem_open hV hv
  obtain ⟨_, ⟨W, hW : IsAffineOpen W, rfl⟩, hxW, -⟩ :=
    X'.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have : IsNoetherian W := by
    have : CompactSpace W := isCompact_iff_compactSpace.1 hW.isCompact
    exact {}
  let Z : Set W := (Subtype.val ⁻¹' V)ᶜ
  have hZc : IsClosed Z := (hV.preimage continuous_subtypeVal).isClosed_compl
  obtain ⟨F, hF, hFc, hirr, hZ⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZc
  have hfin : Z.Finite := by
    rw [hZ]
    refine hF.sUnion fun t ht ↦ ?_
    obtain ⟨g, hgt⟩ := QuasiSober.sober (hirr t ht) (hFc t ht)
    have hgZ : g ∈ Z := hZ ▸ Set.mem_sUnion_of_mem hgt.mem ht
    have hgc : IsClosed ({g.val} : Set X') :=
      (hX g.val).resolve_left fun h ↦ hgZ (show g.val ∈ V from h ▸ hg)
    refine (Set.finite_singleton g).subset fun a ha ↦ ?_
    have h1 : g ⤳ a := hgt.specializes ha
    exact Subtype.ext ((h1.map continuous_subtypeVal).mem_closed hgc rfl)
  have hfin' : (Subtype.val '' Z \ {x}).Finite := (hfin.image _).subset Set.sdiff_subset
  have hcl : IsClosed (Subtype.val '' Z \ {x}) := by
    rw [← Set.biUnion_of_singleton (Subtype.val '' Z \ {x})]
    refine hfin'.isClosed_biUnion fun a ha ↦ (hX a).resolve_left ?_
    rintro rfl
    obtain ⟨⟨b, hb, h⟩, -⟩ := ha
    exact hb (show b.val ∈ V from h ▸ hg)
  rw [isOpen_iff_forall_mem_open]
  rintro z (hz | rfl)
  · exact ⟨V, Set.subset_union_left, hV, hz⟩
  · refine ⟨W ∩ (Subtype.val '' Z \ {z})ᶜ, fun y hy ↦ ?_,
      W.isOpen.inter hcl.isOpen_compl, hxW, fun h ↦ h.2 rfl⟩
    by_contra h
    rw [Set.mem_union, not_or] at h
    exact hy.2 ⟨⟨⟨y, hy.1⟩, h.1, rfl⟩, h.2⟩

/-- The morphism `ν` identifies the two points `x₀` and `x₁`, and nothing else. -/
structure IdentifiesOnly (x₀ x₁ : X') : Prop where
  ne : x₀ ≠ x₁
  map_eq : ν x₀ = ν x₁
  eq_or {a b : X'} (h : ν a = ν b) : a = b ∨ a = x₀ ∧ b = x₁ ∨ a = x₁ ∧ b = x₀

/-- The complement of a closed point. -/
def puncture (x₁ : X') (h : IsClosed ({x₁} : Set X')) : X'.Opens := ⟨{x₁}ᶜ, h.isOpen_compl⟩

section Node

variable {ν} {x₀ x₁ : X'} (h : IdentifiesOnly ν x₀ x₁) (hc : IsClosed ({x₁} : Set X'))
include h

omit [AlgebraicGeometry.IsIntegral X] in
/-- The normalization of a curve with one double point, with one of the two points above it removed,
is a homeomorphism. -/
theorem isHomeomorph_puncture [IsFinite ν] [Surjective ν] [IsLocallyNoetherian X']
    (hX : IsCurveLike X') : IsHomeomorph ((puncture x₁ hc).ι ≫ ν) := by
  let f := (puncture x₁ hc).ι ≫ ν
  have hι : Set.range (puncture x₁ hc).ι = {x₁}ᶜ := (puncture x₁ hc).range_ι
  have hinj : Function.Injective f := fun a b hab ↦ by
    have ha : (puncture x₁ hc).ι a ≠ x₁ := hι.le ⟨a, rfl⟩
    have hb : (puncture x₁ hc).ι b ≠ x₁ := hι.le ⟨b, rfl⟩
    rcases h.eq_or (a := (puncture x₁ hc).ι a) (b := (puncture x₁ hc).ι b) hab with h1 | h1 | h1
    · exact (puncture x₁ hc).ι.injective h1
    · exact (hb h1.2).elim
    · exact (ha h1.1).elim
  have hsurj : Function.Surjective f := fun y ↦ by
    obtain ⟨a, rfl⟩ := ν.surjective y
    by_cases ha : a = x₁
    · obtain ⟨b, hb⟩ := hι.ge h.ne
      exact ⟨b, by rw [ha, ← h.map_eq, ← hb]; rfl⟩
    · obtain ⟨b, rfl⟩ := hι.ge ha
      exact ⟨b, rfl⟩
  refine ⟨f.continuous, fun U hU ↦ ?_, hinj, hsurj⟩
  let V := (puncture x₁ hc).ι '' U
  have hV : IsOpen V := (puncture x₁ hc).ι.isOpenEmbedding.isOpenMap U hU
  have himg : f '' U = ν '' V := by
    rw [← Set.image_comp]
    rfl
  have hq : Topology.IsQuotientMap ν :=
    ν.isClosedMap.isQuotientMap ν.continuous ν.surjective
  change IsOpen (f '' U)
  rw [himg, ← hq.isOpen_preimage]
  have hsub : ν ⁻¹' (ν '' V) ⊆ V ∪ {x₁} := by
    rintro x ⟨v, hv, hx⟩
    rcases h.eq_or hx with rfl | h1 | h1
    · exact .inl hv
    · exact .inr h1.2
    · obtain ⟨w, -, hw⟩ := hv
      exact (hι.le ⟨w, rfl⟩ (hw.trans h1.1)).elim
  by_cases h1 : x₁ ∈ ν ⁻¹' (ν '' V)
  · have hne : V.Nonempty := by
      obtain ⟨v, hv, -⟩ := h1
      exact ⟨v, hv⟩
    rw [Set.Subset.antisymm hsub (Set.union_subset (Set.subset_preimage_image _ _)
      (Set.singleton_subset_iff.2 h1))]
    exact isOpen_union_singleton hX hV hne x₁
  · have : ν ⁻¹' (ν '' V) = V := by
      refine Set.Subset.antisymm (fun x hx => (hsub hx).resolve_right ?_)
        (Set.subset_preimage_image _ _)
      rintro rfl
      exact h1 hx
    rwa [this]

omit [AlgebraicGeometry.IsIntegral X] in
/-- The base change of the punctured normalization along the normalization is not closed. -/
theorem not_isClosedMap_puncture [IsSeparated ν] :
    ¬ IsClosedMap (pullback.snd ((puncture x₁ hc).ι ≫ ν) ν) := by
  refine not_isClosedMap_snd (puncture x₁ hc).ι ν fun h1 ↦ ?_
  have hι : Set.range (puncture x₁ hc).ι = {x₁}ᶜ := (puncture x₁ hc).range_ι
  have h2 : IsClopen (Set.range (puncture x₁ hc).ι) :=
    ⟨h1, (puncture x₁ hc).ι.isOpenEmbedding.isOpen_range⟩
  have h3 := h2.eq_univ ⟨x₀, hι.ge h.ne⟩
  exact hι.le (h3.ge (Set.mem_univ x₁)) rfl

end Node

section Cusp

/-- A finite birational injective morphism of curves over an algebraically closed field is
universally injective. -/
theorem universallyInjective_of_injective {k : Type u} [Field k] [IsAlgClosed k]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [IsFinite ν] [LocallyOfFiniteType ν]
    (hν : IsBirationalHom ν) (hX : IsCurveLike X) (hinj : Function.Injective ν) :
    UniversallyInjective ν := by
  refine ((tfae_universallyInjective ν).out 1 3).2 (And.intro hinj fun x ↦ ?_)
  have key : Function.Bijective (ν.residueFieldMap x).hom := by
    refine ⟨(ν.residueFieldMap x).hom.injective, ?_⟩
    rcases hX (ν x) with h | h
    · have hx : x = genericPoint X' := hinj (h.trans hν.map_genericPoint.symm)
      subst hx
      have := hν.isIso_stalkMap
      intro b
      obtain ⟨b, rfl⟩ := X'.residue_surjective _ b
      obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso
        (ν.stalkMap (genericPoint X'))).2 b
      exact ⟨X.residue _ a, congr($(Scheme.residue_residueFieldMap ν _) a)⟩
    · have hx := isClosed_singleton ν h
      have h1 : (residueFieldIsoBase (ν ≫ p) x hx).inv =
          (residueFieldIsoBase p (ν x) h).inv ≫ ν.residueFieldMap x := by
        apply Spec.map_injective
        rw [Spec.map_comp, SpecMap_residueFieldIsoBase_inv, SpecMap_residueFieldIsoBase_inv]
        simp
      have h2 : ν.residueFieldMap x = (residueFieldIsoBase p (ν x) h).hom ≫
          (residueFieldIsoBase (ν ≫ p) x hx).inv := by
        rw [h1, Iso.hom_inv_id_assoc]
      rw [h2]
      exact (ConcreteCategory.bijective_of_isIso _).2
  let _ := (ν.residueFieldMap x).hom.toAlgebra
  exact isPurelyInseparable_iff.2 fun b ↦ by
    obtain ⟨a, rfl⟩ := key.2 b
    exact ⟨isIntegral_algebraMap (x := a), fun _ ↦ ⟨a, rfl⟩⟩

/-- An integral, universally injective and surjective morphism is a universal homeomorphism. -/
theorem isHomeomorph_of_isPullback {X' X Y' Y : Scheme.{u}} {ν : X' ⟶ X} [IsIntegralHom ν]
    [UniversallyInjective ν] [Surjective ν] {a : Y' ⟶ X'} {b : Y ⟶ X} {f : Y' ⟶ Y}
    (H : IsPullback a f ν b) : IsHomeomorph f := by
  have h₁ : IsIntegralHom f := MorphismProperty.of_isPullback H ‹_›
  have h₂ : UniversallyInjective f := MorphismProperty.of_isPullback H ‹_›
  have h₃ : Surjective f := MorphismProperty.of_isPullback H ‹_›
  exact isHomeomorph_iff_continuous_isClosedMap_bijective.2
    ⟨f.continuous, f.isClosedMap, f.injective, f.surjective⟩

end Cusp

/-- A finite birational morphism is surjective. -/
theorem surjective_of_isBirationalHom [IsFinite ν] (hν : IsBirationalHom ν) : Surjective ν :=
  ⟨fun x ↦ ν.isClosedMap.isClosed_range.closure_subset_iff.2 (Set.singleton_subset_iff.2
    ⟨_, hν.map_genericPoint⟩) (specializes_iff_mem_closure.1 (genericPoint_specializes x))⟩

section Normalization

variable {k : Type u} [Field k] (X : Scheme.{u}) [AlgebraicGeometry.IsIntegral X]
  (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] (hX : IsCurveLike X)
include p hX

/-- Oqhr-Gt66es-35209 (9:46:49) [ex] **The normalization of a cuspidal curve is integral, radicial
and surjective, hence a universal homeomorphism.** The curve `X` is integral, locally of finite type
over an algebraically closed field, and cuspidal means that its normalization is injective. -/
@[buffalo "Oqhr-Gt66es-35209"]
theorem ex_35209_curve [IsAlgClosed k] (hinj : Function.Injective (normalizationHom X)) :
    IsIntegralHom (normalizationHom X) ∧ UniversallyInjective (normalizationHom X) ∧
      Surjective (normalizationHom X) ∧
      ∀ {Y' Y : Scheme.{u}} {a : Y' ⟶ (genericInclusion X).normalization} {b : Y ⟶ X} {f : Y' ⟶ Y},
        IsPullback a f (normalizationHom X) b → IsHomeomorph f := by
  have h1 := isFinite_normalizationHom X p
  have h2 := isBirationalHom_normalizationHom X
  have h3 := universallyInjective_of_injective (normalizationHom X) p h2 hX hinj
  have h4 := surjective_of_isBirationalHom (normalizationHom X) h2
  exact ⟨inferInstance, h3, h4, isHomeomorph_of_isPullback⟩

/-- Oqhr-Gt66es-35272 (9:47:52) [disc] **The normalization of a curve with one double point, minus
one of the two points above it, is a homeomorphism onto the curve but not a universal homeomorphism,
as the base change to the normalization shows**: this base change is not closed. The curve `X` is
integral, locally of finite type over a field; its normalization identifies the two points `x₀` and
`x₁`, and nothing else. -/
@[buffalo "Oqhr-Gt66es-35272"]
theorem disc_35272_curve {x₀ x₁ : (genericInclusion X).normalization}
    (h : IdentifiesOnly (normalizationHom X) x₀ x₁) :
    ∃ hc : IsClosed ({x₁} : Set (genericInclusion X).normalization),
      IsHomeomorph ((puncture x₁ hc).ι ≫ normalizationHom X) ∧
      ¬ IsClosedMap (pullback.snd ((puncture x₁ hc).ι ≫ normalizationHom X)
        (normalizationHom X)) := by
  have h1 := isFinite_normalizationHom X p
  have h2 := isBirationalHom_normalizationHom X
  have h4 := surjective_of_isBirationalHom (normalizationHom X) h2
  have h5 := isCurveLike (normalizationHom X) h2 hX
  have h6 : LocallyOfFiniteType (normalizationHom X ≫ p) := inferInstance
  have h7 : IsLocallyNoetherian (genericInclusion X).normalization :=
    LocallyOfFiniteType.isLocallyNoetherian (normalizationHom X ≫ p)
  have hc : IsClosed ({x₁} : Set (genericInclusion X).normalization) :=
    (h5 x₁).resolve_left fun h8 ↦ h.ne (eq_of_specializes (normalizationHom X)
      (h8 ▸ genericPoint_specializes x₀) h.map_eq.symm).symm
  exact ⟨hc, isHomeomorph_puncture h hc h5, not_isClosedMap_puncture h hc⟩

end Normalization

/-- For the model nodal curve, the base change of the punctured normalization along the
normalization is not closed. -/
theorem not_isClosedMap_puncturedNode (k : Type u) [Field k] :
    ¬ IsClosedMap (pullback.snd (puncturedNode k) (nodeNormalization k)) := by
  refine not_isClosedMap_snd (punctureInclusion k) (nodeNormalization k) fun h ↦ ?_
  have hc : IsClopen (Set.range (punctureInclusion k)) :=
    ⟨h, (punctureInclusion k).isOpenEmbedding.isOpen_range⟩
  have : PreconnectedSpace (Spec (.of k[X])) :=
    inferInstanceAs (PreconnectedSpace (PrimeSpectrum k[X]))
  have hu := hc.eq_univ ⟨_, (mem_range_punctureInclusion k).2 (linePoint_zero_ne_one k)⟩
  exact (mem_range_punctureInclusion k).1 (hu ▸ Set.mem_univ (linePoint k 1)) rfl

end Buffalo.AG.Part07
