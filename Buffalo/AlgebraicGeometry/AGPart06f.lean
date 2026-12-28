/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart06b
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 06: birational morphisms of schemes

A birational morphism of finite type between integral schemes, with noetherian target, is an
isomorphism over a nonempty open set; an integral birational morphism to a normal integral scheme
is an isomorphism; Zariski's main theorem in the birational form; the normalization of an integral
scheme.

## Implementation notes

A morphism `f : X' ⟶ X` of integral schemes is birational (`IsBirationalHom`) if it sends the
generic point to the generic point and induces an isomorphism of function fields.

## References

* the Buffalo lectures on algebraic geometry (1973), 25 June 1973, video `Oqhr-Gt66es`,
  1:57:03–2:03:33 (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Topology

universe u

namespace Buffalo.AG.Part06

noncomputable section

/-- A morphism of integral schemes is birational if it sends the generic point `η'` to the generic
point `η` and the homomorphism `𝒪_{X,η} → 𝒪_{X',η'}` of function fields is an isomorphism. -/
structure IsBirationalHom {X' X : Scheme.{u}} [IrreducibleSpace X'] [IrreducibleSpace X]
    (f : X' ⟶ X) : Prop where
  /-- The generic point is sent to the generic point. -/
  map_genericPoint : f (genericPoint X') = genericPoint X
  /-- The function fields are the same. -/
  isIso_stalkMap : IsIso (f.stalkMap (genericPoint X'))

/-- A constructible set of an irreducible space contains a neighbourhood of the generic point as
soon as it contains the generic point. -/
theorem exists_open_of_isConstructible {T : Type*} [TopologicalSpace T] {η : T}
    (hη : closure {η} = Set.univ) {C : Set T} (hC : IsConstructible C) :
    (η ∈ C → ∃ V : Set T, IsOpen V ∧ η ∈ V ∧ V ⊆ C) ∧
      (η ∉ C → ∃ V : Set T, IsOpen V ∧ η ∈ V ∧ V ⊆ Cᶜ) := by
  induction hC using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    refine ⟨fun h => ⟨U, hU, h, subset_rfl⟩, fun h => ⟨Set.univ, isOpen_univ, trivial, ?_⟩⟩
    intro x _ hx
    have h1 : x ∈ closure {η} := hη ▸ Set.mem_univ x
    obtain ⟨_, hy, rfl⟩ := mem_closure_iff.1 h1 U hU hx
    exact h hy
  | union s _ t _ hs ht =>
    constructor
    · rintro (h | h)
      · obtain ⟨V, hV, hη, hsub⟩ := hs.1 h
        exact ⟨V, hV, hη, hsub.trans Set.subset_union_left⟩
      · obtain ⟨V, hV, hη, hsub⟩ := ht.1 h
        exact ⟨V, hV, hη, hsub.trans Set.subset_union_right⟩
    · intro h
      obtain ⟨V, hV, hηV, hV'⟩ := hs.2 fun h1 => h (Or.inl h1)
      obtain ⟨W, hW, hηW, hW'⟩ := ht.2 fun h1 => h (Or.inr h1)
      refine ⟨V ∩ W, hV.inter hW, ⟨hηV, hηW⟩, fun x hx => ?_⟩
      rintro (h1 | h1)
      · exact hV' hx.1 h1
      · exact hW' hx.2 h1
  | compl s _ hs =>
    exact ⟨hs.2, fun h => by simpa only [compl_compl] using hs.1 (not_not.1 h)⟩

/-- If `f` is birational, the generic point `η'` is the only point above `η`. -/
theorem eq_genericPoint_of_map_eq {X' X : Scheme.{u}} [IrreducibleSpace X'] [IrreducibleSpace X]
    {f : X' ⟶ X} (hf : IsBirationalHom f) {z : X'} (hz : f z = genericPoint X) :
    z = genericPoint X' := by
  have h : genericPoint X' ⤳ z := genericPoint_specializes z
  have hiso := hf.isIso_stalkMap
  have h1 := Scheme.Hom.stalkSpecializes_stalkMap f _ _ h
  have h2 : IsIso (X.presheaf.stalkSpecializes (f.base.hom.map_specializes h)) := by
    have e : f (genericPoint X') = f z := hf.map_genericPoint.trans hz.symm
    exact (X.presheaf.stalkCongr (.of_eq e.symm)).isIso_hom
  let σ := X'.presheaf.stalkSpecializes h
  have hσ : Function.Surjective σ.hom := by
    have h3 : Function.Surjective (f.stalkMap z ≫ σ).hom := by
      rw [← h1]
      exact ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).2
    intro b
    obtain ⟨a, ha⟩ := h3 b
    exact ⟨(f.stalkMap z).hom a, ha⟩
  have h4 : Spec.map σ (IsLocalRing.closedPoint _) = IsLocalRing.closedPoint _ := by
    apply PrimeSpectrum.ext
    refine IsLocalRing.eq_maximalIdeal ?_
    have hm := IsLocalRing.maximalIdeal.isMaximal (X'.presheaf.stalk (genericPoint X'))
    change ((IsLocalRing.maximalIdeal (X'.presheaf.stalk (genericPoint X'))).comap
      σ.hom).IsMaximal
    exact Ideal.comap_isMaximal_of_surjective σ.hom hσ
  have h5 := congrArg (fun g => g (IsLocalRing.closedPoint _))
    (Scheme.SpecMap_stalkSpecializes_fromSpecStalk h)
  change X'.fromSpecStalk z (Spec.map σ (IsLocalRing.closedPoint _)) = _ at h5
  rw [h4, Scheme.fromSpecStalk_closedPoint, Scheme.fromSpecStalk_closedPoint] at h5
  exact h5

/-- Oqhr-Gt66es-7023 (1:57:03) [prop] A birational morphism `f : X' ⟶ X` of finite type between
integral schemes, `X` noetherian, is an isomorphism over a nonempty open set of `X`. -/
@[buffalo "Oqhr-Gt66es-7023"]
theorem prop_7023_scheme {X' X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X']
    [AlgebraicGeometry.IsIntegral X] [IsNoetherian X] (f : X' ⟶ X) [LocallyOfFiniteType f]
    [QuasiCompact f] (hf : IsBirationalHom f) :
    ∃ V : X.Opens, (V : Set X).Nonempty ∧ IsIso (f ∣_ V) := by
  have hiso := hf.isIso_stalkMap
  let η' := genericPoint X'
  -- a section of `f` near the generic point
  let φ : Spec (X.presheaf.stalk (f η')) ⟶ X' :=
    Spec.map (inv (f.stalkMap η')) ≫ X'.fromSpecStalk η'
  have hφ : φ ≫ f = X.fromSpecStalk (f η') ≫ 𝟙 X := by
    rw [Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Spec.map_comp_assoc,
      IsIso.hom_inv_id, Spec.map_id, Category.id_comp, Category.comp_id]
  obtain ⟨U, hxU, s, hs, hsf⟩ := spread_out_of_isGermInjective' (𝟙 X) f φ hφ
  rw [Category.comp_id] at hsf
  -- the composite `f⁻¹(U) ⟶ U ⟶ X'` is the inclusion near the generic point
  let c := (f ⁻¹ᵁ U).fromSpecStalkOfMem η' hxU
  have hc : c ≫ (f ⁻¹ᵁ U).ι = X'.fromSpecStalk η' := Scheme.Opens.fromSpecStalkOfMem_ι _ _ _
  have hcf : c ≫ (f ∣_ U) = Spec.map (f.stalkMap η') ≫ U.fromSpecStalkOfMem (f η') hxU := by
    rw [← cancel_mono U.ι, Category.assoc, Category.assoc, morphismRestrict_ι, reassoc_of% hc,
      Scheme.Opens.fromSpecStalkOfMem_ι, Scheme.SpecMap_stalkMap_fromSpecStalk]
  have hcs : c ≫ (f ∣_ U) ≫ s = c ≫ (f ⁻¹ᵁ U).ι := by
    rw [reassoc_of% hcf, ← hs, hc, ← Spec.map_comp_assoc, IsIso.inv_hom_id, Spec.map_id,
      Category.id_comp]
  let x : (f ⁻¹ᵁ U).toScheme := ⟨η', hxU⟩
  have hxne : Nonempty (f ⁻¹ᵁ U).toScheme := ⟨x⟩
  have hint : AlgebraicGeometry.IsIntegral (f ⁻¹ᵁ U).toScheme :=
    isIntegral_of_isOpenImmersion (f ⁻¹ᵁ U).ι
  obtain ⟨m, hm⟩ : ∃ m, (f ⁻¹ᵁ U).toScheme.fromSpecStalk x = m ≫ c := by
    refine ⟨Spec.map ((f ⁻¹ᵁ U).ι.stalkMap x), ?_⟩
    rw [← cancel_mono (f ⁻¹ᵁ U).ι]
    refine (Scheme.SpecMap_stalkMap_fromSpecStalk (f ⁻¹ᵁ U).ι).symm.trans ?_
    exact (congrArg (Spec.map ((f ⁻¹ᵁ U).ι.stalkMap x) ≫ ·) hc).symm.trans
      (Category.assoc _ _ _).symm
  obtain ⟨W₀, hxW, hW₀⟩ := spread_out_unique_of_isGermInjective' (x := x) (f ⁻¹ᵁ U).ι
    ((f ∣_ U) ≫ s) (by
      rw [hm, Category.assoc, Category.assoc, hcs])
  -- the image of the complement of this neighbourhood
  let W : X'.Opens := (f ⁻¹ᵁ U).ι ''ᵁ W₀
  have hWη : η' ∈ W := ⟨x, hxW, rfl⟩
  have hX' : IsNoetherian X' :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian f
      __ := QuasiCompact.compactSpace_of_compactSpace f }
  have hfp : LocallyOfFinitePresentation f :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 inferInstance
  have hWc : IsConstructible (W : Set X')ᶜ :=
    ((NoetherianSpace.isCompact (W : Set X')).isConstructible W.isOpen).compl
  have hC := f.isConstructible_image hWc
  have hηC : genericPoint X ∉ f '' (W : Set X')ᶜ := by
    rintro ⟨z, hz, hzη⟩
    exact hz (eq_genericPoint_of_map_eq hf hzη ▸ hWη)
  obtain ⟨V₀, hV₀, hηV₀, hV₀C⟩ := (exists_open_of_isConstructible
    (genericPoint_spec X) hC).2 hηC
  let V : X.Opens := ⟨V₀, hV₀⟩ ⊓ U
  have hVU : V ≤ U := inf_le_right
  have hηV : genericPoint X ∈ V := ⟨hηV₀, hf.map_genericPoint ▸ hxU⟩
  have hVW : f ⁻¹ᵁ V ≤ W := by
    intro z hz
    by_contra hzW
    exact hV₀C hz.1 ⟨z, hzW, rfl⟩
  refine ⟨V, ⟨_, hηV⟩, ?_⟩
  -- the inverse
  have hsV : (X.homOfLE hVU ≫ s) ≫ f = V.ι := by
    rw [Category.assoc, hsf, Scheme.homOfLE_ι]
  let t : V.toScheme ⟶ (f ⁻¹ᵁ V).toScheme :=
    IsOpenImmersion.lift (f ⁻¹ᵁ V).ι (X.homOfLE hVU ≫ s) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨v, rfl⟩
      change f ((X.homOfLE hVU ≫ s) v) ∈ V
      have h1 := congrArg (fun g => g v) hsV
      change f ((X.homOfLE hVU ≫ s) v) = V.ι v at h1
      rw [h1]
      exact v.property)
  have ht : t ≫ (f ⁻¹ᵁ V).ι = X.homOfLE hVU ≫ s := IsOpenImmersion.lift_fac _ _ _
  let j : (f ⁻¹ᵁ V).toScheme ⟶ W₀.toScheme :=
    IsOpenImmersion.lift (W₀.ι ≫ (f ⁻¹ᵁ U).ι) (f ⁻¹ᵁ V).ι (by
      rw [Scheme.Opens.range_ι]
      intro z hz
      obtain ⟨y, hy, hyz⟩ := hVW hz
      exact ⟨⟨y, hy⟩, hyz⟩)
  have hj : j ≫ W₀.ι ≫ (f ⁻¹ᵁ U).ι = (f ⁻¹ᵁ V).ι := IsOpenImmersion.lift_fac _ _ _
  refine ⟨t, ?_, ?_⟩
  · have h1 : (f ∣_ V) ≫ X.homOfLE hVU = j ≫ W₀.ι ≫ (f ∣_ U) := by
      rw [← cancel_mono U.ι]
      simp only [Category.assoc, Scheme.homOfLE_ι, morphismRestrict_ι]
      rw [← hj]
      simp only [Category.assoc]
    rw [← cancel_mono (f ⁻¹ᵁ V).ι, Category.assoc, ht, reassoc_of% h1, ← hW₀, hj,
      Category.id_comp]
  · rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, reassoc_of% ht, ← Category.assoc,
      hsV, Category.id_comp]

/-! ### Integral birational morphisms to normal schemes -/

/-- The rings of sections of a normal integral scheme over nonempty affine open sets are integrally
closed. -/
theorem isIntegrallyClosed_of_isNormalScheme {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    (hX : IsNormalScheme X) {U : X.Opens} (hU : IsAffineOpen U) [Nonempty U] :
    IsIntegrallyClosed Γ(X, U) := by
  refine IsIntegrallyClosed.of_localization_maximal fun p _ hp => ?_
  let q : PrimeSpectrum Γ(X, U) := ⟨p, hp.isPrime⟩
  have hq : hU.fromSpec q ∈ U := by
    rw [← SetLike.mem_coe, ← hU.range_fromSpec]
    exact ⟨q, rfl⟩
  let _ : Algebra Γ(X, U) (X.presheaf.stalk (hU.fromSpec q)) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨_, hq⟩ : U)
  have h1 : IsLocalization p.primeCompl (X.presheaf.stalk (hU.fromSpec q)) :=
    hU.isLocalization_stalk' q hq
  have h2 := (hX (hU.fromSpec q)).2
  exact IsIntegrallyClosed.of_equiv (IsLocalization.algEquiv p.primeCompl
    (X.presheaf.stalk (hU.fromSpec q)) (Localization.AtPrime p)).toRingEquiv

/-- For a normal integral scheme, an element of the function field integral over the sections on an
affine open set `U` is a section on `U`. -/
theorem exists_germ_eq_of_isIntegralElem {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
    (hX : IsNormalScheme X) {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hx : x = genericPoint X)
    (hxU : x ∈ U) (k : X.presheaf.stalk x)
    (hk : (X.presheaf.germ U x hxU).hom.IsIntegralElem k) :
    ∃ a, X.presheaf.germ U x hxU a = k := by
  subst hx
  have : Nonempty U := ⟨⟨_, hxU⟩⟩
  have h1 := isIntegrallyClosed_of_isNormalScheme hX hU
  have h2 : IsFractionRing Γ(X, U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  exact (isIntegrallyClosed_iff X.functionField).1 h1 (x := k) hk

/-- An integral birational morphism of integral schemes whose target is normal is an isomorphism. -/
theorem isIso_of_isIntegralHom {X' X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X']
    [AlgebraicGeometry.IsIntegral X] (hX : IsNormalScheme X) (f : X' ⟶ X) [IsIntegralHom f]
    (hf : IsBirationalHom f) : IsIso f := by
  have hiso := hf.isIso_stalkMap
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := .isomorphisms Scheme)
    (fun U : X.affineOpens => U.val) (iSup_affineOpens_eq_top X)).2 fun ⟨U, hU⟩ => ?_
  refine (isIso_morphismRestrict_iff_isIso_app f hU).2
    ((ConcreteCategory.isIso_iff_bijective _).2 ?_)
  by_cases hne : (U : Set X).Nonempty
  · have hηU : genericPoint X ∈ U :=
      ((genericPoint_spec X).mem_open_set_iff U.isOpen).2 (by simpa using hne)
    let x := f (genericPoint X')
    have hx : x = genericPoint X := hf.map_genericPoint
    have hxU : x ∈ U := hx ▸ hηU
    have hη' : genericPoint X' ∈ f ⁻¹ᵁ U := hxU
    have hbij : Function.Bijective (f.stalkMap (genericPoint X')).hom :=
      (ConcreteCategory.isIso_iff_bijective _).1 hiso
    have hcomm : ∀ a, f.stalkMap (genericPoint X') (X.presheaf.germ U x hxU a) =
        X'.presheaf.germ (f ⁻¹ᵁ U) _ hη' (f.app U a) := fun a =>
      Scheme.Hom.germ_stalkMap_apply f U (genericPoint X') hxU a
    constructor
    · intro a b hab
      apply germ_injective_of_isIntegral X x hxU
      apply hbij.1
      exact (hcomm a).trans ((congrArg _ hab).trans (hcomm b).symm)
    · intro b
      obtain ⟨k, hk⟩ := hbij.2 (X'.presheaf.germ (f ⁻¹ᵁ U) _ hη' b)
      obtain ⟨p, hp, hpb⟩ := f.isIntegral_app U hU b
      have hki : (X.presheaf.germ U x hxU).hom.IsIntegralElem k := by
        refine ⟨p, hp, hbij.1 ?_⟩
        have h1 : ((f.stalkMap (genericPoint X')).hom.comp (X.presheaf.germ U x hxU).hom) =
            (X'.presheaf.germ (f ⁻¹ᵁ U) _ hη').hom.comp (f.app U).hom :=
          RingHom.ext hcomm
        rw [Polynomial.hom_eval₂, h1, hk, ← Polynomial.hom_eval₂, hpb, map_zero, map_zero]
      obtain ⟨a, ha⟩ := exists_germ_eq_of_isIntegralElem hX hU hx hxU k hki
      refine ⟨a, germ_injective_of_isIntegral X' _ hη' ?_⟩
      rw [← hcomm, ha]
      exact hk
  · have h1 : U = ⊥ := by
      ext1
      exact Set.not_nonempty_iff_eq_empty.1 hne
    subst h1
    have h2 : Subsingleton Γ(X, ⊥) := inferInstance
    have h3 : Subsingleton Γ(X', f ⁻¹ᵁ ⊥) := inferInstanceAs (Subsingleton Γ(X', ⊥))
    exact ⟨fun a b _ => Subsingleton.elim a b, fun b => ⟨0, Subsingleton.elim _ _⟩⟩

/-- Oqhr-Gt66es-7150 (1:59:10) [thm] Zariski's Main Theorem: if `X` is an integral normal scheme,
every separated birational morphism of finite type `f : X' ⟶ X` with finite fibres, `X'` integral,
is an open immersion. (`X` need not be noetherian.) -/
@[buffalo "Oqhr-Gt66es-7150"]
theorem thm_7150_birational {X' X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X']
    [AlgebraicGeometry.IsIntegral X] (hX : IsNormalScheme X) (f : X' ⟶ X) [LocallyOfFiniteType f]
    [QuasiCompact f] [IsSeparated f] (hfin : ∀ x, (f ⁻¹' {x}).Finite) (hf : IsBirationalHom f) :
    IsOpenImmersion f := by
  have := LocallyQuasiFinite.of_finite_preimage_singleton f hfin
  let j := f.toNormalization
  let g := f.fromNormalization
  have hjg : j ≫ g = f := f.toNormalization_fromNormalization
  have hj : j (genericPoint X') = genericPoint f.normalization :=
    genericPoint_eq_of_isOpenImmersion j
  have h1 : IsIso (g.stalkMap (j (genericPoint X'))) := by
    have h2 := hf.isIso_stalkMap
    have h3 : IsIso ((j ≫ g).stalkMap (genericPoint X')) := by
      rw [hjg]
      exact h2
    rw [Scheme.Hom.stalkMap_comp] at h3
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ (j.stalkMap (genericPoint X')) inferInstance h3
  have hg : IsBirationalHom g := by
    refine ⟨?_, hj ▸ h1⟩
    rw [← hj, ← hf.map_genericPoint]
    exact congrArg (fun φ : X' ⟶ X => φ (genericPoint X')) hjg
  have := isIso_of_isIntegralHom hX g hg
  rw [← hjg]
  infer_instance

/-! ### The normalization of an integral scheme -/

section Normalization

variable (X : Scheme.{u}) [AlgebraicGeometry.IsIntegral X]

/-- The inclusion `Spec K(X) ⟶ X` of the generic point. -/
abbrev genericInclusion : Spec X.functionField ⟶ X := X.fromSpecStalk (genericPoint X)

end Normalization

end

end Buffalo.AG.Part06
