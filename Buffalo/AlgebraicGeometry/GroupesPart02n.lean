/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart02m
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 02: morphisms to an étale scheme, and Galois descent

`k` is a field, `Ω` a separable closure of `k`, `π = Gal(Ω/k)`. Entries `3ULFIl_2Wis-2911`, `-3449`,
`-4508`, `-6815` of `docs/buffalo-groupes/index.tex`.

## Main results

* `EtalePi.hom_ext_of_cover`: morphisms to an étale scheme can be compared on points.
* `EtalePi.point_extension_bijective`: `X(Ω) = X(k')` for `X` étale and `k'` an extension of `Ω`.
* `EtalePi.etale_iff_constant`: `X` is étale iff `X_{k'}` is a sum of copies of `Spec k'`.
* `EtalePi.exists_hom_of_invariant`, `exists_hom_of_equivariant_baseChange`: Galois descent of
  morphisms to an étale scheme.
* `EtalePi.exists_galois_extension`: Galois extensions and quotients of `π`.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part02.EtalePi

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace MonoidalCategory
  CartesianMonoidalCategory

universe u

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]

/-! ## Morphisms to an étale scheme -/

/-- Two morphisms to an étale `k`-scheme are equal if every point is the image of a morphism on
which they agree: the locus where they agree is open. -/
theorem hom_ext_of_cover {Z T : Over (Spec (.of k))} [Etale T.hom] (u v : Z ⟶ T)
    (h : ∀ z : Z.left, ∃ (W : Scheme.{u}) (i : W ⟶ Z.left) (w : W), i w = z ∧
      i ≫ u.left = i ≫ v.left) : u = v := by
  let d := pullback.diagonal T.hom
  have hw : u.left ≫ T.hom = v.left ≫ T.hom := by rw [Over.w, Over.w]
  let w : Z.left ⟶ pullback T.hom T.hom := pullback.lift u.left v.left hw
  have hr : Set.range w ⊆ Set.range d := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨W, i, x, rfl, hi⟩ := h z
    have h1 : i ≫ w = (i ≫ u.left) ≫ d := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.diagonal_fst,
          Category.comp_id]
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.diagonal_snd,
          Category.comp_id, hi]
    exact ⟨(i ≫ u.left) x, congr($h1.symm x)⟩
  have hf : IsOpenImmersion.lift d w hr ≫ d = w := IsOpenImmersion.lift_fac _ _ _
  ext : 1
  have h1 : IsOpenImmersion.lift d w hr = u.left := by
    have := congr($hf ≫ pullback.fst _ _)
    rwa [Category.assoc, pullback.diagonal_fst, Category.comp_id, pullback.lift_fst] at this
  have h2 : IsOpenImmersion.lift d w hr = v.left := by
    have := congr($hf ≫ pullback.snd _ _)
    rwa [Category.assoc, pullback.diagonal_snd, Category.comp_id, pullback.lift_snd] at this
  exact h1.symm.trans h2

/-- A surjective morphism is an epimorphism with respect to étale `k`-schemes. -/
theorem hom_ext_of_surjective {X Z T : Over (Spec (.of k))} [Etale T.hom] (q : X ⟶ Z)
    [Surjective q.left] {u v : Z ⟶ T} (h : q ≫ u = q ≫ v) : u = v :=
  hom_ext_of_cover u v fun z ↦ by
    obtain ⟨x, hx⟩ := q.left.surjective z
    exact ⟨_, q.left, x, hx, congrArg CommaMorphism.left h⟩

/-- The point `Spec κ(z) → Z` as a `k`-morphism from the spectrum of an extension of `k`. -/
theorem exists_residue_point (Z : Over (Spec (.of k))) (z : Z.left) :
    ∃ (F : Type u) (_ : Field F) (_ : Algebra k F) (i : sp k F ⟶ Z),
      i.left (default : PrimeSpectrum F) = z := by
  obtain ⟨a, ha⟩ := Spec.map_surjective (Z.left.fromSpecResidueField z ≫ Z.hom)
  let _ : Algebra k (Z.left.residueField z) := a.hom.toAlgebra
  refine ⟨Z.left.residueField z, inferInstance, inferInstance,
    Over.homMk (Z.left.fromSpecResidueField z) ha.symm, ?_⟩
  exact (Z.left.range_fromSpecResidueField z).le ⟨_, rfl⟩

/-- Two homomorphisms from a normal extension to a field differ by an automorphism. -/
theorem exists_comp_eq [Normal k Ω] {F : Type u} [Field F] [Algebra k F] (a b : Ω →ₐ[k] F) :
    ∃ σ : Gal(Ω/k), a.comp σ.toAlgHom = b := by
  let _ : Algebra Ω F := a.toRingHom.toAlgebra
  have : IsScalarTower k Ω F := .of_algHom a
  exact ⟨Normal.algHomEquivAut k F Ω b, (Normal.algHomEquivAut k F Ω).symm_apply_apply b⟩

/-- 3ULFIl_2Wis-3449 (57:29) [prop] For `X` étale over `k`, `Ω` a separable closure of `k` and
`k'` an extension of `Ω`, `X(Ω) = X(k')`. (The action of `π` on `X(Ω)` is the instance of
`GroupesPart02k`.) -/
@[buffalo "3ULFIl_2Wis-3449"]
theorem point_extension_bijective [IsSepClosed Ω] (X : Over (Spec (.of k))) [Etale X.hom]
    {k' : Type u} [Field k'] [Algebra k k'] (i : Ω →ₐ[k] k') :
    Function.Bijective fun p : sp k Ω ⟶ X ↦ spMap i ≫ p := by
  refine ⟨fun p q h ↦ (cancel_epi (spMap i)).mp h, fun q ↦ ?_⟩
  let x := q.left (default : PrimeSpectrum k')
  let L := chartField Ω X x
  have hr : Set.range q.left ⊆ Set.range (chart Ω X x).left := by
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum k') y default, range_chart]
    rfl
  let r : sp k k' ⟶ sp k L :=
    Over.homMk (IsOpenImmersion.lift (chart Ω X x).left q.left hr) (by
      rw [← Over.w (chart Ω X x), IsOpenImmersion.lift_fac_assoc, Over.w])
  have hrq : r ≫ chart Ω X x = q := by
    ext : 1
    exact IsOpenImmersion.lift_fac _ _ _
  obtain ⟨f, hf⟩ := spMap_surjective r
  have hsep : Algebra.IsSeparable k L := by
    have h1 : Etale (sp k L).hom := by
      have h2 : Etale ((chart Ω X x).left ≫ X.hom) := inferInstance
      rwa [Over.w] at h2
    have h2 : Etale (Spec.map (CommRingCat.ofHom (algebraMap k L))) := h1
    rw [HasRingHomProperty.Spec_iff (P := @Etale)] at h2
    have h3 : Algebra.Etale k L := RingHom.etale_algebraMap.mp h2
    exact Algebra.FormallyUnramified.isSeparable k L
  have hrange : ∀ a, f a ∈ i.fieldRange := by
    intro a
    have h1 : (minpoly k a).Separable := Algebra.IsSeparable.isSeparable k a
    have h2 : ((minpoly k a).map (algebraMap k Ω)).Splits :=
      IsSepClosed.splits_codomain (minpoly k a) h1
    refine h2.mem_range_of_isRoot (i := i.toRingHom) (h1.map.ne_zero) ?_
    rw [Polynomial.map_map]
    have h3 : i.toRingHom.comp (algebraMap k Ω) = algebraMap k k' := i.comp_algebraMap
    rw [h3, Polynomial.IsRoot, Polynomial.eval_map_algebraMap, Polynomial.aeval_algHom_apply,
      minpoly.aeval, map_zero]
  let g : L →ₐ[k] Ω :=
    (AlgEquiv.ofInjectiveField i).symm.toAlgHom.comp (f.codRestrict i.range hrange)
  have hg : i.comp g = f := by
    ext a
    exact congrArg Subtype.val
      ((AlgEquiv.ofInjectiveField i).apply_symm_apply (f.codRestrict i.range hrange a))
  exact ⟨spMap g ≫ chart Ω X x, by
    change spMap i ≫ spMap g ≫ _ = q
    rw [← Category.assoc, ← spMap_comp, hg, hf, hrq]⟩

/-! ## Galois descent of morphisms -/

section Descent

variable (Ω) in
/-- The scheme `X_Ω`, considered over `k`, and its projection to `X`: an effective epimorphism of
schemes. -/
theorem effectiveEpi_fst (X : Over (Spec (.of k))) :
    EffectiveEpi (fst X (sp k Ω)).left ∧ Surjective (fst X (sp k Ω)).left := by
  let g : Spec (.of Ω) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
  have h1 : Surjective g := ⟨fun y ↦ ⟨default, Subsingleton.elim (α := PrimeSpectrum k) _ _⟩⟩
  have h2 : Flat g := by
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have h3 : Surjective (pullback.fst X.hom g) := inferInstance
  have h4 : Flat (pullback.fst X.hom g) := inferInstance
  exact ⟨(inferInstance : EffectiveEpi (pullback.fst X.hom g)), h3⟩

/-- 3ULFIl_2Wis-4508 (1:15:08) [prop] **Galois descent of morphisms to an étale scheme.** `X` is
any `k`-scheme, `T` is étale over `k`: every `k`-morphism `X_Ω → T` invariant under `π` comes from a
unique `k`-morphism `X → T`. -/
@[buffalo "3ULFIl_2Wis-4508"]
theorem exists_hom_of_invariant [Normal k Ω] {X T : Over (Spec (.of k))} [Etale T.hom]
    (f : X ⊗ sp k Ω ⟶ T) (hf : ∀ σ : Gal(Ω/k), X ◁ spMap σ.toAlgHom ≫ f = f) :
    ∃! g : X ⟶ T, fst X (sp k Ω) ≫ g = f := by
  obtain ⟨he, hs⟩ := effectiveEpi_fst Ω X
  have key : ∀ {Z : Scheme.{u}} (g₁ g₂ : Z ⟶ (X ⊗ sp k Ω).left),
      g₁ ≫ (fst X (sp k Ω)).left = g₂ ≫ (fst X (sp k Ω)).left → g₁ ≫ f.left = g₂ ≫ f.left := by
    intro Z g₁ g₂ h
    have hh : g₁ ≫ (X ⊗ sp k Ω).hom = g₂ ≫ (X ⊗ sp k Ω).hom := by
      rw [← Over.w (fst X (sp k Ω)), ← Category.assoc, h, Category.assoc]
    let Z' : Over (Spec (.of k)) := Over.mk (g₁ ≫ (X ⊗ sp k Ω).hom)
    let a : Z' ⟶ X ⊗ sp k Ω := Over.homMk g₁ rfl
    let b : Z' ⟶ X ⊗ sp k Ω := Over.homMk g₂ hh.symm
    have hab : a ≫ fst _ _ = b ≫ fst _ _ := by
      ext : 1
      exact h
    suffices a ≫ f = b ≫ f from congrArg CommaMorphism.left this
    refine hom_ext_of_cover _ _ fun z ↦ ?_
    obtain ⟨F, _, _, i, hi⟩ := exists_residue_point Z' z
    refine ⟨_, i.left, (default : PrimeSpectrum F), hi, ?_⟩
    obtain ⟨α, hα⟩ := spMap_surjective (i ≫ a ≫ snd _ _)
    obtain ⟨β, hβ⟩ := spMap_surjective (i ≫ b ≫ snd _ _)
    obtain ⟨σ, hσ⟩ := exists_comp_eq α β
    have h1 : i ≫ b = (i ≫ a) ≫ X ◁ spMap σ.toAlgHom := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, whiskerLeft_fst, Category.assoc, hab]
      · rw [Category.assoc, Category.assoc, whiskerLeft_snd, ← hβ, ← hσ, spMap_comp, hα]
        simp only [Category.assoc]
    have h2 : i ≫ a ≫ f = i ≫ b ≫ f := by
      rw [← Category.assoc i b, h1, Category.assoc, hf, Category.assoc]
    exact congrArg CommaMorphism.left h2
  let g₀ := EffectiveEpi.desc (fst X (sp k Ω)).left f.left key
  have hg₀ : (fst X (sp k Ω)).left ≫ g₀ = f.left := EffectiveEpi.fac _ _ _
  refine ⟨Over.homMk g₀ ?_, ?_, fun g hg ↦ ?_⟩
  · rw [← cancel_epi (fst X (sp k Ω)).left, ← Category.assoc, hg₀, Over.w f, Over.w]
  · ext : 1
    exact hg₀
  · refine hom_ext_of_surjective (fst X (sp k Ω)) (hg.trans ?_)
    ext : 1
    exact hg₀.symm

/-- 3ULFIl_2Wis-4508 (1:15:08) [prop] For `T` étale over `k` and any `k`-scheme `X`, the
`k`-morphisms `X → T` correspond to the `Ω`-morphisms `X_Ω → T_Ω` which commute with the action of
`π`. -/
@[buffalo "3ULFIl_2Wis-4508"]
theorem exists_hom_of_equivariant_baseChange [Normal k Ω] {X T : Over (Spec (.of k))} [Etale T.hom]
    (F : X ⊗ sp k Ω ⟶ T ⊗ sp k Ω) (h₁ : F ≫ snd _ _ = snd _ _)
    (h₂ : ∀ σ : Gal(Ω/k), X ◁ spMap σ.toAlgHom ≫ F = F ≫ T ◁ spMap σ.toAlgHom) :
    ∃! g : X ⟶ T, g ▷ sp k Ω = F := by
  obtain ⟨g, hg, hu⟩ := exists_hom_of_invariant (F ≫ fst _ _) fun σ ↦ by
    rw [← Category.assoc, h₂, Category.assoc, whiskerLeft_fst]
  refine ⟨g, ?_, fun g' hg' ↦ hu g' ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerRight_fst, hg]
    · rw [whiskerRight_snd, h₁]
  · dsimp only
    rw [← hg', whiskerRight_fst]

end Descent

/-! ## Étale means constant over a separably closed extension -/

/-- 3ULFIl_2Wis-2911 (48:31) [prop] Let `k'` be a separably closed extension of `k`. A `k`-scheme
`X` is étale iff `X_{k'}` is constant: a sum of copies of `Spec k'`. -/
@[buffalo "3ULFIl_2Wis-2911"]
theorem etale_iff_constant (k' : Type u) [Field k'] [Algebra k k'] [IsSepClosed k']
    (X : Over (Spec (.of k))) :
    Etale X.hom ↔ ∃ (I : Type u) (s : I → (Spec (.of k') ⟶
        pullback X.hom (Spec.map (CommRingCat.ofHom (algebraMap k k'))))),
      (∀ a, s a ≫ pullback.snd _ _ = 𝟙 _) ∧ Nonempty (IsColimit (Cofan.mk _ s)) := by
  let g : Spec (.of k') ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k k'))
  constructor
  · intro _
    let Y : Over (Spec (.of k')) := Over.mk (pullback.snd X.hom g)
    have hY : Etale Y.hom := (inferInstance : Etale (pullback.snd X.hom g))
    have hiso : ∀ y : Y.left, IsIso (spMap (chartField k' Y y).val).left := by
      intro y
      have h1 : Algebra.IsSeparable k' (chartField k' Y y) := inferInstance
      have h2 : Function.Bijective (chartField k' Y y).val := by
        refine ⟨(chartField k' Y y).val.injective, fun a ↦ ⟨algebraMap k' _ a, ?_⟩⟩
        exact (chartField k' Y y).val.commutes a
      have h3 : IsIso (CommRingCat.ofHom (chartField k' Y y).val.toRingHom) :=
        (inferInstance : IsIso (RingEquiv.ofBijective _ h2).toCommRingCatIso.hom)
      exact (inferInstance : IsIso (Spec.map (CommRingCat.ofHom
        (chartField k' Y y).val.toRingHom)))
    refine ⟨Y.left, fun y ↦ (spMap (chartField k' Y y).val ≫ chart k' Y y).left, fun y ↦ ?_, ?_⟩
    · have h1 := Over.w (spMap (chartField k' Y y).val ≫ chart k' Y y)
      exact h1.trans (Spec.map_id _)
    · obtain ⟨hc⟩ := nonempty_isColimit_chart (Ω := k') Y
      let e : ∀ y : Y.left, Spec (.of k') ≅ (sp k' (chartField k' Y y)).left := fun y ↦
        have := hiso y
        asIso (spMap (chartField k' Y y).val).left
      refine ⟨Cofan.IsColimit.mk _ (fun s ↦ hc.desc (Cofan.mk _ fun y ↦ (e y).inv ≫ s.inj y)) ?_ ?_⟩
      · intro s y
        have h1 : (chart k' Y y).left ≫ hc.desc (Cofan.mk _ fun y ↦ (e y).inv ≫ s.inj y) =
          (e y).inv ≫ s.inj y := hc.fac _ ⟨y⟩
        change ((e y).hom ≫ (chart k' Y y).left) ≫ _ = _
        rw [Category.assoc, h1, Iso.hom_inv_id_assoc]
      · intro s m hm
        refine hc.hom_ext fun ⟨y⟩ ↦ ?_
        rw [hc.fac]
        change (chart k' Y y).left ≫ m = (e y).inv ≫ s.inj y
        rw [Iso.eq_inv_comp, ← hm y]
        exact (Category.assoc _ _ _).symm
  · rintro ⟨I, s, hs, ⟨hc⟩⟩
    have h1 : Surjective g := ⟨fun y ↦ ⟨default, Subsingleton.elim (α := PrimeSpectrum k) _ _⟩⟩
    have h2 : Flat g := by
      rw [Flat.SpecMap_iff]
      exact RingHom.flat_algebraMap_iff.mpr inferInstance
    have h3 : Etale (pullback.snd X.hom g) := by
      let e := hc.coconePointUniqueUpToIso (coproductIsCoproduct fun _ : I ↦ Spec (.of k'))
      have := isZariskiLocalAtSource_etale.{u}
      have h4 : Etale (Sigma.desc fun _ : I ↦ 𝟙 (Spec (.of k'))) :=
        IsZariskiLocalAtSource.sigmaDesc (P := @Etale.{u}) fun _ ↦ inferInstance
      have h5 : pullback.snd X.hom g = e.hom ≫ Sigma.desc fun _ : I ↦ 𝟙 (Spec (.of k')) := by
        refine hc.hom_ext fun ⟨a⟩ ↦ ?_
        have h6 : s a ≫ e.hom = Sigma.ι (fun _ : I ↦ Spec (.of k')) a :=
          hc.comp_coconePointUniqueUpToIso_hom _ ⟨a⟩
        change s a ≫ pullback.snd X.hom g = s a ≫ e.hom ≫ _
        rw [reassoc_of% h6, Sigma.ι_comp_desc]
        exact hs a
      rw [h5]
      infer_instance
    exact MorphismProperty.of_pullback_snd_of_descendsAlong (P := @Etale)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (f := X.hom) (g := g)
      ⟨⟨h1, h2⟩, inferInstance⟩ h3

/-! ## Galois extensions -/

open IntermediateField in
/-- 3ULFIl_2Wis-6815 (1:53:35) [prop] The finite Galois extensions of `k` with group `G` correspond
to the surjective homomorphisms `π → G` with open kernel: such a homomorphism `c` is the restriction
of automorphisms to `L = Ω^{ker c}` followed by an isomorphism `Gal(L/k) ≃ G`, and `L` is the only
subextension for which this is possible. -/
@[buffalo "3ULFIl_2Wis-6815"]
theorem exists_galois_extension [IsGalois k Ω] {G : Type*} [Group G] (c : Gal(Ω/k) →* G)
    (hc : IsOpen (c.ker : Set Gal(Ω/k))) (hs : Function.Surjective c) :
    ∃! L : IntermediateField k Ω, FiniteDimensional k L ∧ ∃ _ : IsGalois k L,
      ∃ e : Gal(L/k) ≃* G, ∀ σ, e (AlgEquiv.restrictNormalHom L σ) = c σ := by
  let H : ClosedSubgroup Gal(Ω/k) := ⟨c.ker, c.ker.isClosed_of_isOpen hc⟩
  let L := fixedField c.ker
  have hL : L.fixingSubgroup = c.ker := InfiniteGalois.fixingSubgroup_fixedField H
  have h1 : FiniteDimensional k L ∧ IsGalois k L := by
    rw [← InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois]
    refine ⟨?_, ?_⟩
    · change IsOpen (L.fixingSubgroup : Set Gal(Ω/k))
      rwa [hL]
    · rw [hL]
      infer_instance
  have := h1.2
  have hk : (AlgEquiv.restrictNormalHom (F := k) (K₁ := Ω) L).ker = c.ker := by
    rw [IntermediateField.restrictNormalHom_ker, hL]
  refine ⟨L, ⟨h1.1, h1.2, ?_⟩, ?_⟩
  · let e := (QuotientGroup.liftEquiv c.ker
      (φ := AlgEquiv.restrictNormalHom (F := k) (K₁ := Ω) L)
      (AlgEquiv.restrictNormalHom_surjective Ω) hk.symm).symm.trans
      (QuotientGroup.quotientKerEquivOfSurjective c hs)
    refine ⟨e, fun σ ↦ ?_⟩
    have h2 : (QuotientGroup.liftEquiv c.ker
      (φ := AlgEquiv.restrictNormalHom (F := k) (K₁ := Ω) L)
      (AlgEquiv.restrictNormalHom_surjective Ω) hk.symm).symm
        (AlgEquiv.restrictNormalHom L σ) = (σ : Gal(Ω/k) ⧸ c.ker) := by
      rw [MulEquiv.symm_apply_eq]
      rfl
    exact (congrArg (QuotientGroup.quotientKerEquivOfSurjective c hs) h2).trans rfl
  · rintro L' ⟨_, _, e, he⟩
    have h2 : L'.fixingSubgroup = c.ker := by
      rw [← IntermediateField.restrictNormalHom_ker]
      ext σ
      rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← he, map_eq_one_iff e e.injective]
    calc L' = fixedField L'.fixingSubgroup := (InfiniteGalois.fixedField_fixingSubgroup L').symm
      _ = L := by rw [h2]

end Buffalo.Groupes.Part02.EtalePi
