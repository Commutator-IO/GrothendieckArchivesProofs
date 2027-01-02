/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import Mathlib.CategoryTheory.Action.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Creates.Finite
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.KrullDimension.Zero
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 02: étale schemes over a field and Galois sets

Entries `3ULFIl_2Wis-2911` to `3ULFIl_2Wis-3836` of `docs/buffalo-groupes/index.tex`. Let `k` be a
field, `Ω` a separable closure of `k` and `π = Gal(Ω/k)`. We prove that `X ↦ X(Ω)` is an
equivalence from étale `k`-schemes (no finiteness assumed) to sets on which `π` acts with open
stabilizers.

## Main results

* `EtalePi.exists_chart`: an étale `k`-scheme is a sum of spectra of finite separable extensions.
* `EtalePi.hom_ext_points`, `EtalePi.exists_hom_of_equivariant`: for `X` étale and *any*
  `k`-scheme `Y`, morphisms `X → Y` are the equivariant maps `X(Ω) → Y(Ω)`.
* `EtalePi.exists_scheme_of_action`: every such set comes from an étale scheme.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part02.EtalePi

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u

section Spectra

variable (k : Type u) [Field k]

/-- `Spec K` as a `k`-scheme. -/
noncomputable abbrev sp (K : Type u) [Field K] [Algebra k K] : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))

variable {k}
variable {K L N : Type u} [Field K] [Algebra k K] [Field L] [Algebra k L] [Field N] [Algebra k N]

/-- The `k`-morphism `Spec L → Spec K` of a `k`-homomorphism `K → L`. -/
noncomputable def spMap (f : K →ₐ[k] L) : sp k L ⟶ sp k K :=
  Over.homMk (Spec.map (CommRingCat.ofHom f.toRingHom)) (by
    dsimp only [Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact f.comp_algebraMap)

theorem spMap_comp (f : K →ₐ[k] L) (g : L →ₐ[k] N) :
    spMap (g.comp f) = spMap g ≫ spMap f := by
  ext : 1
  change Spec.map (CommRingCat.ofHom (g.toRingHom.comp f.toRingHom)) = Spec.map _ ≫ Spec.map _
  rw [CommRingCat.ofHom_comp, Spec.map_comp]

theorem spMap_id : spMap (AlgHom.id k K) = 𝟙 (sp k K) := by
  ext : 1
  exact Spec.map_id _

theorem spMap_injective : Function.Injective (spMap : (K →ₐ[k] L) → _) := by
  intro f g h
  have h1 : CommRingCat.ofHom f.toRingHom = CommRingCat.ofHom g.toRingHom :=
    Spec.map_injective (congrArg CommaMorphism.left h)
  ext x
  exact congr($h1 x)

theorem spMap_surjective (h : sp k L ⟶ sp k K) : ∃ f : K →ₐ[k] L, spMap f = h := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective h.left
  have h1 : CommRingCat.ofHom (algebraMap k K) ≫ φ = CommRingCat.ofHom (algebraMap k L) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hφ]
    exact Over.w h
  refine ⟨{ φ.hom with commutes' := fun a ↦ congr($h1 a) }, ?_⟩
  ext : 1
  exact hφ

instance (f : K →ₐ[k] L) : Epi (spMap f).left := by
  have : Flat (Spec.map (CommRingCat.ofHom f.toRingHom)) := by
    rw [Flat.SpecMap_iff]
    let _ := f.toRingHom.toAlgebra
    exact (inferInstance : Module.Flat K L)
  have : Surjective (Spec.map (CommRingCat.ofHom f.toRingHom)) :=
    ⟨fun x ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective (Spec.map (CommRingCat.ofHom f.toRingHom))

instance (f : K →ₐ[k] L) : Epi (spMap f) := Over.epi_of_epi_left _

end Spectra

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]

/-- `Gal(Ω/k)` acts on the points of a `k`-scheme with values in `Ω`. -/
noncomputable instance {Y : Over (Spec (.of k))} : MulAction Gal(Ω/k) (sp k Ω ⟶ Y) where
  smul σ p := spMap σ.toAlgHom ≫ p
  one_smul p := by
    change spMap (AlgHom.id k Ω) ≫ p = p
    rw [spMap_id, Category.id_comp]
  mul_smul σ τ p := by
    change spMap (σ.toAlgHom.comp τ.toAlgHom) ≫ p = _ ≫ _ ≫ p
    rw [spMap_comp, Category.assoc]

theorem smul_def {Y : Over (Spec (.of k))} (σ : Gal(Ω/k)) (p : sp k Ω ⟶ Y) :
    σ • p = spMap σ.toAlgHom ≫ p := rfl

theorem smul_comp {Y Z : Over (Spec (.of k))} (σ : Gal(Ω/k)) (p : sp k Ω ⟶ Y) (f : Y ⟶ Z) :
    (σ • p) ≫ f = σ • (p ≫ f) := Category.assoc _ _ _

/-- Galois descent for points: if a `K`-point with values in `Ω` is fixed by the automorphisms of
`Ω` over the image of `K`, it is defined over `K`. -/
theorem exists_desc [IsGalois k Ω] {K : Type u} [Field K] [Algebra k K] (i : K →ₐ[k] Ω)
    {Y : Over (Spec (.of k))} (p : sp k Ω ⟶ Y)
    (h : ∀ σ : Gal(Ω/k), (∀ x, σ (i x) = i x) → σ • p = p) :
    ∃ q : sp k K ⟶ Y, spMap i ≫ q = p := by
  obtain ⟨y, φ, hφ⟩ : ∃ (y : Y.left) (φ : Y.left.residueField y ⟶ .of Ω),
      Spec.map φ ≫ Y.left.fromSpecResidueField y = p.left :=
    ⟨_, _, (Scheme.SpecToEquivOfField Ω Y.left).left_inv p.left⟩
  have hfix : ∀ a, φ.hom a ∈ i.fieldRange := by
    intro a
    rw [← InfiniteGalois.fixedField_fixingSubgroup i.fieldRange,
      IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have h1 := congrArg CommaMorphism.left
      (h σ fun x ↦ (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _ ⟨x, rfl⟩)
    have h2 : Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) ≫ p.left = p.left := h1
    rw [← hφ, ← Category.assoc, cancel_mono, ← Spec.map_comp] at h2
    exact congr($(Spec.map_injective h2) a)
  let e := AlgEquiv.ofInjectiveField i
  let ψ : Y.left.residueField y →+* K :=
    e.symm.toRingEquiv.toRingHom.comp (φ.hom.codRestrict i.fieldRange hfix)
  have hψ : CommRingCat.ofHom ψ ≫ CommRingCat.ofHom i.toRingHom = φ := by
    ext a
    exact congrArg Subtype.val (e.apply_symm_apply ⟨φ.hom a, hfix a⟩)
  have hl : (spMap i).left ≫ Spec.map (CommRingCat.ofHom ψ) ≫ Y.left.fromSpecResidueField y =
      p.left := by
    rw [← hφ, ← hψ, Spec.map_comp, Category.assoc]
    rfl
  refine ⟨Over.homMk (Spec.map (CommRingCat.ofHom ψ) ≫ Y.left.fromSpecResidueField y) ?_, ?_⟩
  · have : Epi (spMap i).left := inferInstance
    rw [← cancel_epi (spMap i).left, ← Category.assoc, hl, Over.w p, Over.w (spMap i)]
  · ext : 1
    exact hl

/-- An étale algebra over `k` with only one prime ideal is a finite subextension of `Ω`. -/
theorem exists_algEquiv_intermediateField [IsSepClosed Ω] (A : Type u) [CommRing A] [Algebra k A]
    [Algebra.Etale k A] [Nontrivial A] [Subsingleton (PrimeSpectrum A)] :
    ∃ L : IntermediateField k Ω, FiniteDimensional k L ∧ Nonempty (A ≃ₐ[k] L) := by
  have : IsReduced A := Algebra.FormallyUnramified.isReduced_of_field k A
  have : Module.Finite k A := Algebra.FormallyUnramified.finite_of_free k A
  let _ : Field A := (PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mp ‹_›).toField
  have : Algebra.IsSeparable k A := Algebra.FormallyUnramified.isSeparable k A
  let i : A →ₐ[k] Ω := IsSepClosed.lift
  let e := AlgEquiv.ofInjectiveField i
  exact ⟨i.fieldRange, Module.Finite.equiv e.toLinearEquiv, ⟨e⟩⟩

theorem discreteTopology_of_etale (X : Over (Spec (.of k))) [Etale X.hom] :
    IsLocallyArtinian X.left ∧ IsReduced X.left := by
  have key : ∀ U : X.left.Opens, IsAffineOpen U → IsArtinianRing Γ(X.left, U) ∧
      _root_.IsReduced Γ(X.left, U) := by
    intro U hU
    obtain ⟨a, ha⟩ := Spec.map_surjective (hU.fromSpec ≫ X.hom)
    have h1 : Etale (Spec.map a) := ha ▸ inferInstance
    rw [HasRingHomProperty.Spec_iff (P := @Etale)] at h1
    algebraize [a.hom]
    have : Module.Finite k Γ(X.left, U) := Algebra.FormallyUnramified.finite_of_free k _
    exact ⟨isArtinian_of_tower k inferInstance,
      Algebra.FormallyUnramified.isReduced_of_field k _⟩
  refine ⟨⟨fun U ↦ (key U U.property).1⟩, ?_⟩
  refine @isReduced_of_isReduced_stalk _ fun x ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have := (key U hU).2
  let _ := X.left.presheaf.algebra_section_stalk (⟨x, hxU⟩ : U)
  have := hU.isLocalization_stalk ⟨x, hxU⟩
  exact isReduced_localizationPreserves (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl _ ‹_›

/-- **An étale `k`-scheme is a sum of spectra of finite separable extensions of `k`**: every point
is the image of an open immersion `Spec L → X`, with `L` a finite subextension of `Ω`. -/
theorem exists_chart [IsSepClosed Ω] (X : Over (Spec (.of k))) [Etale X.hom] (x : X.left) :
    ∃ (L : IntermediateField k Ω) (_ : FiniteDimensional k L) (j : sp k L ⟶ X),
      IsOpenImmersion j.left ∧ Set.range j.left = {x} := by
  have := (discreteTopology_of_etale X).1
  have := (discreteTopology_of_etale X).2
  let U : X.left.Opens := ⟨{x}, isOpen_discrete _⟩
  have : Subsingleton U := inferInstanceAs (Subsingleton ({x} : Set X.left))
  have hU : IsAffineOpen U := inferInstanceAs (IsAffine U.toScheme)
  obtain ⟨a, ha⟩ := Spec.map_surjective (hU.fromSpec ≫ X.hom)
  have h1 : Etale (Spec.map a) := ha ▸ inferInstance
  rw [HasRingHomProperty.Spec_iff (P := @Etale)] at h1
  algebraize [a.hom]
  have hr : Set.range hU.fromSpec = {x} := hU.range_fromSpec
  have hsub : Subsingleton (Spec Γ(X.left, U)) := by
    refine ⟨fun y z ↦ hU.fromSpec.isOpenEmbedding.injective ?_⟩
    have hy : hU.fromSpec y ∈ ({x} : Set X.left) := hr ▸ ⟨y, rfl⟩
    have hz : hU.fromSpec z ∈ ({x} : Set X.left) := hr ▸ ⟨z, rfl⟩
    exact hy.trans hz.symm
  have : Subsingleton (PrimeSpectrum Γ(X.left, U)) := hsub
  have : Nontrivial Γ(X.left, U) := by
    obtain ⟨y, -⟩ : x ∈ Set.range hU.fromSpec := hr ▸ rfl
    exact PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨y⟩
  obtain ⟨L, hL, ⟨e⟩⟩ := exists_algEquiv_intermediateField (k := k) (Ω := Ω) Γ(X.left, U)
  have hiso : IsIso (CommRingCat.ofHom e.toRingEquiv.toRingHom) :=
    (inferInstance : IsIso e.toRingEquiv.toCommRingCatIso.hom)
  refine ⟨L, hL, Over.homMk (Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫ hU.fromSpec)
    ?_, ?_, ?_⟩
  · rw [Category.assoc, ← ha, ← Spec.map_comp]
    dsimp only [Over.mk_hom]
    congr 1
    ext r
    exact congrArg Subtype.val (e.commutes r)
  · exact (inferInstance : IsOpenImmersion
      (Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫ hU.fromSpec))
  · change Set.range (Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom) ≫ hU.fromSpec) = _
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      (Scheme.Hom.surjective (Spec.map _)).range_eq, Set.image_univ, hr]

/-- Étaleness is local on the source. -/
theorem isZariskiLocalAtSource_etale : IsZariskiLocalAtSource @Etale.{u} :=
  HasRingHomProperty.instIsZariskiLocalAtSource

section Points

variable [IsSepClosed Ω]

/-- The field of the chart at `x`. -/
noncomputable def chartField (Ω : Type u) [Field Ω] [Algebra k Ω] [IsSepClosed Ω]
    (X : Over (Spec (.of k))) [Etale X.hom] (x : X.left) : IntermediateField k Ω :=
  (exists_chart (Ω := Ω) X x).choose

instance (X : Over (Spec (.of k))) [Etale X.hom] (x : X.left) :
    FiniteDimensional k (chartField Ω X x) := (exists_chart X x).choose_spec.choose

/-- The chart `Spec L → X` at `x`. -/
noncomputable def chart (Ω : Type u) [Field Ω] [Algebra k Ω] [IsSepClosed Ω]
    (X : Over (Spec (.of k))) [Etale X.hom] (x : X.left) : sp k (chartField Ω X x) ⟶ X :=
  (exists_chart X x).choose_spec.choose_spec.choose

instance (X : Over (Spec (.of k))) [Etale X.hom] (x : X.left) :
    IsOpenImmersion (chart Ω X x).left := (exists_chart X x).choose_spec.choose_spec.choose_spec.1

theorem range_chart (X : Over (Spec (.of k))) [Etale X.hom] (x : X.left) :
    Set.range (chart Ω X x).left = {x} := (exists_chart X x).choose_spec.choose_spec.choose_spec.2

/-- The charts make `X` a sum. -/
theorem nonempty_isColimit_chart (X : Over (Spec (.of k))) [Etale X.hom] :
    Nonempty (IsColimit (Cofan.mk X.left fun x ↦ (chart Ω X x).left)) := by
  refine nonempty_isColimit_cofanMk_of _ ?_ ?_
  · rw [eq_top_iff]
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, show x ∈ Set.range (chart Ω X x).left by
      rw [range_chart]; rfl⟩
  · intro x y hxy
    rw [Function.onFun, disjoint_iff]
    ext z
    refine ⟨fun hz ↦ hxy ?_, fun hz ↦ hz.elim⟩
    have h1 : z ∈ Set.range (chart Ω X x).left := hz.1
    have h2 : z ∈ Set.range (chart Ω X y).left := hz.2
    rw [range_chart] at h1 h2
    exact h1.symm.trans h2

variable [IsGalois k Ω]

omit [IsSepClosed Ω] in
/-- A point of `X` with values in `Ω` lying in an open subscheme `Spec L` is the canonical one, up
to `π`. -/
theorem exists_eq_smul {X : Over (Spec (.of k))} {L : IntermediateField k Ω} (j : sp k L ⟶ X)
    [IsOpenImmersion j.left] (p : sp k Ω ⟶ X)
    (h : p.left (default : PrimeSpectrum Ω) ∈ Set.range j.left) :
    ∃ σ : Gal(Ω/k), p = σ • (spMap L.val ≫ j) := by
  have hr : Set.range p.left ⊆ Set.range j.left := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim (α := PrimeSpectrum Ω) y default]
  let q : sp k Ω ⟶ sp k L :=
    Over.homMk (IsOpenImmersion.lift j.left p.left hr) (by
      rw [← Over.w j, IsOpenImmersion.lift_fac_assoc, Over.w])
  have hq : q ≫ j = p := by
    ext : 1
    exact IsOpenImmersion.lift_fac _ _ _
  obtain ⟨f, hf⟩ := spMap_surjective q
  let g : Ω →ₐ[k] Ω := f.liftNormal Ω
  let σ : Gal(Ω/k) := AlgEquiv.ofBijective g (AlgHom.normal_bijective k Ω Ω _)
  refine ⟨σ, ?_⟩
  rw [← hq, ← hf, smul_def, ← Category.assoc, ← spMap_comp]
  congr 2
  ext a
  exact (f.liftNormal_commutes Ω a).symm

/-- Every point of `X` with values in `Ω` comes from the geometric point of a chart, up to `π`. -/
theorem exists_eq_chart (X : Over (Spec (.of k))) [Etale X.hom] (p : sp k Ω ⟶ X) :
    ∃ (x : X.left) (σ : Gal(Ω/k)), p = σ • (spMap (chartField Ω X x).val ≫ chart Ω X x) := by
  obtain ⟨σ, h⟩ := exists_eq_smul (chart Ω X (p.left (default : PrimeSpectrum Ω))) p
    (by rw [range_chart]; rfl)
  exact ⟨_, σ, h⟩

omit [IsGalois k Ω] in
/-- **Morphisms from an étale `k`-scheme are determined by the geometric points.** -/
theorem hom_ext_points {X : Over (Spec (.of k))} [Etale X.hom] {Y : Over (Spec (.of k))}
    {f g : X ⟶ Y} (h : ∀ p : sp k Ω ⟶ X, p ≫ f = p ≫ g) : f = g := by
  obtain ⟨hc⟩ := nonempty_isColimit_chart (Ω := Ω) X
  ext : 1
  refine hc.hom_ext fun ⟨x⟩ ↦ ?_
  have h1 := h (spMap (chartField Ω X x).val ≫ chart Ω X x)
  rw [Category.assoc, Category.assoc, cancel_epi] at h1
  exact congrArg CommaMorphism.left h1

/-- **Morphisms from an étale `k`-scheme `X` to any `k`-scheme `Y` are the equivariant maps**
`X(Ω) → Y(Ω)`. -/
theorem exists_hom_of_equivariant {X : Over (Spec (.of k))} [Etale X.hom] {Y : Over (Spec (.of k))}
    (φ : (sp k Ω ⟶ X) → (sp k Ω ⟶ Y))
    (hφ : ∀ (σ : Gal(Ω/k)) p, φ (σ • p) = σ • φ p) :
    ∃ f : X ⟶ Y, ∀ p, p ≫ f = φ p := by
  obtain ⟨hc⟩ := nonempty_isColimit_chart (Ω := Ω) X
  have hq : ∀ x, ∃ q : sp k (chartField Ω X x) ⟶ Y, spMap (chartField Ω X x).val ≫ q =
      φ (spMap (chartField Ω X x).val ≫ chart Ω X x) := by
    refine fun x ↦ exists_desc _ _ fun σ hσ ↦ ?_
    rw [← hφ, smul_def, ← Category.assoc, ← spMap_comp]
    congr 3
    ext a
    exact hσ a
  choose q hq using hq
  let g : X.left ⟶ Y.left := hc.desc (Cofan.mk Y.left fun x ↦ (q x).left)
  have hg : ∀ x, (chart Ω X x).left ≫ g = (q x).left := fun x ↦ hc.fac _ ⟨x⟩
  let f : X ⟶ Y := Over.homMk g (by
    refine hc.hom_ext fun ⟨x⟩ ↦ ?_
    change (chart Ω X x).left ≫ g ≫ Y.hom = (chart Ω X x).left ≫ X.hom
    rw [← Category.assoc, hg, Over.w, Over.w])
  refine ⟨f, fun p ↦ ?_⟩
  obtain ⟨x, σ, rfl⟩ := exists_eq_chart X p
  have : chart Ω X x ≫ f = q x := by
    ext : 1
    exact hg x
  rw [smul_comp, hφ, ← hq, Category.assoc, this]

omit [IsSepClosed Ω] [IsGalois k Ω] in
theorem smul_val_comp {X : Over (Spec (.of k))} {L : IntermediateField k Ω} (j : sp k L ⟶ X)
    {σ : Gal(Ω/k)} (hσ : σ ∈ L.fixingSubgroup) : σ • (spMap L.val ≫ j) = spMap L.val ≫ j := by
  rw [smul_def, ← Category.assoc, ← spMap_comp]
  congr 2
  ext a
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ a a.property

omit [IsSepClosed Ω] [IsGalois k Ω] in
theorem stabilizer_val_comp {X : Over (Spec (.of k))} {L : IntermediateField k Ω} (j : sp k L ⟶ X)
    [Mono j] : MulAction.stabilizer Gal(Ω/k) (spMap L.val ≫ j) = L.fixingSubgroup := by
  ext σ
  rw [MulAction.mem_stabilizer_iff]
  refine ⟨fun h ↦ ?_, smul_val_comp j⟩
  rw [smul_def, ← Category.assoc, cancel_mono, ← spMap_comp] at h
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact fun a ha ↦ congr($(spMap_injective h) ⟨a, ha⟩)

/-- The stabilizers of the geometric points of an étale `k`-scheme are open. -/
theorem isOpen_stabilizer (X : Over (Spec (.of k))) [Etale X.hom] (p : sp k Ω ⟶ X) :
    IsOpen (MulAction.stabilizer Gal(Ω/k) p : Set Gal(Ω/k)) := by
  obtain ⟨x, τ, rfl⟩ := exists_eq_chart X p
  have h1 : IsOpen ((fun σ : Gal(Ω/k) ↦ τ⁻¹ * σ * τ) ⁻¹'
      ((chartField Ω X x).fixingSubgroup : Set Gal(Ω/k))) :=
    (IntermediateField.fixingSubgroup_isOpen _).preimage (by fun_prop)
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj]
  refine Subgroup.isOpen_mono (H₁ := (chartField Ω X x).fixingSubgroup.map
    (MulAut.conj τ).toMonoidHom) (Subgroup.map_mono fun σ hσ ↦ smul_val_comp _ hσ) ?_
  convert h1 using 1
  ext σ
  refine ⟨?_, fun h ↦ ⟨_, h, ?_⟩⟩
  · rintro ⟨ρ, hρ, rfl⟩
    change τ⁻¹ * (τ * ρ * τ⁻¹) * τ ∈ (chartField Ω X x).fixingSubgroup
    rwa [show τ⁻¹ * (τ * ρ * τ⁻¹) * τ = ρ by group]
  · change τ * (τ⁻¹ * σ * τ) * τ⁻¹ = σ
    group

/-- `Spec L → Spec k` is étale for `L` finite separable over `k`. -/
instance {L : Type u} [Field L] [Algebra k L] [FiniteDimensional k L] [Algebra.IsSeparable k L] :
    Etale (sp k L).hom := by
  change Etale (Spec.map _)
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  change (algebraMap k L).Etale
  rw [RingHom.etale_algebraMap]
  have : Algebra.FormallyEtale k L := Algebra.FormallyEtale.of_isSeparable k L
  have : Algebra.FinitePresentation k L :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact { formallyEtale := ‹_›, finitePresentation := ‹_› }

omit [IsSepClosed Ω] in
/-- **Every set with an action of `π` whose stabilizers are open is `X(Ω)`** for an étale
`k`-scheme `X`. -/
theorem exists_scheme_of_action (E : Type u) [MulAction Gal(Ω/k) E]
    (hE : ∀ a : E, IsOpen (MulAction.stabilizer Gal(Ω/k) a : Set Gal(Ω/k))) :
    ∃ (X : Over (Spec (.of k))) (_ : Etale X.hom) (e : E ≃ (sp k Ω ⟶ X)),
      ∀ (σ : Gal(Ω/k)) a, e (σ • a) = σ • e a := by
  let O := MulAction.orbitRel.Quotient Gal(Ω/k) E
  let b : O → E := Quotient.out
  let L : O → IntermediateField k Ω := fun o ↦
    IntermediateField.fixedField (MulAction.stabilizer Gal(Ω/k) (b o))
  have hL : ∀ o, (L o).fixingSubgroup = MulAction.stabilizer Gal(Ω/k) (b o) := fun o ↦
    InfiniteGalois.fixingSubgroup_fixedField
      ⟨MulAction.stabilizer Gal(Ω/k) (b o), Subgroup.isClosed_of_isOpen _ (hE _)⟩
  have hfin : ∀ o, FiniteDimensional k (L o) := fun o ↦
    (InfiniteGalois.isOpen_iff_finite (L o)).mp
      (show IsOpen ((L o).fixingSubgroup : Set Gal(Ω/k)) from hL o ▸ hE _)
  have hsep : ∀ o, Algebra.IsSeparable k (L o) := fun o ↦
    Algebra.isSeparable_tower_bot_of_isSeparable k (L o) Ω
  let Z : O → Scheme.{u} := fun o ↦ (sp k (L o)).left
  let X : Over (Spec (.of k)) := Over.mk (Sigma.desc fun o ↦ (sp k (L o)).hom : ∐ Z ⟶ _)
  have := isZariskiLocalAtSource_etale.{u}
  have hX : Etale X.hom :=
    IsZariskiLocalAtSource.sigmaDesc (P := @Etale.{u}) fun o ↦
      (inferInstance : Etale (sp k (L o)).hom)
  let ι : ∀ o, sp k (L o) ⟶ X := fun o ↦ Over.homMk (Sigma.ι Z o) (Sigma.ι_comp_desc _ _)
  have hι : ∀ o, IsOpenImmersion (ι o).left := fun o ↦
    (inferInstance : IsOpenImmersion (Sigma.ι Z o))
  have hm : ∀ o, Mono (ι o) := fun o ↦ Over.mono_of_mono_left _
  let p : ∀ o, sp k Ω ⟶ X := fun o ↦ spMap (L o).val ≫ ι o
  have hst : ∀ o (σ τ : Gal(Ω/k)), σ • p o = τ • p o ↔ σ • b o = τ • b o := by
    intro o σ τ
    rw [← inv_smul_eq_iff, ← mul_smul, ← MulAction.mem_stabilizer_iff,
      stabilizer_val_comp, hL, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
  have hs : ∀ a : E, ∃ σ : Gal(Ω/k), σ • b (Quotient.mk _ a) = a := by
    intro a
    obtain ⟨g, hg⟩ : b (Quotient.mk _ a) ∈ MulAction.orbit Gal(Ω/k) a :=
      Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel Gal(Ω/k) E) a))
    exact ⟨g⁻¹, inv_smul_eq_iff.mpr hg.symm⟩
  have hb : ∀ (o : O) (σ : Gal(Ω/k)), (Quotient.mk _ (σ • b o) : O) = o := fun o σ ↦
    (Quotient.sound (s := MulAction.orbitRel Gal(Ω/k) E) ⟨σ, rfl⟩).trans (Quotient.out_eq o)
  choose s hs using hs
  let e : E → (sp k Ω ⟶ X) := fun a ↦ s a • p (Quotient.mk _ a)
  have he : ∀ (o : O) (σ : Gal(Ω/k)), e (σ • b o) = σ • p o := by
    intro o σ
    have key : ∀ (o' : O) (τ : Gal(Ω/k)), o' = o → τ • b o' = σ • b o → τ • p o' = σ • p o := by
      rintro o' τ rfl h
      exact (hst _ _ _).mpr h
    exact key _ _ (hb o σ) (hs _)
  have hbase : ∀ (o : O) (σ : Gal(Ω/k)),
      (σ • p o).left (default : PrimeSpectrum Ω) ∈ Set.range (ι o).left := fun o σ ↦
    ⟨(spMap σ.toAlgHom ≫ spMap (L o).val).left (default : PrimeSpectrum Ω), rfl⟩
  have hbij : Function.Bijective e := by
    constructor
    · intro a a' h
      obtain ⟨σ, o, rfl⟩ : ∃ σ o, σ • b o = a := ⟨s a, _, hs a⟩
      obtain ⟨τ, o', rfl⟩ : ∃ σ o, σ • b o = a' := ⟨s a', _, hs a'⟩
      rw [he, he] at h
      obtain rfl : o = o' := by
        by_contra hne
        have h1 := hbase o σ
        have h2 := hbase o' τ
        rw [← h] at h2
        have h3 := disjoint_iff.mp (disjoint_opensRange_sigmaι Z o o' hne)
        have h4 : (σ • p o).left (default : PrimeSpectrum Ω) ∈
          ((Sigma.ι Z o).opensRange ⊓ (Sigma.ι Z o').opensRange : (∐ Z).Opens) := ⟨h1, h2⟩
        rw [h3] at h4
        exact h4.elim
      exact (hst _ _ _).mp h
    · intro q
      have hq : ∃ (o : O) (y : Z o), Sigma.ι Z o y = q.left (default : PrimeSpectrum Ω) :=
        (sigmaOpenCover Z).exists_eq _
      obtain ⟨o, y, hy⟩ := hq
      obtain ⟨σ, hσ⟩ := exists_eq_smul (ι o) q ⟨y, hy⟩
      exact ⟨σ • b o, (he o σ).trans hσ.symm⟩
  refine ⟨X, hX, Equiv.ofBijective e hbij, fun σ a ↦ ?_⟩
  obtain ⟨τ, o, rfl⟩ : ∃ σ o, σ • b o = a := ⟨s a, _, hs a⟩
  change e (σ • τ • b o) = σ • e (τ • b o)
  rw [← mul_smul, he, he, mul_smul]

end Points

end Buffalo.Groupes.Part02.EtalePi
