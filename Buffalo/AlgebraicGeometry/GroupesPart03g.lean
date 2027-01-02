/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart03c
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import Mathlib.AlgebraicGeometry.PullbackCarrier
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 03: homomorphisms between groups of finite type over a field

Entries `3ULFIl_2Wis-17566` and `-17629` of `docs/buffalo-groupes/index.tex` (session of
11 July 1973).

## Main results

* `isClosed_range_hom`: the image of a homomorphism between group schemes of finite type over a
  field is closed.
* `isClosedImmersion_of_mono`: a monomorphism between group schemes of finite type over a field is a
  closed immersion.

## Implementation notes

Both statements are first proved over an algebraically closed field, by translations by rational
points, then descended. For the image: its rational points form a subgroup of the group of rational
points which contains a non-empty open subset of its closure (Chevalley), so it is closed. For
monomorphisms: by Zariski's main theorem the morphism is integral over a neighbourhood of a maximal
point of its image, hence over the translates of this neighbourhood.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  TopologicalSpace Topology

universe u

/-! ## Topology -/

/-- A subgroup which contains a non-empty open subset of its closure is closed, in a group whose
translations and inversion are continuous. -/
theorem subgroup_isClosed {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (hl : ∀ a : Γ, Continuous fun x ↦ a * x) (hr : ∀ a : Γ, Continuous fun x ↦ x * a)
    (hi : Continuous fun x : Γ ↦ x⁻¹) (S : Subgroup Γ) {W : Set Γ} (hW : IsOpen W)
    (hne : (W ∩ closure (S : Set Γ)).Nonempty) (hWS : W ∩ closure (S : Set Γ) ⊆ S) :
    IsClosed (S : Set Γ) := by
  obtain ⟨t, htW, htS⟩ := hne
  have ht : t ∈ S := hWS ⟨htW, htS⟩
  refine isClosed_of_closure_subset fun h hh ↦ ?_
  have ho : IsOpen {x : Γ | x⁻¹ * (h * t) ∈ W} := hW.preimage ((hr (h * t)).comp hi)
  obtain ⟨s, hsW, hs⟩ := mem_closure_iff.mp hh _ ho (by simpa using htW)
  have h1 : s⁻¹ * (h * t) ∈ closure (S : Set Γ) := by
    have hc : Continuous fun x ↦ s⁻¹ * (x * t) := (hl _).comp (hr _)
    exact map_mem_closure (f := fun x ↦ s⁻¹ * (x * t)) hc hh fun x hx ↦
      S.mul_mem (S.inv_mem hs) (S.mul_mem hx ht)
  have h2 : s⁻¹ * (h * t) ∈ S := hWS ⟨hsW, h1⟩
  have h3 : h = s * (s⁻¹ * (h * t)) * t⁻¹ := by group
  rw [h3]
  exact S.mul_mem (S.mul_mem hs h2) (S.inv_mem ht)

/-- A constructible set is a finite union of locally closed sets. -/
theorem constructible_pieces {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsConstructible s) :
    ∃ F : Set (Set X), F.Finite ∧ (∀ L ∈ F, IsLocallyClosed L) ∧ s = ⋃₀ F := by
  induction s, hs using BooleanSubalgebra.closure_sdiff_sup_induction with
  | isSublattice =>
    exact ⟨fun s hs t ht ↦ ⟨hs.1.union ht.1, hs.2.union ht.2⟩,
      fun s hs t ht ↦ ⟨hs.1.inter ht.1, hs.2.inter_isOpen ht.2 ht.1⟩⟩
  | bot_mem => exact ⟨isOpen_empty, .empty⟩
  | top_mem => exact ⟨isOpen_univ, .univ⟩
  | sdiff U hU V hV =>
    refine ⟨{U \ V}, Set.finite_singleton _, ?_, by simp⟩
    rintro _ rfl
    exact hU.1.isLocallyClosed.inter hV.1.isClosed_compl.isLocallyClosed
  | sup s _ t _ hs ht =>
    obtain ⟨F, hF, hF', rfl⟩ := hs
    obtain ⟨F', hG, hG', rfl⟩ := ht
    refine ⟨F ∪ F', hF.union hG, ?_, by simp [Set.sUnion_union]⟩
    rintro L (hL | hL)
    exacts [hF' L hL, hG' L hL]

/-- A non-empty finite union of locally closed sets contains a non-empty open subset of its
closure. -/
theorem exists_open_subset {X : Type*} [TopologicalSpace X] {F : Set (Set X)} (hF : F.Finite)
    (hL : ∀ L ∈ F, IsLocallyClosed L) (hne : (⋃₀ F).Nonempty) :
    ∃ O : Set X, IsOpen O ∧ (O ∩ closure (⋃₀ F)).Nonempty ∧ O ∩ closure (⋃₀ F) ⊆ ⋃₀ F := by
  induction F, hF using Set.Finite.induction_on with
  | empty => simp at hne
  | @insert L F _ hF ih =>
    rw [Set.sUnion_insert, closure_union]
    rw [Set.sUnion_insert] at hne
    have hL1 : IsLocallyClosed L := hL L (Set.mem_insert _ _)
    by_cases h : L ⊆ closure (⋃₀ F)
    · have h1 : closure L ∪ closure (⋃₀ F) = closure (⋃₀ F) :=
        Set.union_eq_right.mpr (closure_minimal h isClosed_closure)
      have h2 : (⋃₀ F).Nonempty := by
        rcases hne with ⟨x, hx | hx⟩
        · exact closure_nonempty_iff.mp ⟨x, h hx⟩
        · exact ⟨x, hx⟩
      obtain ⟨O, hO, hO1, hO2⟩ := ih (fun L hL' ↦ hL L (Set.mem_insert_of_mem _ hL')) h2
      rw [h1]
      exact ⟨O, hO, hO1, hO2.trans Set.subset_union_right⟩
    · obtain ⟨U, Z, hU, hZ, rfl⟩ := hL1
      obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp h
      refine ⟨U ∩ (closure (⋃₀ F))ᶜ, hU.inter isClosed_closure.isOpen_compl,
        ⟨x, ⟨hx.1, hx'⟩, Or.inl (subset_closure hx)⟩, ?_⟩
      rintro y ⟨⟨hy, hy'⟩, hy1 | hy1⟩
      · exact Or.inl ⟨hy, closure_minimal Set.inter_subset_right hZ hy1⟩
      · exact absurd hy1 hy'

/-- A prime ideal of a field is maximal. -/
theorem isMaximal_of_isField {R : Type*} [CommRing R] (hF : IsField R) (J : Ideal R)
    (hJ : J.IsPrime) : J.IsMaximal := by
  have := hF.nontrivial
  have hbot := Ring.isField_iff_maximal_bot.mp hF
  have h : ⊥ = J := hbot.eq_of_le hJ.ne_top bot_le
  exact h ▸ hbot

/-- A property stable under base change passes to the first projection of a fibre product. -/
theorem pullback_fst_mem (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (h : P g) : P (pullback.fst f g) :=
  P.pullback_fst f g h

/-! ## Rational points and translations -/

section Points

variable {k : Type u} [Field k]

/-- The point of the scheme `X` defined by a rational point. -/
noncomputable def pt {X : Over (Spec (.of k))} (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) : X.left :=
  x.left (IsLocalRing.closedPoint k)

theorem pt_comp {X Y : Over (Spec (.of k))} (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) (f : X ⟶ Y) :
    pt (x ≫ f) = f.left (pt x) :=
  Scheme.Hom.comp_apply x.left f.left _

variable [IsAlgClosed k] {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]

theorem pt_injective {x y : 𝟙_ (Over (Spec (.of k))) ⟶ X} (h : pt x = pt y) : x = y :=
  Over.OverMorphism.ext (ext_of_apply_closedPoint_eq X.hom (Over.w x) (Over.w y) h)

theorem isClosed_pt (x : 𝟙_ (Over (Spec (.of k))) ⟶ X) : IsClosed {pt x} :=
  (pointEquivClosedPoint X.hom ⟨x.left, Over.w x⟩).property

theorem exists_pt {y : X.left} (hy : IsClosed {y}) :
    ∃ x : 𝟙_ (Over (Spec (.of k))) ⟶ X, pt x = y :=
  ⟨Over.homMk _ ((pointEquivClosedPoint X.hom).symm ⟨y, hy⟩).property,
    congrArg Subtype.val ((pointEquivClosedPoint X.hom).apply_symm_apply ⟨y, hy⟩)⟩

/-- A closed point of the image of `f` is the image of a rational point. -/
theorem exists_pt_of_mem_range {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom] (f : X ⟶ Y)
    {y : 𝟙_ (Over (Spec (.of k))) ⟶ Y} (hy : pt y ∈ Set.range f.left) :
    ∃ x : 𝟙_ (Over (Spec (.of k))) ⟶ X, x ≫ f = y := by
  have := LocallyOfFiniteType.jacobsonSpace X.hom
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints (Z := f.left ⁻¹' {pt y})
    (by obtain ⟨z, hz⟩ := hy; exact ⟨z, hz⟩)
    ((isClosed_pt y).preimage f.left.continuous).isLocallyClosed
  obtain ⟨x, rfl⟩ := exists_pt hzc
  exact ⟨x, pt_injective ((pt_comp x f).trans hz)⟩

end Points

section Translation

variable {S : Scheme.{u}} {G H : Over S} [GrpObj G] [GrpObj H]

/-- The right translation `g ↦ g a` by a rational point. -/
noncomputable def rightTranslation (a : 𝟙_ (Over S) ⟶ G) : G ⟶ G := 𝟙 G * (toUnit G ≫ a)

theorem comp_rightTranslation (a x : 𝟙_ (Over S) ⟶ G) : x ≫ rightTranslation a = x * a := by
  rw [rightTranslation, comp_mul, Category.comp_id, ← Category.assoc, toUnit_unique (x ≫ toUnit G)
    (𝟙 _), Category.id_comp]

theorem rightTranslation_comp (a b : 𝟙_ (Over S) ⟶ G) :
    rightTranslation a ≫ rightTranslation b = rightTranslation (a * b) := by
  rw [rightTranslation, rightTranslation, rightTranslation, comp_mul, Category.comp_id,
    ← Category.assoc, toUnit_unique (_ ≫ toUnit G) (toUnit G), comp_mul, _root_.mul_assoc]

theorem rightTranslation_one : rightTranslation (1 : 𝟙_ (Over S) ⟶ G) = 𝟙 G := by
  rw [rightTranslation, comp_one, _root_.mul_one]

instance (a : 𝟙_ (Over S) ⟶ G) : IsIso (rightTranslation a) :=
  ⟨rightTranslation a⁻¹, by rw [rightTranslation_comp, mul_inv_cancel, rightTranslation_one],
    by rw [rightTranslation_comp, inv_mul_cancel, rightTranslation_one]⟩

theorem rightTranslation_hom (f : G ⟶ H) [IsMonHom f] (a : 𝟙_ (Over S) ⟶ G) :
    rightTranslation a ≫ f = f ≫ rightTranslation (a ≫ f) := by
  rw [rightTranslation, rightTranslation, mul_comp, comp_mul, Category.comp_id, Category.id_comp,
    ← Category.assoc f, toUnit_unique (f ≫ toUnit H) (toUnit G), Category.assoc]

/-- The left translation `g ↦ a g` by a rational point. -/
noncomputable def leftTranslation (a : 𝟙_ (Over S) ⟶ G) : G ⟶ G := (toUnit G ≫ a) * 𝟙 G

theorem comp_leftTranslation (a x : 𝟙_ (Over S) ⟶ G) : x ≫ leftTranslation a = a * x := by
  rw [leftTranslation, comp_mul, Category.comp_id, ← Category.assoc, toUnit_unique (x ≫ toUnit G)
    (𝟙 _), Category.id_comp]

end Translation

/-! ## The image of a homomorphism -/

section Image

variable {k : Type u} [Field k]

theorem isClosed_range_of_isAlgClosed [IsAlgClosed k] {G H : Over (Spec (.of k))} [GrpObj G]
    [GrpObj H] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom] [QuasiCompact G.hom]
    [QuasiCompact H.hom] (f : G ⟶ H) [IsMonHom f] : IsClosed (Set.range f.left) := by
  have hJ := LocallyOfFiniteType.jacobsonSpace H.hom
  have hN : IsLocallyNoetherian H.left := LocallyOfFiniteType.isLocallyNoetherian H.hom
  have hcG : CompactSpace G.left := QuasiCompact.compactSpace_of_compactSpace G.hom
  have hcH : CompactSpace H.left := QuasiCompact.compactSpace_of_compactSpace H.hom
  have hsG : IsSeparated G.hom := isSeparated_over_field G
  have hsH : IsSeparated H.hom := isSeparated_over_field H
  have hsH' : QuasiSeparatedSpace H.left := quasiSeparatedSpace_of_quasiSeparated H.hom
  have hw : f.left ≫ H.hom = G.hom := Over.w f
  have h1 : LocallyOfFiniteType f.left := by
    have : LocallyOfFiniteType (f.left ≫ H.hom) := by rw [hw]; infer_instance
    exact locallyOfFiniteType_of_comp f.left H.hom
  have h2 : QuasiCompact f.left := by
    have : QuasiCompact (f.left ≫ H.hom) := by rw [hw]; infer_instance
    exact QuasiCompact.of_comp f.left H.hom
  have h3 : LocallyOfFinitePresentation f.left :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr h1
  have hC : IsConstructible (Set.range f.left) := by
    rw [← Set.image_univ]
    exact f.left.isConstructible_image .univ
  let Γ := 𝟙_ (Over (Spec (.of k))) ⟶ H
  let _ : TopologicalSpace Γ := TopologicalSpace.induced pt inferInstance
  have hpt : Continuous (pt : Γ → H.left) := continuous_induced_dom
  let S : Subgroup Γ :=
    { carrier := {x | ∃ g, g ≫ f = x}
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a * b, mul_comp a b f⟩
      one_mem' := ⟨1, one_comp f⟩
      inv_mem' := by
        rintro _ ⟨a, rfl⟩
        exact ⟨a⁻¹, GrpObj.inv_comp a f⟩ }
  have hS : ∀ x : Γ, x ∈ S ↔ pt x ∈ Set.range f.left := fun x ↦
    ⟨fun ⟨g, hg⟩ ↦ ⟨pt g, by rw [← hg, pt_comp]⟩, fun h ↦ exists_pt_of_mem_range f h⟩
  have hcl : ∀ x : Γ, x ∈ closure (S : Set Γ) → pt x ∈ closure (Set.range f.left) := fun x hx ↦
    map_mem_closure hpt hx fun y hy ↦ (hS y).mp hy
  obtain ⟨F, hF, hF', hFe⟩ := constructible_pieces hC
  have hne : (Set.range f.left).Nonempty := ⟨_, ⟨pt (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G), rfl⟩⟩
  obtain ⟨O, hO, hO1, hO2⟩ := exists_open_subset hF hF' (hFe ▸ hne)
  rw [← hFe] at hO1 hO2
  have hSc : IsClosed (S : Set Γ) := by
    refine subgroup_isClosed (W := pt ⁻¹' O) (fun a ↦ ?_) (fun a ↦ ?_) ?_ S (hO.preimage hpt) ?_ ?_
    · refine continuous_induced_rng.mpr ?_
      have : pt ∘ (fun x : Γ ↦ a * x) = (leftTranslation a).left ∘ pt := by
        ext x
        rw [Function.comp_apply, Function.comp_apply, ← comp_leftTranslation, pt_comp]
      rw [this]
      exact (leftTranslation a).left.continuous.comp hpt
    · refine continuous_induced_rng.mpr ?_
      have : pt ∘ (fun x : Γ ↦ x * a) = (rightTranslation a).left ∘ pt := by
        ext x
        rw [Function.comp_apply, Function.comp_apply, ← comp_rightTranslation, pt_comp]
      rw [this]
      exact (rightTranslation a).left.continuous.comp hpt
    · refine continuous_induced_rng.mpr ?_
      have : pt ∘ (fun x : Γ ↦ x⁻¹) = (ι[H]).left ∘ pt := by
        ext x
        rw [Function.comp_apply, Function.comp_apply, Hom.inv_def, pt_comp]
      rw [this]
      exact (ι[H]).left.continuous.comp hpt
    · obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints hO1
        (hO.isLocallyClosed.inter isClosed_closure.isLocallyClosed)
      obtain ⟨x, rfl⟩ := exists_pt hyc
      exact ⟨x, hy.1, subset_closure ((hS x).mpr (hO2 hy))⟩
    · exact fun x hx ↦ (hS x).mpr (hO2 ⟨hx.1, hcl x hx.2⟩)
  obtain ⟨Z, hZ, hZS⟩ := isClosed_induced_iff.mp hSc
  have hCZ : Set.range f.left ⊆ Z := by
    intro y hy
    rw [hFe] at hy
    obtain ⟨L, hL, hyL⟩ := hy
    have h4 := JacobsonSpace.closure_inter_closedPoints_eq_closure (hF' L hL)
    have h5 : closure (L ∩ closedPoints H.left) ⊆ Z := by
      refine closure_minimal ?_ hZ
      rintro z ⟨hz, hzc⟩
      obtain ⟨x, rfl⟩ := exists_pt hzc
      have h6 : x ∈ S := (hS x).mpr (hFe ▸ ⟨L, hL, hz⟩)
      exact (hZS.symm ▸ h6 : x ∈ pt ⁻¹' Z)
    exact h5 (h4 ▸ subset_closure hyL)
  by_contra hnc
  have hD : IsConstructible (closure (Set.range f.left) \ Set.range f.left) := by
    have : IsNoetherian H.left := {}
    have : NoetherianSpace H.left := inferInstance
    refine IsConstructible.sdiff ?_ hC
    rw [← isConstructible_compl]
    exact (NoetherianSpace.isCompact _).isConstructible isClosed_closure.isOpen_compl
  obtain ⟨F', -, hG', hGe⟩ := constructible_pieces hD
  have hDne : (closure (Set.range f.left) \ Set.range f.left).Nonempty := by
    rw [Set.sdiff_nonempty]
    exact fun h ↦ hnc (isClosed_of_closure_subset h)
  rw [hGe] at hDne
  obtain ⟨y, L, hL, hyL⟩ := hDne
  obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints ⟨y, hyL⟩ (hG' L hL)
  obtain ⟨x, rfl⟩ := exists_pt hzc
  have h7 : pt x ∈ closure (Set.range f.left) \ Set.range f.left := hGe ▸ ⟨L, hL, hz⟩
  have h8 : x ∈ pt ⁻¹' Z := closure_minimal hCZ hZ h7.1
  rw [hZS] at h8
  exact h7.2 ((hS x).mp h8)

end Image

/-! ## Monomorphisms -/

/-- There is no strict specialization in the fibres of an integral morphism. -/
theorem eq_of_specializes_of_integral {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIntegralHom f] {x y : X}
    (h : x ⤳ y) (e : f x = f y) : x = y := by
  let p := f.fiberToSpecResidueField (f y)
  have hp : IsIntegralHom p := by
    change IsIntegralHom (pullback.snd _ _)
    infer_instance
  let a : f.fiber (f y) := (f.fiberHomeo (f y)).symm ⟨x, e⟩
  let b : f.fiber (f y) := (f.fiberHomeo (f y)).symm ⟨y, rfl⟩
  suffices hab : a = b from
    congrArg Subtype.val ((f.fiberHomeo (f y)).symm.injective hab)
  have h1 : a ⤳ b := ((subtype_specializes_iff (x := (⟨x, e⟩ : f ⁻¹' {f y}))
    (y := ⟨y, rfl⟩)).mpr h).map (f.fiberHomeo (f y)).symm.continuous
  let i := (f.fiber (f y)).isoSpec.hom
  have h2 : i a ⤳ i b := h1.map i.continuous
  have h3 : (i a).asIdeal ≤ (i b).asIdeal := (PrimeSpectrum.le_iff_specializes _ _).mpr h2
  have hint : (p.appTop).hom.IsIntegral := p.isIntegral_app ⊤ (isAffineOpen_top _)
  have hF : IsField Γ(Spec (Y.residueField (f y)), ⊤) :=
    MulEquiv.isField (Field.toIsField (Y.residueField (f y)))
      (Scheme.ΓSpecIso (Y.residueField (f y))).commRingCatIsoToRingEquiv.toMulEquiv
  have hpr : (i a).asIdeal.IsPrime := (i a).isPrime
  have hmax : (i a).asIdeal.IsMaximal := by
    refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap _ hint _ ?_
    exact isMaximal_of_isField hF _ (Ideal.IsPrime.comap _)
  have h4 : (i a).asIdeal = (i b).asIdeal := hmax.eq_of_le (i b).isPrime.ne_top h3
  exact i.homeomorph.injective (PrimeSpectrum.ext h4)

/-- A quasi-finite separated morphism of finite type with closed image, from a non-empty noetherian
scheme, is integral over a non-empty open subset meeting its image. -/
theorem exists_open_integral {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] [IsSeparated f]
    [QuasiCompact f] [LocallyQuasiFinite f] [NoetherianSpace X] [Nonempty X]
    (hc : IsClosed (Set.range f)) :
    ∃ V : Y.Opens, (∃ x, f x ∈ V) ∧ IsIntegralHom (f ∣_ V) := by
  let j := f.toNormalization
  let ν := f.fromNormalization
  have hjν : j ≫ ν = f := f.toNormalization_fromNormalization
  have hf : ∀ x, ν (j x) = f x := fun x ↦ by rw [← Scheme.Hom.comp_apply, hjν]
  have hT : IsClosed (ν '' (Set.range j)ᶜ) :=
    ν.isClosedMap _ j.isOpenEmbedding.isOpen_range.isClosed_compl
  have hq : QuasiSober (Set.range f) := hc.isClosedEmbedding_subtypeVal.quasiSober
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let A := irreducibleComponent (⟨f x₀, x₀, rfl⟩ : Set.range f)
  have hA : IsIrreducible A := isIrreducible_irreducibleComponent
  let ζ := hA.genericPoint
  have hζ : closure {ζ} = A := hA.genericPoint_closure_eq.trans
    isClosed_irreducibleComponent.closure_eq
  have hmax : ∀ y : Set.range f, y ⤳ ζ → y = ζ := fun y hy ↦ by
    have h1 : A ⊆ closure {y} := by
      rw [← hζ]
      exact closure_minimal (Set.singleton_subset_iff.mpr hy.mem_closure) isClosed_closure
    have h2 : closure {y} ⊆ A :=
      (irreducibleComponent_mem_irreducibleComponents _).2 isIrreducible_singleton.closure h1
    have h3 : ζ ⤳ y := specializes_iff_mem_closure.mpr (hζ ▸ h2 (subset_closure rfl))
    exact (hy.antisymm h3).eq
  have hζT : ζ.val ∉ ν '' (Set.range j)ᶜ := by
    rintro ⟨g, hg, hgζ⟩
    obtain ⟨g', hg'⟩ : ∃ x, j x ⤳ g := by
      have h1 : g ∈ closure (Set.range j) := by
        rw [j.denseRange.closure_range]
        exact Set.mem_univ g
      have h2 : Set.range j = ⋃ Z ∈ irreducibleComponents X, j '' Z := by
        rw [← Set.image_iUnion₂, ← Set.sUnion_eq_biUnion, sUnion_irreducibleComponents,
          Set.image_univ]
      rw [h2, (NoetherianSpace.finite_irreducibleComponents).closure_biUnion] at h1
      obtain ⟨Z, hZ, hgZ⟩ := Set.mem_iUnion₂.mp h1
      have hZi : IsIrreducible Z := hZ.1
      refine ⟨hZi.genericPoint, specializes_iff_mem_closure.mpr ?_⟩
      refine closure_minimal ?_ isClosed_closure hgZ
      rintro _ ⟨z, hz, rfl⟩
      exact ((hZi.isGenericPoint_genericPoint_closure.specializes (subset_closure hz)).map
        j.continuous).mem_closure
    have h3 : f g' ⤳ ζ.val := by
      rw [← hf, ← hgζ]
      exact hg'.map ν.continuous
    have h4 : f g' = ζ.val := congrArg Subtype.val
      (hmax ⟨f g', g', rfl⟩ ((subtype_specializes_iff _ _).mpr h3))
    exact hg ⟨g', eq_of_specializes_of_integral ν hg' (by rw [hf, h4, hgζ])⟩
  let V : Y.Opens := ⟨(ν '' (Set.range j)ᶜ)ᶜ, hT.isOpen_compl⟩
  refine ⟨V, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := ζ.property
    exact ⟨x, by rw [hx]; exact hζT⟩
  · have hs : Surjective (j ∣_ (ν ⁻¹ᵁ V)) := by
      refine ⟨fun y ↦ ?_⟩
      have h1 : y.val ∈ Set.range j := by
        by_contra h2
        exact y.property ⟨_, h2, rfl⟩
      obtain ⟨x, hx⟩ := h1
      refine ⟨⟨x, ?_⟩, Subtype.ext ?_⟩
      · change j x ∈ ν ⁻¹ᵁ V
        rw [hx]
        exact y.property
      · exact (morphismRestrict_base_coe j _ _).trans hx
    have hi : IsIso (j ∣_ (ν ⁻¹ᵁ V)) :=
      (isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨inferInstance, hs⟩
    have hν : IsIntegralHom (ν ∣_ V) := inferInstance
    have key : IsIntegralHom ((j ≫ ν) ∣_ V) := by
      rw [morphismRestrict_comp]
      have hi' : IsIntegralHom (j ∣_ (ν ⁻¹ᵁ V)) := inferInstance
      exact MorphismProperty.comp_mem @IsIntegralHom _ _ hi' hν
    exact hjν ▸ key

/-- Integrality over an open set is transported by automorphisms. -/
theorem integral_translate {X Y : Scheme.{u}} (f : X ⟶ Y) (a : X ⟶ X) (b : Y ⟶ Y) [IsIso a]
    [IsIso b] (h : a ≫ f = f ≫ b) (V : Y.Opens) (hV : IsIntegralHom (f ∣_ V)) :
    IsIntegralHom (f ∣_ (b ⁻¹ᵁ V)) := by
  have h1 := (isPullback_morphismRestrict f (b ⁻¹ᵁ V)).flip.paste_horiz
    (IsPullback.of_horiz_isIso ⟨h⟩)
  rw [← morphismRestrict_ι] at h1
  exact MorphismProperty.of_isPullback
    (h1.of_right' (isPullback_morphismRestrict f V).flip) hV

section Mono

variable {k : Type u} [Field k]

theorem isIntegralHom_of_isAlgClosed [IsAlgClosed k] {G H : Over (Spec (.of k))} [GrpObj G]
    [GrpObj H] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom] [QuasiCompact G.hom]
    [QuasiCompact H.hom] (f : G ⟶ H) [IsMonHom f] (hinj : Function.Injective f.left) :
    IsIntegralHom f.left := by
  have hJ := LocallyOfFiniteType.jacobsonSpace H.hom
  have hN : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  have hcG : CompactSpace G.left := QuasiCompact.compactSpace_of_compactSpace G.hom
  have hsG : IsSeparated G.hom := isSeparated_over_field G
  have hsH : IsSeparated H.hom := isSeparated_over_field H
  have hw : f.left ≫ H.hom = G.hom := Over.w f
  have h1 : LocallyOfFiniteType f.left := by
    have : LocallyOfFiniteType (f.left ≫ H.hom) := by rw [hw]; infer_instance
    exact locallyOfFiniteType_of_comp f.left H.hom
  have h2 : QuasiCompact f.left := by
    have : QuasiCompact (f.left ≫ H.hom) := by rw [hw]; infer_instance
    exact QuasiCompact.of_comp f.left H.hom
  have h3 : IsSeparated f.left := by
    have : IsSeparated (f.left ≫ H.hom) := by rw [hw]; infer_instance
    exact IsSeparated.of_comp f.left H.hom
  have h4 : LocallyQuasiFinite f.left := by
    rw [locallyQuasiFinite_iff_isDiscrete_preimage_singleton]
    intro y
    rw [isDiscrete_iff_discreteTopology]
    have : Subsingleton (f.left ⁻¹' {y}) :=
      ⟨fun a b ↦ Subtype.ext (hinj (a.property.trans b.property.symm))⟩
    infer_instance
  have hne : Nonempty G.left := ⟨pt (1 : 𝟙_ (Over (Spec (.of k))) ⟶ G)⟩
  have hc := isClosed_range_of_isAlgClosed f
  have hGn : IsNoetherian G.left := {}
  have hGn' : NoetherianSpace G.left := inferInstance
  obtain ⟨V, ⟨x, hx⟩, hV⟩ := exists_open_integral f.left hc
  obtain ⟨y₀, hy₀, hy₀c⟩ := nonempty_inter_closedPoints
    (Z := (V : Set H.left) ∩ Set.range f.left) ⟨f.left x, hx, x, rfl⟩
    (V.isOpen.isLocallyClosed.inter hc.isLocallyClosed)
  obtain ⟨h₀, rfl⟩ := exists_pt hy₀c
  obtain ⟨g₀, rfl⟩ := exists_pt_of_mem_range f hy₀.2
  have hloc : IsZariskiLocalAtTarget @IsIntegralHom.{u} :=
    (HasAffineProperty.iff.mp IsIntegralHom.hasAffineProperty).1
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsIntegralHom)
    fun y ↦ ?_
  by_cases hy : y ∈ Set.range f.left
  · obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints (Z := closure {y})
      ⟨y, subset_closure rfl⟩ isClosed_closure.isLocallyClosed
    obtain ⟨h₁, rfl⟩ := exists_pt hzc
    obtain ⟨g₁, rfl⟩ := exists_pt_of_mem_range f
      (closure_minimal (Set.singleton_subset_iff.mpr hy) hc hz)
    let a := rightTranslation (g₁⁻¹ * g₀)
    let b := rightTranslation ((g₁⁻¹ * g₀) ≫ f)
    have ha : IsIso a.left := inferInstanceAs (IsIso ((Over.forget _).map a))
    have hb : IsIso b.left := inferInstanceAs (IsIso ((Over.forget _).map b))
    have hab : a.left ≫ f.left = f.left ≫ b.left := by
      rw [← Over.comp_left, ← Over.comp_left, rightTranslation_hom]
    refine ⟨b.left ⁻¹ᵁ V, ?_, integral_translate f.left a.left b.left hab V hV⟩
    have h5 : pt (g₁ ≫ f) ∈ b.left ⁻¹ᵁ V := by
      change b.left (pt (g₁ ≫ f)) ∈ V
      rw [← pt_comp, comp_rightTranslation, ← mul_comp, mul_inv_cancel_left]
      exact hy₀.1
    exact (specializes_iff_mem_closure.mpr hz).mem_open (b.left ⁻¹ᵁ V).isOpen h5
  · let V' : H.left.Opens := ⟨(Set.range f.left)ᶜ, hc.isOpen_compl⟩
    have h6 : IsEmpty (f.left ⁻¹ᵁ V') := ⟨fun z ↦ z.property ⟨z.val, rfl⟩⟩
    exact ⟨V', hy, inferInstance⟩

end Mono

/-! ## Descent to an arbitrary field -/

section Descent

variable {k : Type u} [Field k] {G H : Over (Spec (.of k))}

/-- The base change of a morphism of `S`-schemes is a pullback square. -/
theorem isPullback_baseChange {S T : Scheme.{u}} {G H : Over S} (f : G ⟶ H) (g : T ⟶ S) :
    IsPullback (pullback.fst G.hom g) ((Over.pullback g).map f).left f.left
      (pullback.fst H.hom g) := by
  refine IsPullback.of_bot (h₃₁ := g) (v₂₁ := pullback.snd H.hom g) (v₂₂ := H.hom) ?_ ?_
    (IsPullback.of_hasPullback H.hom g)
  · have e1 : ((Over.pullback g).map f).left ≫ pullback.snd H.hom g = pullback.snd G.hom g := by
      simp
    have e2 : f.left ≫ H.hom = G.hom := Over.w f
    rw [e1, e2]
    exact IsPullback.of_hasPullback G.hom g
  · simp

variable [GrpObj G] [GrpObj H] [LocallyOfFiniteType G.hom] [LocallyOfFiniteType H.hom]
  [QuasiCompact G.hom] [QuasiCompact H.hom] (f : G ⟶ H) [IsMonHom f]

/-- 3ULFIl_2Wis-17629 (4:53:49) [prop] **The image of a homomorphism between groups of finite type
over a field is closed.** -/
@[buffalo "3ULFIl_2Wis-17629"]
theorem isClosed_range_hom : IsClosed (Set.range f.left) := by
  let Ω := AlgebraicClosure k
  let g : Spec (.of Ω) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
  let GΩ : Grp (Over (Spec (.of Ω))) := (Over.pullback g).mapGrp.obj ⟨G⟩
  let HΩ : Grp (Over (Spec (.of Ω))) := (Over.pullback g).mapGrp.obj ⟨H⟩
  let fΩ : GΩ ⟶ HΩ := (Over.pullback g).mapGrp.map (Grp.ofHom f)
  have : LocallyOfFiniteType GΩ.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom g))
  have : LocallyOfFiniteType HΩ.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd H.hom g))
  have : QuasiCompact GΩ.X.hom := inferInstanceAs (QuasiCompact (pullback.snd G.hom g))
  have : QuasiCompact HΩ.X.hom := inferInstanceAs (QuasiCompact (pullback.snd H.hom g))
  have hc : IsClosed (Set.range ((Over.pullback g).map f).left) :=
    isClosed_range_of_isAlgClosed fΩ.hom.hom
  have hg : IsIntegralHom g := by
    rw [IsIntegralHom.SpecMap_iff]
    exact algebraMap_isIntegral_iff.mpr inferInstance
  have h1 : Surjective g := ⟨fun y ↦ ⟨default, Subsingleton.elim (α := PrimeSpectrum k) _ _⟩⟩
  have h2 : Surjective (pullback.fst G.hom g) :=
    pullback_fst_mem @Surjective G.hom g h1
  have h3 : IsIntegralHom (pullback.fst H.hom g) := inferInstance
  have h4 : Set.range f.left =
      pullback.fst H.hom g '' Set.range ((Over.pullback g).map f).left := by
    rw [← Set.range_comp, ← h2.surj.range_comp f.left]
    congr 1
    ext x
    have := congr($((isPullback_baseChange f g).w) x)
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at this
    exact this
  rw [h4]
  exact (pullback.fst H.hom g).isClosedMap _ hc

/-- 3ULFIl_2Wis-17566 (4:52:46) [prop] **A monomorphism between groups of finite type over a field
is a closed immersion.** -/
@[buffalo "3ULFIl_2Wis-17566"]
theorem isClosedImmersion_of_mono [Mono f] : IsClosedImmersion f.left := by
  have hm : Mono f.left := inferInstanceAs (Mono ((Over.forget _).map f))
  let Ω := AlgebraicClosure k
  let g : Spec (.of Ω) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k Ω))
  let GΩ : Grp (Over (Spec (.of Ω))) := (Over.pullback g).mapGrp.obj ⟨G⟩
  let HΩ : Grp (Over (Spec (.of Ω))) := (Over.pullback g).mapGrp.obj ⟨H⟩
  let fΩ : GΩ ⟶ HΩ := (Over.pullback g).mapGrp.map (Grp.ofHom f)
  have : LocallyOfFiniteType GΩ.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom g))
  have : LocallyOfFiniteType HΩ.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd H.hom g))
  have : QuasiCompact GΩ.X.hom := inferInstanceAs (QuasiCompact (pullback.snd G.hom g))
  have : QuasiCompact HΩ.X.hom := inferInstanceAs (QuasiCompact (pullback.snd H.hom g))
  have hpb := isPullback_baseChange f g
  have h0 : UniversallyInjective ((Over.pullback g).map f).left :=
    MorphismProperty.of_isPullback (P := @UniversallyInjective) hpb inferInstance
  have hi : IsIntegralHom ((Over.pullback g).map f).left :=
    isIntegralHom_of_isAlgClosed fΩ.hom.hom ((Over.pullback g).map f).left.injective
  have h1 : Surjective g := ⟨fun y ↦ ⟨default, Subsingleton.elim (α := PrimeSpectrum k) _ _⟩⟩
  have h2 : Surjective (pullback.fst H.hom g) :=
    pullback_fst_mem @Surjective H.hom g h1
  have h3 : Flat (pullback.fst H.hom g) := inferInstance
  have h4 : QuasiCompact (pullback.fst H.hom g) := inferInstance
  have hu : UniversallyClosed f.left :=
    MorphismProperty.of_isPullback_of_descendsAlong (P := @UniversallyClosed)
      (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) hpb.flip ⟨⟨h2, h3⟩, h4⟩ inferInstance
  have hw : f.left ≫ H.hom = G.hom := Over.w f
  have h5 : LocallyOfFiniteType f.left := by
    have : LocallyOfFiniteType (f.left ≫ H.hom) := by rw [hw]; infer_instance
    exact locallyOfFiniteType_of_comp f.left H.hom
  have h6 : LocallyQuasiFinite f.left := by
    rw [locallyQuasiFinite_iff_isDiscrete_preimage_singleton]
    intro y
    rw [isDiscrete_iff_discreteTopology]
    have : Subsingleton (f.left ⁻¹' {y}) :=
      ⟨fun a b ↦ Subtype.ext (f.left.injective (a.property.trans b.property.symm))⟩
    infer_instance
  have h7 : IsProper f.left := {}
  rw [IsClosedImmersion.iff_isFinite_and_mono]
  exact ⟨IsFinite.of_isProper_of_locallyQuasiFinite _, hm⟩

end Descent

end Buffalo.Groupes.Part03
