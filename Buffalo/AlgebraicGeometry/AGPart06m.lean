/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Buffalo.AlgebraicGeometry.GroupesPart02za
import Grothendieck.Attr

/-!
# Buffalo lectures, algebraic geometry, part 6: monomorphic endomorphisms, the arithmetic case

This file prepares entry `Oqhr-Gt66es-8653` of `docs/buffalo-ag/index.tex`, concluded in
`AGPart06n`: a monomorphism of a scheme of finite presentation over a base into itself is an
isomorphism (EGA IV 17.9.6). Here the base is the spectrum of a finitely generated ring.

Let `f : X → X` be a monomorphism of a scheme of finite type over such a ring. For every finite
local ring `T`, the set `X(T)` is finite, so that `f` is bijective on the points in `T`. Hence `f`
is flat, by a criterion on infinitesimal neighbourhoods, and its image contains the points whose
residue field is finite. A flat monomorphism of finite presentation is an open immersion.

## Main results

* `finite_points`: a scheme of finite type has finitely many points in a finite local ring.
* `isIso_of_mono_of_points`: a monomorphism surjective on the points in the finite local rings is an
  isomorphism.
* `isIso_of_mono_endo_int`: the case of an endomorphism.

## References

* A. Grothendieck, *Éléments de géométrie algébrique* IV, 17.9.6
* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es`
-/

@[expose] public section

namespace Buffalo.AG.Part06

open CategoryTheory AlgebraicGeometry IsLocalRing Buffalo.Groupes.Part02

universe u

section Ring

variable {A B : Type u} [CommRing A] [CommRing B]

/-- Let `φ : A → B` be an epimorphism and `I` an ideal of `A` such that `A → A / I` extends to `B`.
Then `A / I → B / I B` is bijective. -/
theorem quotient_of_extension {φ : A →+* B} (hφ : IsRingEpi φ) (I : Ideal A) (q : B →+* A ⧸ I)
    (hq : q.comp φ = Ideal.Quotient.mk I) :
    (∀ a, φ a ∈ I.map φ → a ∈ I) ∧ ∀ b, ∃ a, b - φ a ∈ I.map φ := by
  have h2 : I.map φ ≤ RingHom.ker q := Ideal.map_le_iff_le_comap.2
    fun a ha ↦ (DFunLike.congr_fun hq a).trans (Ideal.Quotient.eq_zero_iff_mem.2 ha)
  refine ⟨fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.1
    ((DFunLike.congr_fun hq a).symm.trans (h2 ha)), fun b ↦ ?_⟩
  let v : A ⧸ I →+* B ⧸ I.map φ := Ideal.quotientMap _ φ Ideal.le_comap_map
  have h3 : Ideal.Quotient.mk (I.map φ) = v.comp q := hφ _ _ _ (RingHom.ext fun a ↦ by
    have h4 : q (φ a) = Ideal.Quotient.mk I a := DFunLike.congr_fun hq a
    change _ = v (q (φ a))
    rw [h4]
    rfl)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (q b)
  refine ⟨a, Ideal.Quotient.eq.1 ((DFunLike.congr_fun h3 b).trans ?_)⟩
  change v (q b) = _
  rw [← ha]
  rfl

/-- An epimorphism between finitely generated rings is flat if, for every maximal ideal `q` of `B`
above `m`, the homomorphisms `A → A / mⁿ` extend to `B`. -/
theorem flat_of_extensions [Algebra.FiniteType ℤ A] [Algebra.FiniteType ℤ B] {φ : A →+* B}
    (hφ : IsRingEpi φ)
    (h : ∀ q : Ideal B, q.IsMaximal → (q.comap φ).IsMaximal → Finite (A ⧸ q.comap φ) → ∀ n,
      ∃ r : B →+* A ⧸ (q.comap φ) ^ (n + 1), r.comp φ = Ideal.Quotient.mk _) : φ.Flat := by
  algebraize [φ]
  have hA : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℤ A
  have hB : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℤ B
  change Module.Flat A B
  refine flat_of_quotient_pow fun q hq ↦ ⟨q.comap φ, Ideal.map_comap_le, ?_⟩
  have := finite_quotient_of_isMaximal q
  have h6 : Finite (A ⧸ q.comap φ) := Finite.of_injective
    (Ideal.quotientMap q φ le_rfl) Ideal.quotientMap_injective
  have h5 : (q.comap φ).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)
  have h7 : ∀ n, (∀ a, φ a ∈ ((q.comap φ) ^ n).map φ → a ∈ (q.comap φ) ^ n) ∧
      ∀ b, ∃ a, b - φ a ∈ ((q.comap φ) ^ n).map φ := by
    rintro (_ | n)
    · refine ⟨fun a _ ↦ by simp, fun b ↦ ⟨0, ?_⟩⟩
      rw [pow_zero, Ideal.one_eq_top, Ideal.map_top]
      trivial
    · obtain ⟨r, hr⟩ := h q hq h5 h6 n
      exact quotient_of_extension hφ _ r hr
  exact ⟨fun n ↦ (h7 n).1, fun n ↦ (h7 n).2⟩

/-- The ideal `m` is above the maximal ideals of `A / mⁿ⁺¹`. -/
theorem comap_quotient_pow {m : Ideal A} [hm : m.IsMaximal] {n : ℕ} (J : Ideal (A ⧸ m ^ (n + 1)))
    [hJ : J.IsMaximal] : J.comap (Ideal.Quotient.mk _) = m := by
  have h1 : (J.comap (Ideal.Quotient.mk (m ^ (n + 1)))).IsPrime := Ideal.comap_isPrime _ _
  refine (hm.eq_of_le h1.ne_top (h1.le_of_pow_le (n := n + 1) fun a ha ↦ ?_)).symm
  rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 ha]
  exact zero_mem _

theorem isLocalRing_quotient_pow (m : Ideal A) [hm : m.IsMaximal] (n : ℕ) :
    IsLocalRing (A ⧸ m ^ (n + 1)) := by
  have hne : m ^ (n + 1) ≠ ⊤ := fun h1 ↦ hm.ne_top
    ((Ideal.eq_top_iff_one _).2 (Ideal.pow_le_self (Nat.succ_ne_zero n) (h1 ▸ trivial)))
  have : Nontrivial (A ⧸ m ^ (n + 1)) := Ideal.Quotient.nontrivial_iff.2 hne
  obtain ⟨J, hJ⟩ := Ideal.exists_maximal (A ⧸ m ^ (n + 1))
  exact .of_unique_max_ideal ⟨J, hJ, fun K hK ↦
    Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
      ((comap_quotient_pow (hJ := hK) K).trans (comap_quotient_pow J).symm)⟩

end Ring

section Scheme

/-- The sections of a scheme locally of finite type over a finitely generated ring form a finitely
generated ring. -/
theorem finiteType_sections {R : CommRingCat.{u}} [Algebra.FiniteType ℤ R] {X : Scheme.{u}}
    (p : X ⟶ Spec R) [LocallyOfFiniteType p] {U : X.Opens} (hU : IsAffineOpen U) :
    Algebra.FiniteType ℤ Γ(X, U) := by
  have h1 := (HasRingHomProperty.iff_appLE (P := @LocallyOfFiniteType)).1 ‹_›
    ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top
  have h2 : (algebraMap ℤ R).FiniteType := RingHom.finiteType_algebraMap.2 ‹_›
  have h3 := (h1.comp (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso R).inv).2)).comp h2
  rw [← RingHom.finiteType_algebraMap]
  convert h3
  exact RingHom.ext_int _ _

theorem apply_eq_of_comp_eq {W X Y Z : Scheme.{u}} {a : W ⟶ X} {b : X ⟶ Z} {c : W ⟶ Y} {d : Y ⟶ Z}
    (h : a ≫ b = c ≫ d) (w : W) : b (a w) = d (c w) := by
  rw [← Scheme.Hom.comp_apply, h, Scheme.Hom.comp_apply]

/-- A morphism from the spectrum of a local ring factors through any open immersion whose image
contains the image of the closed point. -/
theorem exists_lift_of_closedPoint {T : CommRingCat.{u}} [IsLocalRing T] {X V : Scheme.{u}}
    (x : Spec T ⟶ X) (j : V ⟶ X) [IsOpenImmersion j] (h : x (closedPoint T) ∈ Set.range j) :
    ∃ x' : Spec T ⟶ V, x' ≫ j = x := by
  have h1 := Scheme.preimage_eq_top_of_closedPoint_mem (f := x) (U := j.opensRange) h
  have h2 : Set.range x ⊆ Set.range j := by
    rintro _ ⟨t, rfl⟩
    have : t ∈ x ⁻¹ᵁ j.opensRange := h1 ▸ trivial
    exact this
  exact ⟨IsOpenImmersion.lift j x h2, IsOpenImmersion.lift_fac _ _ _⟩

/-- **A scheme of finite type over a finitely generated ring has finitely many points in a finite
local ring.** -/
theorem finite_points {R : CommRingCat.{u}} [Algebra.FiniteType ℤ R] {X : Scheme.{u}}
    (p : X ⟶ Spec R) [LocallyOfFiniteType p] [CompactSpace X] (T : CommRingCat.{u}) [Finite T]
    [IsLocalRing T] : Finite (Spec T ⟶ X) := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun U : X.affineOpens ↦ (U : Set X))
    (fun U ↦ (U : X.Opens).isOpen) fun x _ ↦ by
      obtain ⟨U, hU, hx, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_univ x) isOpen_univ
      obtain ⟨V, hV, rfl⟩ := hU
      exact Set.mem_iUnion.2 ⟨⟨V, hV⟩, hx⟩
  have hfin (U : X.affineOpens) : Finite (Γ(X, U) ⟶ T) := by
    have := finiteType_sections p U.property
    have := finite_ringHom Γ(X, U) T
    exact Finite.of_injective (β := Γ(X, U) →+* T) (fun g ↦ g.hom) fun g g' h ↦
      CommRingCat.hom_ext h
  refine Finite.of_surjective (α := Σ U : s, (Γ(X, U.val) ⟶ T))
    (fun g ↦ Spec.map g.2 ≫ g.1.val.property.fromSpec) fun x ↦ ?_
  obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ (x (closedPoint T))))
  have hU' : IsAffineOpen (U : X.Opens) := U.property
  obtain ⟨x', hx'⟩ := exists_lift_of_closedPoint x hU'.fromSpec (by
    rw [hU'.range_fromSpec]
    exact hxU)
  refine ⟨⟨⟨U, hU⟩, Spec.preimage x'⟩, ?_⟩
  change Spec.map (Spec.preimage x') ≫ hU'.fromSpec = x
  rw [Spec.map_preimage, hx']

variable {R : CommRingCat.{u}} [Algebra.FiniteType ℤ R] {X Y : Scheme.{u}}

/-- **A monomorphism between schemes of finite type over a finitely generated ring which is
surjective on the points in the finite local rings is an isomorphism.** -/
theorem isIso_of_mono_of_points (p : Y ⟶ Spec R) [LocallyOfFiniteType p] (f : X ⟶ Y) [Mono f]
    [LocallyOfFinitePresentation f]
    (h : ∀ (T : CommRingCat.{u}) [Finite T] [IsLocalRing T] (y : Spec T ⟶ Y), ∃ x, x ≫ f = y) :
    IsIso f := by
  have hflat : Flat f := by
    rw [HasRingHomProperty.iff_appLE (P := @Flat)]
    rintro ⟨U, hU : IsAffineOpen U⟩ ⟨V, hV : IsAffineOpen V⟩ e
    change V ≤ f ⁻¹ᵁ U at e
    change (f.appLE U V e).hom.Flat
    have := finiteType_sections p hU
    have := finiteType_sections (f ≫ p) hV
    have hcomm := hU.SpecMap_appLE_fromSpec f hV e
    have hepi : IsRingEpi (f.appLE U V e).hom := fun T _ u v huv ↦ by
      have h1 : (Spec.map (CommRingCat.ofHom u) ≫ hV.fromSpec) ≫ f =
          (Spec.map (CommRingCat.ofHom v) ≫ hV.fromSpec) ≫ f := by
        rw [Category.assoc, Category.assoc, ← hcomm, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
        congr 2
        exact CommRingCat.hom_ext huv
      exact congrArg CommRingCat.Hom.hom
        (Spec.map_injective ((cancel_mono hV.fromSpec).1 ((cancel_mono f).1 h1)))
    refine flat_of_extensions hepi fun q hq hm hfin n ↦ ?_
    let m := q.comap (f.appLE U V e).hom
    let T : CommRingCat.{u} := .of (Γ(Y, U) ⧸ m ^ (n + 1))
    let π : Γ(Y, U) ⟶ T := CommRingCat.ofHom (Ideal.Quotient.mk _)
    have hT : Finite T := by
      have : IsNoetherianRing Γ(Y, U) := Algebra.FiniteType.isNoetherianRing ℤ _
      exact Ideal.finite_quotient_pow (IsNoetherian.noetherian _) _
    have hloc : IsLocalRing T := isLocalRing_quotient_pow m n
    obtain ⟨x, hx⟩ := h T (Spec.map π ≫ hU.fromSpec)
    -- the closed point of `x` is the point of `X` given by `q`
    have h1 : x (closedPoint T) = hV.fromSpec ⟨q, hq.isPrime⟩ := by
      apply f.injective
      have h2 : f (x (closedPoint T)) = hU.fromSpec (Spec.map π (closedPoint T)) :=
        apply_eq_of_comp_eq hx _
      have h3 : f (hV.fromSpec ⟨q, hq.isPrime⟩) =
          hU.fromSpec (Spec.map (f.appLE U V e) ⟨q, hq.isPrime⟩) :=
        (apply_eq_of_comp_eq hcomm _).symm
      rw [h2, h3]
      congr 1
      refine PrimeSpectrum.ext ?_
      exact comap_quotient_pow (hJ := IsLocalRing.maximalIdeal.isMaximal T) _
    obtain ⟨x', hx'⟩ := exists_lift_of_closedPoint x hV.fromSpec ⟨_, h1.symm⟩
    refine ⟨(Spec.preimage x').hom, ?_⟩
    have h4 : f.appLE U V e ≫ Spec.preimage x' = π := by
      apply Spec.map_injective
      rw [Spec.map_comp, Spec.map_preimage, ← cancel_mono hU.fromSpec, Category.assoc, hcomm,
        reassoc_of% hx', hx]
    exact congrArg CommRingCat.Hom.hom h4
  have := IsOpenImmersion.of_flat_of_mono f
  have hsurj : Surjective f := ⟨fun y ↦ by
    obtain ⟨_, ⟨U, hU : IsAffineOpen U, rfl⟩, hyU, -⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
    rw [SetLike.mem_coe, ← SetLike.mem_coe, ← hU.range_fromSpec] at hyU
    obtain ⟨q, rfl⟩ := hyU
    have := finiteType_sections p hU
    obtain ⟨m, hm, hqm⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
    let _ : Field (Γ(Y, U) ⧸ m) := Ideal.Quotient.field m
    let T : CommRingCat.{u} := .of (Γ(Y, U) ⧸ m)
    have : Finite T := finite_quotient_of_isMaximal m
    have : IsLocalRing T := inferInstanceAs (IsLocalRing (Γ(Y, U) ⧸ m))
    let π : Γ(Y, U) ⟶ T := CommRingCat.ofHom (Ideal.Quotient.mk _)
    obtain ⟨x, hx⟩ := h T (Spec.map π ≫ hU.fromSpec)
    have h1 : q ⤳ Spec.map π (closedPoint T) := by
      refine (PrimeSpectrum.le_iff_specializes _ _).1 (hqm.trans fun a ha ↦ ?_)
      change Ideal.Quotient.mk m a ∈ (closedPoint T).asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.2 ha]
      exact zero_mem _
    have h2 : hU.fromSpec (Spec.map π (closedPoint T)) ∈ Set.range f :=
      ⟨x (closedPoint T), apply_eq_of_comp_eq hx _⟩
    exact (h1.map hU.fromSpec.continuous).mem_open f.isOpenEmbedding.isOpen_range h2⟩
  exact (isIso_iff_isOpenImmersion_and_surjective f).2 ⟨this, hsurj⟩

/-- A monomorphism of a scheme of finite type over a finitely generated ring into itself is an
isomorphism. -/
theorem isIso_of_mono_endo_int (p : X ⟶ Spec R) [LocallyOfFiniteType p] [CompactSpace X]
    (f : X ⟶ X) (hf : f ≫ p = p) [Mono f] : IsIso f := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : LocallyOfFiniteType (f ≫ p) := by rwa [hf]
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f p
  have : LocallyOfFinitePresentation f := inferInstance
  refine isIso_of_mono_of_points p f fun T _ _ y ↦ ?_
  have := finite_points p T
  exact Finite.surjective_of_injective (f := fun x : Spec T ⟶ X ↦ x ≫ f)
    (fun x y h ↦ (cancel_mono f).1 h) y

end Scheme

end Buffalo.AG.Part06
