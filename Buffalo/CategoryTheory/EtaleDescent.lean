/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.StrictlyLocalRings
public import Buffalo.CategoryTheory.ToposFieldRings
public import Mathlib.RingTheory.Smooth.NoetherianDescent
public import Mathlib.RingTheory.Etale.Basic

/-!
# Buffalo, topos theory: étale coverings and finitely presented rings

## Main results

* `isFinitelyPresentable_of`: a ring which is finitely presented over `ℤ` is a finitely presentable
  object of the category of commutative rings;
* `exists_etale_descent`: an étale covering of a ring `A` comes from an étale covering of a ring of
  finite presentation over `ℤ`.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe v

open CategoryTheory Limits TensorProduct

namespace Buffalo.Topos.StrictlyLocal

open Buffalo.Topos.Classify

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-! ## Finite presentation -/

lemma isFinitelyPresentable_mvPolynomial (σ : Type v) [Finite σ] :
    IsFinitelyPresentable.{v} (CommRingCat.of (MvPolynomial σ ℤ)) := by
  let c : Cofan fun _ : σ => freeOne.{v} := Cofan.mk (CommRingCat.of (MvPolynomial σ ℤ))
    fun i => freeOne.lift (MvPolynomial.X i)
  have hc : IsColimit c := Cofan.IsColimit.mk _
    (fun s => CommRingCat.ofHom (MvPolynomial.eval₂Hom (Int.castRingHom _)
      fun i => s.inj i freeOne.gen))
    (fun s i => freeOne.hom_ext (by
      rw [ConcreteCategory.comp_apply]
      refine (congrArg _ (freeOne.lift_gen _)).trans ?_
      exact MvPolynomial.eval₂_X _ _ _))
    fun s m hm => CommRingCat.hom_ext (MvPolynomial.ringHom_ext (R := ℤ)
      (fun n => by simp) fun i => by
      have h1 := ConcreteCategory.congr_hom (hm i) freeOne.gen
      rw [ConcreteCategory.comp_apply] at h1
      refine ((congrArg m (freeOne.lift_gen _)).symm.trans h1).trans ?_
      exact (MvPolynomial.eval₂_X (Int.castRingHom s.pt) (fun i => s.inj i freeOne.gen) i).symm)
  have hσ : HasCardinalLT (Arrow (Discrete σ)) Cardinal.aleph0.{v} := by
    rw [hasCardinalLT_arrow_discrete_iff, hasCardinalLT_aleph0_iff]
    infer_instance
  have : (ObjectProperty.isFinitelyPresentable.{v} CommRingCat.{v}).IsClosedUnderColimitsOfShape
      (Discrete σ) := by
    rw [ObjectProperty.isFinitelyPresentable_eq_isCardinalPresentable]
    exact isClosedUnderColimitsOfShape_isCardinalPresentable _ hσ
  exact ObjectProperty.prop_of_isColimit (ObjectProperty.isFinitelyPresentable.{v} CommRingCat.{v})
    hc fun _ => isFinitelyPresentable_freeOne

/-- The quotient of a finitely presentable ring by a finitely generated ideal is finitely
presentable. -/
lemma isFinitelyPresentable_of_surjective {P T : Type v} [CommRing P] [CommRing T]
    (hP : IsFinitelyPresentable.{v} (CommRingCat.of P)) (g : P →+* T) (hg : Function.Surjective g)
    (h : (RingHom.ker g).FG) : IsFinitelyPresentable.{v} (CommRingCat.of T) := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨T', hT', j, hj, hj'⟩ := exists_quotient _ hP s
  have h1 : RingHom.ker g ≤ RingHom.ker j.hom := hs ▸ Ideal.span_le.2 fun a ha => hj a ha
  obtain ⟨y, hy⟩ := hj' (CommRingCat.ofHom g) (fun a ha => by
    have h2 : a ∈ RingHom.ker g := hs ▸ Ideal.subset_span ha
    exact h2)
  let z : CommRingCat.of T ⟶ T' := CommRingCat.ofHom (RingHom.liftOfSurjective g hg ⟨j.hom, h1⟩)
  have hz : z ≫ y = 𝟙 _ := by
    refine CommRingCat.hom_ext (RingHom.ext fun t => ?_)
    obtain ⟨x, rfl⟩ := hg t
    have h2 : z (g x) = j x := RingHom.liftOfRightInverse_comp_apply _ _ _ _ _
    exact (congrArg y h2).trans (ConcreteCategory.congr_hom hy x)
  have hret : (ObjectProperty.isFinitelyPresentable.{v} CommRingCat.{v}).IsStableUnderRetracts := by
    rw [ObjectProperty.isFinitelyPresentable_eq_isCardinalPresentable]
    infer_instance
  exact ObjectProperty.prop_of_retract _ (⟨z, y, hz⟩ : Retract (CommRingCat.of T) T') hT'

/-- The polynomial rings over a finitely presentable ring are finitely presentable. -/
lemma isFinitelyPresentable_mvPolynomial_over (R : CommRingCat.{v})
    (hR : IsFinitelyPresentable.{v} R) (σ : Type v) [Finite σ] :
    IsFinitelyPresentable.{v} (CommRingCat.of (MvPolynomial σ R)) := by
  let c : BinaryCofan R (CommRingCat.of (MvPolynomial σ ℤ)) := BinaryCofan.mk
    (P := CommRingCat.of (MvPolynomial σ R)) (CommRingCat.ofHom MvPolynomial.C)
    (CommRingCat.ofHom (MvPolynomial.map (Int.castRingHom R)))
  have hc : IsColimit c := BinaryCofan.isColimitMk
    (fun s => CommRingCat.ofHom (MvPolynomial.eval₂Hom s.inl.hom
      fun i => s.inr (MvPolynomial.X i)))
    (fun s => CommRingCat.hom_ext (RingHom.ext fun a => MvPolynomial.eval₂_C _ _ a))
    (fun s => CommRingCat.hom_ext (MvPolynomial.ringHom_ext (R := ℤ) (fun n => by simp)
      fun i => (congrArg _ (MvPolynomial.map_X _ i)).trans (MvPolynomial.eval₂_X _ _ i)))
    fun s m h1 h2 => CommRingCat.hom_ext (MvPolynomial.ringHom_ext (R := R)
      (fun a => (ConcreteCategory.congr_hom h1 a).trans (MvPolynomial.eval₂_C _ _ a).symm)
      fun i => ((congrArg m (MvPolynomial.map_X _ i)).symm.trans
        (ConcreteCategory.congr_hom h2 (MvPolynomial.X i))).trans (MvPolynomial.eval₂_X _ _ i).symm)
  exact ObjectProperty.prop_of_isColimit (ObjectProperty.isFinitelyPresentable.{v} CommRingCat.{v})
    hc (by rintro ⟨_ | _⟩; exacts [hR, isFinitelyPresentable_mvPolynomial σ])

/-- An algebra of finite presentation over a finitely presentable ring is finitely presentable in
the category of rings. -/
theorem isFinitelyPresentable_of_algebra (R : CommRingCat.{v}) (hR : IsFinitelyPresentable.{v} R)
    (T : Type v) [CommRing T] [Algebra R T] [Algebra.FinitePresentation R T] :
    IsFinitelyPresentable.{v} (CommRingCat.of T) := by
  obtain ⟨n, f, hf, h⟩ := Algebra.FinitePresentation.out (R := R) (A := T)
  let r : MvPolynomial (ULift.{v} (Fin n)) R ≃ₐ[R] MvPolynomial (Fin n) R :=
    MvPolynomial.renameEquiv R Equiv.ulift
  refine isFinitelyPresentable_of_surjective
    (isFinitelyPresentable_mvPolynomial_over R hR (ULift.{v} (Fin n)))
    (f.comp r.toAlgHom).toRingHom (hf.comp r.surjective) ?_
  have h1 : RingHom.ker (f.comp r.toAlgHom).toRingHom =
      (RingHom.ker f.toRingHom).map (r.symm : _ →+* MvPolynomial (ULift.{v} (Fin n)) R) := by
    refine le_antisymm (fun x hx => ?_) (Ideal.map_le_iff_le_comap.2 fun x hx => ?_)
    · have h2 := Ideal.mem_map_of_mem (r.symm : _ →+* MvPolynomial (ULift.{v} (Fin n)) R)
        (show r x ∈ RingHom.ker f.toRingHom from hx)
      exact (r.symm_apply_apply x) ▸ h2
    · exact (congrArg f (r.apply_symm_apply x)).trans hx
  exact h1 ▸ h.map _

/-- A ring of finite presentation over `ℤ` is finitely presentable in the category of rings. -/
theorem isFinitelyPresentable_of (T : Type v) [CommRing T] [Algebra.FinitePresentation ℤ T] :
    IsFinitelyPresentable.{v} (CommRingCat.of T) := by
  obtain ⟨n, f, hf, h⟩ := Algebra.FinitePresentation.out (R := ℤ) (A := T)
  let r : MvPolynomial (ULift.{v} (Fin n)) ℤ ≃ₐ[ℤ] MvPolynomial (Fin n) ℤ :=
    MvPolynomial.renameEquiv ℤ Equiv.ulift
  refine isFinitelyPresentable_of_surjective
    (isFinitelyPresentable_mvPolynomial (ULift.{v} (Fin n)))
    (f.comp r.toAlgHom).toRingHom (hf.comp r.surjective) ?_
  have h1 : RingHom.ker (f.comp r.toAlgHom).toRingHom =
      (RingHom.ker f.toRingHom).map (r.symm : _ →+* MvPolynomial (ULift.{v} (Fin n)) ℤ) := by
    refine le_antisymm (fun x hx => ?_) (Ideal.map_le_iff_le_comap.2 fun x hx => ?_)
    · have h2 := Ideal.mem_map_of_mem (r.symm : _ →+* MvPolynomial (ULift.{v} (Fin n)) ℤ)
        (show r x ∈ RingHom.ker f.toRingHom from hx)
      exact (r.symm_apply_apply x) ▸ h2
    · exact (congrArg f (r.apply_symm_apply x)).trans hx
  exact h1 ▸ h.map _

/-! ## Descent of the étale coverings -/

/-- The points of the spectrum of a base change. -/
lemma mem_range_baseChange {A₀ A₁ B₀ : Type*} [CommRing A₀] [CommRing A₁] [CommRing B₀]
    [Algebra A₀ A₁] [Algebra A₀ B₀] (p : PrimeSpectrum A₁)
    (h : PrimeSpectrum.comap (algebraMap A₀ A₁) p ∈
      Set.range (PrimeSpectrum.comap (algebraMap A₀ B₀))) :
    p ∈ Set.range (PrimeSpectrum.comap (algebraMap A₁ (A₁ ⊗[A₀] B₀))) := by
  rw [← PrimeSpectrum.nontrivial_iff_mem_rangeComap] at h ⊢
  let p₀ := PrimeSpectrum.comap (algebraMap A₀ A₁) p
  let ρ : p₀.asIdeal.ResidueField →+* p.asIdeal.ResidueField :=
    Ideal.ResidueField.map p₀.asIdeal p.asIdeal (algebraMap A₀ A₁) rfl
  let _ : Algebra p₀.asIdeal.ResidueField p.asIdeal.ResidueField := ρ.toAlgebra
  have : IsScalarTower A₀ p₀.asIdeal.ResidueField p.asIdeal.ResidueField :=
    IsScalarTower.of_algebraMap_eq fun r => by
      refine Eq.trans ?_ (Ideal.ResidueField.map_algebraMap _ _ _ _ r).symm
      exact IsScalarTower.algebraMap_apply A₀ A₁ _ r
  have h1 : Nontrivial (p₀.asIdeal.ResidueField ⊗[A₀] B₀) := h
  have h2 : Nontrivial (p.asIdeal.ResidueField ⊗[p₀.asIdeal.ResidueField]
    (p₀.asIdeal.ResidueField ⊗[A₀] B₀)) := inferInstance
  have h3 : Nontrivial (p.asIdeal.ResidueField ⊗[A₀] B₀) :=
    (AlgebraTensorModule.cancelBaseChange A₀ p₀.asIdeal.ResidueField p₀.asIdeal.ResidueField
      p.asIdeal.ResidueField B₀).symm.toEquiv.nontrivial
  exact (AlgebraTensorModule.cancelBaseChange A₀ A₁ A₁ p.asIdeal.ResidueField
    B₀).toEquiv.nontrivial

/-- An étale covering of a ring `A` comes, by base change, from an étale covering of a ring of
finite presentation over `ℤ`. -/
theorem exists_etale_descent (A C : Type v) [CommRing A] [CommRing C] [Algebra A C]
    [Algebra.Etale A C] (h : Function.Surjective (PrimeSpectrum.comap (algebraMap A C))) :
    ∃ (A₁ B₁ : Type v) (_ : CommRing A₁) (_ : CommRing B₁) (_ : Algebra A₁ B₁) (ρ : A₁ →+* A),
      Algebra.FinitePresentation ℤ A₁ ∧ Algebra.Etale A₁ B₁ ∧
        Function.Surjective (PrimeSpectrum.comap (algebraMap A₁ B₁)) ∧
          ∀ (D : Type v) [CommRing D] (x : A →+* D) (y : B₁ →+* D),
            y.comp (algebraMap A₁ B₁) = x.comp ρ → ∃ χ : C →+* D, χ.comp (algebraMap A C) = x := by
  classical
  obtain ⟨A₀, B₀, _, _, hA₀, hB₀, ⟨e⟩⟩ := Algebra.Etale.exists_subalgebra_fg (R := ℤ) (A := A)
    (B := C)
  have hopen : IsOpenMap (PrimeSpectrum.comap (algebraMap A₀ B₀)) :=
    PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation
  obtain ⟨s, hs⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).1 hopen.isOpen_range.isClosed_compl
  let u : B₀ →+* C := (e.symm : A ⊗[A₀] B₀ →+* C).comp
    (Algebra.TensorProduct.includeRight : B₀ →ₐ[A₀] A ⊗[A₀] B₀).toRingHom
  have hu : u.comp (algebraMap A₀ B₀) = (algebraMap A C).comp (algebraMap A₀ A) := by
    refine RingHom.ext fun a => ?_
    have h2 : (1 : A) ⊗ₜ[A₀] algebraMap A₀ B₀ a = algebraMap A (A ⊗[A₀] B₀) (algebraMap A₀ A a) :=
      ((Algebra.TensorProduct.includeRight : B₀ →ₐ[A₀] A ⊗[A₀] B₀).commutes a).trans
        (IsScalarTower.algebraMap_apply A₀ A _ a)
    exact (congrArg e.symm h2).trans (e.symm.commutes _)
  have h1 : Ideal.span (algebraMap A₀ A '' s) = ⊤ := by
    by_contra h2
    obtain ⟨m, hm, hm'⟩ := Ideal.exists_le_maximal _ h2
    obtain ⟨q, hq⟩ := h ⟨m, hm.isPrime⟩
    let p₀ := PrimeSpectrum.comap (algebraMap A₀ A) ⟨m, hm.isPrime⟩
    have h3 : p₀ ∈ PrimeSpectrum.zeroLocus s := fun a ha =>
      hm' (Ideal.subset_span (Set.mem_image_of_mem _ ha))
    rw [← hs] at h3
    refine h3 ⟨PrimeSpectrum.comap u q, ?_⟩
    rw [← PrimeSpectrum.comap_comp_apply, hu, PrimeSpectrum.comap_comp_apply, hq]
  have h2 : (1 : A) ∈ Submodule.span A (algebraMap A₀ A '' s) := (Ideal.eq_top_iff_one _).1 h1
  obtain ⟨t, hts, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun A).1 h2
  let A₁ : Subalgebra ℤ A := A₀ ⊔ Algebra.adjoin ℤ (Set.range c)
  have hA₁ : A₁.FG := hA₀.sup ⟨(Set.finite_range c).toFinset, by rw [Set.Finite.coe_toFinset]⟩
  let _ : Algebra A₀ A₁ := (Subalgebra.inclusion (le_sup_left : A₀ ≤ A₁)).toRingHom.toAlgebra
  have hfin : Algebra.FiniteType ℤ A₁ := (Subalgebra.fg_iff_finiteType _).1 hA₁
  have hfp : Algebra.FinitePresentation ℤ A₁ :=
    Algebra.FinitePresentation.of_finiteType.1 hfin
  refine ⟨A₁, A₁ ⊗[A₀] B₀, inferInstance, inferInstance, inferInstance, A₁.val.toRingHom, hfp,
    inferInstance, fun p => ?_, fun D _ x y hxy => ?_⟩
  · refine mem_range_baseChange p ?_
    by_contra h3
    have h4 : PrimeSpectrum.comap (algebraMap A₀ A₁) p ∈ PrimeSpectrum.zeroLocus s := hs ▸ h3
    let c' (i : t) : A₁ := ⟨c i, (le_sup_right : _ ≤ A₁) (Algebra.subset_adjoin ⟨i, rfl⟩)⟩
    have h5 : ∑ i, c' i * algebraMap A₀ A₁ i = 1 := Subtype.ext (by
      refine (map_sum A₁.val _ _).trans ?_
      exact hc)
    refine p.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (h5 ▸ Ideal.sum_mem _ fun i _ => ?_))
    exact Ideal.mul_mem_left _ _ (h4 (hts i.property))
  · let _ : Algebra A D := x.toAlgebra
    have : IsScalarTower A₀ A D := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let y₀ : B₀ →ₐ[A₀] D :=
      { y.comp (Algebra.TensorProduct.includeRight : B₀ →ₐ[A₀] A₁ ⊗[A₀] B₀).toRingHom with
        commutes' := fun a => by
          have h3 : (1 : A₁) ⊗ₜ[A₀] algebraMap A₀ B₀ a =
              algebraMap A₁ (A₁ ⊗[A₀] B₀) (algebraMap A₀ A₁ a) :=
            ((Algebra.TensorProduct.includeRight : B₀ →ₐ[A₀] A₁ ⊗[A₀] B₀).commutes a).trans
              (IsScalarTower.algebraMap_apply A₀ A₁ _ a)
          exact (congrArg y h3).trans (RingHom.congr_fun hxy _) }
    let χ : C →ₐ[A] D := (Algebra.TensorProduct.lift (Algebra.ofId A D) y₀
      fun _ _ => Commute.all _ _).comp e.toAlgHom
    exact ⟨χ.toRingHom, RingHom.ext fun a => χ.commutes a⟩

end Buffalo.Topos.StrictlyLocal
