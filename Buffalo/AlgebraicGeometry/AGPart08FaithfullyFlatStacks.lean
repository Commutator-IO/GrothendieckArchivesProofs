/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import StacksFrontier.AlgebraicGeometry.AffineBaseChange.Basic
public import StacksFrontier.AlgebraicGeometry.Modules.CoherentPullbackPushforward
public import StacksFrontier.AlgebraicGeometry.Modules.PullbackVanishing
public import StacksFrontier.AlgebraicGeometry.QcohLimits.ClosedUnderCokernels
public import StacksFrontier.AlgebraicGeometry.QcohLimits.ClosedUnderKernels
public import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineTilde
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 08: inverse image by a faithfully flat morphism

For `g : S' ⟶ S` flat and surjective, without any condition of quasi-compactness, the functor `g^*`
is exact, and it is faithful and conservative on the quasi-coherent modules. The library has the
exactness; the faithfulness is proved here, by reduction to the following statement of commutative
algebra: if the spectra of the flat `A`-algebras `B i` cover `Spec A` and `B i ⊗ φ = 0` for all `i`,
then `φ = 0`.

## Main results

* `Buffalo.AG.Part08.eq_zero_of_pullback_map_eq_zero`: faithfulness on the quasi-coherent modules.
* `Buffalo.AG.Part08.prop_6217_scheme`: `g^*` is exact, faithful and conservative.
* `Buffalo.AG.Part08.prop_1230_scheme`: comparison of quasi-coherent submodules.

## References

* the Buffalo lectures on algebraic geometry (1973), video `vuys5SNs2eQ` (20:30 to 2:49:55)
* Stacks Project, tags 02N2, 022B, 01I9
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct Opposite

universe u

namespace Buffalo.AG.Part08

/-- If the `B i` are flat over `A` and every prime of `A` is the inverse image of a prime of some
`B i`, a linear map which becomes zero over all the `B i` is zero. -/
theorem linearMap_eq_zero_of_flat_cover {A : Type u} [CommRing A] {ι : Type*} (B : ι → Type u)
    [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] [∀ i, Module.Flat A (B i)]
    (hB : ∀ p : PrimeSpectrum A, ∃ (i : ι) (q : PrimeSpectrum (B i)),
      PrimeSpectrum.comap (algebraMap A (B i)) q = p)
    {M N : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (φ : M →ₗ[A] N)
    (h : ∀ i, φ.lTensor (B i) = 0) : φ = 0 := by
  ext m
  by_contra hm
  let I : Ideal A := LinearMap.ker (LinearMap.toSpanSingleton A N (φ m))
  have hI : I ≠ ⊤ := fun h => hm (by simpa [I] using (Ideal.eq_top_iff_one I).1 h)
  obtain ⟨p, hp, hIp⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨i, q, hq⟩ := hB ⟨p, hp.isPrime⟩
  let j : A ⧸ I →ₗ[A] N := I.liftQ (LinearMap.toSpanSingleton A N (φ m)) le_rfl
  have hj : Function.Injective j := LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  have h1 : (1 : B i) ⊗ₜ[A] (Ideal.Quotient.mk I 1) = 0 := by
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := B i) j hj
    have e : j (Ideal.Quotient.mk I 1) = φ m :=
      (Submodule.liftQ_apply I (LinearMap.toSpanSingleton A N (φ m)) 1).trans (by simp)
    rw [LinearMap.lTensor_tmul, e, map_zero, ← LinearMap.lTensor_tmul, h i, LinearMap.zero_apply]
  have h2 : (1 : B i) ∈ I.map (algebraMap A (B i)) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_one, ← EmbeddingLike.map_eq_zero_iff
      (f := Algebra.TensorProduct.quotIdealMapEquivTensorQuot (B i) I), map_one]
    exact h1
  have h3 : I.map (algebraMap A (B i)) ≤ q.asIdeal := by
    rw [Ideal.map_le_iff_le_comap]
    refine hIp.trans (le_of_eq ?_)
    exact (congrArg PrimeSpectrum.asIdeal hq).symm
  exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (h3 h2))

/-- The same statement for quasi-coherent modules on `Spec R`. -/
theorem eq_zero_of_flat_cover_spec {R : CommRingCat.{u}} {ι : Type*} (B : ι → CommRingCat.{u})
    (f : ∀ i, R ⟶ B i) (hf : ∀ i, (f i).hom.Flat)
    (hB : ∀ p : Spec R, ∃ (i : ι) (q : Spec (B i)), Spec.map (f i) q = p)
    {M N : (Spec R).Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (φ : M ⟶ N)
    (h : ∀ i, (Scheme.Modules.pullback (Spec.map (f i))).map φ = 0) : φ = 0 := by
  let a := (Scheme.Modules.fromTildeΓNatTrans (R := R)).app M
  let b := (Scheme.Modules.fromTildeΓNatTrans (R := R)).app N
  have ha : IsIso a := inferInstanceAs (IsIso (Scheme.Modules.fromTildeΓ M))
  have hb : IsIso b := inferInstanceAs (IsIso (Scheme.Modules.fromTildeΓ N))
  let ψ := moduleSpecΓFunctor.map φ
  have hφ : a ≫ φ = (tilde.functor R).map ψ ≫ b :=
    (Scheme.Modules.fromTildeΓNatTrans.naturality φ).symm
  suffices hψ : ψ = 0 by
    rw [← cancel_epi a, hφ, hψ, Functor.map_zero, zero_comp, comp_zero]
  have key : ∀ i, (ModuleCat.extendScalars.{u, u, u} (f i).hom).map ψ = 0 := by
    intro i
    have h1 : (Scheme.Modules.pullback (Spec.map (f i))).map ((tilde.functor R).map ψ) = 0 := by
      have e : (tilde.functor R).map ψ = a ≫ φ ≫ inv b := by
        rw [← Category.assoc, hφ, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      rw [e, Functor.map_comp, Functor.map_comp, h i, zero_comp, comp_zero]
    have h2 := (pullbackTildeIso R (B i) (f i)).hom.naturality ψ
    simp only [Functor.comp_map] at h2
    rw [h1, zero_comp] at h2
    apply (tilde.functor (B i)).map_injective
    rw [Functor.map_zero, ← cancel_epi ((pullbackTildeIso R (B i) (f i)).hom.app _), ← h2,
      comp_zero]
  let : ∀ i, Algebra R (B i) := fun i => (f i).hom.toAlgebra
  have : ∀ i, Module.Flat R (B i) := hf
  refine ModuleCat.hom_ext (linearMap_eq_zero_of_flat_cover (fun i => B i) hB ψ.hom fun i => ?_)
  refine LinearMap.ext fun x => ?_
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (key i)) x

variable {S S' : Scheme.{u}} (g : S' ⟶ S) [Flat g] [Surjective g]

/-- Let `g` be flat and surjective. A morphism of quasi-coherent modules whose inverse image by `g`
is zero is zero. -/
theorem eq_zero_of_pullback_map_eq_zero {M N : S.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (φ : M ⟶ N) (h : (Scheme.Modules.pullback g).map φ = 0) : φ = 0 := by
  refine Scheme.Modules.hom_eq_zero_of_pullback_ι_map_eq_zero
    (fun V : S.affineOpens => V.val) (iSup_affineOpens_eq_top S) φ ?_
  rintro ⟨V, hV⟩
  have hV : IsAffineOpen V := hV
  refine Scheme.Modules.pullback_ι_map_eq_zero_of_fromSpec hV φ ?_
  have hM := Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback hV.fromSpec M
  have hN := Stacks.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback hV.fromSpec N
  let ι := {W : S'.Opens // IsAffineOpen W ∧ W ≤ g ⁻¹ᵁ V}
  refine eq_zero_of_flat_cover_spec (ι := ι) (fun W => Γ(S', W.val))
    (fun W => g.appLE V W.val W.property.2)
    (fun W => g.flat_appLE hV W.property.1 W.property.2) (fun p => ?_) _ fun W => ?_
  · obtain ⟨x, hx⟩ := g.surjective (hV.fromSpec p)
    have hxV : x ∈ g ⁻¹ᵁ V := by
      change g x ∈ V
      rw [hx]
      exact hV.range_fromSpec.le ⟨p, rfl⟩
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ :=
      S'.isBasis_affineOpens.exists_subset_of_mem_open hxV (g ⁻¹ᵁ V).isOpen
    have hW : IsAffineOpen W := hW
    have hWV : W ≤ g ⁻¹ᵁ V := hWV
    obtain ⟨q, hq⟩ : x ∈ Set.range hW.fromSpec := by
      rw [hW.range_fromSpec]
      exact hxW
    refine ⟨⟨W, hW, hWV⟩, q, hV.fromSpec.isOpenEmbedding.injective ?_⟩
    rw [← hx, ← hq, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
      hV.SpecMap_appLE_fromSpec g hW hWV]
  · rw [← Scheme.Modules.pullback_comp_map_eq_zero_iff,
      hV.SpecMap_appLE_fromSpec g W.property.1 W.property.2,
      Scheme.Modules.pullback_comp_map_eq_zero_iff, h, Functor.map_zero]

/-- vuys5SNs2eQ-6217 (1:43:37) [prop] Let `g : S' ⟶ S` be flat and surjective, `M ↦ M' = g^* M`. The
functor `g^*` is exact; on the quasi-coherent modules it is faithful, that is
`Hom(M, N) ⟶ Hom(M', N')` is injective, and conservative. -/
@[buffalo "vuys5SNs2eQ-6217"]
theorem prop_6217_scheme :
    (PreservesFiniteLimits (Scheme.Modules.pullback g) ∧
      PreservesFiniteColimits (Scheme.Modules.pullback g)) ∧
    ∀ (M N : S.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent],
      Function.Injective (fun φ : M ⟶ N => (Scheme.Modules.pullback g).map φ) ∧
      ∀ φ : M ⟶ N, IsIso ((Scheme.Modules.pullback g).map φ) → IsIso φ := by
  have hl : PreservesFiniteLimits (Scheme.Modules.pullback g) :=
    preservesFiniteLimits_modulesPullback_of_flat g
  have hr : PreservesFiniteColimits (Scheme.Modules.pullback g) :=
    have : PreservesColimitsOfSize.{u, u} (Scheme.Modules.pullback g) :=
      (Scheme.Modules.pullbackPushforwardAdjunction g).leftAdjoint_preservesColimits
    PreservesColimitsOfSize.preservesFiniteColimits _
  refine ⟨⟨hl, hr⟩, fun M N _ _ => ⟨fun φ ψ h => ?_, fun φ h => ?_⟩⟩
  · rw [← sub_eq_zero]
    refine eq_zero_of_pullback_map_eq_zero g _ ?_
    rw [Functor.map_sub]
    exact sub_eq_zero.2 h
  · have hk : (kernel φ).IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_kernel φ ‹_› ‹_›
    have hc : (cokernel φ).IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_cokernel φ ‹_› ‹_›
    have h1 : kernel.ι φ = 0 := by
      refine eq_zero_of_pullback_map_eq_zero g _ ?_
      rw [← cancel_mono ((Scheme.Modules.pullback g).map φ), ← Functor.map_comp,
        kernel.condition, Functor.map_zero, zero_comp]
    have h2 : cokernel.π φ = 0 := by
      refine eq_zero_of_pullback_map_eq_zero g _ ?_
      rw [← cancel_epi ((Scheme.Modules.pullback g).map φ), ← Functor.map_comp,
        cokernel.condition, Functor.map_zero, comp_zero]
    have := Preadditive.mono_of_kernel_zero h1
    have := Preadditive.epi_of_cokernel_zero h2
    exact isIso_of_mono_of_epi φ

/-- Let `g` be flat and surjective and `N₁`, `N₂` quasi-coherent submodules of `M`. If
`N₁' ⊆ N₂'` in `M'`, then `N₁ ⊆ N₂`. -/
theorem subobject_le_of_pullback {M N₁ N₂ : S.Modules} [M.IsQuasicoherent] [N₁.IsQuasicoherent]
    [N₂.IsQuasicoherent] (i₁ : N₁ ⟶ M) (i₂ : N₂ ⟶ M) [Mono i₂]
    (h : ∃ k, k ≫ (Scheme.Modules.pullback g).map i₂ = (Scheme.Modules.pullback g).map i₁) :
    ∃ k, k ≫ i₂ = i₁ := by
  obtain ⟨k, hk⟩ := h
  have hc : (cokernel i₂).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_cokernel i₂ ‹_› ‹_›
  have h1 : i₁ ≫ cokernel.π i₂ = 0 := by
    refine eq_zero_of_pullback_map_eq_zero g _ ?_
    rw [Functor.map_comp, ← hk, Category.assoc, ← Functor.map_comp, cokernel.condition,
      Functor.map_zero, comp_zero]
  exact ⟨Abelian.monoLift i₂ i₁ h1, Abelian.monoLift_comp i₂ i₁ h1⟩

/-- vuys5SNs2eQ-1230 (20:30) [prop] and 10195 (2:49:55) [prop] (first assertion) If `g` is
faithfully flat, `g^*` is exact and faithful on the quasi-coherent modules, and two quasi-coherent
submodules `N₁`, `N₂` of `M` whose inverse images in `M'` are equal are equal. -/
@[buffalo "vuys5SNs2eQ-1230", buffalo "vuys5SNs2eQ-10195"]
theorem prop_1230_scheme :
    (PreservesFiniteLimits (Scheme.Modules.pullback g) ∧
      PreservesFiniteColimits (Scheme.Modules.pullback g)) ∧
    (∀ (M N : S.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent],
      Function.Injective (fun φ : M ⟶ N => (Scheme.Modules.pullback g).map φ)) ∧
    ∀ {M N₁ N₂ : S.Modules} [M.IsQuasicoherent] [N₁.IsQuasicoherent] [N₂.IsQuasicoherent]
      (i₁ : N₁ ⟶ M) (i₂ : N₂ ⟶ M) [Mono i₁] [Mono i₂]
      (e : (Scheme.Modules.pullback g).obj N₁ ≅ (Scheme.Modules.pullback g).obj N₂),
      e.hom ≫ (Scheme.Modules.pullback g).map i₂ = (Scheme.Modules.pullback g).map i₁ →
        ∃ k : N₁ ≅ N₂, k.hom ≫ i₂ = i₁ := by
  refine ⟨(prop_6217_scheme g).1, fun M N _ _ => ((prop_6217_scheme g).2 M N).1, ?_⟩
  intro M N₁ N₂ _ _ _ i₁ i₂ _ _ e he
  obtain ⟨a, ha⟩ := subobject_le_of_pullback g i₁ i₂ ⟨e.hom, he⟩
  obtain ⟨b, hb⟩ := subobject_le_of_pullback g i₂ i₁ ⟨e.inv, by rw [← he, e.inv_hom_id_assoc]⟩
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · rw [← cancel_mono i₁, Category.assoc, hb, ha, Category.id_comp]
  · rw [← cancel_mono i₂, Category.assoc, ha, hb, Category.id_comp]

end Buffalo.AG.Part08
