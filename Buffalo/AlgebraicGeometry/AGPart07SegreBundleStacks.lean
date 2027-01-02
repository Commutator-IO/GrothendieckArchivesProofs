/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart07BundleTwistStacks
public import Buffalo.AlgebraicGeometry.AGPart07TensorQuotientStacks
public import StacksFrontier.AlgebraicGeometry.AmpleEventualGeneration.Basic
public import StacksFrontier.AlgebraicGeometry.ProjTwistMono.Trivialized
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 07: tensor products of very ample sheaves

Let `E` and `F` be quasi-coherent modules on `Y` and let `α : f^*E ⟶ L` and `β : f^*F ⟶ N` be
invertible quotients on `f : X ⟶ Y`. If the morphism `X ⟶ ℙ(E)` given by `α` is an immersion, so is
the morphism `X ⟶ ℙ(E ⊗ F)` given by `α ⊗ β`. With the two projections of `ℙ(E) ×_Y ℙ(F)` this is
the Segre morphism. The proof uses only the universal property of the bundles: on the open subset
of `ℙ(E ⊗ F)` where the image of a section `e ⊗ g` generates the fundamental sheaf, the quotient
`x ↦ x ⊗ g` defines a morphism to `ℙ(E)`, whose composition with `X ⟶ ℙ(E ⊗ F)` is the given
immersion.

## Main results

* `Buffalo.AG.Part07.isImmersion_of_classifies_tensor`: the statement above.
* `Buffalo.AG.Part07.prop_26511`: tensor products and positive powers of very ample sheaves.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es` (7:21:51)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.RelativeProj Stacks.Divisors Buffalo.AG.Part07.BundleQuotient
open Buffalo.AG.Part07.TensorQuotient
open Stacks.NonvanishingLocusRestrict (nonvanishingLocusOn)

universe u

namespace Buffalo.AG.Part07

section Segre

variable {X Y : Scheme.{u}} {f : X ⟶ Y} {E F : Y.Modules} [E.IsQuasicoherent] [F.IsQuasicoherent]
  [((twistFunctor F).obj E).IsQuasicoherent] {L N : X.Modules}

omit [F.IsQuasicoherent] in
/-- If the quotient `α : f^*E ⟶ L` defines an immersion `X ⟶ ℙ(E)` and if `α ⊗ β` is a quotient,
the morphism `X ⟶ ℙ(E ⊗ F)` defined by `α ⊗ β` is an immersion. -/
theorem isImmersion_of_classifies_tensor
    (hL : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L)
    (α : (Scheme.Modules.pullback f).obj E ⟶ L) (β : (Scheme.Modules.pullback f).obj F ⟶ N)
    (i : X ⟶ projectiveBundle Y E) [hi : IsImmersion i] (hiα : Classifies E i f α)
    (r : X ⟶ projectiveBundle Y ((twistFunctor F).obj E))
    (hr : Classifies ((twistFunctor F).obj E) r f
      ((pullbackTwistIso f E F).hom ≫ tensorMor α β)) : IsImmersion r := by
  let P := projectiveBundle Y ((twistFunctor F).obj E)
  let π : P ⟶ Y := projectiveBundleToBase Y ((twistFunctor F).obj E)
  let O : P.Modules := (tautologicalDatum ((twistFunctor F).obj E)).twist
  let τ : (Scheme.Modules.pullback π).obj ((twistFunctor F).obj E) ⟶ O :=
    (tautologicalDatum ((twistFunctor F).obj E)).univ
  have hO := (tautologicalDatum ((twistFunctor F).obj E)).invertible
  have hO' : Stacks.Ample.IsInvertibleModule P O := (isInvertibleModule_iff O).2 hO
  have : Epi τ := (tautologicalDatum ((twistFunctor F).obj E)).epi_univ
  suffices H : ∀ x : P, ∃ W : P.Opens, x ∈ W ∧ IsImmersion (r ∣_ W) by
    choose W hW h using H
    exact IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsImmersion) W
      (top_le_iff.1 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hW x⟩) h
  intro x
  obtain ⟨V, e, g, hx⟩ := exists_mem_nonvanishingLocusOn_tmul π τ x
  let W : P.Opens := ⟨_, Stacks.SectionPowerOpen.isOpen_nonvanishingLocusOn O (π ⁻¹ᵁ V)
    (τ.val.app (op (π ⁻¹ᵁ V)) (pullbackSection π _ V (tmulSection E F V e g)))⟩
  refine ⟨W, hx, ?_⟩
  let p : W.toScheme ⟶ V := IsOpenImmersion.lift V.ι (W.ι ≫ π) (by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact w.property.1)
  have hp : p ≫ V.ι = W.ι ≫ π := IsOpenImmersion.lift_fac _ _ _
  have hOW := isInvertible_pullback' W.ι O hO
  have hOW' : Stacks.Ample.IsInvertibleModule _ ((Scheme.Modules.pullback W.ι).obj O) :=
    (isInvertibleModule_iff _).2 hOW
  let q := pullbackQuotient W.ι (rfl : W.ι ≫ π = W.ι ≫ π) τ
  let φ := transport p hp (tmulSectionHom V.ι E F (openSection V F g)) ≫ q
  have hφ : Epi φ := by
    refine epi_transport V p hp e g q fun w => ?_
    have h₁ := pullbackQuotient_app W.ι π τ V (tmulSection E F V e g)
    have h₂ := (Set.ext_iff.1 (Stacks.NonvanishingLocusRestrict.preimage_nonvanishingLocusOn
      W.ι O (τ.val.app (op (π ⁻¹ᵁ V)) (pullbackSection π _ V (tmulSection E F V e g)))) w).1
      w.property
    exact (congrArg (fun s => w ∈ nonvanishingLocusOn _ ((W.ι ≫ π) ⁻¹ᵁ V) s) h₁).mpr h₂
  obtain ⟨y, hy⟩ := exists_classifies (E := E) (W.ι ≫ π) hOW φ
  let k := r ∣_ W
  let u := (r ⁻¹ᵁ W).ι
  have hku : k ≫ W.ι = u ≫ r := morphismRestrict_ι r W
  have hrπ : r ≫ π = f := hr.choose
  have hk : k ≫ W.ι ≫ π = u ≫ f := by rw [reassoc_of% hku, hrπ]
  have hy' := hy.pullback k hk
  have hq : Classifies _ W.ι (W.ι ≫ π) q := ⟨rfl, Iso.refl _, Category.comp_id _⟩
  have hq' := hq.pullback k hk
  have hr' := hr.pullback u (rfl : u ≫ f = u ≫ f)
  rw [hku] at hq'
  obtain ⟨j, hj⟩ := hr'.exists_iso hq'
  rw [pullbackQuotient_tensor] at hj
  have hkp : (k ≫ p) ≫ V.ι = u ≫ f := by rw [Category.assoc, hp, hk]
  obtain ⟨m, hm⟩ := transport_comp_tensor (k ≫ p) hkp (openSection V F g)
    (pullbackQuotient u rfl α) (pullbackQuotient u rfl β)
  let m' := m ≫ (pullbackTwistIso u L N).inv ≫ j.hom
  have key : pullbackQuotient k hk φ = pullbackQuotient u rfl α ≫ m' := by
    refine (pullbackQuotient_transport k p hp rfl hk hkp _ q).trans ?_
    rw [← hj]
    simp only [Category.assoc] at hm ⊢
    rw [reassoc_of% hm]
  have : Epi (pullbackQuotient u rfl α ≫ m') := by
    rw [← key]
    infer_instance
  have hm' : Epi m' := epi_of_epi (pullbackQuotient u rfl α) m'
  have h₁ := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _
    (isInvertible_pullback' u L hL)
  have h₂ := Stacks.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _
    (isInvertible_pullback' k _ hOW)
  have : IsIso m' := @Stacks.AlgebraicGeometry.ProjTwistMono.isIso_of_epi_of_isInvertible
    _ _ _ m' hm' h₁ h₂
  rw [key] at hy'
  have hc := (hiα.pullback u rfl).comp_iso (asIso m')
  have hyi : k ≫ y = u ≫ i := hy'.eq hc
  have : IsImmersion (k ≫ y) := by
    rw [hyi]
    infer_instance
  exact IsImmersion.of_comp k y

end Segre

section VeryAmple

open Stacks.Tag01VMVeryAmple Stacks.Ample Stacks.ProjectiveBundle
open Stacks.AlgebraicGeometry.RelativeProj
open MonoidalCategory

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.TensorSectionNonvanishing.isInvertibleModule_tensorObj

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- An invertible module is very ample relative to `f` if and only if it is the target of a
quotient of some `f^*E` which defines an immersion into `ℙ(E)`. -/
theorem isRelativelyVeryAmple_iff_classifies (L : X.Modules) [hL : IsInvertibleModule X L] :
    IsRelativelyVeryAmple f L ↔
      ∃ (E : Y.Modules) (_ : E.IsQuasicoherent) (i : X ⟶ projectiveBundle Y E)
        (α : (Scheme.Modules.pullback f).obj E ⟶ L),
        IsImmersion i ∧ Epi α ∧ Classifies E i f α := by
  constructor
  · rintro ⟨E, hE, i, him, hover, ⟨e⟩⟩
    have : E.IsQuasicoherent := hE
    let b := bundlePresentationIso E
    have hi' : (i ≫ b.hom) ≫ projectiveBundleToBase Y E = f := by
      rw [Category.assoc, bundlePresentationIso_hom_comp_toBase]
      exact hover
    let t : (Scheme.Modules.pullback (i ≫ b.hom)).obj (tautologicalDatum E).twist ≅ L :=
      (compIso (i ≫ b.hom) b.inv i (by simp)).app (twistOne E) ≪≫ e.symm
    have := (tautologicalDatum E).epi_univ
    refine ⟨E, hE, i ≫ b.hom, pullbackQuotient (i ≫ b.hom) hi' (tautologicalDatum E).univ ≫ t.hom,
      inferInstance, epi_comp _ _, hi', t, rfl⟩
  · rintro ⟨E, hE, i, α, him, -, hover, t, -⟩
    let b := bundlePresentationIso E
    refine isRelativelyVeryAmple_of_immersion f L E (i ≫ b.inv) inferInstance ?_
      (t.symm ≪≫ (compIso i b.inv (i ≫ b.inv) rfl).app (twistOne E))
    rw [Category.assoc]
    exact (whisker_eq i (bundlePresentationIso_inv_comp_toBase E)).trans hover

/-- If `L` is very ample relative to `f` and `N` is an invertible quotient of the inverse image of
a quasi-coherent module on `Y`, then `L ⊗ N` is very ample relative to `f`. -/
theorem isRelativelyVeryAmple_twist (L N : X.Modules) [IsInvertibleModule X L]
    [IsInvertibleModule X N] (hL : IsRelativelyVeryAmple f L) (F : Y.Modules)
    [F.IsQuasicoherent] (β : (Scheme.Modules.pullback f).obj F ⟶ N) [Epi β]
    [IsInvertibleModule X ((twistFunctor N).obj L)] :
    IsRelativelyVeryAmple f ((twistFunctor N).obj L) := by
  obtain ⟨E, hE, i, α, hi, hα, hc⟩ := (isRelativelyVeryAmple_iff_classifies f L).1 hL
  have hEF : ((twistFunctor F).obj E).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_tensorObj E F hE inferInstance
  have hq : Epi ((pullbackTwistIso f E F).hom ≫ tensorMor α β) := by
    have := epi_tensorMor α β
    exact epi_comp _ _
  obtain ⟨r, hr⟩ := exists_classifies f ((isInvertibleModule_iff _).1 inferInstance)
    ((pullbackTwistIso f E F).hom ≫ tensorMor α β)
  exact (isRelativelyVeryAmple_iff_classifies f _).2 ⟨_, hEF, r, _,
    isImmersion_of_classifies_tensor ((isInvertibleModule_iff _).1 inferInstance) α β i hc r hr,
    hq, hr⟩

/-- Oqhr-Gt66es-26511 (7:21:51) [prop] The tensor product of two invertible modules which are very
ample relative to `f : X ⟶ Y` is very ample relative to `f`, and so are the powers of positive
exponent of such a module. -/
@[buffalo "Oqhr-Gt66es-26511"]
theorem prop_26511 (L : X.Modules) [IsInvertibleModule X L] (hL : IsRelativelyVeryAmple f L) :
    (∀ (N : X.Modules) [IsInvertibleModule X N],
      IsRelativelyVeryAmple f N → IsRelativelyVeryAmple f (L ⊗ N : X.Modules)) ∧
    ∀ d : ℕ, 0 < d → IsRelativelyVeryAmple f (tensorPowModule X L (d : ℤ)) := by
  have congr {L₁ L₂ : X.Modules} [IsInvertibleModule X L₁] [IsInvertibleModule X L₂]
      (e : L₁ ≅ L₂) (h : IsRelativelyVeryAmple f L₁) : IsRelativelyVeryAmple f L₂ := by
    obtain ⟨E, hE, i, hi, hif, ⟨e₁⟩⟩ := h
    exact ⟨E, hE, i, hi, hif, ⟨e.symm ≪≫ e₁⟩⟩
  have key (L₁ L₂ : X.Modules) [IsInvertibleModule X L₁] [IsInvertibleModule X L₂]
      (h₁ : IsRelativelyVeryAmple f L₁) (h₂ : IsRelativelyVeryAmple f L₂) :
      IsRelativelyVeryAmple f (L₁ ⊗ L₂ : X.Modules) := by
    obtain ⟨F, hF, -, β, -, hβ, -⟩ := (isRelativelyVeryAmple_iff_classifies f L₂).1 h₂
    let e := (AlgebraicGeometry.SheafOfModules.tensorIso X.presheaf X.ringCatSheaf.property
      L₁ L₂).symm
    have hT : IsInvertibleModule X ((twistFunctor L₂).obj L₁) := (isInvertibleModule_iff _).2
      (isInvertible_twist _ _ ((isInvertibleModule_iff _).1 inferInstance)
        ((isInvertibleModule_iff _).1 inferInstance))
    exact congr e (isRelativelyVeryAmple_twist f L₁ L₂ h₁ F β)
  refine ⟨fun N _ hN => key L N hL hN, fun d hd => ?_⟩
  induction d, hd using Nat.le_induction with
  | base => exact congr (tensorPowModuleOneIso X L).symm hL
  | succ d _ ih =>
    refine congr (Stacks.AmpleEventualGeneration.tensorPowAdd (a := (d : ℤ)) (b := 1) ?_)
      (key _ _ ih (congr (tensorPowModuleOneIso X L).symm hL))
    push_cast
    rfl

end VeryAmple

end Buffalo.AG.Part07

end
