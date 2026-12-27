/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Presentable.StrongGenerator
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.ObjectProperty.FiniteLimits
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.LargeColimits
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.CategoryTheory.Presentable.Type
public import Mathlib.CategoryTheory.Presentable.Adjunction
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.GroupTheory.FinitelyPresentedGroup
public import Mathlib.Algebra.Module.FinitePresentation
public import Buffalo.CategoryTheory.TheoryExamples
import Grothendieck.Attr

/-!
# Buffalo, topos theory: finitely presented groups and modules

We prove that the finitely presentable objects of the category of groups (respectively of the
category of modules over a ring) are the finitely presented groups (respectively modules) in the
usual sense: entry 4gynb9uTEE4-22570 of `docs/buffalo-topos/index.tex`.

By a theorem of Mathlib, in a category with small colimits and a strong generator `G` which is
finitely presentable, the finitely presentable objects are obtained from `G` by finite colimits; we
only have to check that the finitely presented groups and modules are stable under finite
coproducts and coequalizers, and conversely.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 6:16:10
-/

@[expose] public section

universe w v u

open CategoryTheory Limits Opposite Functor

attribute [local instance] Cardinal.fact_isRegular_aleph0

namespace Buffalo.Topos.Envelope

noncomputable section

section General

variable {C : Type u} [Category.{v} C]

/-- A property stable under finite coproducts and coequalizers is stable under finite colimits. -/
theorem isClosedUnderColimitsOfShape_of_coequalizers [HasFiniteColimits C] (Q : ObjectProperty C)
    [Q.IsClosedUnderColimitsOfShape (Discrete.{0} PEmpty)] [Q.IsClosedUnderBinaryCoproducts]
    [Q.IsClosedUnderColimitsOfShape WalkingParallelPair] (J : Type w) [SmallCategory J]
    [FinCategory J] : Q.IsClosedUnderColimitsOfShape J := by
  have := ObjectProperty.IsClosedUnderBinaryCoproducts.closedUnderIsomorphisms Q
  have := ObjectProperty.IsClosedUnderFiniteCoproducts.mk' (P := Q)
  have := hasFiniteCoproducts_of_has_binary_and_initial (C := Q.FullSubcategory)
  have := hasFiniteColimits_of_hasCoequalizers_and_finite_coproducts (C := Q.FullSubcategory)
  have : PreservesFiniteCoproducts Q.ι :=
    ⟨fun n => PreservesFiniteCoproducts.of_preserves_binary_and_initial Q.ι (Fin n)⟩
  have := preservesFiniteColimits_of_preservesCoequalizers_and_finiteCoproducts Q.ι
  exact Q.isClosedUnderColimitsOfShape_of_preservesColimitsOfShape_ι J

/-- In a category with small colimits, if `G` is a finitely presentable strong generator, every
finitely presentable object has the properties of `G` which are stable under finite colimits. -/
theorem isFinitelyPresentable_le [HasColimitsOfSize.{w, w} C] [LocallySmall.{w} C]
    [HasFiniteColimits C] {P Q : ObjectProperty C}
    [ObjectProperty.Small.{w} P] (hP : P.IsStrongGenerator)
    (hP' : P ≤ ObjectProperty.isFinitelyPresentable.{w} C) (hQ : P ≤ Q)
    [Q.IsClosedUnderColimitsOfShape (Discrete.{0} PEmpty)] [Q.IsClosedUnderBinaryCoproducts]
    [Q.IsClosedUnderColimitsOfShape WalkingParallelPair] :
    ObjectProperty.isFinitelyPresentable.{w} C ≤ Q := by
  have := ObjectProperty.IsClosedUnderBinaryCoproducts.closedUnderIsomorphisms Q
  rw [ObjectProperty.isFinitelyPresentable_eq_isCardinalPresentable] at hP' ⊢
  rw [IsStrongGenerator.colimitsCardinalClosure_eq_isCardinalPresentable hP hP']
  refine ObjectProperty.colimitsCardinalClosure_le _ _ (fun J _ hJ => ?_) hQ
  have : Finite (Arrow J) := (hasCardinalLT_aleph0_iff _).1 hJ
  have : FinCategory J := (Arrow.finite_iff J).1 this |>.some
  exact isClosedUnderColimitsOfShape_of_coequalizers Q J

/-- An object with a presentation `F₁ ⇉ F₀ ⟶ X` by finitely presentable objects is finitely
presentable. -/
theorem isFinitelyPresentable_of_cofork [LocallySmall.{w} C] {X Y : C} {f g : X ⟶ Y}
    {c : Cofork f g} (hc : IsColimit c) (hX : IsFinitelyPresentable.{w} X)
    (hY : IsFinitelyPresentable.{w} Y) : IsFinitelyPresentable.{w} c.pt := by
  have (k : WalkingParallelPair) :
      IsCardinalPresentable ((parallelPair f g).obj k) Cardinal.aleph0.{w} := by
    cases k <;> assumption
  exact isCardinalPresentable_of_isColimit c hc Cardinal.aleph0.{w}
    ((hasCardinalLT_aleph0_iff _).2 inferInstance)

/-- The stability of a property under binary coproducts can be checked on one coproduct for each
pair of objects. -/
theorem closedUnderBinaryCoproducts_of (Q : ObjectProperty C) [Q.IsClosedUnderIsomorphisms]
    (h : ∀ X Y : C, Q X → Q Y → ∃ c : BinaryCofan X Y, Nonempty (IsColimit c) ∧ Q c.pt) :
    Q.IsClosedUnderBinaryCoproducts where
  colimitsOfShape_le := by
    rintro Z ⟨p⟩
    obtain ⟨c, ⟨hc⟩, h⟩ := h _ _ (p.prop_diag_obj ⟨.left⟩) (p.prop_diag_obj ⟨.right⟩)
    exact Q.prop_of_iso (((IsColimit.precomposeHomEquiv (diagramIsoPair p.diag) c).symm
      hc).coconePointUniqueUpToIso p.isColimit) h

/-- The stability of a property under coequalizers can be checked on one coequalizer for each pair
of parallel arrows. -/
theorem closedUnderCoequalizers_of (Q : ObjectProperty C) [Q.IsClosedUnderIsomorphisms]
    (h : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), Q X → Q Y →
      ∃ c : Cofork f g, Nonempty (IsColimit c) ∧ Q c.pt) :
    Q.IsClosedUnderColimitsOfShape WalkingParallelPair where
  colimitsOfShape_le := by
    rintro Z ⟨p⟩
    obtain ⟨c, ⟨hc⟩, h⟩ := h (p.diag.map .left) (p.diag.map .right)
      (p.prop_diag_obj .zero) (p.prop_diag_obj .one)
    exact Q.prop_of_iso (((IsColimit.precomposeHomEquiv (diagramIsoParallelPair p.diag) c).symm
      hc).coconePointUniqueUpToIso p.isColimit) h

end General

section Groups

/-- The coequalizer of two homomorphisms of groups. -/
def grpCofork {G H : GrpCat.{u}} (f g : G ⟶ H) (S : Set H)
    (hS : ∀ x, (f.hom x : H ⧸ Subgroup.normalClosure S) = g.hom x) : Cofork f g :=
  Cofork.ofπ (P := GrpCat.of (H ⧸ Subgroup.normalClosure S))
    (GrpCat.ofHom (QuotientGroup.mk' (Subgroup.normalClosure S))) (by
      ext x
      exact hS x)

/-- `H / N` is the coequalizer of `f, g` if `N` is the normal closure of a set of elements whose
images in every group in which `f` and `g` become equal are trivial. -/
def grpCoforkIsColimit {G H : GrpCat.{u}} (f g : G ⟶ H) (S : Set H)
    (hS : ∀ x, (f.hom x : H ⧸ Subgroup.normalClosure S) = g.hom x)
    (hS' : ∀ {K : GrpCat.{u}} (k : H ⟶ K), f ≫ k = g ≫ k → ∀ s ∈ S, k.hom s = 1) :
    IsColimit (grpCofork f g S hS) :=
  Cofork.IsColimit.mk _
    (fun s => GrpCat.ofHom (X := H ⧸ Subgroup.normalClosure S)
      (QuotientGroup.lift _ s.π.hom
      (Subgroup.normalClosure_le_normal (N := s.π.hom.ker) (hS' s.π s.condition))))
    (fun s => by
      ext x
      rfl)
    (fun s m hm => by
      ext x
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.normalClosure S) x
      exact ConcreteCategory.congr_hom hm x)

theorem freeGroup_isFinitelyPresentable (α : Type u) [Finite α] :
    IsFinitelyPresentable.{u} (GrpCat.of (FreeGroup α)) := by
  have : IsCardinalPresentable α Cardinal.aleph0.{u} :=
    HasCardinalLT.isCardinalPresentable ((hasCardinalLT_aleph0_iff _).2 inferInstance)
  have : (forget GrpCat.{u}).IsCardinalAccessible Cardinal.aleph0.{u} :=
    Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.2 inferInstance
  exact GrpCat.adj.isCardinalPresentable_leftAdjoint_obj Cardinal.aleph0.{u} α

/-- The finitely presented groups, in the usual sense. -/
abbrev isFPGrp : ObjectProperty GrpCat.{u} := fun G => Group.IsFinitelyPresented G

theorem isFinitelyPresentable_of_isFPGrp {G : GrpCat.{u}} (hG : isFPGrp G) :
    IsFinitelyPresentable.{u} G := by
  obtain ⟨n, φ, hφ, T, hT, hT'⟩ := hG
  let e : FreeGroup (ULift.{u} (Fin n)) ≃* FreeGroup (Fin n) := FreeGroup.freeGroupCongr Equiv.ulift
  let S : Set (FreeGroup (ULift.{u} (Fin n))) := e ⁻¹' T
  have hS : Finite S := hT.preimage e.injective.injOn
  let F₁ := GrpCat.of (FreeGroup S)
  let F₀ := GrpCat.of (FreeGroup (ULift.{u} (Fin n)))
  let f : F₁ ⟶ F₀ := GrpCat.ofHom (FreeGroup.lift (fun s => s.val))
  let g : F₁ ⟶ F₀ := GrpCat.ofHom 1
  let ψ : FreeGroup (ULift.{u} (Fin n)) →* G := φ.comp e.toMonoidHom
  have hψ : Function.Surjective ψ := hφ.comp e.surjective
  have hker : Subgroup.normalClosure S = ψ.ker := by
    have h₁ : e '' S = T := Set.image_preimage_eq _ e.surjective
    have h₂ : ψ.ker = φ.ker.comap e.toMonoidHom := rfl
    rw [h₂, ← hT', ← h₁]
    have := Subgroup.map_normalClosure S e.toMonoidHom e.surjective
    refine Eq.trans ?_ (congrArg (Subgroup.comap e.toMonoidHom) this)
    exact (Subgroup.comap_map_eq_self_of_injective e.injective _).symm
  have hS₁ (x : F₁) : (f.hom x : F₀ ⧸ Subgroup.normalClosure S) = g.hom x := by
    have : (QuotientGroup.mk' (Subgroup.normalClosure S)).comp f.hom =
        (QuotientGroup.mk' (Subgroup.normalClosure S)).comp g.hom := by
      refine FreeGroup.ext_hom _ _ (fun s => ?_)
      have hf : f.hom (.of s) = s.val := FreeGroup.lift_apply_of
      change (f.hom (.of s) : F₀ ⧸ Subgroup.normalClosure S) = 1
      rw [hf]
      exact (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure s.property)
    exact DFunLike.congr_fun this x
  have hc := grpCoforkIsColimit f g S hS₁ (fun k hk s hs => by
    have := ConcreteCategory.congr_hom hk (FreeGroup.of ⟨s, hs⟩)
    change k.hom (f.hom (.of ⟨s, hs⟩)) = k.hom 1 at this
    have hf : f.hom (.of ⟨s, hs⟩) = s := FreeGroup.lift_apply_of
    rwa [hf, _root_.map_one] at this)
  have h := isFinitelyPresentable_of_cofork.{u} hc (freeGroup_isFinitelyPresentable S)
    (freeGroup_isFinitelyPresentable _)
  let i : (grpCofork f g S hS₁).pt ≅ G := MulEquiv.toGrpIso
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψ hψ))
  exact isCardinalPresentable_of_iso i _

instance : isFPGrp.{u}.IsClosedUnderIsomorphisms where
  of_iso e _ := Group.IsFinitelyPresented.equiv e.groupIsoToMulEquiv

instance : isFPGrp.{u}.ContainsZero where
  exists_zero := ⟨GrpCat.of PUnit, GrpCat.isZero_of_subsingleton _,
    inferInstanceAs (Group.IsFinitelyPresented PUnit)⟩

instance : isFPGrp.{u}.IsClosedUnderBinaryCoproducts :=
  closedUnderBinaryCoproducts_of _ (fun G H (_ : Group.IsFinitelyPresented G)
    (_ : Group.IsFinitelyPresented H) => ⟨BinaryCofan.mk (P := GrpCat.of (Monoid.Coprod G H))
      (GrpCat.ofHom Monoid.Coprod.inl) (GrpCat.ofHom Monoid.Coprod.inr),
      ⟨BinaryCofan.IsColimit.mk _ (fun f g => GrpCat.ofHom (Monoid.Coprod.lift f.hom g.hom))
        (fun f g => by ext x; exact Monoid.Coprod.lift_apply_inl f.hom g.hom x)
        (fun f g => by ext x; exact Monoid.Coprod.lift_apply_inr f.hom g.hom x)
        (fun f g m h₁ h₂ => by
          refine GrpCat.hom_ext (Monoid.Coprod.hom_ext (M := G) (N := H) ?_ ?_)
          · ext x
            exact (ConcreteCategory.congr_hom h₁ x).trans
              (Monoid.Coprod.lift_apply_inl f.hom g.hom x).symm
          · ext x
            exact (ConcreteCategory.congr_hom h₂ x).trans
              (Monoid.Coprod.lift_apply_inr f.hom g.hom x).symm)⟩,
      inferInstanceAs (Group.IsFinitelyPresented (Monoid.Coprod G H))⟩)

instance : isFPGrp.{u}.IsClosedUnderColimitsOfShape WalkingParallelPair :=
  closedUnderCoequalizers_of _ (fun G H f g hG (hH : Group.IsFinitelyPresented H) => by
    obtain ⟨n, φ, hφ, -⟩ := hG
    let x (i : Fin n) : G := φ (.of i)
    let S : Set H := Set.range (fun i => (f.hom (x i))⁻¹ * g.hom (x i))
    have hS (y : G) : (f.hom y : H ⧸ Subgroup.normalClosure S) = g.hom y := by
      let q := QuotientGroup.mk' (Subgroup.normalClosure S)
      have h : (q.comp f.hom).comp φ = (q.comp g.hom).comp φ := by
        ext i
        exact QuotientGroup.eq.2 (Subgroup.subset_normalClosure ⟨i, rfl⟩)
      obtain ⟨y, rfl⟩ := hφ y
      exact DFunLike.congr_fun h y
    refine ⟨grpCofork f g S hS, ⟨grpCoforkIsColimit f g S hS ?_⟩, ?_⟩
    · rintro K k hk _ ⟨i, rfl⟩
      have := ConcreteCategory.congr_hom hk (x i)
      change k.hom (f.hom (x i)) = k.hom (g.hom (x i)) at this
      rw [_root_.map_mul, _root_.map_inv, this, inv_mul_cancel]
    · change Group.IsFinitelyPresented (H ⧸ Subgroup.normalClosure S)
      exact Group.IsFinitelyPresented.quotient (G := H) _ ⟨S, Set.finite_range _, rfl⟩)

/-- The group `ℤ` is a strong generator of the category of groups. -/
theorem isStrongGenerator_int : (ObjectProperty.singleton
    (GrpCat.of (FreeGroup PUnit.{u + 1}))).IsStrongGenerator := by
  let k {G : GrpCat.{u}} (x : G) : GrpCat.of (FreeGroup PUnit.{u + 1}) ⟶ G :=
    GrpCat.ofHom (FreeGroup.lift (fun _ => x))
  have hk {G : GrpCat.{u}} (x : G) : (k x).hom (.of PUnit.unit) = x := FreeGroup.lift_apply_of
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨fun G H f g h => ?_, fun G H i _ hi => ?_⟩
  · ext x
    have := ConcreteCategory.congr_hom (h _
      (ObjectProperty.ofObj_apply _ PUnit.unit) (k x)) (.of PUnit.unit)
    change f.hom ((k x).hom _) = g.hom ((k x).hom _) at this
    rwa [hk] at this
  · refine (ConcreteCategory.isIso_iff_bijective i).2
      ⟨(GrpCat.mono_iff_injective i).1 inferInstance, fun y => ?_⟩
    obtain ⟨h, hh⟩ := hi _ (ObjectProperty.ofObj_apply _ PUnit.unit) (k y)
    refine ⟨h.hom (.of PUnit.unit), ?_⟩
    exact (ConcreteCategory.congr_hom hh (.of PUnit.unit)).trans (hk y)

instance : HasColimits GrpCat.{u} := by
  let _ : Reflective (forget₂ GrpCat.{u} MonCat.{u}) := ⟨_, envelopingGroupAdj⟩
  exact hasColimits_of_reflective (forget₂ GrpCat.{u} MonCat.{u})

/-- 4gynb9uTEE4-22570 (6:16:10) [ex] In the category of groups, the finitely presentable objects are
the groups finitely presented in the usual sense; ... -/
@[buffalo "4gynb9uTEE4-22570"]
theorem grp_isFinitelyPresentable_iff (G : GrpCat.{u}) :
    IsFinitelyPresentable.{u} G ↔ Group.IsFinitelyPresented G := by
  refine ⟨isFinitelyPresentable_le.{u} (Q := isFPGrp) isStrongGenerator_int ?_ ?_ G,
    isFinitelyPresentable_of_isFPGrp⟩
  · rintro _ ⟨⟩
    exact freeGroup_isFinitelyPresentable PUnit
  · rintro _ ⟨⟩
    exact inferInstanceAs (Group.IsFinitelyPresented (FreeGroup PUnit))

end Groups

section Modules

variable {R : Type u} [Ring R]

/-- The coequalizer of two linear maps. -/
def modCofork {M N : ModuleCat.{u} R} (f g : M ⟶ N) : Cofork f g :=
  Cofork.ofπ (P := ModuleCat.of R (N ⧸ LinearMap.range (f.hom - g.hom)))
    (ModuleCat.ofHom (Submodule.mkQ (LinearMap.range (f.hom - g.hom)))) (by
      ext x
      exact (Submodule.Quotient.eq _).2 ⟨x, rfl⟩)

/-- `N / Im(f - g)` is the coequalizer of `f` and `g`. -/
def modCoforkIsColimit {M N : ModuleCat.{u} R} (f g : M ⟶ N) : IsColimit (modCofork f g) :=
  Cofork.IsColimit.mk _
    (fun s => ModuleCat.ofHom (X := N ⧸ LinearMap.range (f.hom - g.hom))
      (Submodule.liftQ _ s.π.hom (by
        rintro _ ⟨x, rfl⟩
        have := ConcreteCategory.congr_hom s.condition x
        change s.π.hom (f.hom x) = s.π.hom (g.hom x) at this
        rw [LinearMap.mem_ker, LinearMap.sub_apply, _root_.map_sub, this, sub_self])))
    (fun s => by
      ext x
      rfl)
    (fun s m hm => by
      ext x
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range (f.hom - g.hom)) x
      exact ConcreteCategory.congr_hom hm x)

theorem freeModule_isFinitelyPresentable (α : Type u) [Finite α] :
    IsFinitelyPresentable.{u} (ModuleCat.of R (α →₀ R)) := by
  have : IsCardinalPresentable α Cardinal.aleph0.{u} :=
    HasCardinalLT.isCardinalPresentable ((hasCardinalLT_aleph0_iff _).2 inferInstance)
  have : (forget (ModuleCat.{u} R)).IsCardinalAccessible Cardinal.aleph0.{u} :=
    Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.2 inferInstance
  exact (ModuleCat.adj R).isCardinalPresentable_leftAdjoint_obj Cardinal.aleph0.{u} α

variable (R) in
/-- The finitely presented modules, in the usual sense. -/
abbrev isFPMod : ObjectProperty (ModuleCat.{u} R) := fun M => Module.FinitePresentation R M

theorem isFinitelyPresentable_of_isFPMod {M : ModuleCat.{u} R} (hM : isFPMod R M) :
    IsFinitelyPresentable.{u} M := by
  have : Module.FinitePresentation R M := hM
  obtain ⟨n, φ, hφ⟩ := Module.Finite.exists_fin' R M
  let e := (Finsupp.linearEquivFunOnFinite R R (ULift.{u} (Fin n))).trans
    (LinearEquiv.funCongrLeft R R Equiv.ulift.symm)
  let F₀ := ModuleCat.of R (ULift.{u} (Fin n) →₀ R)
  let ψ : (ULift.{u} (Fin n) →₀ R) →ₗ[R] M := φ.comp e.toLinearMap
  have hψ : Function.Surjective ψ := hφ.comp e.surjective
  obtain ⟨S, hS⟩ := Module.FinitePresentation.fg_ker ψ hψ
  let F₁ := ModuleCat.of R (S →₀ R)
  let f : F₁ ⟶ F₀ := ModuleCat.ofHom (Finsupp.linearCombination R (fun s : S => s.val))
  let g : F₁ ⟶ F₀ := ModuleCat.ofHom 0
  have hker : LinearMap.range (f.hom - g.hom) = LinearMap.ker ψ := by
    have : f.hom - g.hom = Finsupp.linearCombination R (fun s : S => s.val) := sub_zero _
    rw [this, Finsupp.range_linearCombination, ← hS, Subtype.range_coe_subtype]
    rfl
  have h := isFinitelyPresentable_of_cofork.{u} (modCoforkIsColimit f g)
    (freeModule_isFinitelyPresentable _) (freeModule_isFinitelyPresentable _)
  let i : (modCofork f g).pt ≅ M := LinearEquiv.toModuleIso
    ((Submodule.quotEquivOfEq _ _ hker).trans (ψ.quotKerEquivOfSurjective hψ))
  exact isCardinalPresentable_of_iso i _

instance : (isFPMod R).IsClosedUnderIsomorphisms where
  of_iso e h := (LinearEquiv.finitePresentation_iff e.toLinearEquiv).1 h

instance : (isFPMod R).ContainsZero where
  exists_zero := ⟨ModuleCat.of R PUnit, ModuleCat.isZero_of_subsingleton _,
    inferInstanceAs (Module.FinitePresentation R PUnit.{u + 1})⟩

instance : (isFPMod R).IsClosedUnderBinaryCoproducts :=
  closedUnderBinaryCoproducts_of _ (fun M N (_ : Module.FinitePresentation R M)
    (_ : Module.FinitePresentation R N) => ⟨BinaryCofan.mk (P := ModuleCat.of R (M × N))
      (ModuleCat.ofHom (LinearMap.inl R M N)) (ModuleCat.ofHom (LinearMap.inr R M N)),
      ⟨BinaryCofan.IsColimit.mk _ (fun f g => ModuleCat.ofHom (LinearMap.coprod f.hom g.hom))
        (fun f g => ModuleCat.hom_ext (LinearMap.coprod_inl f.hom g.hom))
        (fun f g => ModuleCat.hom_ext (LinearMap.coprod_inr f.hom g.hom))
        (fun f g m h₁ h₂ => by
          refine ModuleCat.hom_ext (LinearMap.prod_ext ?_ ?_)
          · exact (congrArg ModuleCat.Hom.hom h₁).trans (LinearMap.coprod_inl f.hom g.hom).symm
          · exact (congrArg ModuleCat.Hom.hom h₂).trans (LinearMap.coprod_inr f.hom g.hom).symm)⟩,
      inferInstanceAs (Module.FinitePresentation R (M × N))⟩)

instance : (isFPMod R).IsClosedUnderColimitsOfShape WalkingParallelPair :=
  closedUnderCoequalizers_of _ (fun M N f g (hM : Module.FinitePresentation R M)
    (hN : Module.FinitePresentation R N) => ⟨modCofork f g, ⟨modCoforkIsColimit f g⟩, by
      change Module.FinitePresentation R (N ⧸ LinearMap.range (f.hom - g.hom))
      refine Module.finitePresentation_of_surjective
        (Submodule.mkQ _) (Submodule.mkQ_surjective _) ?_
      rw [Submodule.ker_mkQ]
      rw [LinearMap.range_eq_map]
      exact Module.Finite.fg_top.map _⟩)

variable (R) in
/-- `R` is a strong generator of the category of `R`-modules. -/
theorem isStrongGenerator_ring : (ObjectProperty.singleton
    (ModuleCat.of R (PUnit.{u + 1} →₀ R))).IsStrongGenerator := by
  let k {M : ModuleCat.{u} R} (x : M) : ModuleCat.of R (PUnit.{u + 1} →₀ R) ⟶ M :=
    ModuleCat.ofHom (Finsupp.linearCombination R (fun _ => x))
  have hk {M : ModuleCat.{u} R} (x : M) : (k x).hom (Finsupp.single PUnit.unit 1) = x :=
    (Finsupp.linearCombination_single R _ _).trans (one_smul _ _)
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨fun M N f g h => ?_, fun M N i _ hi => ?_⟩
  · ext x
    have := ConcreteCategory.congr_hom (h _
      (ObjectProperty.ofObj_apply _ PUnit.unit) (k x)) (Finsupp.single PUnit.unit 1)
    change f.hom ((k x).hom _) = g.hom ((k x).hom _) at this
    rwa [hk] at this
  · refine (ConcreteCategory.isIso_iff_bijective i).2
      ⟨(ModuleCat.mono_iff_injective i).1 inferInstance, fun y => ?_⟩
    obtain ⟨h, hh⟩ := hi _ (ObjectProperty.ofObj_apply _ PUnit.unit) (k y)
    refine ⟨h.hom (Finsupp.single PUnit.unit 1), ?_⟩
    exact (ConcreteCategory.congr_hom hh (Finsupp.single PUnit.unit (1 : R))).trans (hk y)

/-- ... and in the category of modules over a ring, they are the modules finitely presented in the
usual sense. -/
@[buffalo "4gynb9uTEE4-22570"]
theorem module_isFinitelyPresentable_iff (M : ModuleCat.{u} R) :
    IsFinitelyPresentable.{u} M ↔ Module.FinitePresentation R M := by
  refine ⟨isFinitelyPresentable_le.{u} (Q := isFPMod R) (isStrongGenerator_ring R) ?_ ?_ M,
    isFinitelyPresentable_of_isFPMod⟩
  · rintro _ ⟨⟩
    exact freeModule_isFinitelyPresentable PUnit
  · rintro _ ⟨⟩
    exact inferInstanceAs (Module.FinitePresentation R (PUnit →₀ R))

end Modules

end

end Buffalo.Topos.Envelope
