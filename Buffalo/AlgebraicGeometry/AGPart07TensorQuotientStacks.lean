/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart07TwistFunctorStacks
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorEncodings
public import StacksFrontier.AlgebraicGeometry.ExternalTensorPullback.ComparisonSections
public import StacksFrontier.AlgebraicGeometry.GradedAlgebraTwist.Basic
public import StacksFrontier.AlgebraicGeometry.Modules.TensorStalkGenerators
public import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.SectionsBaseChange
public import StacksFrontier.AlgebraicGeometry.RelativeVeryAmpleTwist.AdjointEpi

/-!
# Buffalo, algebraic geometry, part 07: quotients of inverse images of tensor products

Let `j : V ⟶ Y` be the inclusion of an open subscheme and let `g` be a section of a module `F` over
`V`. For a morphism `h : Z ⟶ Y` which factors through `V`, a quotient `h^*(E ⊗ F) ⟶ N` gives the
morphism `h^*E ⟶ N`, `x ↦ q(x ⊗ g)`. This file has the definition of this morphism, its
compatibility with the inverse images, and its value for the tensor product of two quotients. It is
used for the Segre embedding.

## Main results

* `Buffalo.AG.Part07.TensorQuotient.pullbackQuotient_tensor`: the inverse image of a tensor product
  of quotients.
* `Buffalo.AG.Part07.TensorQuotient.transport_comp_tensor`: `x ↦ α(x) ⊗ β(g)`.
* `Buffalo.AG.Part07.TensorQuotient.exists_mem_nonvanishingLocusOn_tmul`: a quotient of
  `h^*(E ⊗ F)` is generated, locally, by the image of a section `e ⊗ g`.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Stacks.AlgebraicGeometry.GradedAlgebraTwist
open Stacks.NonvanishingLocusRestrict (nonvanishingLocusOn)

universe u

namespace Buffalo.AG.Part07.TensorQuotient

section Tensor

variable {X : Scheme.{u}}

/-- The tensor product `M ⊗ K ⟶ M' ⊗ K'` of two morphisms. -/
def tensorMor {M M' K K' : X.Modules} (a : M ⟶ M') (b : K ⟶ K') :
    (twistFunctor K).obj M ⟶ (twistFunctor K').obj M' :=
  (twistFunctor K).map a ≫ twistMap M' b

/-- The section `x ⊗ y` of `M ⊗ K` given by two sections. -/
def tmulSection (M K : X.Modules) (U : X.Opens) (x : M.val.obj (op U)) (y : K.val.obj (op U)) :
    ((twistFunctor K).obj M).val.obj (op U) :=
  Stacks.SheafOfModules.tensorSectionsAt X.sheaf.obj X.ringCatSheaf.property (op U) M K x y

theorem tensorMor_app {M M' K K' : X.Modules} (a : M ⟶ M') (b : K ⟶ K') (U : X.Opens)
    (x : M.val.obj (op U)) (y : K.val.obj (op U)) :
    (tensorMor a b).val.app (op U) (tmulSection M K U x y) =
      tmulSection M' K' U (a.val.app (op U) x) (b.val.app (op U) y) :=
  Stacks.RingedSpace.tensorSheaf_map_unit_tmul X.toRingedSpace a b (op U) x y

theorem tensorMor_comp {M M' M'' K K' K'' : X.Modules} (a : M ⟶ M') (a' : M' ⟶ M'')
    (b : K ⟶ K') (b' : K' ⟶ K'') :
    tensorMor (a ≫ a') (b ≫ b') = tensorMor a b ≫ tensorMor a' b' := by
  have h₁ : twistMap M'' (b ≫ b') = twistMap M'' b ≫ twistMap M'' b' := Functor.map_comp _ b b'
  have h₂ := twistMap_naturality a' b
  rw [tensorMor, tensorMor, tensorMor, Functor.map_comp, h₁, Category.assoc, Category.assoc,
    reassoc_of% h₂]

theorem tensorMor_id (M K : X.Modules) : tensorMor (𝟙 M) (𝟙 K) = 𝟙 _ := by
  have h : twistMap M (𝟙 K) = 𝟙 _ := CategoryTheory.Functor.map_id _ K
  rw [tensorMor, CategoryTheory.Functor.map_id, h, Category.comp_id]

theorem epi_tensorMor {M M' K K' : X.Modules} (a : M ⟶ M') (b : K ⟶ K') [Epi a] [Epi b] :
    Epi (tensorMor a b) := by
  let O : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u} := ⟨X.sheaf.obj,
    Presheaf.isSheaf_of_isSheaf_comp _ (X.sheaf.obj) (forget₂ CommRingCat RingCat)
      (X.ringCatSheaf.property)⟩
  have ha : @Epi (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O)) _ _ _ a := ‹Epi a›
  have hb : @Epi (SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf O)) _ _ _ b := ‹Epi b›
  exact Stacks.SheafOfModules.TensorEncodings.epi_tensorSheafBifunctor_map _ O a b

/-- The isomorphism `M ⊗ K ≅ M' ⊗ K'` given by two isomorphisms. -/
def tensorMorIso {M M' K K' : X.Modules} (a : M ≅ M') (b : K ≅ K') :
    (twistFunctor K).obj M ≅ (twistFunctor K').obj M' where
  hom := tensorMor a.hom b.hom
  inv := tensorMor a.inv b.inv
  hom_inv_id := by rw [← tensorMor_comp, a.hom_inv_id, b.hom_inv_id, tensorMor_id]
  inv_hom_id := by rw [← tensorMor_comp, a.inv_hom_id, b.inv_hom_id, tensorMor_id]

/-- The global section `s` of `K`, restricted to an open subset. -/
abbrev restrictTop (K : X.Modules) (s : K.val.obj (op ⊤)) (U : X.Opens) : K.val.obj (op U) :=
  K.val.map (homOfLE le_top).op s

/-- The family of the restrictions of a global section. -/
def globalSections (K : X.Modules) (s : K.val.obj (op ⊤)) : K.sections :=
  PresheafOfModules.sectionsMk (fun U => restrictTop K s U.unop) fun _ _ f =>
    (ConcreteCategory.congr_hom (K.presheaf.map_comp (homOfLE le_top).op f) s).symm

/-- The morphism `M ⟶ M ⊗ K`, `x ↦ x ⊗ s`, given by a global section `s` of `K`. -/
def tmulRight (M K : X.Modules) (s : K.val.obj (op ⊤)) : M ⟶ (twistFunctor K).obj M :=
  (Stacks.SheafOfModules.Invertible.tensorProductRightUnitor X.sheaf.obj X.ringCatSheaf.property
      M).inv ≫
    tensorMap X.sheaf.obj X.ringCatSheaf.property (𝟙 M) (K.unitHomEquiv.symm (globalSections K s))

theorem tmulRight_app (M K : X.Modules) (s : K.val.obj (op ⊤)) (U : X.Opens)
    (x : M.val.obj (op U)) :
    (tmulRight M K s).val.app (op U) x = tmulSection M K U x (restrictTop K s U) := by
  change (tensorMap X.sheaf.obj X.ringCatSheaf.property (𝟙 M) _).val.app (op U)
    ((Stacks.SheafOfModules.Invertible.tensorProductRightUnitor X.sheaf.obj X.ringCatSheaf.property
      M).inv.val.app (op U) x) = _
  refine (congrArg _ (tensorSections_rightUnitorInvAt
    X.sheaf.obj X.ringCatSheaf.property (op U) M x)).trans ?_
  refine (tensorMap_app X.sheaf.obj X.ringCatSheaf.property (𝟙 M) _ (op U) x _).trans ?_
  exact congrArg (tmulSection M K U x) (one_smul (X.ringCatSheaf.obj.obj (op U)) _)

end Tensor

section Pullback

variable {X Y : Scheme.{u}}

/-- The inverse image of a section, as a section of the inverse image. -/
abbrev pullbackSection (h : X ⟶ Y) (M : Y.Modules) (U : Y.Opens) (x : M.val.obj (op U)) :
    ((Scheme.Modules.pullback h).obj M).val.obj (op (h ⁻¹ᵁ U)) :=
  Stacks.Tag01VSPullbackTensor.modulesPullbackUnit h M U x

/-- Two morphisms from an inverse image which agree on the inverse images of sections are equal. -/
theorem hom_ext_pullbackSection (h : X ⟶ Y) {M : Y.Modules} {N : X.Modules}
    (a b : (Scheme.Modules.pullback h).obj M ⟶ N)
    (hab : ∀ (U : Y.Opens) (x : M.val.obj (op U)),
      a.val.app (op (h ⁻¹ᵁ U)) (pullbackSection h M U x) =
        b.val.app (op (h ⁻¹ᵁ U)) (pullbackSection h M U x)) : a = b := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv M N).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  exact hab U x

theorem map_pullbackSection (h : X ⟶ Y) {M M' : Y.Modules} (a : M ⟶ M') (U : Y.Opens)
    (x : M.val.obj (op U)) :
    ((Scheme.Modules.pullback h).map a).val.app (op (h ⁻¹ᵁ U)) (pullbackSection h M U x) =
      pullbackSection h M' U (a.val.app (op U) x) :=
  congrArg (fun ρ : M ⟶ (Scheme.Modules.pushforward h).obj ((Scheme.Modules.pullback h).obj M') =>
    ρ.val.app (op U) x) ((Scheme.Modules.pullbackPushforwardAdjunction h).unit.naturality a).symm

theorem pullbackTwistIso_pullbackSection (h : X ⟶ Y) (M K : Y.Modules) (U : Y.Opens)
    (x : M.val.obj (op U)) (y : K.val.obj (op U)) :
    (pullbackTwistIso h M K).hom.val.app (op (h ⁻¹ᵁ U))
        (pullbackSection h _ U (tmulSection M K U x y)) =
      tmulSection _ _ (h ⁻¹ᵁ U) (pullbackSection h M U x) (pullbackSection h K U y) :=
  Stacks.Tag01VSPullbackTensor.schemePullbackTensorIso_hom_modulesPullbackUnit
    h M K U x y

theorem pullbackTwistIso_naturality₂ (h : X ⟶ Y) {M M' K K' : Y.Modules} (a : M ⟶ M')
    (b : K ⟶ K') :
    (Scheme.Modules.pullback h).map (tensorMor a b) ≫ (pullbackTwistIso h M' K').hom =
      (pullbackTwistIso h M K).hom ≫ tensorMor ((Scheme.Modules.pullback h).map a)
        ((Scheme.Modules.pullback h).map b) :=
  (Stacks.RingedSpace.comparisonNatTrans h.toLRSHom.toShHom).naturality
    ((a, b) : ((M, K) : _ × _) ⟶ (M', K'))

/-- The inverse image along `p` of `x ↦ x ⊗ s`, followed by the tensor product of two morphisms `a`
and `b`, is `a` followed by `x ↦ x ⊗ b(s)`. -/
theorem pullback_map_tmulRight (p : X ⟶ Y) (M K : Y.Modules) (s : K.val.obj (op ⊤))
    {L N : X.Modules} (a : (Scheme.Modules.pullback p).obj M ⟶ L)
    (b : (Scheme.Modules.pullback p).obj K ⟶ N) :
    (Scheme.Modules.pullback p).map (tmulRight M K s) ≫ (pullbackTwistIso p M K).hom ≫
        tensorMor a b =
      a ≫ tmulRight L N (b.val.app (op ⊤) (pullbackSection p K ⊤ s)) := by
  refine hom_ext_pullbackSection p _ _ fun U x => ?_
  change (tensorMor a b).val.app _ ((pullbackTwistIso p M K).hom.val.app _
    (((Scheme.Modules.pullback p).map (tmulRight M K s)).val.app _ (pullbackSection p M U x))) =
    (tmulRight L N _).val.app _ (a.val.app _ (pullbackSection p M U x))
  rw [map_pullbackSection, tmulRight_app, pullbackTwistIso_pullbackSection, tensorMor_app,
    tmulRight_app]
  refine congrArg (tmulSection L N (p ⁻¹ᵁ U) _) ?_
  have h₁ : pullbackSection p K U (restrictTop K s U) =
      restrictTop _ (pullbackSection p K ⊤ s) (p ⁻¹ᵁ U) :=
    PresheafOfModules.naturality_apply
      ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app K).val (homOfLE le_top).op s
  rw [h₁]
  exact PresheafOfModules.naturality_apply b.val (homOfLE le_top).op _

end Pullback

section Comp

/-- The comparison `p^* j^* ≅ h^*` for `p ≫ j = h`. -/
def compIso {Z V Y : Scheme.{u}} (p : Z ⟶ V) (j : V ⟶ Y) (h : Z ⟶ Y) (hp : p ≫ j = h) :
    Scheme.Modules.pullback j ⋙ Scheme.Modules.pullback p ≅ Scheme.Modules.pullback h :=
  Scheme.Modules.pullbackComp p j ≪≫ Scheme.Modules.pullbackCongr hp

theorem compIso_rfl {Z V Y : Scheme.{u}} (p : Z ⟶ V) (j : V ⟶ Y) :
    compIso p j (p ≫ j) rfl = Scheme.Modules.pullbackComp p j := by
  ext : 2
  simp [compIso, Scheme.Modules.pullbackCongr]

variable {A B C D : Scheme.{u}}

theorem compIso_assoc (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (ab : A ⟶ C) (hab : a ≫ b = ab)
    (bc : B ⟶ D) (hbc : b ≫ c = bc) (abc : A ⟶ D) (h₁ : a ≫ bc = abc) (h₂ : ab ≫ c = abc)
    (M : D.Modules) :
    (Scheme.Modules.pullback a).map ((compIso b c bc hbc).hom.app M) ≫
        (compIso a bc abc h₁).hom.app M =
      (compIso a b ab hab).hom.app ((Scheme.Modules.pullback c).obj M) ≫
        (compIso ab c abc h₂).hom.app M :=
  Stacks.Modules.pullbackComp_congr_assoc a b c ab hab bc hbc abc h₂ M

theorem compIso_assoc_inv (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (ab : A ⟶ C) (hab : a ≫ b = ab)
    (bc : B ⟶ D) (hbc : b ≫ c = bc) (abc : A ⟶ D) (h₁ : a ≫ bc = abc) (h₂ : ab ≫ c = abc)
    (M : D.Modules) :
    (compIso a bc abc h₁).inv.app M ≫
        (Scheme.Modules.pullback a).map ((compIso b c bc hbc).inv.app M) =
      (compIso ab c abc h₂).inv.app M ≫
        (compIso a b ab hab).inv.app ((Scheme.Modules.pullback c).obj M) := by
  have h : (Scheme.Modules.pullback a).mapIso ((compIso b c bc hbc).app M) ≪≫
        (compIso a bc abc h₁).app M =
      (compIso a b ab hab).app ((Scheme.Modules.pullback c).obj M) ≪≫
        (compIso ab c abc h₂).app M :=
    Iso.ext (compIso_assoc a b c ab hab bc hbc abc h₁ h₂ M)
  exact congrArg Iso.inv h

/-- The inverse image by `k` of a morphism `h^*M ⟶ N`, as a morphism from the inverse image of `M`
by `k ≫ h`. -/
def pullbackQuotient {M : C.Modules} {N : B.Modules} (k : A ⟶ B) {h : B ⟶ C} {h' : A ⟶ C}
    (hk : k ≫ h = h') (q : (Scheme.Modules.pullback h).obj M ⟶ N) :
    (Scheme.Modules.pullback h').obj M ⟶ (Scheme.Modules.pullback k).obj N :=
  (compIso k h h' hk).inv.app M ≫ (Scheme.Modules.pullback k).map q

instance epi_pullbackQuotient {M : C.Modules} {N : B.Modules} (k : A ⟶ B) {h : B ⟶ C}
    {h' : A ⟶ C} (hk : k ≫ h = h') (q : (Scheme.Modules.pullback h).obj M ⟶ N) [Epi q] :
    Epi (pullbackQuotient k hk q) := by
  unfold pullbackQuotient
  infer_instance

theorem pullbackQuotient_comp {M : C.Modules} {N N' : B.Modules} (k : A ⟶ B) {h : B ⟶ C}
    {h' : A ⟶ C} (hk : k ≫ h = h') (q : (Scheme.Modules.pullback h).obj M ⟶ N) (r : N ⟶ N') :
    pullbackQuotient k hk (q ≫ r) =
      pullbackQuotient k hk q ≫ (Scheme.Modules.pullback k).map r := by
  simp [pullbackQuotient]

theorem pullbackQuotient_pullbackQuotient {M : D.Modules} {N : C.Modules} (a : A ⟶ B) (b : B ⟶ C)
    {c : C ⟶ D} {ab : A ⟶ C} (hab : a ≫ b = ab) {bc : B ⟶ D} (hbc : b ≫ c = bc) {abc : A ⟶ D}
    (h₁ : a ≫ bc = abc) (h₂ : ab ≫ c = abc) (q : (Scheme.Modules.pullback c).obj M ⟶ N) :
    pullbackQuotient a h₁ (pullbackQuotient b hbc q) =
      pullbackQuotient ab h₂ q ≫ (compIso a b ab hab).inv.app N := by
  have h := compIso_assoc_inv a b c ab hab bc hbc abc h₁ h₂ M
  have n := (compIso a b ab hab).inv.naturality q
  change (compIso a bc abc h₁).inv.app M ≫ (Scheme.Modules.pullback a).map
    ((compIso b c bc hbc).inv.app M ≫ (Scheme.Modules.pullback b).map q) =
    ((compIso ab c abc h₂).inv.app M ≫ (Scheme.Modules.pullback ab).map q) ≫ _
  rw [Functor.map_comp, ← Category.assoc, h, Category.assoc, Category.assoc]
  exact whisker_eq _ n.symm

theorem pullbackQuotient_app {M : C.Modules} {N : B.Modules} (k : A ⟶ B) (h : B ⟶ C)
    (q : (Scheme.Modules.pullback h).obj M ⟶ N) (U : C.Opens) (x : M.val.obj (op U)) :
    (pullbackQuotient k rfl q).val.app (op ((k ≫ h) ⁻¹ᵁ U)) (pullbackSection (k ≫ h) M U x) =
      pullbackSection k N (h ⁻¹ᵁ U) (q.val.app (op (h ⁻¹ᵁ U)) (pullbackSection h M U x)) := by
  rw [pullbackQuotient, compIso_rfl]
  refine (congrArg (((Scheme.Modules.pullback k).map q).val.app _)
    (Stacks.Tag01VSPullbackTensor.modulesPullbackUnit_pullbackComp_inv k h M U x)).trans ?_
  exact map_pullbackSection k q (h ⁻¹ᵁ U) _

/-- The morphism `h^*M ⟶ h^*M'` given by a morphism `j^*M ⟶ j^*M'`, when `h` factors as
`p ≫ j`. -/
def transport {M M' : C.Modules} (p : A ⟶ B) {j : B ⟶ C} {h : A ⟶ C} (hp : p ≫ j = h)
    (c : (Scheme.Modules.pullback j).obj M ⟶ (Scheme.Modules.pullback j).obj M') :
    (Scheme.Modules.pullback h).obj M ⟶ (Scheme.Modules.pullback h).obj M' :=
  (compIso p j h hp).inv.app M ≫ (Scheme.Modules.pullback p).map c ≫ (compIso p j h hp).hom.app M'

theorem pullbackQuotient_transport {M M' : D.Modules} {N : B.Modules} (k : A ⟶ B) (p : B ⟶ C)
    {j : C ⟶ D} {h : B ⟶ D} (hp : p ≫ j = h) {kp : A ⟶ C} (hkp : k ≫ p = kp) {h' : A ⟶ D}
    (hk : k ≫ h = h') (hkp' : kp ≫ j = h')
    (c : (Scheme.Modules.pullback j).obj M ⟶ (Scheme.Modules.pullback j).obj M')
    (q : (Scheme.Modules.pullback h).obj M' ⟶ N) :
    pullbackQuotient k hk (transport p hp c ≫ q) =
      transport kp hkp' c ≫ pullbackQuotient k hk q := by
  have h₁ := compIso_assoc_inv k p j kp hkp h hp h' hk hkp' M
  have h₂ := compIso_assoc k p j kp hkp h hp h' hk hkp' M'
  have n : (compIso k p kp hkp).inv.app _ ≫ (Scheme.Modules.pullback k).map
      ((Scheme.Modules.pullback p).map c) = (Scheme.Modules.pullback kp).map c ≫
        (compIso k p kp hkp).inv.app _ := ((compIso k p kp hkp).inv.naturality c).symm
  have h₃ : (Scheme.Modules.pullback k).map ((compIso p j h hp).hom.app M') =
      (compIso k p kp hkp).hom.app _ ≫ (compIso kp j h' hkp').hom.app M' ≫
        (compIso k h h' hk).inv.app M' := by
    rw [← Category.assoc, ← h₂, Category.assoc, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  simp only [pullbackQuotient, transport, Functor.map_comp, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% n, h₃]
  simp only [Category.assoc]
  rw [Iso.inv_hom_id_app_assoc]

/-- The isomorphism `g^*(M ⊗ J) ≅ g^*M ⊗ g^*J` and the comparison `u^* f^* ≅ f'^*`. -/
theorem pullbackTwistIso_compIso (u : A ⟶ B) (f : B ⟶ C) (f' : A ⟶ C) (hu : u ≫ f = f')
    (M K : C.Modules) :
    (compIso u f f' hu).hom.app ((twistFunctor K).obj M) ≫ (pullbackTwistIso f' M K).hom =
      (Scheme.Modules.pullback u).map (pullbackTwistIso f M K).hom ≫
        (pullbackTwistIso u _ _).hom ≫
        tensorMor ((compIso u f f' hu).hom.app M) ((compIso u f f' hu).hom.app K) := by
  subst hu
  rw [compIso_rfl]
  exact pullbackTwistIso_comp u f M K

/-- The inverse image of the tensor product of two quotients is the tensor product of their inverse
images. -/
theorem pullbackQuotient_tensor (u : A ⟶ B) {f : B ⟶ C} {f' : A ⟶ C} (hu : u ≫ f = f')
    {M K : C.Modules} {L N : B.Modules} (α : (Scheme.Modules.pullback f).obj M ⟶ L)
    (β : (Scheme.Modules.pullback f).obj K ⟶ N) :
    pullbackQuotient u hu ((pullbackTwistIso f M K).hom ≫ tensorMor α β) =
      (pullbackTwistIso f' M K).hom ≫
        tensorMor (pullbackQuotient u hu α) (pullbackQuotient u hu β) ≫
          (pullbackTwistIso u L N).inv := by
  have h := pullbackTwistIso_compIso u f f' hu M K
  have n := pullbackTwistIso_naturality₂ u α β
  have h' : (pullbackTwistIso f' M K).hom ≫ tensorMor ((compIso u f f' hu).inv.app M)
      ((compIso u f f' hu).inv.app K) = (compIso u f f' hu).inv.app ((twistFunctor K).obj M) ≫
        (Scheme.Modules.pullback u).map (pullbackTwistIso f M K).hom ≫
          (pullbackTwistIso u _ _).hom := by
    rw [← cancel_epi ((compIso u f f' hu).hom.app ((twistFunctor K).obj M)), ← Category.assoc, h,
      Iso.hom_inv_id_app_assoc]
    simp only [Category.assoc]
    rw [← tensorMor_comp, Iso.hom_inv_id_app, Iso.hom_inv_id_app]
    refine whisker_eq _ ((whisker_eq _ (tensorMor_id _ _)).trans (Category.comp_id _))
  rw [pullbackQuotient, pullbackQuotient, pullbackQuotient, tensorMor_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% h', ← reassoc_of% n, Iso.hom_inv_id, Category.comp_id]

end Comp

section Section

variable {Y V : Scheme.{u}} (j : V ⟶ Y) (E F : Y.Modules)

/-- The morphism `j^*E ⟶ j^*(E ⊗ F)`, `x ↦ x ⊗ s`, for a global section `s` of `j^*F`. -/
def tmulSectionHom (s : ((Scheme.Modules.pullback j).obj F).val.obj (op ⊤)) :
    (Scheme.Modules.pullback j).obj E ⟶ (Scheme.Modules.pullback j).obj ((twistFunctor F).obj E) :=
  tmulRight _ _ s ≫ (pullbackTwistIso j E F).inv

variable {j E F} {Z : Scheme.{u}}

/-- For the tensor product of two quotients `α : h^*E ⟶ L` and `β : h^*F ⟶ N`, the morphism
`x ↦ α(x) ⊗ β(s)` factors through `α`. -/
theorem transport_comp_tensor (p : Z ⟶ V) {h : Z ⟶ Y} (hp : p ≫ j = h)
    (s : ((Scheme.Modules.pullback j).obj F).val.obj (op ⊤)) {L N : Z.Modules}
    (α : (Scheme.Modules.pullback h).obj E ⟶ L) (β : (Scheme.Modules.pullback h).obj F ⟶ N) :
    ∃ m : L ⟶ (twistFunctor N).obj L,
      transport p hp (tmulSectionHom j E F s) ≫ (pullbackTwistIso h E F).hom ≫ tensorMor α β =
        α ≫ m := by
  have h₁ := pullbackTwistIso_compIso p j h hp E F
  have h₂ := pullback_map_tmulRight p _ _ s ((compIso p j h hp).hom.app E ≫ α)
    ((compIso p j h hp).hom.app F ≫ β)
  refine ⟨tmulRight L N (((compIso p j h hp).hom.app F ≫ β).val.app (op ⊤)
    (pullbackSection p _ ⊤ s)), ?_⟩
  have h₃ := whisker_eq ((compIso p j h hp).inv.app E) h₂
  rw [Category.assoc, Iso.inv_hom_id_app_assoc] at h₃
  refine Eq.trans ?_ h₃
  rw [transport, tmulSectionHom, Functor.map_comp, tensorMor_comp]
  simp only [Category.assoc]
  rw [reassoc_of% h₁]
  refine whisker_eq _ (whisker_eq _ ?_)
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

end Section

section Generation

variable {Y Z : Scheme.{u}} {E F : Y.Modules}

/-- The section of the inverse image of `F` on an open subscheme given by a section over it. -/
def openSection (W : Y.Opens) (F : Y.Modules) (g : F.val.obj (op W)) :
    ((Scheme.Modules.pullback W.ι).obj F).val.obj (op ⊤) :=
  ((Scheme.Modules.pullback W.ι).obj F).val.map
    (homOfLE (show ⊤ ≤ W.ι ⁻¹ᵁ W from fun x _ => x.property)).op (pullbackSection W.ι F W g)

theorem restrictTop_openSection (W : Y.Opens) (F : Y.Modules) (g : F.val.obj (op W)) :
    restrictTop _ (openSection W F g) (W.ι ⁻¹ᵁ W) = pullbackSection W.ι F W g := by
  let M := (Scheme.Modules.pullback W.ι).obj F
  have h : ⊤ ≤ W.ι ⁻¹ᵁ W := fun x _ => x.property
  change M.presheaf.map (homOfLE le_top).op (M.presheaf.map (homOfLE h).op
    (pullbackSection W.ι F W g)) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
  rw [show homOfLE le_top ≫ homOfLE h = 𝟙 (W.ι ⁻¹ᵁ W) from Subsingleton.elim _ _, op_id,
    CategoryTheory.Functor.map_id]
  rfl

theorem tmulSectionHom_app (W : Y.Opens) (e : E.val.obj (op W)) (g : F.val.obj (op W)) :
    (tmulSectionHom W.ι E F (openSection W F g)).val.app (op (W.ι ⁻¹ᵁ W))
        (pullbackSection W.ι E W e) =
      pullbackSection W.ι ((twistFunctor F).obj E) W (tmulSection E F W e g) := by
  change (pullbackTwistIso W.ι E F).inv.val.app _ ((tmulRight _ _ _).val.app _ _) = _
  rw [tmulRight_app, restrictTop_openSection, ← pullbackTwistIso_pullbackSection]
  change ((pullbackTwistIso W.ι E F).hom ≫ (pullbackTwistIso W.ι E F).inv).val.app _ _ = _
  rw [Iso.hom_inv_id]
  rfl

theorem transport_app (W : Y.Opens) (p : Z ⟶ W) {h : Z ⟶ Y} (hp : p ≫ W.ι = h)
    (e : E.val.obj (op W)) (g : F.val.obj (op W)) :
    (transport p hp (tmulSectionHom W.ι E F (openSection W F g))).val.app (op (h ⁻¹ᵁ W))
        (pullbackSection h E W e) =
      pullbackSection h ((twistFunctor F).obj E) W (tmulSection E F W e g) := by
  subst hp
  rw [transport, compIso_rfl]
  change ((Scheme.Modules.pullbackComp p W.ι).hom.app _).val.app _
    (((Scheme.Modules.pullback p).map _).val.app _
      (((Scheme.Modules.pullbackComp p W.ι).inv.app E).val.app _ _)) = _
  refine (congrArg _ (congrArg _
    (Stacks.Tag01VSPullbackTensor.modulesPullbackUnit_pullbackComp_inv p W.ι E W e))).trans ?_
  refine (congrArg _ (map_pullbackSection p _ (W.ι ⁻¹ᵁ W) (pullbackSection W.ι E W e))).trans ?_
  rw [tmulSectionHom_app]
  exact Stacks.Tag01VSPullbackTensor.modulesPullbackUnit_pullbackComp_hom p W.ι _ W _

/-- If the image of the section `e ⊗ g` generates the invertible module `N`, then `x ↦ q(x ⊗ g)`
is surjective. -/
theorem epi_transport (W : Y.Opens) (p : Z ⟶ W) {h : Z ⟶ Y} (hp : p ≫ W.ι = h)
    (e : E.val.obj (op W)) (g : F.val.obj (op W)) {N : Z.Modules}
    [Stacks.Ample.IsInvertibleModule Z N]
    (q : (Scheme.Modules.pullback h).obj ((twistFunctor F).obj E) ⟶ N)
    (hq : ∀ z : Z, z ∈ nonvanishingLocusOn N (h ⁻¹ᵁ W)
      (q.val.app (op (h ⁻¹ᵁ W)) (pullbackSection h _ W (tmulSection E F W e g)))) :
    Epi (transport p hp (tmulSectionHom W.ι E F (openSection W F g)) ≫ q) := by
  refine Stacks.VeryAmpleGlue.epi_of_forall_mem_nonvanishingLocusOn _ fun z =>
    ⟨h ⁻¹ᵁ W, pullbackSection h E W e, ?_⟩
  change z ∈ nonvanishingLocusOn N (h ⁻¹ᵁ W) (q.val.app _ ((transport p hp _).val.app _ _))
  rw [transport_app]
  exact hq z

/-- Let `q : h^*(E ⊗ F) ⟶ N` be a quotient with `N` invertible. Every point has a neighbourhood on
which `N` is generated by the image of a section `e ⊗ g`. -/
theorem exists_mem_nonvanishingLocusOn_tmul (h : Z ⟶ Y) {N : Z.Modules}
    [Stacks.Ample.IsInvertibleModule Z N]
    (q : (Scheme.Modules.pullback h).obj ((twistFunctor F).obj E) ⟶ N) [Epi q] (z : Z) :
    ∃ (W : Y.Opens) (e : E.val.obj (op W)) (g : F.val.obj (op W)),
      z ∈ nonvanishingLocusOn N (h ⁻¹ᵁ W)
        (q.val.app (op (h ⁻¹ᵁ W)) (pullbackSection h _ W (tmulSection E F W e g))) := by
  let T : Y.Modules := (twistFunctor F).obj E
  let v : ∀ W : Y.Opens, Γ(T, W) → Γ(N, h ⁻¹ᵁ W) := fun W s =>
    q.val.app (op (h ⁻¹ᵁ W)) (pullbackSection h T W s)
  have hv_add (W : Y.Opens) (s t : Γ(T, W)) : v W (s + t) = v W s + v W t := by
    change ((Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv T N q).app W (s + t) = _
    exact map_add _ s t
  have hv_res {W W' : Y.Opens} (i : W' ≤ W) (s : Γ(T, W)) :
      v W' (T.presheaf.map (homOfLE i).op s) =
        N.presheaf.map (homOfLE (h.preimage_mono i)).op (v W s) :=
    ConcreteCategory.congr_hom
      (((Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv T N q).mapPresheaf.naturality
        (homOfLE i).op) s
  have hgerm {W W' : Y.Opens} (i : W' ≤ W) (s : Γ(T, W)) (hz : z ∈ h ⁻¹ᵁ W') :
      (N.presheaf.germ (h ⁻¹ᵁ W') z hz).hom (v W' (T.presheaf.map (homOfLE i).op s)) =
        (N.presheaf.germ (h ⁻¹ᵁ W) z (h.preimage_mono i hz)).hom (v W s) := by
    rw [hv_res]
    exact TopCat.Presheaf.germ_res_apply (C := Ab.{u}) N.presheaf _ z hz _
  by_contra hcon
  push Not at hcon
  have hpure (W : Y.Opens) (e : E.val.obj (op W)) (g : F.val.obj (op W)) (hz : z ∈ h ⁻¹ᵁ W) :
      (N.presheaf.germ (h ⁻¹ᵁ W) z hz).hom (v W (tmulSection E F W e g)) ∈
        Stacks.ModuleStalk.maximalSmul N z :=
    of_not_not fun hne => hcon W e g ⟨hz, hne⟩
  have hrep (t : TensorProduct (Y.presheaf.stalk (h z)) (E.presheaf.stalk (h z))
      (F.presheaf.stalk (h z))) : ∃ (W : Y.Opens) (hz : z ∈ h ⁻¹ᵁ W) (s : Γ(T, W)),
        (T.presheaf.germ W (h z) hz).hom s =
          (AlgebraicGeometry.tensorStalkEquiv E F (h z)).symm t ∧
        (N.presheaf.germ (h ⁻¹ᵁ W) z hz).hom (v W s) ∈ Stacks.ModuleStalk.maximalSmul N z := by
    induction t using TensorProduct.inductionOn with
    | tmul m n =>
      obtain ⟨U₁, h₁, e, rfl⟩ := E.presheaf.exists_germ_eq m
      obtain ⟨U₂, h₂, g, rfl⟩ := F.presheaf.exists_germ_eq n
      refine ⟨U₁ ⊓ U₂, ⟨h₁, h₂⟩, tmulSection E F _ (E.presheaf.map (homOfLE inf_le_left).op e)
        (F.presheaf.map (homOfLE inf_le_right).op g), ?_, hpure _ _ _ _⟩
      apply (AlgebraicGeometry.tensorStalkEquiv E F (h z)).injective
      rw [LinearEquiv.apply_symm_apply]
      refine (AlgebraicGeometry.tensorStalkEquiv_germ E F (h z) (U₁ ⊓ U₂) ⟨h₁, h₂⟩ _
        _).trans ?_
      congr 1
      · exact TopCat.Presheaf.germ_res_apply (C := Ab.{u}) E.presheaf _ _ _ _
      · exact TopCat.Presheaf.germ_res_apply (C := Ab.{u}) F.presheaf _ _ _ _
    | add t t' ht ht' =>
      obtain ⟨W, hz, s, hs, hm⟩ := ht
      obtain ⟨W', hz', s', hs', hm'⟩ := ht'
      refine ⟨W ⊓ W', ⟨hz, hz'⟩, T.presheaf.map (homOfLE inf_le_left).op s +
        T.presheaf.map (homOfLE inf_le_right).op s', ?_, ?_⟩
      · rw [map_add, map_add, ← hs, ← hs']
        congr 1
        · exact TopCat.Presheaf.germ_res_apply (C := Ab.{u}) T.presheaf _ _ _ _
        · exact TopCat.Presheaf.germ_res_apply (C := Ab.{u}) T.presheaf _ _ _ _
      · rw [hv_add, map_add]
        exact Submodule.add_mem _
          ((congrArg (· ∈ Stacks.ModuleStalk.maximalSmul N z)
            (hgerm inf_le_left s ⟨hz, hz'⟩)).mpr hm)
          ((congrArg (· ∈ Stacks.ModuleStalk.maximalSmul N z)
            (hgerm inf_le_right s' ⟨hz, hz'⟩)).mpr hm')
  let w := (Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv T N q
  have hw : ((Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv T N).symm w = q :=
    Equiv.symm_apply_apply _ _
  have : Epi (((Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv T N).symm w) := by
    rwa [hw]
  obtain ⟨W, -, s, hz, hs⟩ :=
    Stacks.Tag01VMVeryAmple.exists_mem_nonvanishingLocusOn_of_epi_adjoint h w z
  obtain ⟨W', hz', s', hs', hm⟩ := hrep (AlgebraicGeometry.tensorStalkEquiv E F (h z)
    ((T.presheaf.germ W (h z) hz).hom s))
  replace hs' := hs'.trans (LinearEquiv.symm_apply_apply _ _)
  obtain ⟨O, hO, i, i', hii⟩ := TopCat.Presheaf.germ_eq (C := Ab.{u}) T.presheaf (h z) hz' hz
    s' s hs'
  refine hs ?_
  have e₁ := hgerm i.le s' (show z ∈ h ⁻¹ᵁ O from hO)
  have e₂ := hgerm i'.le s (show z ∈ h ⁻¹ᵁ O from hO)
  have e₃ : T.presheaf.map (homOfLE i.le).op s' = T.presheaf.map (homOfLE i'.le).op s := hii
  rw [e₃] at e₁
  have e₄ := e₂.symm.trans e₁
  refine (congrArg (· ∈ Stacks.ModuleStalk.maximalSmul N z) e₄).mpr hm

end Generation

end Buffalo.AG.Part07.TensorQuotient

end
