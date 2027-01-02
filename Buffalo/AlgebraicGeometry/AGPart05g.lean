/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.GroupTheory.GroupAction.Defs
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Basic
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 05: torsors and free quotients

On an arbitrary site: a torsor under a sheaf of groups `G` is locally isomorphic to `G`; if `G`
acts freely on a sheaf of sets `F`, the sheaf quotient `T = F/G` exists and `F` is a torsor under
`G` over `T`.

## References

* the Buffalo lectures on algebraic geometry (1973), 13 June 1973, video `thSz9ZHDK9o`,
  8:37:12 and 8:38:19 (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory Opposite

universe w v u

namespace Buffalo.AG.Part05

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- thSz9ZHDK9o-31032 (8:37:12) [def] A torsor under a sheaf of groups `G` on a site (Tau Ceti's
`Sheaf.Torsor`: a sheaf with a simply transitive action of `G`, which has sections locally) is
locally isomorphic to `G`: every object `U` has a covering by objects `V` over which there is a
section `p`, and `g ↦ g • p` is then a bijection of `G(W)` with `P(W)`, for all `W ⟶ V`,
compatible with restrictions. For `𝔾_m`, take the Zariski site of the schemes over `S`. -/
@[buffalo "thSz9ZHDK9o-31032"]
theorem def_31032_locallyTrivial {G : Sheaf J GrpCat.{w}} (P : Sheaf.Torsor G) (U : C) :
    ∃ R ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), R f → ∃ p : P.sheaf.obj.obj (op V),
      (∀ ⦃W : C⦄ (g : W ⟶ V),
        Function.Bijective fun a : G.obj.obj (op W) => a • P.sheaf.obj.map g.op p) ∧
      ∀ ⦃W W' : C⦄ (g : W ⟶ V) (h : W' ⟶ W) (a : G.obj.obj (op W)),
        P.sheaf.obj.map h.op (a • P.sheaf.obj.map g.op p) =
          G.obj.map h.op a • P.sheaf.obj.map (h ≫ g).op p := by
  refine ⟨_, P.coversTop U, ?_⟩
  rintro V f ⟨⟨W, ⟨q⟩⟩, ⟨b⟩⟩
  refine ⟨P.sheaf.obj.map b.op q, fun W g => ⟨?_, fun x => ?_⟩, fun W W' g h a => ?_⟩
  · exact P.smul_left_injective _
  · exact MulAction.exists_smul_eq _ _ x
  · rw [P.map_smul, op_comp, P.sheaf.obj.map_comp]
    rfl

section FreeAction

variable (G : Sheaf J GrpCat.{w}) (F : Sheaf J (Type w))
  [∀ U : Cᵒᵖ, MulAction (G.obj.obj U) (F.obj.obj U)]
  (hmap : ∀ ⦃U V : Cᵒᵖ⦄ (f : U ⟶ V) (g : G.obj.obj U) (x : F.obj.obj U),
    F.obj.map f (g • x) = G.obj.map f g • F.obj.map f x)

/-- The presheaf of orbits `U ↦ F(U)/G(U)` of an action of a sheaf of groups. -/
def orbitPresheaf : Cᵒᵖ ⥤ Type w where
  obj U := MulAction.orbitRel.Quotient (G.obj.obj U) (F.obj.obj U)
  map {U V} f := ↾Quotient.map (sa := MulAction.orbitRel (G.obj.obj U) (F.obj.obj U))
    (sb := MulAction.orbitRel (G.obj.obj V) (F.obj.obj V)) (F.obj.map f) (by
      rintro _ y ⟨g, rfl⟩
      exact ⟨G.obj.map f g, (hmap f g y).symm⟩)
  map_id U := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    obtain ⟨x, rfl⟩ := Quotient.exists_rep x
    exact congrArg (Quotient.mk _) (ConcreteCategory.congr_hom (F.obj.map_id U) x)
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    obtain ⟨x, rfl⟩ := Quotient.exists_rep x
    exact congrArg (Quotient.mk _) (ConcreteCategory.congr_hom (F.obj.map_comp f g) x)

/-- The projection of `F` on the presheaf of orbits. -/
def toOrbitPresheaf : F.obj ⟶ orbitPresheaf G F hmap where
  app _ := ↾fun x => Quotient.mk _ x
  naturality _ _ _ := rfl

variable [HasSheafify J (Type w)]

/-- The quotient sheaf `F/G`. -/
noncomputable def quotientSheaf : Sheaf J (Type w) :=
  (presheafToSheaf J (Type w)).obj (orbitPresheaf G F hmap)

/-- The projection `F ⟶ F/G`. -/
noncomputable def quotientSheafMap : F ⟶ quotientSheaf G F hmap :=
  ⟨toOrbitPresheaf G F hmap ≫ toSheafify J _⟩

/-- The projection `F ⟶ F/G` is the quotient of `F` by `G` in the category of sheaves of sets:
every morphism from `F` to a sheaf which is invariant under `G` factors uniquely through it. -/
theorem existsUnique_quotientSheafMap_comp (H : Sheaf J (Type w)) (φ : F ⟶ H)
    (hφ : ∀ (U : Cᵒᵖ) (g : G.obj.obj U) (x : F.obj.obj U), φ.hom.app U (g • x) = φ.hom.app U x) :
    ∃! ψ : quotientSheaf G F hmap ⟶ H, quotientSheafMap G F hmap ≫ ψ = φ := by
  let ψ₀ : orbitPresheaf G F hmap ⟶ H.obj :=
    { app := fun U => ↾Quotient.lift (φ.hom.app U) (by
        rintro _ y ⟨g, rfl⟩
        exact hφ U g y)
      naturality := fun U V f => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        obtain ⟨x, rfl⟩ := Quotient.exists_rep x
        exact NatTrans.naturality_apply φ.hom f x }
  have h₀ : toOrbitPresheaf G F hmap ≫ ψ₀ = φ.hom := rfl
  refine ⟨⟨sheafifyLift J ψ₀ H.property⟩, ?_, fun ψ hψ => ?_⟩
  · refine Sheaf.hom_ext ?_
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ h₀)
    exact congrArg (toOrbitPresheaf G F hmap ≫ ·) (toSheafify_sheafifyLift J ψ₀ H.property)
  · refine Sheaf.hom_ext (sheafifyLift_unique J ψ₀ H.property ψ.hom ?_)
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
    obtain ⟨x, rfl⟩ := Quotient.exists_rep x
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (·.hom) hψ) U) x

variable [J.WEqualsLocallyBijective (Type w)]

include hmap in
/-- thSz9ZHDK9o-31099 (8:38:19) [prop] If a sheaf of groups `G` acts freely on a sheaf of sets `F`
on a site, then `F` is a torsor under `G_T` over the quotient sheaf `T = F/G`: the projection
`π : F ⟶ T` is an epimorphism of sheaves, and `(g, x) ↦ (g • x, x)` is an isomorphism
`G × F ≃ F ×_T F`, i.e. two sections of `F` have the same image in `T` if and only if they are
conjugate by a unique section of `G`. (`T` is the quotient in the category of sheaves of sets:
`existsUnique_quotientSheafMap_comp`.) -/
@[buffalo "thSz9ZHDK9o-31099"]
theorem prop_31099_sheaf
    (hfree : ∀ (U : Cᵒᵖ) (g : G.obj.obj U) (x : F.obj.obj U), g • x = x → g = 1) :
    Presheaf.IsLocallySurjective J (quotientSheafMap G F hmap).hom ∧
      ∀ (U : Cᵒᵖ) (x y : F.obj.obj U),
        (quotientSheafMap G F hmap).hom.app U x = (quotientSheafMap G F hmap).hom.app U y ↔
          ∃! g : G.obj.obj U, g • y = x := by
  have huniq : ∀ (U : Cᵒᵖ) (g h : G.obj.obj U) (y : F.obj.obj U), g • y = h • y → g = h := by
    intro U g h y e
    have h1 : (h⁻¹ * g) • y = y := by rw [mul_smul, e, inv_smul_smul]
    exact (inv_mul_eq_one.1 (hfree U _ y h1)).symm
  refine ⟨?_, fun U x y => ⟨fun h => ?_, ?_⟩⟩
  · have : Presheaf.IsLocallySurjective J (toOrbitPresheaf G F hmap) :=
      Presheaf.isLocallySurjective_of_surjective J _ fun U => Quotient.mk_surjective
    exact inferInstanceAs
      (Presheaf.IsLocallySurjective J (toOrbitPresheaf G F hmap ≫ toSheafify J _))
  · let x' : (orbitPresheaf G F hmap).obj U := Quotient.mk _ x
    let y' : (orbitPresheaf G F hmap).obj U := Quotient.mk _ y
    let R := Presheaf.equalizerSieve (F := orbitPresheaf G F hmap) x' y'
    have hR : R ∈ J U.unop :=
      Presheaf.equalizerSieve_mem (X := U) J (toSheafify J (orbitPresheaf G F hmap)) x' y' h
    have hloc : ∀ ⦃V : C⦄ (f : V ⟶ U.unop), R f →
        ∃ g : G.obj.obj (op V), g • F.obj.map f.op y = F.obj.map f.op x := fun V f hf =>
      Quotient.exact (s := MulAction.orbitRel (G.obj.obj (op V)) (F.obj.obj (op V))) hf
    choose γ hγ using hloc
    let G' := (sheafCompose J (forget GrpCat.{w})).obj G
    have hG := (isSheaf_iff_isSheaf_of_type J G'.obj).1 G'.property R hR
    have hF := (isSheaf_iff_isSheaf_of_type J F.obj).1 F.property R hR
    let c : Presieve.FamilyOfElements G'.obj R.arrows := fun V f hf => γ f hf
    have hc : c.Compatible := by
      rw [Presieve.compatible_iff_sieveCompatible]
      intro V W f g hf
      refine huniq (op W) _ _ (F.obj.map (g ≫ f).op y) ?_
      refine (hγ _ _).trans ?_
      have h2 : ∀ z : F.obj.obj U, F.obj.map (g ≫ f).op z = F.obj.map g.op (F.obj.map f.op z) :=
        fun z => ConcreteCategory.congr_hom (F.obj.map_comp f.op g.op) z
      rw [h2, h2]
      exact (congrArg (F.obj.map g.op) (hγ f hf)).symm.trans (hmap g.op _ _)
    obtain ⟨g, hg, -⟩ := hG c hc
    refine ⟨g, hF.isSeparatedFor.ext fun V f hf => ?_, fun g' hg' => ?_⟩
    · refine (hmap f.op g y).trans (Eq.trans ?_ (hγ f hf))
      exact congrArg (· • F.obj.map f.op y) (hg f hf)
    · refine hG.isSeparatedFor.ext fun V f hf => ?_
      refine Eq.trans ?_ (hg f hf).symm
      refine huniq (op V) _ _ (F.obj.map f.op y) ?_
      exact (hmap f.op g' y).symm.trans ((congrArg (F.obj.map f.op) hg').trans (hγ f hf).symm)
  · rintro ⟨g, rfl, -⟩
    refine congrArg ((toSheafify J (orbitPresheaf G F hmap)).app U) ?_
    exact Quotient.sound ⟨g, rfl⟩

end FreeAction

end Buffalo.AG.Part05
