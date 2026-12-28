/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.SchemeTheoreticImage
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 08: descent of quotients and of closed subschemes

## Main results

* `Buffalo.AG.Part08.exists_descended_quotient`: let `F` be a fibred category given by a
  pseudofunctor for which `g : S' ⟶ S` is of effective descent, and `M` an object over `S`. A
  quotient `Q'` of `g^* M` comes from `S` as soon as the canonical isomorphisms between the inverse
  images of `g^* M` pass to `Q'`.
* `Buffalo.AG.Part08.prop_14094_closed`: for `g` faithfully flat and quasi-compact, the closed
  subschemes of `S` are the closed subschemes of `S'` with the same inverse images on `S' ×_S S'`.

## References

* the Buffalo lectures on algebraic geometry (1973), video `vuys5SNs2eQ` (3:54:54)
* Stacks Project, tags 023V and 081I
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Buffalo.AG.Part08

section Quotient

universe v' v u' u

open Bicategory CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}

/-- A commutative square between inverse images on `Y` gives a commutative square between inverse
images on `Y' ⟶ Y`. -/
theorem pullHom_comm {X₁ X₂ : C} {M₁ N₁ : F.obj (.mk (op X₁))} {M₂ N₂ : F.obj (.mk (op X₂))}
    {Y : C} {f₁ : Y ⟶ X₁} {f₂ : Y ⟶ X₂}
    (φ : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂)
    (ψ : (F.map f₁.op.toLoc).toFunctor.obj N₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj N₂)
    (α : M₁ ⟶ N₁) (β : M₂ ⟶ N₂)
    (h : (F.map f₁.op.toLoc).toFunctor.map α ≫ ψ = φ ≫ (F.map f₂.op.toLoc).toFunctor.map β)
    {Y' : C} (k : Y' ⟶ Y) (g₁ : Y' ⟶ X₁) (g₂ : Y' ⟶ X₂) (h₁ : k ≫ f₁ = g₁) (h₂ : k ≫ f₂ = g₂) :
    (F.map g₁.op.toLoc).toFunctor.map α ≫ pullHom ψ k g₁ g₂ h₁ h₂ =
      pullHom φ k g₁ g₂ h₁ h₂ ≫ (F.map g₂.op.toLoc).toFunctor.map β := by
  have n₁ := (F.mapComp' f₁.op.toLoc k.op.toLoc g₁.op.toLoc
    (by aesop)).hom.toNatTrans.naturality α
  have n₂ := (F.mapComp' f₂.op.toLoc k.op.toLoc g₂.op.toLoc
    (by aesop)).inv.toNatTrans.naturality β
  have h' := congrArg (F.map k.op.toLoc).toFunctor.map h
  rw [Functor.map_comp, Functor.map_comp] at h'
  unfold pullHom
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n₁).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ?_
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h').trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) n₂

variable {S S' : C} (g : S' ⟶ S)

/-- The canonical isomorphism between the inverse images of `g^* M` by two morphisms `p₁`, `p₂`
equalized by `g`. -/
abbrev canonicalIso (M : F.obj (.mk (op S))) {Y : C} (q : Y ⟶ S) (p₁ p₂ : Y ⟶ S')
    (h₁ : p₁ ≫ g = q) (h₂ : p₂ ≫ g = q) :
    (F.map p₁.op.toLoc).toFunctor.obj ((F.map g.op.toLoc).toFunctor.obj M) ⟶
      (F.map p₂.op.toLoc).toFunctor.obj ((F.map g.op.toLoc).toFunctor.obj M) :=
  ((F.toDescentData (fun _ : PUnit.{1} => g)).obj M).hom (i₁ := ⟨⟩) (i₂ := ⟨⟩) q p₁ p₂ h₁ h₂

/-- Suppose that `g` is a morphism of effective descent for the fibred category `F`. Let `Q'` be a
quotient of `g^* M` which remains a quotient after every base change `p : Y ⟶ S'`. If the canonical
isomorphisms `p₁^* g^* M ≅ p₂^* g^* M` pass to the quotients `p₁^* Q'`, `p₂^* Q'`, then `Q'` is the
inverse image of a quotient of `M`. -/
theorem exists_descended_quotient [(F.toDescentData (fun _ : PUnit.{1} => g)).IsEquivalence]
    (M : F.obj (.mk (op S))) {Q' : F.obj (.mk (op S'))}
    (π : (F.map g.op.toLoc).toFunctor.obj M ⟶ Q')
    (hπ : ∀ {Y : C} (p : Y ⟶ S'), Epi ((F.map p.op.toLoc).toFunctor.map π))
    (h : ∀ ⦃Y : C⦄ (q : Y ⟶ S) (p₁ p₂ : Y ⟶ S') (h₁ : p₁ ≫ g = q) (h₂ : p₂ ≫ g = q),
      ∃ φ : (F.map p₁.op.toLoc).toFunctor.obj Q' ⟶ (F.map p₂.op.toLoc).toFunctor.obj Q',
        (F.map p₁.op.toLoc).toFunctor.map π ≫ φ =
          canonicalIso g M q p₁ p₂ h₁ h₂ ≫ (F.map p₂.op.toLoc).toFunctor.map π) :
    ∃ (Q : F.obj (.mk (op S))) (a : M ⟶ Q) (e : (F.map g.op.toLoc).toFunctor.obj Q ≅ Q'),
      (F.map g.op.toLoc).toFunctor.map a ≫ e.hom = π := by
  choose φ hφ using h
  let D₀ := (F.toDescentData (fun _ : PUnit.{1} => g)).obj M
  let D : F.DescentData (fun _ : PUnit.{1} => g) :=
    { obj := fun _ => Q'
      hom := fun Y q i₁ i₂ p₁ p₂ h₁ h₂ => φ q p₁ p₂ h₁ h₂
      pullHom_hom := fun Y' Y k q q' hq i₁ i₂ p₁ p₂ h₁ h₂ g₁ g₂ hg₁ hg₂ => by
        have := hπ g₁
        rw [← cancel_epi ((F.map g₁.op.toLoc).toFunctor.map π)]
        refine (pullHom_comm _ _ π π (hφ q p₁ p₂ h₁ h₂) k g₁ g₂ hg₁ hg₂).trans ?_
        refine Eq.trans ?_ (hφ q' g₁ g₂ _ _).symm
        exact congrArg (· ≫ _) (D₀.pullHom_hom k q q' hq (i₁ := ⟨⟩) (i₂ := ⟨⟩) p₁ p₂ h₁ h₂ g₁ g₂
          hg₁ hg₂)
      hom_self := fun Y q i p hp => by
        have := hπ p
        rw [← cancel_epi ((F.map p.op.toLoc).toFunctor.map π)]
        refine (hφ q p p hp hp).trans ?_
        refine (congrArg (· ≫ _) (D₀.hom_self q (i := ⟨⟩) p hp)).trans ?_
        exact (Category.id_comp _).trans (Category.comp_id _).symm
      hom_comp := fun Y q i₁ i₂ i₃ p₁ p₂ p₃ h₁ h₂ h₃ => by
        have := hπ p₁
        rw [← cancel_epi ((F.map p₁.op.toLoc).toFunctor.map π)]
        refine Eq.trans ?_ (hφ q p₁ p₃ h₁ h₃).symm
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hφ q p₁ p₂ h₁ h₂)).trans ?_)
        refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hφ q p₂ p₃ h₂ h₃)).trans ?_)
        refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
        exact D₀.hom_comp q (i₁ := ⟨⟩) (i₂ := ⟨⟩) (i₃ := ⟨⟩) p₁ p₂ p₃ h₁ h₂ h₃ }
  let Θ : D₀ ⟶ D :=
    { hom := fun _ => π
      comm := fun Y q i₁ i₂ p₁ p₂ h₁ h₂ => hφ q p₁ p₂ h₁ h₂ }
  let T := F.toDescentData (fun _ : PUnit.{1} => g)
  let e : T.obj (T.objPreimage D) ≅ D := T.objObjPreimageIso D
  let e' : (F.map g.op.toLoc).toFunctor.obj (T.objPreimage D) ≅ Q' :=
    { hom := e.hom.hom ⟨⟩
      inv := e.inv.hom ⟨⟩
      hom_inv_id := congrArg (fun α : T.obj (T.objPreimage D) ⟶ _ => α.hom ⟨⟩) e.hom_inv_id
      inv_hom_id := congrArg (fun α : D ⟶ D => α.hom ⟨⟩) e.inv_hom_id }
  refine ⟨T.objPreimage D, T.preimage (Θ ≫ e.inv), e', ?_⟩
  have h₁ : T.map (T.preimage (Θ ≫ e.inv)) ≫ e.hom = Θ := by
    rw [T.map_preimage, Category.assoc, e.inv_hom_id, Category.comp_id]
  exact congrArg (fun α : D₀ ⟶ D => α.hom ⟨⟩) h₁

end Quotient

section Closed

universe u

/-- A faithfully flat quasi-compact morphism is schematically dominant. -/
theorem isSchemeTheoreticallyDominant_of_flat {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    [Surjective f] [QuasiCompact f] : IsSchemeTheoreticallyDominant f := by
  refine ⟨Scheme.IdealSheafData.ext (funext fun U => ?_)⟩
  rw [Scheme.Hom.ker_apply]
  refine (RingHom.injective_iff_ker_eq_bot _).1 fun a b hab => ?_
  refine TopCat.Presheaf.section_ext Y.sheaf _ _ _ fun y hy => ?_
  obtain ⟨x, rfl⟩ := f.surjective y
  have hx : Function.Injective (f.stalkMap x) := by
    algebraize [(f.stalkMap x).hom]
    have h₁ : Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := Flat.stalkMap f x
    have h₂ : IsLocalHom (algebraMap (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)) :=
      f.toLRSHom.prop x
    have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := Y.presheaf.stalk (f x))
      (B := X.presheaf.stalk x)
    exact FaithfulSMul.algebraMap_injective _ _
  apply hx
  change f.stalkMap x (Y.presheaf.germ U (f x) hy a) = f.stalkMap x (Y.presheaf.germ U (f x) hy b)
  rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.germ_stalkMap_apply, hab]

variable {S S' : Scheme.{u}} (g : S' ⟶ S) [Flat g] [Surjective g] [QuasiCompact g]

/-- A closed subscheme of `S` is the schematic image of its inverse image in `S'`. -/
theorem map_comap_eq (I : S.IdealSheafData) : (I.comap g).map g = I := by
  have h₁ : IsSchemeTheoreticallyDominant (pullback.snd g I.subschemeι) :=
    isSchemeTheoreticallyDominant_of_flat _
  have h₂ : (I.comapIso g).hom ≫ pullback.snd g I.subschemeι ≫ I.subschemeι =
      (I.comap g).subschemeι ≫ g := by
    rw [← pullback.condition, Scheme.IdealSheafData.comapIso_hom_fst_assoc]
  rw [Scheme.IdealSheafData.map, ← h₂, Scheme.Hom.ker_comp_of_isIso, Scheme.Hom.ker_comp,
    h₁.ker_eq_bot, Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.ker_subschemeι]

/-- vuys5SNs2eQ-14094 (3:54:54) [prop] (descent of closed subschemes) Let `g : S' ⟶ S` be
faithfully flat and quasi-compact. The inverse image is a bijection from the closed subschemes of
`S`, given by their quasi-coherent ideals, onto the closed subschemes of `S'` whose two inverse
images on `S' ×_S S'` are equal. -/
@[buffalo "vuys5SNs2eQ-14094"]
theorem prop_14094_closed :
    Function.Injective (fun I : S.IdealSheafData => I.comap g) ∧
    ∀ J : S'.IdealSheafData, (∃ I : S.IdealSheafData, I.comap g = J) ↔
      J.comap (pullback.fst g g) = J.comap (pullback.snd g g) := by
  refine ⟨fun I I' h => ?_, fun J => ⟨?_, fun h => ⟨J.map g, ?_⟩⟩⟩
  · rw [← map_comap_eq g I, ← map_comap_eq g I']
    exact congrArg (Scheme.IdealSheafData.map · g) h
  · rintro ⟨I, rfl⟩
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      pullback.condition]
  · have h₁ : (pullback.snd (J.subschemeι ≫ g) g).ker = (J.map g).comap g :=
      ker_pullback_snd_eq_comap g (J.subschemeι ≫ g)
    refine h₁.symm.trans (Eq.trans ?_ (map_comap_eq (pullback.snd g g) J))
    rw [← h]
    let e : pullback (pullback.fst g g) J.subschemeι ≅ pullback (J.subschemeι ≫ g) g :=
      pullbackSymmetry _ _ ≪≫ pullbackRightPullbackFstIso g g J.subschemeι
    have h₂ : e.hom ≫ pullback.snd (J.subschemeι ≫ g) g =
        pullback.fst (pullback.fst g g) J.subschemeι ≫ pullback.snd g g := by
      simp [e]
    rw [← Scheme.Hom.ker_comp_of_isIso e.hom, h₂, Scheme.Hom.ker_comp]
    rfl

end Closed

end Buffalo.AG.Part08
