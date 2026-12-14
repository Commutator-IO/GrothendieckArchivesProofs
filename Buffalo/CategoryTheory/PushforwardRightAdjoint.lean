/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import OpenProblems.Buffalo
public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.CategoryTheory.Limits.Preorder
public import Mathlib.Order.ULift
import Grothendieck.Attr

/-!
# p:fshriek: a direct image with a right adjoint that is not an equivalence

At 4:05:50 of the topos course (video `PqCQM3Pcl6Q`), Grothendieck had « a feeling » that the
direct image `f_*` of a morphism of topoi cannot have a right adjoint unless `f` is an
equivalence (`OpenProblems.Buffalo.PushforwardWithRightAdjointIsEquivalence`). The edition's
note (`docs/buffalo-open/article.tex`) answers no: the global-sections functor of presheaves on a
category with a terminal object has a right adjoint. This file checks that answer.

Let `C` be the two-element chain `ULift Bool`, with the topology `⊥`, whose sheaves are all the
presheaves. The morphism of topoi `Sh(C) → Sh(C)` used is the global-sections morphism
`Sh(C) → Set` followed by the constant-sheaf morphism `Set → Sh(C)`: its direct image is
`F ↦ const F(⊤)`. Evaluation at `⊤` has a right adjoint (`evaluationAdjunctionLeft`), and the
constant functor has one, evaluation at `⊥`, since `⊥` is terminal in `Cᵒᵖ`; so the direct image
is a left adjoint. It is not an equivalence: it sends the map from the empty presheaf to the
representable `yoneda.obj ⊥`, which is empty at `⊤` and not at `⊥`, to an isomorphism.

## Main results

* `OpenProblems.Buffalo.constAdjEvaluationOfIsInitial`, `evaluationAdjConstOfIsTerminal`: the
  constant presheaf functor is left adjoint to evaluation at an initial object of the index
  category, and right adjoint to evaluation at a terminal object.
* `OpenProblems.Buffalo.not_pushforwardWithRightAdjointIsEquivalence`: the question is false.

## References

* the Buffalo lectures (1973), topos course, video `PqCQM3Pcl6Q`, 4:05:50
* the edition's note on the open problems, `docs/buffalo-open/article.tex`, p:fshriek
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite

namespace OpenProblems.Buffalo

section ConstAdjunctions

variable {J : Type u} [Category.{u} J]

/-- The constant functor `Type u ⥤ (J ⥤ Type u)` is left adjoint to evaluation at an initial
object `i` of `J`: a natural transformation `const A ⟶ F` is determined by its component at
`i`. -/
def constAdjEvaluationOfIsInitial {i : J} (hi : IsInitial i) :
    Functor.const J ⊣ (evaluation J (Type u)).obj i :=
  Adjunction.mkOfHomEquiv
    { homEquiv A F :=
        { toFun α := α.app i
          invFun g :=
            { app j := g ≫ F.map (hi.to j)
              naturality j j' f := by
                simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp,
                  Category.assoc, ← F.map_comp]
                rw [hi.hom_ext (hi.to j ≫ f) (hi.to j')] }
          left_inv α := NatTrans.ext <| funext fun j => by
            simpa using (α.naturality (hi.to j)).symm
          right_inv g := by
            simp } }

/-- The constant functor `Type u ⥤ (J ⥤ Type u)` is right adjoint to evaluation at a terminal
object `t` of `J`: a natural transformation `F ⟶ const A` is determined by its component at
`t`. -/
def evaluationAdjConstOfIsTerminal {t : J} (ht : IsTerminal t) :
    (evaluation J (Type u)).obj t ⊣ Functor.const J :=
  Adjunction.mkOfHomEquiv
    { homEquiv F A :=
        { toFun g :=
            { app j := F.map (ht.from j) ≫ g
              naturality j j' f := by
                simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id,
                  ← Category.assoc, ← F.map_comp]
                rw [ht.hom_ext (f ≫ ht.from j') (ht.from j)] }
          invFun α := α.app t
          left_inv g := by
            simp
          right_inv α := NatTrans.ext <| funext fun j => by
            simp } }

end ConstAdjunctions

/-- The two-element chain, the site of the counterexample. -/
abbrev Chain2 : Type u := ULift.{u} Bool

/-- A morphism of topoi out of an equivalence of categories. -/
@[simps]
noncomputable def morphismOfTopoiOfEquivalence {E F : Type*} [Category E] [Category F]
    (e : E ≌ F) : MorphismOfTopoi E F where
  pushforward := e.functor
  inverseImage := e.inverse
  adj := e.symm.toAdjunction
  preservesFiniteLimits := inferInstance

/-- The global-sections morphism of the presheaf topos on `Chain2`: direct image the evaluation
at `⊤`, inverse image the constant presheaf. -/
@[simps]
noncomputable def globalSections :
    MorphismOfTopoi (Chain2.{u}ᵒᵖ ⥤ Type u) (Type u) where
  pushforward := (evaluation _ _).obj (op ⊤)
  inverseImage := Functor.const _
  adj := constAdjEvaluationOfIsInitial isTerminalTop.op
  preservesFiniteLimits := by
    have := (evaluationAdjConstOfIsTerminal
      (isInitialBot (α := Chain2.{u})).op).rightAdjoint_preservesLimits
    infer_instance

/-- The constant-presheaf morphism `Set → Psh(Chain2)`: direct image the constant presheaf,
inverse image the evaluation at `⊥`, terminal in `Chain2ᵒᵖ`. -/
@[simps]
noncomputable def constantPresheaves :
    MorphismOfTopoi (Type u) (Chain2.{u}ᵒᵖ ⥤ Type u) where
  pushforward := Functor.const _
  inverseImage := (evaluation _ _).obj (op ⊥)
  adj := evaluationAdjConstOfIsTerminal (isInitialBot (α := Chain2.{u})).op
  preservesFiniteLimits := inferInstance

/-- The counterexample: `Sh(Chain2) → Set → Sh(Chain2)`, with the topology `⊥`. -/
noncomputable def fshriekCounterexample :
    MorphismOfTopoi (Sheaf (⊥ : GrothendieckTopology Chain2.{u}) (Type u))
      (Sheaf (⊥ : GrothendieckTopology Chain2.{u}) (Type u)) :=
  (morphismOfTopoiOfEquivalence (sheafBotEquivalence (Type u)).symm).comp
    (constantPresheaves.comp
      (globalSections.comp (morphismOfTopoiOfEquivalence (sheafBotEquivalence (Type u)))))

/-- The map from the empty presheaf to the representable presheaf of `⊥`. -/
def emptyToYonedaBot : (Functor.const Chain2.{u}ᵒᵖ).obj PEmpty.{u + 1} ⟶ yoneda.obj ⊥ where
  app _ := TypeCat.ofHom fun x => x.elim

lemma isEmpty_top_hom_bot : IsEmpty ((⊤ : Chain2.{u}) ⟶ ⊥) :=
  ⟨fun f => absurd (leOfHom f) (by decide)⟩

lemma not_isIso_emptyToYonedaBot : ¬ IsIso emptyToYonedaBot.{u} := by
  intro h
  obtain ⟨x, -⟩ := ((isIso_iff_bijective _).1
    (inferInstance : IsIso (emptyToYonedaBot.{u}.app (op ⊥)))).2 (𝟙 (⊥ : Chain2.{u}))
  exact x.elim

lemma isIso_app_top_emptyToYonedaBot : IsIso (emptyToYonedaBot.{u}.app (op ⊤)) :=
  (isIso_iff_bijective _).2
    ⟨fun x => x.elim, fun y => (isEmpty_top_hom_bot.false y).elim⟩

lemma isLeftAdjoint_fshriekCounterexample :
    (fshriekCounterexample.{u}.pushforward).IsLeftAdjoint :=
  ⟨_, ⟨(sheafBotEquivalence (Type u)).toAdjunction.comp
    ((evaluationAdjunctionLeft (Type u) (op ⊤)).comp
      ((constAdjEvaluationOfIsInitial isTerminalTop.op).comp
        (sheafBotEquivalence (Type u)).symm.toAdjunction))⟩⟩

lemma not_isEquivalence_fshriekCounterexample :
    ¬ (fshriekCounterexample.{u}.pushforward).IsEquivalence := by
  intro hf
  let e := sheafBotEquivalence (C := Chain2.{u}) (Type u)
  let ψ := e.inverse.map emptyToYonedaBot
  have h1 : IsIso (((evaluation _ (Type u)).obj (op ⊤)).map (e.functor.map ψ)) := by
    simp only [ψ, Equivalence.fun_inv_map, Functor.map_comp]
    have := isIso_app_top_emptyToYonedaBot.{u}
    dsimp
    infer_instance
  have h2 : IsIso (fshriekCounterexample.{u}.pushforward.map ψ) := by
    change IsIso (e.inverse.map ((Functor.const _).map
      (((evaluation _ (Type u)).obj (op ⊤)).map (e.functor.map ψ))))
    infer_instance
  have : IsIso ψ := isIso_of_reflects_iso ψ fshriekCounterexample.pushforward
  exact not_isIso_emptyToYonedaBot (isIso_of_reflects_iso _ e.inverse)

/-- **p:fshriek is false.** The direct image of `Sh(Chain2) → Set → Sh(Chain2)` has a right
adjoint and is not an equivalence. -/
@[buffalo "PqCQM3Pcl6Q-14750"]
theorem not_pushforwardWithRightAdjointIsEquivalence :
    ¬ PushforwardWithRightAdjointIsEquivalence.{u} := fun h =>
  not_isEquivalence_fshriekCounterexample
    (h Chain2 Chain2 ⊥ ⊥ fshriekCounterexample isLeftAdjoint_fshriekCounterexample)

end OpenProblems.Buffalo
