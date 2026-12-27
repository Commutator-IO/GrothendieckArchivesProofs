/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.CategoryTheory.Folder157Derivateurs
public import Mathlib.CategoryTheory.Sums.Products
public import Mathlib.CategoryTheory.PEmpty
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Grothendieck.Attr

/-!
# Folder 157-1: the axioms Der 1, Der 3 for `𝔻_ℳ`

Issue #414, step 4. `𝔻_ℳ = ofCategory M` (p. 35) satisfies **Der 1** (p. 36) for any `ℳ`
(`ofCategory_der1`), using `(I ⊔ J)° ≌ I° ⊔ J°` (`sumOpEquiv`) and Mathlib's
`Sum.functorEquiv`. It satisfies **Der 3 (g)** when `ℳ` has small limits and **Der 3 (d)** when
`ℳ` has small colimits (`ofCategory_der3g`, `ofCategory_der3d`): the adjoints are Mathlib's
right and left Kan extensions along `f°`. These hypotheses on `ℳ` are ours: pages 35–37 state
the axioms, not which `ℳ` satisfy them.
-/

@[expose] public section

namespace Grothendieck.Folder157

open CategoryTheory Functor Opposite

universe w' w u

namespace Prederivator

/-- `(I ⊔ J)° ≅ I° ⊔ J°`, the functor `I° ⊔ J° → (I ⊔ J)°`. -/
def sumOpFunctor (I J : Type u) [SmallCategory I] [SmallCategory J] :
    Iᵒᵖ ⊕ Jᵒᵖ ⥤ (I ⊕ J)ᵒᵖ :=
  (Sum.inl_ I J).op.sum' (Sum.inr_ I J).op

/-- Its inverse `(I ⊔ J)° → I° ⊔ J°`. -/
def sumOpInverse (I J : Type u) [SmallCategory I] [SmallCategory J] :
    (I ⊕ J)ᵒᵖ ⥤ Iᵒᵖ ⊕ Jᵒᵖ :=
  ((Sum.inl_ Iᵒᵖ Jᵒᵖ).rightOp.sum' (Sum.inr_ Iᵒᵖ Jᵒᵖ).rightOp).leftOp

/-- `(I ⊔ J)° ≌ I° ⊔ J°`. -/
def sumOpEquiv (I J : Type u) [SmallCategory I] [SmallCategory J] :
    (I ⊕ J)ᵒᵖ ≌ Iᵒᵖ ⊕ Jᵒᵖ :=
  CategoryTheory.Equivalence.mk (sumOpInverse I J) (sumOpFunctor I J)
    (NatIso.ofComponents (fun X => eqToIso (by rcases X with ⟨X | X⟩ <;> rfl)) (by
        rintro ⟨X⟩ ⟨Y⟩ f
        obtain ⟨g, rfl⟩ : ∃ g : Y ⟶ X, f = g.op := ⟨f.unop, rfl⟩
        cases g
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · exact (Category.comp_id _).trans (Category.id_comp _).symm))
    (Functor.sumIsoExt (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
        exact (Category.comp_id _).trans (Category.id_comp _).symm))
      (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
        exact (Category.comp_id _).trans (Category.id_comp _).symm)))

section OfCategory

variable (M : Type w) [Category.{w'} M]

/-- `𝔻_ℳ(∅)` is the final category. -/
theorem ofCategory_der1_empty :
    (Functor.star.{0} ((ofCategory M : Prederivator.{max u w', max u w w', u}).obj
      (Discrete PEmpty.{u + 1}))).IsEquivalence := by
  have : IsEmpty (Discrete PEmpty.{u + 1})ᵒᵖ := ⟨fun x => isEmptyElim x.unop⟩
  exact (CategoryTheory.Equivalence.mk (Functor.star.{0} ((Discrete PEmpty.{u + 1})ᵒᵖ ⥤ M))
    (fromPUnit (functorOfIsEmpty _ _))
    (NatIso.ofComponents (fun F => Functor.isEmptyExt _ _)
      (fun _ => by ext x; exact isEmptyElim x))
    (NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => Subsingleton.elim _ _))).isEquivalence_functor

/-- `𝔻_ℳ(I ⊔ J) → 𝔻_ℳ(I) × 𝔻_ℳ(J)` is an equivalence. -/
theorem ofCategory_der1_sum (I J : Type u) [SmallCategory I] [SmallCategory J] :
    (Functor.prod' ((ofCategory M : Prederivator.{max u w', max u w w', u}).map (Sum.inl_ I J))
      ((ofCategory M).map (Sum.inr_ I J))).IsEquivalence := by
  have : (sumOpFunctor I J).IsEquivalence := (sumOpEquiv I J).isEquivalence_inverse
  have : ((whiskeringLeft _ _ M).obj (sumOpFunctor I J)).IsEquivalence := inferInstance
  have : (Sum.functorEquiv Iᵒᵖ Jᵒᵖ M).functor.IsEquivalence :=
    (Sum.functorEquiv Iᵒᵖ Jᵒᵖ M).isEquivalence_functor
  exact Functor.isEquivalence_of_iso (F := (whiskeringLeft _ _ M).obj (sumOpFunctor I J) ⋙
      (Sum.functorEquiv Iᵒᵖ Jᵒᵖ M).functor)
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
      exact (Category.comp_id _).trans (Category.id_comp _).symm))

/-- `𝔻_ℳ` satisfies **Der 1** (p. 36). -/
@[montpellier "157-1, 36"]
theorem ofCategory_der1 : (ofCategory M : Prederivator.{max u w', max u w w', u}).Der1 :=
  ⟨fun I J _ _ => ofCategory_der1_sum M I J, ofCategory_der1_empty M⟩

/-- `𝔻_ℳ` satisfies **Der 3 (g)** (p. 37) when `ℳ` has small limits: `f*` has the right
adjoint `f_*`, the right Kan extension along `f°`. -/
@[montpellier "157-1, 37"]
theorem ofCategory_der3g [Limits.HasLimitsOfSize.{u, u} M] :
    (ofCategory M : Prederivator.{max u w', max u w w', u}).Der3g := fun f =>
  ⟨_, ⟨f.op.ranAdjunction M⟩⟩

/-- `𝔻_ℳ` satisfies **Der 3 (d)** (p. 37) when `ℳ` has small colimits: `f*` has the left
adjoint `f_!`, the left Kan extension along `f°`. -/
@[montpellier "157-1, 37"]
theorem ofCategory_der3d [Limits.HasColimitsOfSize.{u, u} M] :
    (ofCategory M : Prederivator.{max u w', max u w w', u}).Der3d := fun f =>
  ⟨_, ⟨f.op.lanAdjunction M⟩⟩

end OfCategory

end Prederivator

end Grothendieck.Folder157
