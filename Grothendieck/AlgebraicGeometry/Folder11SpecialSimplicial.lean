/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder11Poincare
import Grothendieck.Attr

/-!
# Folder 11 (pages 37 and 41): special simplicial Poincaré algebras with signs

Page 37: a simplicial bivariant algebra is a contravariant functor `I ↦ A(I)` from the finite
non-empty sets to the bivariant algebras; it is *special* if, for `I = I' ⊔ I''`, the
`α^* : A(I') → A(I)`, `β^* : A(I'') → A(I)` define an isomorphism `A(I') ⊗ A(I'') ≅ A(I)`; and,
restricted to those whose value `A(pt)` at a point is a Poincaré algebra, `A ↦ A(pt)` is an
equivalence with the Poincaré algebras. Page 41 repeats it for the gauged algebras.

Here, with the Koszul signs: a simplicial algebra of `𝒫₀` is a functor `NEFinᵒᵖ ⥤ 𝒫₀` (`NEFinᵒᵖ`
the powers `X^I`, `I` finite non-empty; `𝒫₀` the Poincaré algebras of even degree, gauged, with
`f = (f_*, f^*)`). In `𝒫₀` the graded tensor product `A ⊗ B`, with its Koszul signs, is the
product (`GAlg.tensorIsLimit`, page 28); so *special* means that `F` sends the products
`X^{I ⊔ J} = X^I × X^J` to products: the morphism `F(I ⊔ J) → F(I) ⊗ F(J)` with components
`F(α)`, `F(β)` is an isomorphism (`P0.Special`).

## Main results

* `P0.Special`: Künneth isomorphisms `F(I ⊔ J) ≅ F(I) ⊗ F(J)`.
* `P0.eq_of_app_pt` (pages 37 and 41): evaluation at a point is faithful on special objects: two
  natural transformations into a special `G` that agree at the point agree everywhere.

## Not formalised

That evaluation at a point is full and essentially surjective in the graded case. The
commutative case is `Folder11.Simplicial.evaluation_equivalence` (with `full`, `essSurj`,
`powFun`). The graded proof would go the same way, without computing a sign: `F(I)` is the
`I`-fold product of `F(pt)` in `𝒫₀` (by induction on `|I|` from the binary Künneth maps), so a
morphism `F(pt) → G(pt)` extends uniquely to `F(I) → G(I)`, and for a Poincaré algebra `P` of
even degree the iterated tensor powers `P^{⊗I}`, with the maps given by the universal property of
the product, form a special functor with value `P` (the Koszul signs of the permutations come
with `tensorIsLimit`). Also not formalised: that a special functor whose value at a point is
Poincaré takes Poincaré values (here the functor lands in `𝒫₀` by definition, which the page
deduces).

## References

* A. Grothendieck, cote 11, pp. 37, 41
-/

@[expose] public section

namespace Grothendieck.Folder11.Signed

open CategoryTheory Opposite

attribute [local instance] NEFin.fintype NEFin.nonempty

namespace NEFin

/-- The point, `[1, 1]`. -/
def pt : NEFin := ⟨Unit⟩

/-- A bijection as an isomorphism of `NEFin`. -/
def isoOfEquiv {I J : NEFin} (e : I.carrier ≃ J.carrier) : I ≅ J where
  hom := (e : I.carrier → J.carrier)
  inv := (e.symm : J.carrier → I.carrier)
  hom_inv_id := funext fun x => e.symm_apply_apply x
  inv_hom_id := funext fun x => e.apply_symm_apply x

end NEFin

namespace GAlg.P0

open BinaryProducts

universe u v

variable {k : Type u} [Field k]

/-- **Pages 37 and 41**: a simplicial algebra `F : NEFinᵒᵖ ⥤ 𝒫₀` is *special* if the Künneth
morphisms `F(I ⊔ J) → F(I) ⊗ F(J)`, with components `F(α)` and `F(β)`, are isomorphisms. -/
@[montpellier "11, 37, 41"]
def Special (F : NEFinᵒᵖ ⥤ P0.{u, v} k) : Prop :=
  ∀ X Y : NEFinᵒᵖ, IsIso (lift (F.map (fst X Y)) (F.map (snd X Y)))

/-- **Pages 37 and 41, faithfulness of the evaluation at a point**, graded with signs: two natural
transformations `φ, ψ : F → G`, `G` special, that agree at the point agree everywhere. -/
@[montpellier "11, 37, 41"]
theorem eq_of_app_pt {F G : NEFinᵒᵖ ⥤ P0.{u, v} k} (hG : Special G) (φ ψ : F ⟶ G)
    (h : φ.app (op NEFin.pt) = ψ.app (op NEFin.pt)) : φ = ψ := by
  classical
  have htr : ∀ {X Y : NEFinᵒᵖ} (e : X ≅ Y), φ.app Y = ψ.app Y → φ.app X = ψ.app X := by
    intro X Y e hY
    have h1 : F.map e.hom ≫ φ.app Y ≫ G.map e.inv = φ.app X := by
      rw [← Category.assoc, φ.naturality, Category.assoc, ← G.map_comp, e.hom_inv_id, G.map_id,
        Category.comp_id]
    have h2 : F.map e.hom ≫ ψ.app Y ≫ G.map e.inv = ψ.app X := by
      rw [← Category.assoc, ψ.naturality, Category.assoc, ← G.map_comp, e.hom_inv_id, G.map_id,
        Category.comp_id]
    rw [← h1, ← h2, hY]
  have hprod : ∀ {X Y : NEFinᵒᵖ}, φ.app X = ψ.app X → φ.app Y = ψ.app Y →
      φ.app (X ⊗ Y) = ψ.app (X ⊗ Y) := by
    intro X Y hX hY
    have := hG X Y
    rw [← cancel_mono (lift (G.map (fst X Y)) (G.map (snd X Y)))]
    refine BinaryProducts.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, lift_fst, ← φ.naturality, ← ψ.naturality, hX]
    · rw [Category.assoc, Category.assoc, lift_snd, ← φ.naturality, ← ψ.naturality, hY]
  have H : ∀ (n : ℕ) (I : NEFin), Fintype.card I.carrier = n + 1 → φ.app (op I) = ψ.app (op I) := by
    intro n
    induction n with
    | zero =>
      intro I hI
      let e : I.carrier ≃ Unit := Fintype.equivOfCardEq (by rw [hI, Fintype.card_unit])
      exact htr (NEFin.isoOfEquiv (I := I) (J := NEFin.pt) e).op.symm h
    | succ n ih =>
      intro I hI
      let x : I.carrier := Classical.arbitrary _
      obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by omega) x
      let R : NEFin := @NEFin.mk {z : I.carrier // z ≠ x} inferInstance ⟨⟨y, hy⟩⟩
      let e : I.carrier ≃ R.carrier ⊕ Unit :=
        (Equiv.optionSubtypeNe x).symm.trans (Equiv.optionEquivSumPUnit _)
      have hR : Fintype.card R.carrier = n + 1 := by
        have h1 := Fintype.card_congr e
        rw [Fintype.card_sum, Fintype.card_unit] at h1
        omega
      exact htr (NEFin.isoOfEquiv (I := I) (J := NEFin.sum R NEFin.pt) e).op.symm
        (hprod (X := op R) (Y := op NEFin.pt) (ih R hR) h)
  refine NatTrans.ext (funext fun X => ?_)
  have hpos : 0 < Fintype.card X.unop.carrier := Fintype.card_pos
  exact H (Fintype.card X.unop.carrier - 1) X.unop (by omega)

end GAlg.P0

end Grothendieck.Folder11.Signed
