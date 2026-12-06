/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Monoidal.Skeleton
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Endomorphism

/-!
# IHÉS FG_IL_5_SGA4_1_4, views 2–3: the invariants π₀ and π₁ of a Picard category

Autograph letter of the Fonds Grothendieck–Illusie (IHÉS), FG_IL_5_SGA4_1_4, views 2–3. The
finding row `FG_IL_5_SGA4_1_4-picard-category-invariants` reads: the letter defines a Picard
category (a symmetric monoidal groupoid with inverses, the constraints as data), its invariants
π₀ (group of iso classes) and π₁ (the automorphism group of any object, commutative and
canonically independent of the object). The row's own answer to the page's question whether the
commutativity of `Aut X` follows from the other axioms: yes, by Eckmann–Hilton on `Aut 𝟙`,
transported by `- ⊗ X`. Both are proved here.

## Main results

* `isUnit_toSkeleton`, `pi0CommGroup`: in a braided monoidal category in which every object is
  invertible for `⊗` (`AllInvertible`), the iso classes (mathlib's `Skeleton C`, with the
  monoid structure induced by `⊗`) form an abelian group, the unit being the class of `𝟙_ C`;
* `end_unit_comm`, `aut_unit_comm`: **Eckmann–Hilton**: in any monoidal category the monoid
  `End (𝟙_ C)`, hence the group `Aut (𝟙_ C)`, is commutative (no braiding, no invertibility);
* `autUnitToAut X : Aut (𝟙_ C) →* Aut X`, `u ↦ λ⁻¹ ≫ (u ▷ X) ≫ λ` (that is, `u ⊗ id_X` read
  through the left unitor), and `autUnitToAut_naturality`: it commutes with every morphism
  `X ⟶ X'`, in any monoidal category;
* `autUnitMulEquiv`: when `X` is invertible and `C` braided, `autUnitToAut X` is an
  isomorphism `Aut (𝟙_ C) ≃* Aut X`; `aut_comm`: hence every `Aut X` is commutative;
* `IsPicard.invariants`: the three statements together for a Picard category.

## Implementation notes

`AllInvertible C` asks, for each `X`, some `Y` with `X ⊗ Y ≅ 𝟙_ C`. The braiding is used for
the commutativity of π₀ and to show that `- ⊗ X` is an equivalence (its quasi-inverse is
`- ⊗ Y`, by `Y ⊗ X ≅ X ⊗ Y`); the symmetry `β² = 1` is never used, nor is the hypothesis that
every morphism is invertible (`IsPicard.isIso`), which is kept in `IsPicard` only to match the
definition. The source attributes of `Grothendieck.Attr` record Montpellier cotes and Buffalo
entries only; IHÉS items are cited in docstrings, as in the other `Ihes*` files.

## Not formalised

The « Postnikov » invariant the letter expects (the homomorphism `π₀ → π₁` given by the symmetry
on `X ⊗ X`, or a `k`-invariant) and the classification of Picard categories by `π₀`, `π₁` and
that invariant (Deligne, SGA 4 XVIII § 1.4; Sinh's thesis).

## References

* A. Grothendieck, autograph letter, Fonds Grothendieck–Illusie (IHÉS), FG_IL_5_SGA4_1_4,
  views 2–3
* P. Deligne, « La formule de dualité globale », SGA 4, Exp. XVIII, § 1.4
-/

@[expose] public section

namespace Grothendieck.IhesSGA4_1_4

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

variable (C) in
/-- Every object is invertible for the tensor product: for each `X` there is `Y` with
`X ⊗ Y ≅ 𝟙_ C`. -/
def AllInvertible : Prop := ∀ X : C, ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C)

variable (C) in
/-- A Picard category (views 2–3): a symmetric monoidal category which is a groupoid and in
which every object is invertible for `⊗`. -/
structure IsPicard [SymmetricCategory C] : Prop where
  /-- Every morphism is an isomorphism. -/
  isIso : ∀ {X Y : C} (f : X ⟶ Y), IsIso f
  /-- Every object is invertible for `⊗`. -/
  invertible : AllInvertible C

/-! ### π₀: the group of iso classes -/

section Pi0

variable [BraidedCategory C]

/-- The class of an invertible object is a unit of the monoid of iso classes. -/
theorem isUnit_toSkeleton (h : AllInvertible C) (X : C) : IsUnit (toSkeleton X) := by
  obtain ⟨Y, ⟨e⟩⟩ := h X
  exact IsUnit.of_mul_eq_one (toSkeleton Y)
    ((Skeleton.toSkeleton_tensorObj X Y).symm.trans (congr_toSkeleton_of_iso e))

/-- **π₀ is an abelian group**: when every object is invertible, the commutative monoid of iso
classes of the braided monoidal category `C` (product `[X] * [Y] = [X ⊗ Y]`, unit `[𝟙_ C]`) is
an abelian group. Its monoid structure is mathlib's `Skeleton.instCommMonoid`. -/
@[instance_reducible]
noncomputable def pi0CommGroup (h : AllInvertible C) : CommGroup (Skeleton C) :=
  commGroupOfIsUnit fun x => by
    induction x using Quotient.inductionOn with
    | h X => exact isUnit_toSkeleton h X

end Pi0

/-! ### π₁: Eckmann–Hilton and the transport to `Aut X` -/

section Pi1

/-- **Eckmann–Hilton**: the endomorphisms of the unit object commute, in any monoidal
category. -/
theorem end_unit_comm (f g : 𝟙_ C ⟶ 𝟙_ C) : f ≫ g = g ≫ f := by
  have key := whisker_exchange f g
  simp only [id_whiskerLeft, whiskerRight_id, unitors_equal, unitors_inv_equal,
    Category.assoc, Iso.inv_hom_id_assoc] at key
  simpa using key.symm

/-- `Aut (𝟙_ C)` is commutative (Eckmann–Hilton). -/
theorem aut_unit_comm (a b : Aut (𝟙_ C)) : a * b = b * a := by
  ext
  exact end_unit_comm _ _

/-- The abelian group `π₁ = Aut (𝟙_ C)`. -/
@[instance_reducible]
def autUnitCommGroup : CommGroup (Aut (𝟙_ C)) :=
  { (inferInstance : Group (Aut (𝟙_ C))) with mul_comm := aut_unit_comm }

/-- The map `Aut (𝟙_ C) → Aut X`, `u ↦ u ⊗ id_X`, read through the left unitor
`λ_X : 𝟙_ C ⊗ X ≅ X`. -/
@[simps]
def autUnitToAut (X : C) : Aut (𝟙_ C) →* Aut X where
  toFun u := .of ((λ_ X).symm ≪≫ whiskerRightIso u.asIso X ≪≫ λ_ X)
  map_one' := by ext; simp
  map_mul' u v := by ext; simp

/-- **Naturality**: the image of `u ∈ Aut (𝟙_ C)` in `Aut X` commutes with every morphism
`f : X ⟶ X'`. -/
theorem autUnitToAut_naturality {X X' : C} (f : X ⟶ X') (u : Aut (𝟙_ C)) :
    (autUnitToAut X u).asIso.hom ≫ f = f ≫ (autUnitToAut X' u).asIso.hom := by
  simp only [autUnitToAut_apply_asIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

variable [BraidedCategory C]

/-- When `X ⊗ Y ≅ 𝟙_ C`, the functor `- ⊗ X` is an equivalence, with quasi-inverse `- ⊗ Y`. -/
noncomputable def tensorRightEquivalence {X Y : C} (e : X ⊗ Y ≅ 𝟙_ C) : C ≌ C :=
  CategoryTheory.Equivalence.mk (tensorRight X) (tensorRight Y)
    (NatIso.ofComponents
      (fun Z => (ρ_ Z).symm ≪≫ whiskerLeftIso Z e.symm ≪≫ (α_ Z X Y).symm)
      (fun f => by
        dsimp
        simp only [Iso.symm_hom, whiskerLeftIso_hom, Category.assoc]
        rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
          associator_inv_naturality_left]))
    (NatIso.ofComponents
      (fun Z => α_ Z Y X ≪≫ whiskerLeftIso Z (β_ Y X ≪≫ e) ≪≫ ρ_ Z)
      (fun f => by
        dsimp
        simp only [Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
        rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]))

/-- **π₁ is independent of the object**: for an invertible `X` in a braided monoidal category,
`u ↦ u ⊗ id_X` is an isomorphism `Aut (𝟙_ C) ≃* Aut X`. -/
noncomputable def autUnitMulEquiv {X Y : C} (e : X ⊗ Y ≅ 𝟙_ C) : Aut (𝟙_ C) ≃* Aut X :=
  MulEquiv.ofBijective (autUnitToAut X) <| by
    have hF : (tensorRight X).FullyFaithful := (tensorRightEquivalence e).fullyFaithfulFunctor
    refine ⟨fun u v huv => ?_, fun a => ?_⟩
    · have h := congrArg (fun a : Aut X => (λ_ X).hom ≫ a.asIso.hom ≫ (λ_ X).inv) huv
      simp only [autUnitToAut_apply_asIso, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
        Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc] at h
      exact Aut.ext (Iso.ext (hF.map_injective h))
    · refine ⟨.of (hF.preimageIso ((λ_ X) ≪≫ a.asIso ≪≫ (λ_ X).symm)), ?_⟩
      ext
      have h : hF.preimage ((λ_ X).hom ≫ a.asIso.hom ≫ (λ_ X).inv) ▷ X = _ :=
        hF.map_preimage ((λ_ X).hom ≫ a.asIso.hom ≫ (λ_ X).inv)
      simp [h]

@[simp]
theorem autUnitMulEquiv_apply {X Y : C} (e : X ⊗ Y ≅ 𝟙_ C) (u : Aut (𝟙_ C)) :
    autUnitMulEquiv e u = autUnitToAut X u := rfl

/-- The automorphism group of an invertible object is commutative: the page's question whether
this follows from the other axioms, answered yes. -/
theorem aut_comm {X Y : C} (e : X ⊗ Y ≅ 𝟙_ C) (a b : Aut X) : a * b = b * a := by
  obtain ⟨u, rfl⟩ := (autUnitMulEquiv e).surjective a
  obtain ⟨v, rfl⟩ := (autUnitMulEquiv e).surjective b
  rw [← map_mul, ← map_mul, aut_unit_comm]

end Pi1

/-- **The invariants of a Picard category** (views 2–3): every element of π₀ (iso classes,
with `⊗`) is a unit of the commutative monoid π₀, so π₀ is an abelian group (`pi0CommGroup`);
`Aut (𝟙_ C)` is commutative; and for every object `X`, `u ↦ u ⊗ id_X` is a group isomorphism
`Aut (𝟙_ C) ≃* Aut X` commuting with every morphism `X ⟶ X'`. -/
theorem IsPicard.invariants [SymmetricCategory C] (hC : IsPicard C) :
    (∀ x : Skeleton C, IsUnit x) ∧ (∀ a b : Aut (𝟙_ C), a * b = b * a) ∧
      ∀ X : C, Function.Bijective (autUnitToAut X) ∧
        ∀ {X' : C} (f : X ⟶ X') (u : Aut (𝟙_ C)),
          (autUnitToAut X u).asIso.hom ≫ f = f ≫ (autUnitToAut X' u).asIso.hom := by
  refine ⟨fun x => ?_, aut_unit_comm, fun X => ⟨?_, autUnitToAut_naturality⟩⟩
  · induction x using Quotient.inductionOn with
    | h X => exact isUnit_toSkeleton hC.invertible X
  · obtain ⟨Y, ⟨e⟩⟩ := hC.invertible X
    exact (autUnitMulEquiv e).bijective

end Grothendieck.IhesSGA4_1_4
