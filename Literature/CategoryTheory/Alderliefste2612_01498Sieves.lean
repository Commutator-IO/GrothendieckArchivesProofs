/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.CategoryTheory.Alderliefste2612_01498Composition
public import Literature.CategoryTheory.Alderliefste2612_01498Gluing
public import Literature.CategoryTheory.Alderliefste2612_01498Examples

/-!
# Alderliefste, hexagon:2612.01498, Corollary 6.4: composition of totally dwyérienne sieves

*Grothendieck's total presheaves can have nontotal categories of elements, and totally dwyérienne
sieves compose*, Alderliefste (AI-produced research programme; not checked by a human),
hexagon:2612.01498, version 1 (https://hexagonmath.org/2612.01498v1). It bears on *Les
Dérivateurs*, chapter XII, V.2.3 and V.2.4.

A sieve `U → X` is totally dwyérienne when every slice `U/x` that is not empty is a total category.
The paper proves, for weak homotopy equivalences, that such sieves compose. Its proof has two
steps: a nonempty full cosieve of a total category is total, and Theorem 6.3 is applied to a
cosieve of `X/y`. The second step is proved here for every basic localizer; the first is a
hypothesis, and it does not hold for every basic localizer.

## Main results

* `IsTotallyDwyer.comp`: for a basic localizer `W`, if the nonempty full cosieves of the total
  categories are total (`CosieveStable W`), the functors whose nonempty slices are total compose.
* `isTotalCat_W₁_iff`: a category is total for `W₁` if and only if its fundamental groupoid is
  trivial (from `Alderliefste2612_01506OneTotal`).
* `exists_not_isTotallyDwyer_W₀` and `not_cosieveStable_W₀`: for the basic localizer `W₀` of the
  functors bijective on connected components, both the composition and the hypothesis on cosieves
  fail, on a poset with six elements. This example is ours. It does not contradict the paper, which
  states Corollary 6.4 for weak homotopy equivalences only.

## What is not checked

* That weak homotopy equivalences satisfy `CosieveStable` (the paper: by actions on total
  categories), hence Corollary 6.4 itself.
* That dwyérienne sieves do not compose (Corollary 6.2 of the paper).
-/

@[expose] public section

universe u

namespace Literature.Alderliefste2612_01498

open CategoryTheory CategoryTheory.Limits Opposite LeanPool.HomotopyTheoryOfCategories
open Literature.PursuingStacks

section Composition

variable {W : MorphismProperty Cat.{u, u}}

/-- The condition of totally dwyérienne sieves, for any functor `f : X → Y`: every slice `X/y` that
is not empty is a total category. -/
def IsTotallyDwyer (W : MorphismProperty Cat.{u, u}) {X Y : Type u} [SmallCategory X]
    [SmallCategory Y] (f : X ⥤ Y) : Prop :=
  ∀ y : Y, Nonempty (CostructuredArrow f y) → IsTotalCat W (CostructuredArrow f y)

/-- Every nonempty full cosieve of a total category is total. -/
def CosieveStable (W : MorphismProperty Cat.{u, u}) : Prop :=
  ∀ (A : Type u) [SmallCategory A] (S : ObjectProperty A), (∀ {x y : A}, (x ⟶ y) → S x → S y) →
    Nonempty S.FullSubcategory → IsTotalCat W A → IsTotalCat W S.FullSubcategory

/-- **The second half of Corollary 6.4**, for every basic localizer. If the nonempty full cosieves
of the total categories are total, the functors whose nonempty slices are total compose. -/
theorem IsTotallyDwyer.comp (hW : IsBasicLocalizer W) (hS : CosieveStable W) {X Y Z : Type u}
    [SmallCategory X] [SmallCategory Y] [SmallCategory Z] {f : X ⥤ Y} {g : Y ⥤ Z}
    (hf : IsTotallyDwyer W f) (hg : IsTotallyDwyer W g) : IsTotallyDwyer W (f ⋙ g) := by
  rintro z ⟨t⟩
  let S : ObjectProperty (CostructuredArrow g z) := fun β => Nonempty (CostructuredArrow f β.left)
  let k : CostructuredArrow (f ⋙ g) z ⥤ S.FullSubcategory :=
    S.lift (CostructuredArrow.pre f g z) fun a => ⟨CostructuredArrow.mk (𝟙 (f.obj a.left))⟩
  have h1 : IsTotalCat W (CostructuredArrow g z) :=
    hg z ⟨(CostructuredArrow.pre f g z).obj t⟩
  have h2 : IsTotalCat W S.FullSubcategory :=
    hS _ S (fun m ⟨a⟩ => ⟨(CostructuredArrow.map m.left).obj a⟩) ⟨k.obj t⟩ h1
  refine IsTotalCat.of_functor hW (f := k) (fun β => ?_) h2
  have h3 := (hf β.obj.left β.property).of_final (equivInv hW)
    (CostructuredArrow.preEquivalence f β.obj).inverse
  let e : CostructuredArrow k β ⥤ CostructuredArrow (CostructuredArrow.pre f g z) β.obj :=
    CostructuredArrow.post k S.ι β
  have : e.IsEquivalence := inferInstanceAs (CostructuredArrow.post k S.ι β).IsEquivalence
  exact h3.of_final (equivInv hW) e.inv

end Composition

/-! ### The condition on cosieves is needed -/

/-- A category is total for `W₁` if and only if its fundamental groupoid is trivial. -/
theorem isTotalCat_W₁_iff (A : Type u) [SmallCategory A] :
    IsTotalCat W₁ A ↔ IsAspherical W₁ A := by
  let e : El ((Functor.const Aᵒᵖ).obj PUnit.{u + 1}) ⥤ A := El.proj _
  have : e.IsEquivalence :=
    { faithful := ⟨fun h => El.hom_ext h⟩
      full := ⟨fun m => ⟨⟨m, rfl⟩, rfl⟩⟩
      essSurj := ⟨fun v => ⟨⟨v, ⟨⟩⟩, ⟨Iso.refl _⟩⟩⟩ }
  exact (Alderliefste2612_01506.isTotal_W₁_iff _).trans (equivInv_W₁ e)

/-- A category that is total for `W₁` is total for `W₀`. -/
lemma IsTotalCat.toW₀ {A : Type u} [SmallCategory A] (h : IsTotalCat W₁ A) : IsTotalCat W₀ A :=
  fun V _ p => W₁_le_W₀ _ (h V p)

/-- A category that is total for `W₀` is connected. -/
lemma IsTotalCat.isConnected {A : Type u} [SmallCategory A] (h : IsTotalCat W₀ A) :
    IsConnected A :=
  (isAspherical_W₀_iff A).1 (h.isAspherical_of_final (equivInv isBasicLocalizer_W₀) (𝟭 A))

/-- The poset `u₀ < x₀ > o < x₁ > u₁` with a greatest element. -/
inductive Zig : Type
  /-- the elements `u₀`, `u₁` -/
  | u (i : Bool)
  /-- the element `o` -/
  | o
  /-- the elements `x₀`, `x₁` -/
  | x (i : Bool)
  /-- the greatest element -/
  | y
  deriving DecidableEq

namespace Zig

instance : Fintype Zig :=
  ⟨{u false, u true, o, x false, x true, y}, by
    rintro ((_ | _) | _ | (_ | _) | _) <;> decide⟩

/-- The order. -/
def rel : Zig → Zig → Bool
  | _, y => true
  | u i, u j => i == j
  | u i, x j => i == j
  | o, o => true
  | o, x _ => true
  | x i, x j => i == j
  | _, _ => false

instance : PartialOrder Zig where
  le a b := rel a b = true
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : DecidableRel (α := Zig) (· ≤ ·) := fun a b =>
  inferInstanceAs (Decidable (rel a b = true))

/-- The sieve `{u₀, u₁}`. -/
def sieveU : ObjectProperty Zig := fun a => ∃ i, a = u i

/-- The sieve of the elements other than `y`. -/
def sieveX : ObjectProperty Zig := fun a => a ≠ y

lemma sieveU_le : sieveU ≤ sieveX := by
  rintro _ ⟨i, rfl⟩
  exact Zig.noConfusion

lemma sieveU_down {a b : Zig} (f : a ⟶ b) (h : sieveU b) : sieveU a := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨i, (by decide : ∀ a i, a ≤ u i → a = u i) a i (leOfHom f)⟩

lemma sieveX_down {a b : Zig} (f : a ⟶ b) (h : sieveX b) : sieveX a :=
  (by decide : ∀ a b : Zig, a ≤ b → b ≠ y → a ≠ y) a b (leOfHom f) h

instance {P : ObjectProperty Zig} (a b : P.FullSubcategory) : Subsingleton (a ⟶ b) :=
  ⟨fun _ _ => ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩

/-- The slices of `{u₀, u₁} → {u₀, u₁, o, x₀, x₁}` are empty or points. -/
lemma isTotallyDwyer_U : IsTotallyDwyer W₁ (ObjectProperty.ιOfLE sieveU_le) := by
  rintro ⟨b, hb⟩ ⟨t⟩
  rw [isTotalCat_W₁_iff]
  have h1 : t.left.obj ≤ b := leOfHom t.hom.hom
  have key (s : CostructuredArrow (ObjectProperty.ιOfLE sieveU_le) ⟨b, hb⟩) :
      s.left.obj ≤ t.left.obj := by
    have h2 : s.left.obj ≤ b := leOfHom s.hom.hom
    obtain ⟨i, hi⟩ := t.left.property
    obtain ⟨j, hj⟩ := s.left.property
    rw [hi] at h1 ⊢
    rw [hj] at h2 ⊢
    exact (by decide : ∀ i j b, u i ≤ b → u j ≤ b → b ≠ y → u j ≤ u i) i j b h1 h2 hb
  have : HasTerminal (CostructuredArrow (ObjectProperty.ιOfLE sieveU_le) ⟨b, hb⟩) :=
    (IsTerminal.ofUniqueHom (X := t)
      (fun s => CostructuredArrow.homMk (ObjectProperty.homMk (homOfLE (key s)))
        (Subsingleton.elim _ _))
      fun _ _ => CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)).hasTerminal
  exact isAspherical_W₁_of_hasTerminal _

/-- The slices of the inclusion of `{u₀, u₁, o, x₀, x₁}` have a trivial fundamental groupoid. -/
lemma isTotallyDwyer_X : IsTotallyDwyer W₁ sieveX.ι := by
  intro b _
  rw [isTotalCat_W₁_iff]
  by_cases hb : b = y
  · subst hb
    let S (i : Bool) : ObjectProperty (CostructuredArrow sieveX.ι y) := fun a => a.left.obj ≤ x i
    let t (i : Bool) : CostructuredArrow sieveX.ι y :=
      CostructuredArrow.mk (Y := ⟨x i, Zig.noConfusion⟩) (homOfLE (by revert i; decide))
    have sub {a b : CostructuredArrow sieveX.ι y} (f g : a ⟶ b) : f = g :=
      CostructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)
    let c : TwoCones (S false) (S true) :=
      { s := t false
        t := t true
        s_mem := le_refl (x false)
        t_mem := le_refl (x true)
        toS := fun a h => CostructuredArrow.homMk (ObjectProperty.homMk (homOfLE h))
          (Subsingleton.elim _ _)
        toT := fun a h => CostructuredArrow.homMk (ObjectProperty.homMk (homOfLE h))
          (Subsingleton.elim _ _)
        uniqS := sub
        uniqT := sub
        downU := fun f h => (leOfHom f.left.hom).trans h
        downV := fun f h => (leOfHom f.left.hom).trans h
        cover := fun a => (by decide : ∀ a : Zig, a ≠ y → a ≤ x false ∨ a ≤ x true) _
          a.left.property }
    have : IsConnected (S false ⊓ S true).FullSubcategory := by
      let m₀ : CostructuredArrow sieveX.ι y :=
        CostructuredArrow.mk (Y := ⟨o, Zig.noConfusion⟩) (homOfLE (by decide))
      have hm₀ : m₀.left.obj ≤ x false ∧ m₀.left.obj ≤ x true := by
        change o ≤ x false ∧ o ≤ x true
        decide
      let m : (S false ⊓ S true).FullSubcategory := ⟨m₀, hm₀⟩
      have : Nonempty (S false ⊓ S true).FullSubcategory := ⟨m⟩
      have key (a : (S false ⊓ S true).FullSubcategory) : a.obj.left.obj ≤ o :=
        (by decide : ∀ a : Zig, a ≤ x false → a ≤ x true → a ≤ o) _ a.property.1 a.property.2
      have h (a) : Nonempty (a ⟶ m) :=
        ⟨ObjectProperty.homMk (CostructuredArrow.homMk (ObjectProperty.homMk (homOfLE (key a)))
          (Subsingleton.elim _ _))⟩
      exact zigzag_isConnected fun a b => Zigzag.of_hom_inv (h a).some (h b).some
    exact c.isAspherical_W₁
  · have : HasTerminal (CostructuredArrow sieveX.ι b) :=
      (CostructuredArrow.mkIdTerminal (S := sieveX.ι)
        (Y := (⟨b, hb⟩ : sieveX.FullSubcategory))).hasTerminal
    exact isAspherical_W₁_of_hasTerminal _

/-- The slice `{u₀, u₁}/y` is not empty and not connected. -/
lemma not_isTotallyDwyer : ¬ IsTotallyDwyer W₀ sieveU.ι := by
  intro h
  let a (i : Bool) : CostructuredArrow sieveU.ι y :=
    CostructuredArrow.mk (Y := ⟨u i, i, rfl⟩) (homOfLE (by revert i; decide))
  have := (h y ⟨a true⟩).isConnected
  have h1 := constant_of_preserves_morphisms (J := CostructuredArrow sieveU.ι y)
    (fun s => s.left.obj) (fun s s' f => by
      obtain ⟨i, hi⟩ := s.left.property
      obtain ⟨j, hj⟩ := s'.left.property
      have h2 : s.left.obj ≤ s'.left.obj := leOfHom f.left.hom
      rw [hi, hj] at h2 ⊢
      exact (by decide : ∀ i j, u i ≤ u j → u i = u j) i j h2) (a true) (a false)
  exact absurd (show u true = u false from h1) (by decide)

end Zig

/-- **Totally dwyérienne sieves do not compose for every basic localizer.** For the functors
bijective on connected components, there are sieves `U ⊆ X` of a finite poset such that `U → X` and
the inclusion of `X` are totally dwyérienne, and that of `U` is not. -/
theorem exists_not_isTotallyDwyer_W₀ :
    ∃ (Y : Type) (_ : SmallCategory Y) (U X : ObjectProperty Y) (hUX : U ≤ X),
      (∀ {a b : Y}, (a ⟶ b) → U b → U a) ∧ (∀ {a b : Y}, (a ⟶ b) → X b → X a) ∧
        IsTotallyDwyer W₀ (ObjectProperty.ιOfLE hUX) ∧ IsTotallyDwyer W₀ X.ι ∧
          ¬ IsTotallyDwyer W₀ U.ι :=
  ⟨Zig, inferInstance, Zig.sieveU, Zig.sieveX, Zig.sieveU_le, Zig.sieveU_down, Zig.sieveX_down,
    fun b hb => (Zig.isTotallyDwyer_U b hb).toW₀, fun b hb => (Zig.isTotallyDwyer_X b hb).toW₀,
    Zig.not_isTotallyDwyer⟩

/-- For `W₀`, a nonempty full cosieve of a total category need not be total. -/
theorem not_cosieveStable_W₀ : ¬ CosieveStable W₀.{0} := fun h =>
  Zig.not_isTotallyDwyer (IsTotallyDwyer.comp isBasicLocalizer_W₀ h
    (fun b hb => (Zig.isTotallyDwyer_U b hb).toW₀) (fun b hb => (Zig.isTotallyDwyer_X b hb).toW₀))

end Literature.Alderliefste2612_01498
