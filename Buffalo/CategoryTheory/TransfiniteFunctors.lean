/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.SmallObject.WellOrderInductionData
public import Mathlib.CategoryTheory.SmallObject.Iteration.FunctorOfCocone
import Grothendieck.Attr

/-!
# Construction of functors by transfinite recursion

Let `J` be a well-ordered type with a last element and `C` a category. A functor `J ⥤ C` is built by
transfinite recursion if, for every `j`, every functor defined on the `i < j` and satisfying the
conditions imposed so far has a cocone, whose vertex is taken as the value at `j`, for which the
condition at `j` is satisfied. No choice of colimits in `C` is needed.

## Main results

* `exists_functor`: the statement above.

## References

* used for the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 2:03:54
-/

@[expose] public section

universe w v u

open CategoryTheory Limits Opposite

namespace Buffalo.TransfiniteFunctors

noncomputable section

variable {J : Type w} [LinearOrder J] {C : Type u} [Category.{v} C]

/-- The restriction to the `k ≤ i` of a functor on the `k ≤ j`. -/
abbrev resLE {i j : J} (h : i ≤ j) (Φ : Set.Iic j ⥤ C) : Set.Iic i ⥤ C :=
  Monotone.functor (f := fun k : Set.Iic i => (⟨k.val, k.property.trans h⟩ : Set.Iic j))
    (fun _ _ h => h) ⋙ Φ

/-- The restriction to the `k ≤ i` of a functor on the `k < j`. -/
abbrev resIio {i j : J} (h : i < j) (Φ : Set.Iio j ⥤ C) : Set.Iic i ⥤ C :=
  Monotone.functor (f := fun k : Set.Iic i => (⟨k.val, lt_of_le_of_lt k.property h⟩ : Set.Iio j))
    (fun _ _ h => h) ⋙ Φ

/-- The restriction to the `k < j` of a functor on the `k ≤ j`. -/
abbrev lt {j : J} (Φ : Set.Iic j ⥤ C) : Set.Iio j ⥤ C :=
  Monotone.functor (f := fun k : Set.Iio j => (⟨k.val, k.property.le⟩ : Set.Iic j))
    (fun _ _ h => h) ⋙ Φ

/-- The cocone given by the value at `j`. -/
abbrev top {j : J} (Φ : Set.Iic j ⥤ C) : Cocone (lt Φ) where
  pt := Φ.obj ⟨j, le_rfl⟩
  ι :=
    { app := fun k => Φ.map (homOfLE k.property.le)
      naturality := fun k l f => by
        refine Eq.trans ?_ (Category.comp_id _).symm
        exact (Φ.map_comp _ _).symm }

theorem sigma_cocone_ext {K : Type*} [Category* K] {G F : K ⥤ C} {b : Cocone G} {c : Cocone F}
    (h₁ : ∀ k, G.obj k = F.obj k) (h₂ : b.pt = c.pt)
    (h₃ : ∀ {k l : K} (f : k ⟶ l), G.map f = eqToHom (h₁ k) ≫ F.map f ≫ eqToHom (h₁ l).symm)
    (h₄ : ∀ k, b.ι.app k = eqToHom (h₁ k) ≫ c.ι.app k ≫ eqToHom h₂.symm) :
    (⟨G, b⟩ : Σ F : K ⥤ C, Cocone F) = ⟨F, c⟩ := by
  obtain rfl : G = F := CategoryTheory.Functor.ext h₁ fun _ _ f => h₃ f
  obtain ⟨p, ι⟩ := b
  obtain ⟨q, κ⟩ := c
  obtain rfl : p = q := h₂
  obtain rfl : ι = κ := NatTrans.ext (funext fun k => (h₄ k).trans (by simp))
  rfl

/-- A functor on the `k < j` and a cocone define a functor on the `k ≤ j`. -/
theorem exists_extension {j : J} (F : Set.Iio j ⥤ C) (c : Cocone F) :
    ∃ Ψ : Set.Iic j ⥤ C, (⟨lt Ψ, top Ψ⟩ : Σ F : Set.Iio j ⥤ C, Cocone F) = ⟨F, c⟩ := by
  let Ψ := SmallObject.SuccStruct.ofCocone c
  have h₁ (k : Set.Iio j) : (lt Ψ).obj k = F.obj k :=
    SmallObject.SuccStruct.ofCocone_obj_eq c k.val k.property
  have h₂ : (top Ψ).pt = c.pt := SmallObject.SuccStruct.ofCocone_obj_eq_pt c
  have h₃ {k l : Set.Iio j} (f : k ⟶ l) :
      (lt Ψ).map f = eqToHom (h₁ k) ≫ F.map f ≫ eqToHom (h₁ l).symm :=
    SmallObject.SuccStruct.ofCocone_map c k.val l.val (leOfHom f) l.property
  have h₄ (k : Set.Iio j) : (top Ψ).ι.app k = eqToHom (h₁ k) ≫ c.ι.app k ≫ eqToHom h₂.symm :=
    SmallObject.SuccStruct.ofCocone_map_to_top c k.val k.property
  exact ⟨Ψ, sigma_cocone_ext h₁ h₂ h₃ h₄⟩

/-- Functors on the `k ≤ i`, for `i < j`, compatible with the restrictions, come from a functor on
the `k < j`. -/
theorem exists_glue {j : J} (x : ∀ i, i < j → Set.Iic i ⥤ C)
    (hx : ∀ i k (hi : i < j) (h : k ≤ i), resLE h (x i hi) = x k (h.trans_lt hi)) :
    ∃ F : Set.Iio j ⥤ C, ∀ i (hi : i < j), resIio hi F = x i hi := by
  have ho {i k : J} (hi : i < j) (h : k ≤ i) :
      (x k (h.trans_lt hi)).obj ⟨k, le_rfl⟩ = (x i hi).obj ⟨k, h⟩ :=
    (Functor.congr_obj (hx i k hi h) ⟨k, le_rfl⟩).symm
  have hm {i l k : J} (hi : i < j) (hl : l ≤ i) (h : k ≤ l) (e₁ e₂) :
      (x l (hl.trans_lt hi)).map (homOfLE h : (⟨k, h⟩ : Set.Iic l) ⟶ ⟨l, le_rfl⟩) =
        eqToHom e₁ ≫ (x i hi).map (homOfLE h : (⟨k, h.trans hl⟩ : Set.Iic i) ⟶ ⟨l, hl⟩) ≫
          eqToHom e₂ :=
    Functor.congr_hom (hx i l hi hl).symm (homOfLE h : (⟨k, h⟩ : Set.Iic l) ⟶ ⟨l, le_rfl⟩)
  let F : Set.Iio j ⥤ C :=
    { obj := fun k => (x k.val k.property).obj ⟨k.val, le_rfl⟩
      map := fun {k l} f => eqToHom (ho l.property (leOfHom f)) ≫
        (x l.val l.property).map (homOfLE (leOfHom f))
      map_id := fun k => by
        refine (congrArg (eqToHom _ ≫ ·) ((x k.val k.property).map_id _)).trans ?_
        exact Category.comp_id _
      map_comp := fun {k l m} f g => by
        have := hm m.property (leOfHom g) (leOfHom f)
          (Functor.congr_obj (hx m.val l.val m.property (leOfHom g)).symm ⟨k.val, leOfHom f⟩)
          (ho m.property (leOfHom g)).symm
        rw [this]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← Functor.map_comp]
        rfl }
  refine ⟨F, fun i hi => CategoryTheory.Functor.ext (fun k => ho hi k.property) fun k l f => ?_⟩
  have := hm hi l.property (leOfHom f)
    (Functor.congr_obj (hx i l.val hi l.property).symm ⟨k.val, leOfHom f⟩)
    (ho hi l.property).symm
  change eqToHom _ ≫ (x l.val _).map (homOfLE (leOfHom f)) = _
  rw [this]
  simp only [eqToHom_trans_assoc]
  rfl

variable [OrderBot J] [SuccOrder J] [WellFoundedLT J]

/-- **Construction of functors by transfinite recursion.** Let `P j F c` be a condition on a functor
`F` defined on the `i < j` and on a cocone `c` of `F`. Suppose that for every `j` and every `F`
whose restrictions satisfy the conditions at the `i < j` there is a cocone satisfying the condition
at `j`. Then there is a functor on `J` which satisfies all the conditions, the cocone at `j` being
given by its value at `j`. -/
theorem exists_functor [OrderTop J] (P : ∀ (j : J) (F : Set.Iio j ⥤ C), Cocone F → Prop)
    (h : ∀ (j : J) (F : Set.Iio j ⥤ C),
      (∀ i (hi : i < j), P i (lt (resIio hi F)) (top (resIio hi F))) → ∃ c, P j F c) :
    ∃ Φ : J ⥤ C, ∀ j, P j ((Set.principalSegIio j).monotone.functor ⋙ Φ)
      ((Set.principalSegIio j).cocone Φ) := by
  let S (j : J) : Type _ :=
    {Φ : Set.Iic j ⥤ C // ∀ i (hi : i ≤ j), P i (lt (resLE hi Φ)) (top (resLE hi Φ))}
  let F : Jᵒᵖ ⥤ Type _ :=
    { obj := fun j => S j.unop
      map := fun f => ↾fun Φ => ⟨resLE (leOfHom f.unop) Φ.val, fun i hi =>
        Φ.property i (hi.trans (leOfHom f.unop))⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  have key (j : J) (G : Set.Iio j ⥤ C)
      (hG : ∀ i (hi : i < j), P i (lt (resIio hi G)) (top (resIio hi G))) :
      ∃ Φ : S j, lt Φ.val = G := by
    obtain ⟨c, hc⟩ := h j G hG
    obtain ⟨Ψ, hΨ⟩ := exists_extension G c
    have h₀ : lt Ψ = G := congrArg Sigma.fst hΨ
    refine ⟨⟨Ψ, fun i hi => ?_⟩, h₀⟩
    obtain rfl | hi := hi.eq_or_lt
    · exact (congrArg (fun p : Σ F : Set.Iio i ⥤ C, Cocone F => P i p.1 p.2) hΨ).mpr hc
    · subst h₀
      exact hG i hi
  have d : F.WellOrderInductionData := .ofExists
    (fun j hj Φ => by
      let G : Set.Iio (Order.succ j) ⥤ C := Monotone.functor (f := fun k : Set.Iio (Order.succ j) =>
        (⟨k.val, Order.lt_succ_iff_of_not_isMax hj |>.1 k.property⟩ : Set.Iic j))
        (fun _ _ h => h) ⋙ Φ.val
      obtain ⟨Ψ, hΨ⟩ := key _ G fun i hi =>
        Φ.property i (Order.lt_succ_iff_of_not_isMax hj |>.1 hi)
      exact ⟨Ψ, Subtype.ext (congrArg (resIio (Order.lt_succ_of_not_isMax hj)) hΨ)⟩)
    (fun j hj x => by
      obtain ⟨G, hG⟩ := exists_glue (fun i hi => (x.val (op ⟨i, hi⟩)).val) fun i k hi hk =>
        congrArg Subtype.val (x.property (homOfLE hk : (⟨k, hk.trans_lt hi⟩ : Set.Iio j) ⟶
          ⟨i, hi⟩).op)
      obtain ⟨Ψ, hΨ⟩ := key j G fun i hi => by
        rw [hG i hi]
        exact (x.val (op ⟨i, hi⟩)).property i le_rfl
      exact ⟨Ψ, fun i hi => Subtype.ext ((congrArg (resIio hi) hΨ).trans (hG i hi))⟩)
  obtain ⟨Φ₀, -⟩ := key ⊥
    { obj := fun k => (not_lt_bot k.property).elim
      map := fun {k} => (not_lt_bot k.property).elim
      map_id := fun k => (not_lt_bot k.property).elim
      map_comp := fun {k} => (not_lt_bot k.property).elim } fun i hi => (not_lt_bot hi).elim
  let Φ := (d.sectionsMk Φ₀).val (op ⊤)
  exact ⟨Monotone.functor (f := fun k : J => (⟨k, le_top⟩ : Set.Iic ⊤)) (fun _ _ h => h) ⋙ Φ.val,
    fun j => Φ.property j le_top⟩

end

end Buffalo.TransfiniteFunctors
