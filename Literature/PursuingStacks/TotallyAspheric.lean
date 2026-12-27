/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.PursuingStacks.TestCategories
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.CategoryTheory.Localization.Adjunction
public import Mathlib.CategoryTheory.Localization.FiniteProducts

/-!
# Totally aspheric categories with a separating interval are strict test categories

*Pursuing Stacks*, §§ 44 c and 65 D (A. Grothendieck, SMF, vol. I, ed. G. Maltsiniotis, 2022;
arXiv:2111.01000v2), and G. Maltsiniotis, *La théorie de l'homotopie de Grothendieck* (2005),
Proposition 1.6.8: let `W` be a basic localizer and `A` a small category which is totally
`W`-aspheric (`A` and all `A/(a × b)` are `W`-aspheric). If there is a `W`-aspheric presheaf `I` on
`A` with two global sections that differ at every object, `A` is a strict `W`-test category. This is
one direction of the equivalences of § 65 D; the converse is not formalised. The definitions are
lean-pool's (`LeanPool.HomotopyTheoryOfCategories`), and `W` is any basic localizer.

The proof is the usual one, written out by us on lean-pool's definitions.

1. If every `I × y(a)` is aspheric, `I × X → X` is in `W_Â` for every presheaf `X`
   (`mem_prod_snd`, Theorem A over the elements of `X`).
2. The two sections give a map from `I` to `i_A^*({0 < 1})` (`SeparatingInterval.side`), so a
   natural transformation between functors `D ⥤ D'` gives a homotopy `I × i_A^* D → i_A^* D'`
   (`SeparatingInterval.homotopy`). When `D` has a final object, `i_A^* D` is aspheric
   (`SeparatingInterval.isAsphericalPresheaf_star`).
3. The slice of the counit `A/(i_A^* C) ⥤ C` over `c` is `A/(i_A^* (C/c))`
   (`isEquivalence_counitSlice`), so the counit is in `W` and the unit is in `W_Â`: `A` is a weak
   test category (`SeparatingInterval.isWeakTestCategory`).
4. The hypothesis of 1 passes to the slices `A/a`, whose final object makes them aspheric: `A` is a
   local test category (`SeparatingInterval.isLocalTestCategory`).
5. When all `A/(a × b)` are aspheric, `A/(X × Y) ⥤ A/X × A/Y` is in `W` (`mem_pairing`), so `W_Â` is
   stable under binary products and the localisation functor preserves them, which is lean-pool's
   form of strictness.

## Main results

* `IsTotallyAspheric`, `SeparatingInterval`: the two notions.
* `mem_prod`: a basic localizer is stable under products of two functors.
* `isStrictTestCategory_of_separatingInterval`: **the criterion**.

## References

* A. Grothendieck, *Pursuing Stacks*, §§ 44, 65 (arXiv:2111.01000v2)
* G. Maltsiniotis, *La théorie de l'homotopie de Grothendieck*, Astérisque 301 (2005), § 1.6
* D.-C. Cisinski, *Les préfaisceaux comme modèles des types d'homotopie*, Astérisque 308 (2006),
  Proposition 4.3.4
-/

@[expose] public section

namespace Literature.PursuingStacks

open CategoryTheory CategoryTheory.Limits Opposite LeanPool.HomotopyTheoryOfCategories

universe u

variable {W : MorphismProperty Cat.{u, u}}

section Aspheric

/-- A functor in `W` preserves and reflects `W`-asphericity. -/
theorem isAspherical_iff_of_mem (hW : IsBasicLocalizer W) {A B : Type u} [SmallCategory A]
    [SmallCategory B] (F : A ⥤ B) (hF : W F.toCatHom) :
    IsAspherical W A ↔ IsAspherical W B := by
  have e : F.toCatHom ≫ (Functor.star B).toCatHom = (Functor.star A).toCatHom :=
    congrArg Functor.toCatHom (Functor.punit_ext' _ _)
  unfold IsAspherical
  rw [← e]
  exact ⟨fun h ↦ hW.of_precomp _ _ hF h, fun h ↦ hW.comp_mem _ _ hF h⟩

/-- Equivalent small categories are aspheric together. -/
theorem isAspherical_iff_of_isEquivalence (hW : IsBasicLocalizer W) {A B : Type u}
    [SmallCategory A] [SmallCategory B] (F : A ⥤ B) [F.IsEquivalence] :
    IsAspherical W A ↔ IsAspherical W B :=
  isAspherical_iff_of_mem hW F (mem_of_isLeftAdjoint hW F)

/-- For `F` in `W`, the functor `F × C` is in `W`. -/
theorem mem_prod_id (hW : IsBasicLocalizer W) {A B : Type u} (C : Type u) [SmallCategory A]
    [SmallCategory B] [SmallCategory C] (F : A ⥤ B) (hF : W F.toCatHom) :
    W (F.prod (𝟭 C)).toCatHom := by
  refine hW.of_slices (F.prod (𝟭 C)) (CategoryTheory.Prod.snd B C) fun c ↦ ?_
  have hB : W (sliceFst B C c).toCatHom :=
    have := (sliceAdj B C c).isLeftAdjoint
    mem_of_isLeftAdjoint hW _
  have hA : W (sliceFst A C c).toCatHom :=
    have := (sliceAdj A C c).isLeftAdjoint
    mem_of_isLeftAdjoint hW _
  refine hW.of_postcomp _ (sliceFst B C c).toCatHom hB ?_
  exact hW.comp_mem (sliceFst A C c).toCatHom F.toCatHom hA hF

/-- For `F` in `W`, the functor `C × F` is in `W`. -/
theorem mem_id_prod (hW : IsBasicLocalizer W) {A B : Type u} (C : Type u) [SmallCategory A]
    [SmallCategory B] [SmallCategory C] (F : A ⥤ B) (hF : W F.toCatHom) :
    W ((𝟭 C).prod F).toCatHom := by
  have h1 : W (CategoryTheory.Prod.swap C A).toCatHom := mem_of_isLeftAdjoint hW _
  have h2 : W (CategoryTheory.Prod.swap B C).toCatHom := mem_of_isLeftAdjoint hW _
  exact hW.comp_mem _ _ (hW.comp_mem _ _ h1 (mem_prod_id hW C F hF)) h2

/-- A basic localizer is stable under products of two functors. -/
theorem mem_prod (hW : IsBasicLocalizer W) {A B C D : Type u} [SmallCategory A] [SmallCategory B]
    [SmallCategory C] [SmallCategory D] (F : A ⥤ B) (G : C ⥤ D) (hF : W F.toCatHom)
    (hG : W G.toCatHom) : W (F.prod G).toCatHom :=
  hW.comp_mem _ _ (mem_prod_id hW C F hF) (mem_id_prod hW B G hG)

end Aspheric

section Presheaves

variable {A : Type u} [SmallCategory A]

/-- A presheaf `X` on `A` is `W`-aspheric when the category of elements `A/X` is. -/
abbrev IsAsphericalPresheaf (W : MorphismProperty Cat.{u, u}) (X : Aᵒᵖ ⥤ Type u) : Prop :=
  IsAspherical W (CostructuredArrow yoneda X)

/-- `A/y(a)` has a final object. -/
theorem isAsphericalPresheaf_yoneda (hW : IsBasicLocalizer W) (a : A) :
    IsAsphericalPresheaf W (yoneda.obj a) :=
  have : HasTerminal (CostructuredArrow yoneda (yoneda.obj a)) :=
    (CostructuredArrow.mkIdTerminal (S := yoneda) (Y := a)).hasTerminal
  hW.aspherical_of_hasTerminal _

/-- Two presheaves related by a map in `W_Â` are aspheric together. -/
theorem isAsphericalPresheaf_iff_of_mem (hW : IsBasicLocalizer W) {X Y : Aᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (hf : presheafWeq A W f) : IsAsphericalPresheaf W X ↔ IsAsphericalPresheaf W Y :=
  isAspherical_iff_of_mem hW (CostructuredArrow.map f) hf

/-- Two maps into an explicit product of presheaves with the same components are equal. -/
theorem prod_hom_ext {X Y Z : Aᵒᵖ ⥤ Type u} (s t : Z ⟶ FunctorToTypes.prod X Y)
    (h₁ : s ≫ FunctorToTypes.prod.fst = t ≫ FunctorToTypes.prod.fst)
    (h₂ : s ≫ FunctorToTypes.prod.snd = t ≫ FunctorToTypes.prod.snd) : s = t :=
  BinaryFan.IsLimit.hom_ext (FunctorToTypes.binaryProductLimit X Y) h₁ h₂

/-- The element of `X(a)` of an object `(a, x)` of `A/X`. -/
def elt {X : Aᵒᵖ ⥤ Type u} (t : CostructuredArrow yoneda X) : X.obj (op t.left) :=
  yonedaEquiv t.hom

theorem elt_map {X : Aᵒᵖ ⥤ Type u} {s t : CostructuredArrow yoneda X} (φ : s ⟶ t) :
    X.map φ.left.op (elt t) = elt s :=
  (yonedaEquiv_naturality t.hom φ.left).trans (congrArg _ (CostructuredArrow.w φ))

/-- An arrow of `A/X` from an arrow of `A` compatible with the elements. -/
def homOfElt {X : Aᵒᵖ ⥤ Type u} {s t : CostructuredArrow yoneda X} (g : s.left ⟶ t.left)
    (h : X.map g.op (elt t) = elt s) : s ⟶ t :=
  CostructuredArrow.homMk g (yonedaEquiv.injective ((yonedaEquiv_naturality t.hom g).symm.trans h))

/-- The object `(a, x)` of `A/X`. -/
def ofElt {X : Aᵒᵖ ⥤ Type u} {a : A} (x : X.obj (op a)) : CostructuredArrow yoneda X :=
  CostructuredArrow.mk (yonedaEquiv.symm x)

theorem elt_ofElt {X : Aᵒᵖ ⥤ Type u} {a : A} (x : X.obj (op a)) : elt (ofElt x) = x :=
  yonedaEquiv.apply_symm_apply x

/-- An object of `A/X` is given by its element. -/
theorem ofElt_eq {X : Aᵒᵖ ⥤ Type u} (t : CostructuredArrow yoneda X) {x : X.obj (op t.left)}
    (h : x = elt t) : ofElt x = t := by
  subst h
  exact congrArg (fun k ↦ CostructuredArrow.mk k) (yonedaEquiv.symm_apply_apply t.hom)

/-- `A/1 ⥤ A` is an equivalence, for a presheaf `1` with one element at each object. -/
theorem isEquivalence_proj {X : Aᵒᵖ ⥤ Type u} [∀ a, Unique (X.obj a)] :
    (CostructuredArrow.proj yoneda X).IsEquivalence where
  faithful := ⟨fun {s t} φ ψ e ↦ by
    ext
    exact e⟩
  full := ⟨fun {s t} g ↦ ⟨homOfElt g (Subsingleton.elim _ _), rfl⟩⟩
  essSurj := ⟨fun a ↦ ⟨ofElt default, ⟨Iso.refl _⟩⟩⟩

section Slice

variable {X Y P : Aᵒᵖ ⥤ Type u} (f : X ⟶ Y) {a : A} (y : yoneda.obj a ⟶ Y) (p : P ⟶ X)
  (q : P ⟶ yoneda.obj a) (w : p ≫ f = q ≫ y)

/-- The functor from `A/P` to the slice of `A/X ⥤ A/Y` over `(a, y)`, for a commutative square. -/
noncomputable def sliceOfSquare : CostructuredArrow yoneda P ⥤
    CostructuredArrow (CostructuredArrow.map f : CostructuredArrow yoneda X ⥤ _)
      (CostructuredArrow.mk y) where
  obj t := CostructuredArrow.mk (Y := CostructuredArrow.mk (t.hom ≫ p))
    (CostructuredArrow.homMk (yoneda.preimage (t.hom ≫ q)) (by
      simp [w]))
  map φ := CostructuredArrow.homMk (CostructuredArrow.homMk φ.left (by simp)) (by
    ext
    apply yoneda.map_injective
    simp)

/-- For a pullback square (tested on representables), `A/P` is the slice of `A/X ⥤ A/Y` over
`(a, y)`. -/
theorem isEquivalence_sliceOfSquare
    (h : ∀ (c : A) (u : yoneda.obj c ⟶ X) (v : yoneda.obj c ⟶ yoneda.obj a), u ≫ f = v ≫ y →
      ∃ t : yoneda.obj c ⟶ P, t ≫ p = u ∧ t ≫ q = v)
    (h' : ∀ (c : A) (s t : yoneda.obj c ⟶ P), s ≫ p = t ≫ p → s ≫ q = t ≫ q → s = t) :
    (sliceOfSquare f y p q w).IsEquivalence where
  faithful := ⟨fun {s t} φ ψ e ↦ by
    ext
    exact congrArg (fun k ↦ k.left.left) e⟩
  full := ⟨fun {s t} φ ↦ by
    refine ⟨CostructuredArrow.homMk φ.left.left (h' _ _ _ ?_ ?_), ?_⟩
    · have := CostructuredArrow.w φ.left
      simpa [sliceOfSquare] using this
    · have := congrArg (fun k ↦ yoneda.map k.left) (CostructuredArrow.w φ)
      simpa [sliceOfSquare] using this
    · ext
      rfl⟩
  essSurj := ⟨fun s ↦ by
    have e := CostructuredArrow.w s.hom
    obtain ⟨t, h₁, h₂⟩ := h s.left.left s.left.hom (yoneda.map s.hom.left) e.symm
    refine ⟨CostructuredArrow.mk t, ⟨CostructuredArrow.isoMk
      (CostructuredArrow.isoMk (Iso.refl _) ?_) ?_⟩⟩
    · simp [sliceOfSquare, h₁]
    · ext
      apply yoneda.map_injective
      simp [sliceOfSquare, h₂]⟩

end Slice

/-- **Theorem A for presheaves**, for a projection: if `I × y(a)` is `W`-aspheric for every `a`,
the projection `I × X → X` is in `W_Â` for every presheaf `X`. -/
theorem mem_prod_snd (hW : IsBasicLocalizer W) {I : Aᵒᵖ ⥤ Type u}
    (hI : ∀ a : A, IsAsphericalPresheaf W (FunctorToTypes.prod I (yoneda.obj a)))
    (X : Aᵒᵖ ⥤ Type u) :
    presheafWeq A W (FunctorToTypes.prod.snd : FunctorToTypes.prod I X ⟶ X) := by
  refine mem_of_isAsphericalFunctor hW _ fun y ↦ ?_
  let j : FunctorToTypes.prod I (yoneda.obj y.left) ⟶ FunctorToTypes.prod I X :=
    FunctorToTypes.prod.lift FunctorToTypes.prod.fst (FunctorToTypes.prod.snd ≫ y.hom)
  have hq := isEquivalence_sliceOfSquare
    (FunctorToTypes.prod.snd : FunctorToTypes.prod I X ⟶ X) y.hom j FunctorToTypes.prod.snd rfl
    (fun c u v e ↦ ⟨FunctorToTypes.prod.lift (u ≫ FunctorToTypes.prod.fst) v,
      prod_hom_ext _ _ rfl e.symm, rfl⟩)
    (fun c s t h₁ h₂ ↦ prod_hom_ext _ _
      (by have := congrArg (fun k ↦ k ≫ FunctorToTypes.prod.fst) h₁; exact this) h₂)
  exact (isAspherical_iff_of_isEquivalence hW (sliceOfSquare
    (FunctorToTypes.prod.snd : FunctorToTypes.prod I X ⟶ X) y.hom j
    FunctorToTypes.prod.snd rfl)).1 (hI y.left)

section Pairing

variable {X Y P : Aᵒᵖ ⥤ Type u} (p : P ⟶ X) (q : P ⟶ Y)

/-- The functor `A/P ⥤ A/X × A/Y` of a span of presheaves. -/
abbrev pairing : CostructuredArrow yoneda P ⥤
    CostructuredArrow yoneda X × CostructuredArrow yoneda Y :=
  (CostructuredArrow.map p).prod' (CostructuredArrow.map q)

variable (h : ∀ (c : A) (u : yoneda.obj c ⟶ X) (v : yoneda.obj c ⟶ Y),
    ∃ t : yoneda.obj c ⟶ P, t ≫ p = u ∧ t ≫ q = v)
  (h' : ∀ (c : A) (s t : yoneda.obj c ⟶ P), s ≫ p = t ≫ p → s ≫ q = t ≫ q → s = t)

/-- The functor from `A/(y(a) × y(b))` to the slice of `A/P ⥤ A/X × A/Y` over
`((a, x), (b, y))`. -/
noncomputable def pairingSlice (z : CostructuredArrow yoneda X × CostructuredArrow yoneda Y) :
    CostructuredArrow yoneda
      (FunctorToTypes.prod (yoneda.obj z.1.left) (yoneda.obj z.2.left)) ⥤
      CostructuredArrow (pairing p q) z where
  obj t := CostructuredArrow.mk
    (Y := CostructuredArrow.mk
      (h t.left (t.hom ≫ FunctorToTypes.prod.fst ≫ z.1.hom)
        (t.hom ≫ FunctorToTypes.prod.snd ≫ z.2.hom)).choose)
    (Prod.mkHom
      (CostructuredArrow.homMk (yoneda.preimage (t.hom ≫ FunctorToTypes.prod.fst)) (by
        have := (h t.left (t.hom ≫ FunctorToTypes.prod.fst ≫ z.1.hom)
          (t.hom ≫ FunctorToTypes.prod.snd ≫ z.2.hom)).choose_spec.1
        simp [this]))
      (CostructuredArrow.homMk (yoneda.preimage (t.hom ≫ FunctorToTypes.prod.snd)) (by
        have := (h t.left (t.hom ≫ FunctorToTypes.prod.fst ≫ z.1.hom)
          (t.hom ≫ FunctorToTypes.prod.snd ≫ z.2.hom)).choose_spec.2
        simp [this])))
  map {s t} φ := CostructuredArrow.homMk (CostructuredArrow.homMk φ.left (by
      have hs := (h s.left (s.hom ≫ FunctorToTypes.prod.fst ≫ z.1.hom)
          (s.hom ≫ FunctorToTypes.prod.snd ≫ z.2.hom)).choose_spec
      have ht := (h t.left (t.hom ≫ FunctorToTypes.prod.fst ≫ z.1.hom)
          (t.hom ≫ FunctorToTypes.prod.snd ≫ z.2.hom)).choose_spec
      apply h'
      · simp [hs.1, ht.1]
      · simp [hs.2, ht.2])) (by
    ext
    · apply yoneda.map_injective
      simp
    · apply yoneda.map_injective
      simp)

/-- `A/(y(a) × y(b))` is the slice of `A/P ⥤ A/X × A/Y` over `((a, x), (b, y))`. -/
theorem isEquivalence_pairingSlice
    (z : CostructuredArrow yoneda X × CostructuredArrow yoneda Y) :
    (pairingSlice p q h h' z).IsEquivalence where
  faithful := ⟨fun {s t} φ ψ e ↦ by
    ext
    exact congrArg (fun k ↦ k.left.left) e⟩
  full := ⟨fun {s t} φ ↦ by
    refine ⟨CostructuredArrow.homMk φ.left.left (prod_hom_ext _ _ ?_ ?_), ?_⟩
    · have := congrArg (fun k ↦ yoneda.map k.1.left) (CostructuredArrow.w φ)
      simpa [pairingSlice] using this
    · have := congrArg (fun k ↦ yoneda.map k.2.left) (CostructuredArrow.w φ)
      simpa [pairingSlice] using this
    · ext
      rfl⟩
  essSurj := ⟨fun s ↦ by
    have e₁ := CostructuredArrow.w s.hom.1
    have e₂ := CostructuredArrow.w s.hom.2
    let t : CostructuredArrow yoneda
        (FunctorToTypes.prod (yoneda.obj z.1.left) (yoneda.obj z.2.left)) :=
      CostructuredArrow.mk (Y := s.left.left)
        (FunctorToTypes.prod.lift (yoneda.map s.hom.1.left) (yoneda.map s.hom.2.left))
    have ht := (h t.left (t.hom ≫ FunctorToTypes.prod.fst ≫ z.1.hom)
      (t.hom ≫ FunctorToTypes.prod.snd ≫ z.2.hom)).choose_spec
    refine ⟨t, ⟨CostructuredArrow.isoMk (CostructuredArrow.isoMk (Iso.refl _) ?_) ?_⟩⟩
    · apply h'
      · refine Eq.trans ?_ ht.1.symm
        exact (congrArg (· ≫ _) (yoneda.map_id _)).trans ((Category.id_comp _).trans e₁.symm)
      · refine Eq.trans ?_ ht.2.symm
        exact (congrArg (· ≫ _) (yoneda.map_id _)).trans ((Category.id_comp _).trans e₂.symm)
    · ext
      · apply yoneda.map_injective
        simp [pairingSlice, t]
      · apply yoneda.map_injective
        simp [pairingSlice, t]⟩

include h h' in
/-- If every `y(a) × y(b)` is `W`-aspheric and `P` is the product of `X` and `Y`, the functor
`A/P ⥤ A/X × A/Y` is in `W`. -/
theorem mem_pairing (hW : IsBasicLocalizer W)
    (hA : ∀ a b : A, IsAsphericalPresheaf W (FunctorToTypes.prod (yoneda.obj a) (yoneda.obj b))) :
    W (pairing p q).toCatHom := by
  refine mem_of_isAsphericalFunctor hW _ fun z ↦ ?_
  have := isEquivalence_pairingSlice p q h h' z
  exact (isAspherical_iff_of_isEquivalence hW (pairingSlice p q h h' z)).1 (hA _ _)

end Pairing

/-- Over a base with `W`-aspheric products of representables, the product of two `W`-aspheric
presheaves is `W`-aspheric. -/
theorem isAsphericalPresheaf_prod (hW : IsBasicLocalizer W)
    (hA : ∀ a b : A, IsAsphericalPresheaf W (FunctorToTypes.prod (yoneda.obj a) (yoneda.obj b)))
    {X Y : Aᵒᵖ ⥤ Type u} (hX : IsAsphericalPresheaf W X) (hY : IsAsphericalPresheaf W Y) :
    IsAsphericalPresheaf W (FunctorToTypes.prod X Y) := by
  refine (isAspherical_iff_of_mem hW _ (mem_pairing FunctorToTypes.prod.fst FunctorToTypes.prod.snd
    (fun c u v ↦ ⟨FunctorToTypes.prod.lift u v, rfl, rfl⟩)
    (fun c s t ↦ prod_hom_ext s t) hW hA)).2 ?_
  refine (isAspherical_iff_of_mem hW _ (mem_snd_of_isAspherical _ _ hW hX)).2 hY

/-- When the products of representables are `W`-aspheric, `W_Â` is stable under binary products. -/
theorem isStableUnderProductsOfShape_walkingPair (hW : IsBasicLocalizer W)
    (hA : ∀ a b : A, IsAsphericalPresheaf W (FunctorToTypes.prod (yoneda.obj a) (yoneda.obj b))) :
    (presheafWeq A W).IsStableUnderProductsOfShape WalkingPair where
  condition X₁ X₂ c₁ c₂ hc₁ hc₂ f hf φ hφ := by
    have key : ∀ {X : Discrete WalkingPair ⥤ Aᵒᵖ ⥤ Type u} (c : Cone X), IsLimit c →
        W (pairing (c.π.app ⟨.left⟩) (c.π.app ⟨.right⟩)).toCatHom := fun {X} c hc ↦
      mem_pairing _ _
        (fun d u v ↦ ⟨hc.lift ⟨_, Discrete.natTrans fun j ↦
          match j with
          | ⟨.left⟩ => u
          | ⟨.right⟩ => v⟩, hc.fac _ _, hc.fac _ _⟩)
        (fun d s t h₁ h₂ ↦ hc.hom_ext fun ⟨j⟩ ↦ by
          cases j
          exacts [h₁, h₂]) hW hA
    refine hW.of_postcomp _ _ (key c₂ hc₂) ?_
    have hmap : ∀ {P X Y : Aᵒᵖ ⥤ Type u} (g : P ⟶ X) (k : X ⟶ Y),
        (CostructuredArrow.map (g ≫ k) : CostructuredArrow yoneda P ⥤ _) =
          CostructuredArrow.map g ⋙ CostructuredArrow.map k := fun g k ↦
      congrArg (fun F ↦ F.toFunctor) ((iAFunctor A).map_comp g k)
    have e : CostructuredArrow.map φ ⋙ pairing (c₂.π.app ⟨.left⟩) (c₂.π.app ⟨.right⟩) =
        pairing (c₁.π.app ⟨.left⟩) (c₁.π.app ⟨.right⟩) ⋙
          (CostructuredArrow.map (f.app ⟨.left⟩)).prod
            (CostructuredArrow.map (f.app ⟨.right⟩)) := by
      change (CostructuredArrow.map φ ⋙ CostructuredArrow.map _).prod'
        (CostructuredArrow.map φ ⋙ CostructuredArrow.map _) =
        (CostructuredArrow.map _ ⋙ CostructuredArrow.map _).prod'
        (CostructuredArrow.map _ ⋙ CostructuredArrow.map _)
      rw [← hmap, ← hmap, ← hmap, ← hmap, hφ, hφ]
    change W (CostructuredArrow.map φ ⋙ pairing (c₂.π.app ⟨.left⟩) (c₂.π.app ⟨.right⟩)).toCatHom
    rw [e]
    exact hW.comp_mem _ _ (key c₁ hc₁) (mem_prod hW _ _ (hf _) (hf _))

end Presheaves

section Counit

variable {A : Type u} [SmallCategory A]

/-- Two objects over `c` with the same source and the same structure map are equal. -/
theorem over_ext {C : Type u} [SmallCategory C] {c : C} {P Q : Over c} (e : P.left = Q.left)
    (h : P.hom = eqToHom e ≫ Q.hom) : P = Q := by
  obtain ⟨P, ⟨⟨⟩⟩, p⟩ := P
  obtain ⟨Q, ⟨⟨⟩⟩, q⟩ := Q
  cases e
  obtain rfl : p = q := h.trans (Category.id_comp _)
  rfl

/-- Two objects of a slice with the same source and the same structure map are equal. -/
theorem costructuredArrow_ext {B C : Type u} [SmallCategory B] [SmallCategory C] {F : B ⥤ C}
    {c : C} {P Q : CostructuredArrow F c} (e : P.left = Q.left)
    (h : P.hom = eqToHom (congrArg F.obj e) ≫ Q.hom) : P = Q := by
  obtain ⟨P, ⟨⟨⟩⟩, p⟩ := P
  obtain ⟨Q, ⟨⟨⟩⟩, q⟩ := Q
  cases e
  obtain rfl : p = q := h.trans (Category.id_comp _)
  rfl

/-- Two functors `A/a ⥤ C/c` with the same composite to `C` and the same structure map at the
final object are equal. -/
theorem over_functor_ext {C : Type u} [SmallCategory C] {a : A} {c : C} (U V : Over a ⥤ Over c)
    (hF : U ⋙ Over.forget c = V ⋙ Over.forget c)
    (hh : (U.obj (Over.mk (𝟙 a))).hom =
      eqToHom (Functor.congr_obj hF _) ≫ (V.obj (Over.mk (𝟙 a))).hom) : U = V := by
  have hobj : ∀ k, U.obj k = V.obj k := fun k ↦ by
    let r : k ⟶ Over.mk (𝟙 a) := Over.homMk k.hom
    have h₁ : (U.obj k).hom = eqToHom (Functor.congr_obj hF k) ≫ (V.obj k).hom := by
      rw [← Over.w (U.map r), ← Over.w (V.map r), hh]
      have := Functor.congr_hom hF r
      simp only [Functor.comp_map, Over.forget_map, Functor.comp_obj, Over.forget_obj] at this
      rw [this]
      simp
    exact over_ext (Functor.congr_obj hF k) h₁
  refine CategoryTheory.Functor.ext hobj fun k l φ ↦ Over.OverMorphism.ext ?_
  have := Functor.congr_hom hF φ
  simpa using this

variable {W : MorphismProperty Cat.{u, u}}

/-- The counit `A/(i_A^* C) ⥤ C` of `i_A ⊣ i_A^*`, `(a, U) ↦ U(𝟙_a)`. -/
abbrev counitFunctor (C : Cat.{u, u}) :
    CostructuredArrow yoneda ((iAStarFunctor A).obj C) ⥤ C :=
  ((iAAdjunction A).counit.app C).toFunctor

/-- The projection `i_A^* (C/c) → i_A^* C`. -/
abbrev starForget (C : Cat.{u, u}) (c : C) :
    (iAStarFunctor A).obj (Cat.of (Over c)) ⟶ (iAStarFunctor A).obj C :=
  (iAStarFunctor A).map (Over.forget c).toCatHom

/-- The functor `A/a ⥤ C` of an object `(a, U)` of `A/(i_A^* C)`. -/
def starElt {C : Cat.{u, u}} (t : CostructuredArrow yoneda ((iAStarFunctor A).obj C)) :
    Over t.left ⥤ C :=
  Cat.Hom.toFunctor (C := Cat.of (Over t.left)) (yonedaEquiv t.hom)

/-- An arrow of `A/(i_A^* C)` over `g` is the equation `U = V ∘ (A/g)`. -/
theorem starElt_eq {C : Cat.{u, u}} {s t : CostructuredArrow yoneda ((iAStarFunctor A).obj C)}
    (φ : s ⟶ t) : starElt s = Over.map φ.left ⋙ starElt t :=
  congrArg (fun F ↦ Cat.Hom.toFunctor F) (app_eq_overMap_comp (𝟙 _) φ)

/-- The converse of `starElt_eq`. -/
theorem yoneda_map_comp_of_starElt {C : Cat.{u, u}}
    {s t : CostructuredArrow yoneda ((iAStarFunctor A).obj C)} (g : s.left ⟶ t.left)
    (h : starElt s = Over.map g ⋙ starElt t) : yoneda.map g ≫ t.hom = s.hom :=
  yonedaEquiv.injective ((yonedaEquiv_naturality t.hom g).symm.trans
    (Cat.Hom.ext h.symm))

/-- The action of the counit on arrows, for a target coming from `i_A^* (C/c)`. -/
theorem overTransport_forget {C : Type u} [SmallCategory C] {c : C} {a b : A} (f : a ⟶ b)
    (G : Over a ⥤ C) (H : Over b ⥤ Over c) (hG : G = Over.map f ⋙ H ⋙ Over.forget c)
    (e : G.toCatHom = (Over.map f).toCatHom ≫ (H ⋙ Over.forget c).toCatHom) :
    overTransport (C := Cat.of C) f G.toCatHom (H ⋙ Over.forget c).toCatHom e ≫
      (H.obj (Over.mk (𝟙 b))).hom =
        eqToHom (Functor.congr_obj hG _) ≫ ((Over.map f ⋙ H).obj (Over.mk (𝟙 a))).hom := by
  subst hG
  have h := Over.w (H.map (Over.homMk f (by simp) : Over.mk (𝟙 a ≫ f) ⟶ Over.mk (𝟙 b)))
  unfold overTransport
  rw [Category.assoc]
  exact congrArg (fun k ↦ _ ≫ k) h

/-- The functor from `A/(i_A^* (C/c))` to the slice of `A/(i_A^* C) ⥤ C` over `c`. -/
def counitSlice (C : Cat.{u, u}) (c : C) :
    CostructuredArrow yoneda ((iAStarFunctor A).obj (Cat.of (Over c))) ⥤
      CostructuredArrow (counitFunctor (A := A) C) c where
  obj t := CostructuredArrow.mk (Y := (CostructuredArrow.map (starForget C c)).obj t)
    ((starElt t).obj (Over.mk (𝟙 _))).hom
  map {s t} φ := CostructuredArrow.homMk ((CostructuredArrow.map (starForget C c)).map φ) (by
    refine (overTransport_forget φ.left (starElt s ⋙ Over.forget c) (starElt t)
      (congrArg (· ⋙ Over.forget c) (starElt_eq φ))
      (app_eq_overMap_comp (𝟙 _) ((CostructuredArrow.map (starForget C c)).map φ))).trans ?_
    have h := Functor.congr_obj (starElt_eq φ) (Over.mk (𝟙 _))
    have : ∀ {P Q : Over c} (h : P = Q) (e : P.left = Q.left), eqToHom e ≫ Q.hom = P.hom := by
      rintro P _ rfl e
      exact Category.id_comp _
    exact this h _)
  map_id _ := by
    ext
    rfl
  map_comp _ _ := by
    ext
    rfl

/-- `A/(i_A^* (C/c))` is the slice of the counit `A/(i_A^* C) ⥤ C` over `c`. -/
theorem isEquivalence_counitSlice (C : Cat.{u, u}) (c : C) :
    (counitSlice (A := A) C c).IsEquivalence where
  faithful := ⟨fun {s t} φ ψ e ↦ by
    ext
    exact congrArg (fun k ↦ k.left.left) e⟩
  full := ⟨fun {s t} ψ ↦ by
    let g : s.left ⟶ t.left := ψ.left.left
    have h₁ : starElt s ⋙ Over.forget c = (Over.map g ⋙ starElt t) ⋙ Over.forget c :=
      starElt_eq ψ.left
    have key : starElt s = Over.map g ⋙ starElt t := by
      refine over_functor_ext _ _ h₁ ?_
      exact (CostructuredArrow.w ψ).symm.trans
        (overTransport_forget g (starElt s ⋙ Over.forget c) (starElt t) h₁
          (app_eq_overMap_comp (𝟙 _) ψ.left))
    refine ⟨CostructuredArrow.homMk g (yoneda_map_comp_of_starElt g key), ?_⟩
    ext
    rfl⟩
  essSurj := ⟨fun s ↦ by
    let V : Over s.left.left ⥤ C := starElt s.left
    let q : V.obj (Over.mk (𝟙 _)) ⟶ c := s.hom
    let U : Over s.left.left ⥤ Over c := Functor.toOver V c
      (fun k ↦ V.map (Over.homMk k.hom : k ⟶ Over.mk (𝟙 _)) ≫ q)
      (fun φ ↦ by
        rw [← Category.assoc, ← Functor.map_comp]
        congr 2
        ext
        simp)
    let x : ((iAStarFunctor A).obj (Cat.of (Over c))).obj (op s.left.left) := U.toCatHom
    let t : CostructuredArrow yoneda ((iAStarFunctor A).obj (Cat.of (Over c))) :=
      CostructuredArrow.mk (Y := s.left.left) (yonedaEquiv.symm x)
    have hU : starElt t = U := congrArg (fun F ↦ Cat.Hom.toFunctor F)
      (yonedaEquiv.apply_symm_apply x)
    have ht : t.hom ≫ starForget C c = s.left.hom :=
      yonedaEquiv.injective (Cat.Hom.ext (congrArg (· ⋙ Over.forget c) hU))
    have hL : (CostructuredArrow.map (starForget C c)).obj t = s.left :=
      congrArg (fun k ↦ CostructuredArrow.mk k) ht
    have hq : (U.obj (Over.mk (𝟙 _))).hom = q := by
      have e : (Over.homMk (𝟙 _) : Over.mk (𝟙 s.left.left) ⟶ Over.mk (𝟙 _)) = 𝟙 _ := by
        ext
        rfl
      change V.map (Over.homMk (𝟙 _)) ≫ q = q
      rw [e, V.map_id, Category.id_comp]
    have hs : (counitSlice C c).obj t = s := costructuredArrow_ext hL (by
      have h₁ : ∀ {P Q : Over c} (h : P = Q),
          P.hom = eqToHom (congrArg (fun R ↦ R.left) h) ≫ Q.hom := by
        rintro P _ rfl
        exact (Category.id_comp _).symm
      refine (h₁ (Functor.congr_obj hU (Over.mk (𝟙 _)))).trans ?_
      exact congrArg (fun r ↦ _ ≫ r) hq)
    exact ⟨t, ⟨eqToIso hs⟩⟩⟩

end Counit

section Interval

variable (A : Type u) [SmallCategory A]

/-- A **separating interval** on `A`: a presheaf `I` with two global sections that differ at every
object of `A` (« segment séparant »). -/
structure SeparatingInterval where
  /-- The presheaf. -/
  I : Aᵒᵖ ⥤ Type u
  /-- The section `e₀` of `I`. -/
  e₀ : ∀ a : A, I.obj (op a)
  /-- The section `e₁` of `I`. -/
  e₁ : ∀ a : A, I.obj (op a)
  map_e₀ : ∀ {a b : A} (f : a ⟶ b), I.map f.op (e₀ b) = e₀ a
  map_e₁ : ∀ {a b : A} (f : a ⟶ b), I.map f.op (e₁ b) = e₁ a
  ne : ∀ a : A, e₀ a ≠ e₁ a

variable {A}

namespace SeparatingInterval

variable (J : SeparatingInterval A)

open Classical in
/-- The functor `A/a ⥤ {0 < 1}` attached to `i ∈ I(a)`: it is `0` where `i` restricts to `e₀`. -/
noncomputable def side {a : A} (i : J.I.obj (op a)) : Over a ⥤ Fin 2 where
  obj k := if J.I.map k.hom.op i = J.e₀ k.left then 0 else 1
  map {k l} φ := homOfLE (by
    split_ifs with h h' h'
    · exact le_rfl
    · exact Fin.zero_le _
    · refine absurd ?_ h
      have e : k.hom = φ.left ≫ l.hom := (Over.w φ).symm
      rw [e, op_comp, Functor.map_comp, ← J.map_e₀ φ.left, ← h']
      rfl
    · exact le_rfl)

theorem side_e₀ (a : A) : J.side (J.e₀ a) = (Functor.const _).obj 0 :=
  CategoryTheory.Functor.ext (fun k ↦ ite_eq_left (J.map_e₀ k.hom))
    fun _ _ _ ↦ Subsingleton.elim _ _

theorem side_e₁ (a : A) : J.side (J.e₁ a) = (Functor.const _).obj 1 :=
  CategoryTheory.Functor.ext
    (fun k ↦ ite_eq_right fun h ↦ J.ne k.left (h.symm.trans (J.map_e₁ k.hom)))
    fun _ _ _ ↦ Subsingleton.elim _ _

theorem side_map {a b : A} (f : a ⟶ b) (i : J.I.obj (op b)) :
    J.side (J.I.map f.op i) = Over.map f ⋙ J.side i :=
  CategoryTheory.Functor.ext (fun k ↦ by
    have e : J.I.map k.hom.op (J.I.map f.op i) = J.I.map (k.hom ≫ f).op i := by
      rw [op_comp, Functor.map_comp]
      rfl
    classical
    exact if_congr (iff_of_eq (congrArg (· = J.e₀ k.left) e)) rfl rfl)
    fun _ _ _ ↦ Subsingleton.elim _ _

/-- For a natural transformation `α : u ⟶ v` of functors `D ⥤ D'`, the homotopy
`I × i_A^* D → i_A^* D'`. -/
noncomputable def homotopy {D D' : Type u} [SmallCategory D] [SmallCategory D'] {u v : D ⥤ D'}
    (α : u ⟶ v) :
    FunctorToTypes.prod J.I ((iAStarFunctor A).obj (Cat.of D)) ⟶
      (iAStarFunctor A).obj (Cat.of D') where
  app a := ↾fun x ↦ ((J.side x.1).prod' (Cat.Hom.toFunctor (C := Cat.of (Over a.unop)) x.2) ⋙
    cylinder α).toCatHom
  naturality a b f := by
    ext x
    refine Cat.Hom.ext ?_
    exact congrArg (fun F ↦ (Functor.prod' F
      (Over.map f.unop ⋙ Cat.Hom.toFunctor (C := Cat.of (Over a.unop)) x.2)) ⋙ cylinder α)
      (J.side_map f.unop x.1)

/-- The section `(e₀, id)` of `I × X → X`. -/
def ι₀ (X : Aᵒᵖ ⥤ Type u) : X ⟶ FunctorToTypes.prod J.I X where
  app a := ↾fun x ↦ (J.e₀ a.unop, x)
  naturality _ _ f := by
    ext x
    exacts [(J.map_e₀ f.unop).symm, rfl]

/-- The section `(e₁, id)` of `I × X → X`. -/
def ι₁ (X : Aᵒᵖ ⥤ Type u) : X ⟶ FunctorToTypes.prod J.I X where
  app a := ↾fun x ↦ (J.e₁ a.unop, x)
  naturality _ _ f := by
    ext x
    exacts [(J.map_e₁ f.unop).symm, rfl]

theorem ι₀_homotopy {D D' : Type u} [SmallCategory D] [SmallCategory D'] {u v : D ⥤ D'}
    (α : u ⟶ v) : J.ι₀ _ ≫ J.homotopy α = (iAStarFunctor A).map u.toCatHom := by
  ext a x
  refine Cat.Hom.ext ?_
  let U : Over a.unop ⥤ D := Cat.Hom.toFunctor (C := Cat.of (Over a.unop)) x
  change (J.side (J.e₀ _)).prod' U ⋙ cylinder α = U ⋙ u
  rw [J.side_e₀]
  exact congrArg (U ⋙ ·) (sectR_zero_comp_cylinder α)

theorem ι₁_homotopy {D D' : Type u} [SmallCategory D] [SmallCategory D'] {u v : D ⥤ D'}
    (α : u ⟶ v) : J.ι₁ _ ≫ J.homotopy α = (iAStarFunctor A).map v.toCatHom := by
  ext a x
  refine Cat.Hom.ext ?_
  let U : Over a.unop ⥤ D := Cat.Hom.toFunctor (C := Cat.of (Over a.unop)) x
  change (J.side (J.e₁ _)).prod' U ⋙ cylinder α = U ⋙ v
  rw [J.side_e₁]
  exact congrArg (U ⋙ ·) (sectR_one_comp_cylinder α)

variable {W : MorphismProperty Cat.{u, u}}

/-- If `I × y(a)` is `W`-aspheric for every `a`, then `i_A^*` sends two functors related by a
natural transformation to maps that are both in `W_Â` or both outside it. -/
theorem star_mem_iff_of_natTrans (hW : IsBasicLocalizer W)
    (hI : ∀ a : A, IsAsphericalPresheaf W (FunctorToTypes.prod J.I (yoneda.obj a)))
    {D D' : Type u} [SmallCategory D] [SmallCategory D'] {u v : D ⥤ D'} (α : u ⟶ v) :
    presheafWeq A W ((iAStarFunctor A).map u.toCatHom) ↔
      presheafWeq A W ((iAStarFunctor A).map v.toCatHom) := by
  have := hW.twoOutOfThree
  have := hW.containsIdentities
  have hp := mem_prod_snd hW hI ((iAStarFunctor A).obj (Cat.of D))
  have h₀ : presheafWeq A W (J.ι₀ ((iAStarFunctor A).obj (Cat.of D))) :=
    (presheafWeq A W).of_postcomp _ FunctorToTypes.prod.snd hp
      ((presheafWeq A W).id_mem _)
  have h₁ : presheafWeq A W (J.ι₁ ((iAStarFunctor A).obj (Cat.of D))) :=
    (presheafWeq A W).of_postcomp _ FunctorToTypes.prod.snd hp
      ((presheafWeq A W).id_mem _)
  rw [← J.ι₀_homotopy α, ← J.ι₁_homotopy α,
    MorphismProperty.precomp_iff (W := presheafWeq A W) (W' := presheafWeq A W) _ _ h₀,
    MorphismProperty.precomp_iff (W := presheafWeq A W) (W' := presheafWeq A W) _ _ h₁]

variable (hW : IsBasicLocalizer W) (hA : IsAspherical W A)
  (hI : ∀ a : A, IsAsphericalPresheaf W (FunctorToTypes.prod J.I (yoneda.obj a)))

include hW hA hI in
/-- If `A` and every `I × y(a)` are `W`-aspheric, `i_A^* D` is `W`-aspheric for every small
category `D` with a final object. -/
theorem isAsphericalPresheaf_star (D : Type u) [SmallCategory D] [HasTerminal D] :
    IsAsphericalPresheaf W ((iAStarFunctor A).obj (Cat.of D)) := by
  let p : D ⥤ Discrete PUnit.{u + 1} := Functor.star D
  let s : Discrete PUnit.{u + 1} ⥤ D := (Functor.const _).obj (⊤_ D)
  let α : 𝟭 D ⟶ p ⋙ s :=
    { app := fun a ↦ terminal.from a
      naturality := fun _ _ _ ↦ terminal.hom_ext _ _ }
  have h := (J.star_mem_iff_of_natTrans hW hI α).1 (by
    have e : (iAStarFunctor A).map (𝟭 D).toCatHom = 𝟙 _ := (iAStarFunctor A).map_id _
    rw [e]
    have := hW.containsIdentities
    exact (presheafWeq A W).id_mem _)
  have hsp : s.toCatHom ≫ p.toCatHom = 𝟙 (Cat.of (Discrete PUnit.{u + 1})) :=
    congrArg Functor.toCatHom (Functor.punit_ext' (s ⋙ p) (𝟭 _))
  have hp : presheafWeq A W ((iAStarFunctor A).map p.toCatHom) := by
    refine hW.retract ((iAFunctor A).map ((iAStarFunctor A).map s.toCatHom)) _ ?_ ?_
    · rw [← Functor.map_comp, ← Functor.map_comp, hsp, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id]
    · rw [← Functor.map_comp, ← Functor.map_comp]
      exact h
  refine (isAsphericalPresheaf_iff_of_mem hW _ hp).2 ?_
  have : ∀ a, Unique (((iAStarFunctor A).obj (Cat.of (Discrete PUnit.{u + 1}))).obj a) := fun a ↦
    { default := (Functor.star (Over a.unop)).toCatHom
      uniq := fun _ ↦ Cat.Hom.ext (Functor.punit_ext' _ _) }
  have := isEquivalence_proj (X := (iAStarFunctor A).obj (Cat.of (Discrete PUnit.{u + 1})))
  exact (isAspherical_iff_of_isEquivalence hW (CostructuredArrow.proj yoneda _)).2 hA

include hW hA hI in
/-- Under the same hypotheses, the counit `A/(i_A^* C) ⥤ C` is in `W`. -/
theorem mem_counit (C : Cat.{u, u}) : W ((iAAdjunction A).counit.app C) := by
  refine mem_of_isAsphericalFunctor hW (counitFunctor (A := A) C) fun c ↦ ?_
  have := isEquivalence_counitSlice (A := A) C c
  have : HasTerminal (Over c) := Over.mkIdTerminal.hasTerminal
  exact (isAspherical_iff_of_isEquivalence hW (counitSlice (A := A) C c)).1
    (J.isAsphericalPresheaf_star hW hA hI (Over c))

include hW hA hI in
/-- The unit `X → i_A^* (A/X)` is in `W_Â`. -/
theorem mem_unit (X : Aᵒᵖ ⥤ Type u) : presheafWeq A W ((iAAdjunction A).unit.app X) := by
  refine hW.of_postcomp _ ((iAAdjunction A).counit.app ((iAFunctor A).obj X))
    (J.mem_counit hW hA hI _) ?_
  exact (congrArg (fun m ↦ W m) ((iAAdjunction A).left_triangle_components X)).mpr
    (hW.id_mem _)

include hW hA hI in
/-- **Weak test categories from a separating interval.** If `A` is `W`-aspheric and has a
separating interval `I` with every `I × y(a)` `W`-aspheric, `A` is a weak `W`-test category. -/
theorem isWeakTestCategory : IsWeakTestCategory A W where
  iAStar_mem_iff C D F := by
    have h := (iAAdjunction A).counit.naturality F
    have hC := J.mem_counit hW hA hI C
    have hD := J.mem_counit hW hA hI D
    constructor
    · intro hF
      refine hW.of_postcomp _ _ hD ?_
      exact h ▸ hW.comp_mem _ _ hC hF
    · intro hF
      refine hW.of_precomp _ _ hC ?_
      exact h ▸ hW.comp_mem _ _ hF hD
  isEquivalence := by
    let F' : W.Localization ⥤ (presheafWeq A W).Localization :=
      Localization.Construction.lift (iAStarFunctor A ⋙ (presheafWeq A W).Q) fun C D F hF ↦ by
        refine Localization.inverts (presheafWeq A W).Q (presheafWeq A W) _ ?_
        refine hW.of_postcomp _ _ (J.mem_counit hW hA hI D) ?_
        have h := (iAAdjunction A).counit.naturality F
        exact h ▸ hW.comp_mem _ _ (J.mem_counit hW hA hI C) hF
    let c₁ : CatCommSq (iAFunctor A) (presheafWeq A W).Q W.Q (iALocalized A W) :=
      ⟨eqToIso (Localization.Construction.fac _ _).symm⟩
    let c₂ : CatCommSq (iAStarFunctor A) W.Q (presheafWeq A W).Q F' :=
      ⟨eqToIso (Localization.Construction.fac _ _).symm⟩
    let adj := (iAAdjunction A).localization (presheafWeq A W).Q (presheafWeq A W) W.Q W
      (iALocalized A W) F'
    have h₁ : IsIso adj.unit := by
      have : ∀ X, IsIso (adj.unit.app X) := fun X ↦ by
        have := Localization.essSurj (presheafWeq A W).Q (presheafWeq A W)
        rw [← NatTrans.isIso_app_iff_of_iso adj.unit ((presheafWeq A W).Q.objObjPreimageIso X)]
        rw [Adjunction.localization_unit_app]
        have := Localization.inverts (presheafWeq A W).Q (presheafWeq A W) _
          (J.mem_unit hW hA hI ((presheafWeq A W).Q.objPreimage X))
        infer_instance
      exact NatIso.isIso_of_isIso_app _
    have h₂ : IsIso adj.counit := by
      have : ∀ X, IsIso (adj.counit.app X) := fun X ↦ by
        have := Localization.essSurj W.Q W
        rw [← NatTrans.isIso_app_iff_of_iso adj.counit (W.Q.objObjPreimageIso X)]
        rw [Adjunction.localization_counit_app]
        have := Localization.inverts W.Q W _ (J.mem_counit hW hA hI (W.Q.objPreimage X))
        infer_instance
      exact NatIso.isIso_of_isIso_app _
    exact adj.toEquivalence.isEquivalence_functor

/-- The restriction of a separating interval to `A/a`. -/
def over (a : A) : SeparatingInterval (Over a) where
  I := (Over.forget a).op ⋙ J.I
  e₀ k := J.e₀ k.left
  e₁ k := J.e₁ k.left
  map_e₀ f := J.map_e₀ f.left
  map_e₁ f := J.map_e₁ f.left
  ne k := J.ne k.left

/-- The functor from the elements of `I|_{A/a} × y(k)` to those of `I × y(b)`, `k : b ⟶ a`. -/
def overElements {a : A} (k : Over a) :
    CostructuredArrow yoneda (FunctorToTypes.prod (J.over a).I (yoneda.obj k)) ⥤
      CostructuredArrow yoneda (FunctorToTypes.prod J.I (yoneda.obj k.left)) where
  obj t := ofElt (a := t.left.left) ((elt t).1, (elt t).2.left)
  map {s t} φ := homOfElt φ.left.left (by
    refine (congrArg _ (elt_ofElt _)).trans (Eq.trans ?_ (elt_ofElt _).symm)
    rw [← elt_map φ]
    rfl)
  map_id _ := by
    ext
    rfl
  map_comp _ _ := by
    ext
    rfl

/-- `(A/a)/(I|_{A/a} × y(k)) ⥤ A/(I × y(b))` is an equivalence, for `k : b ⟶ a`. -/
theorem isEquivalence_overElements {a : A} (k : Over a) : (J.overElements k).IsEquivalence where
  faithful := ⟨fun {s t} φ ψ e ↦ by
    ext
    exact congrArg (fun k ↦ k.left) e⟩
  full := ⟨fun {s t} ψ ↦ by
    let g : s.left.left ⟶ t.left.left := ψ.left
    have h : (J.I.map g.op (elt t).1, g ≫ (elt t).2.left) = ((elt s).1, (elt s).2.left) := by
      have := elt_map ψ
      exact (congrArg _ (elt_ofElt _)).symm.trans (this.trans (elt_ofElt _))
    have h₁ := congrArg Prod.fst h
    have h₂ : g ≫ (elt t).2.left = (elt s).2.left := congrArg Prod.snd h
    let g' : s.left ⟶ t.left := Over.homMk g (by
      rw [← Over.w (elt t).2, ← Over.w (elt s).2, ← h₂, Category.assoc])
    refine ⟨homOfElt g' (Prod.ext h₁ (Over.OverMorphism.ext h₂)), ?_⟩
    ext
    rfl⟩
  essSurj := ⟨fun s ↦ by
    let m : s.left ⟶ k.left := (elt s).2
    let t : CostructuredArrow yoneda (FunctorToTypes.prod (J.over a).I (yoneda.obj k)) :=
      ofElt (a := Over.mk (m ≫ k.hom)) ((elt s).1, Over.homMk m)
    have ht : (J.overElements k).obj t = s :=
      ofElt_eq s (congrArg (fun z : J.I.obj (op s.left) × (Over.mk (m ≫ k.hom) ⟶ k) ↦
        (z.1, z.2.left)) (elt_ofElt (X := FunctorToTypes.prod (J.over a).I (yoneda.obj k))
          (a := Over.mk (m ≫ k.hom)) ((elt s).1, Over.homMk m)))
    exact ⟨t, ⟨eqToIso ht⟩⟩⟩

include hW hI in
/-- Under the same hypothesis, `A` is a local `W`-test category. -/
theorem isLocalTestCategory : IsLocalTestCategory A W := fun a ↦ by
  have : HasTerminal (Over a) := Over.mkIdTerminal.hasTerminal
  refine (J.over a).isWeakTestCategory hW (hW.aspherical_of_hasTerminal _) fun k ↦ ?_
  have := J.isEquivalence_overElements k
  exact (isAspherical_iff_of_isEquivalence hW (J.overElements k)).2 (hI k.left)

end SeparatingInterval

/-- A small category `A` is **totally `W`-aspheric** when it is `W`-aspheric and every product of
two representable presheaves is `W`-aspheric (Maltsiniotis 2005, 1.6). -/
structure IsTotallyAspheric (A : Type u) [SmallCategory A] (W : MorphismProperty Cat.{u, u}) :
    Prop where
  /-- `A` is `W`-aspheric. -/
  aspheric : IsAspherical W A
  /-- `A/(a × b)` is `W`-aspheric. -/
  aspheric_prod (a b : A) :
    IsAsphericalPresheaf W (FunctorToTypes.prod (yoneda.obj a) (yoneda.obj b))

/-- **The criterion** (Maltsiniotis 2005, Proposition 1.6.8; Cisinski 2006, Proposition 4.3.4): a
totally `W`-aspheric small category with a separating interval `I` that is `W`-aspheric is a
strict `W`-test category, for every basic localizer `W`. -/
theorem isStrictTestCategory_of_separatingInterval (hW : IsBasicLocalizer W)
    (hA : IsTotallyAspheric A W) (J : SeparatingInterval A) (hJ : IsAsphericalPresheaf W J.I) :
    IsStrictTestCategory A W := by
  have hI : ∀ a : A, IsAsphericalPresheaf W (FunctorToTypes.prod J.I (yoneda.obj a)) := fun a ↦
    isAsphericalPresheaf_prod hW hA.aspheric_prod hJ (isAsphericalPresheaf_yoneda hW a)
  refine ⟨⟨J.isWeakTestCategory hW hA.aspheric hI, J.isLocalTestCategory hW hI⟩, fun X Y ↦ ?_⟩
  have := hW.twoOutOfThree
  have := hW.containsIdentities
  have := isStableUnderProductsOfShape_walkingPair hW hA.aspheric_prod
  have := Localization.preservesProductsOfShape (presheafWeq A W).Q (presheafWeq A W) WalkingPair
  infer_instance

end Interval

end Literature.PursuingStacks
