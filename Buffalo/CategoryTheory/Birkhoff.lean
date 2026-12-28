/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import Mathlib.CategoryTheory.Adjunction.Comma
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.ObjectProperty.LimitsOfShape
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum
public import LeanPool.ManySortedBirkhoff.Models
public import LeanPool.ManySortedBirkhoff.Variety
import Grothendieck.Attr

/-!
# Buffalo, topos theory: Birkhoff's theorem

A theory defined by finite products is a small category `R` with finite products; its models are the
functors `R ⥤ Set` commuting with finite products (`IsModel`). An equation is a pair of arrows
`f, g : r ⟶ s` of `R`, satisfied by the models `M` such that `M(f) = M(g)`.

* `birkhoff_reflection`: a class of models stable under products and submodels is reflective, the
  reflection of `M` being its largest quotient in the class (4gynb9uTEE4-24671);
* `birkhoff`: if every object of `R` is a finite power of a single object, a class of models stable
  under products, submodels and quotients is defined by equations (4gynb9uTEE4-24608);
* `quotient_models_isEquivalence`: a class of models defined by equations is the category of
  models of a quotient `R ⥤ R'`, bijective on objects and surjective on arrows
  (4gynb9uTEE4-24866).

The hypothesis of a single base object cannot be omitted: see
`Buffalo.CategoryTheory.BirkhoffSorts`.

The proofs are in lean-pool, project `ManySortedBirkhoff`, to which they were contributed from this
repository; this file keeps the names used here.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 6:50:08–6:54:26
* G. Birkhoff, *On the structure of abstract algebras*, Proc. Cambridge Philos. Soc. 31 (1935)
-/

@[expose] public section

universe w v u u₁

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

noncomputable section

/-! ## Models of a theory defined by finite products -/

section Models

variable {R : Type u₁} [Category.{v} R]

/-- The models in sets of the theory `R`: the functors commuting with finite products. -/
@[reducible] alias IsModel := LeanPool.ManySortedBirkhoff.IsModel

variable {ι : Type w} {X : ι → R} {r : R} {p : ∀ i, r ⟶ X i}

theorem IsModel.exists_elem [Finite ι] {M : R ⥤ Type u} (hM : IsModel M)
    (hr : IsLimit (Fan.mk r p)) (y : ∀ i, M.obj (X i)) :
    ∃ a : M.obj r, ∀ i, M.map (p i) a = y i :=
  LeanPool.ManySortedBirkhoff.IsModel.exists_elem hM hr y

theorem IsModel.ext_elem [Finite ι] {M : R ⥤ Type u} (hM : IsModel M)
    (hr : IsLimit (Fan.mk r p)) {a b : M.obj r} (h : ∀ i, M.map (p i) a = M.map (p i) b) :
    a = b := LeanPool.ManySortedBirkhoff.IsModel.ext_elem hM hr h

/-- A functor `R ⥤ Set` is a model if it transforms the products of finite families into
products. -/
alias isModel_of_bijective := LeanPool.ManySortedBirkhoff.isModel_of_bijective

/-- The product of a family of functors, computed argumentwise. -/
@[reducible] alias piFunctor := LeanPool.ManySortedBirkhoff.piFunctor
alias piFunctor_map := LeanPool.ManySortedBirkhoff.piFunctor_map
alias piFunctor_obj := LeanPool.ManySortedBirkhoff.piFunctor_obj

/-- The projections of the product. -/
@[reducible] alias piFunctorProj := LeanPool.ManySortedBirkhoff.piFunctorProj

/-- `piFunctor N` is the product of the `N j`. -/
@[reducible] alias piFunctorIsLimit := LeanPool.ManySortedBirkhoff.piFunctorIsLimit

/-- The image of a natural transformation. -/
@[reducible] alias imageFunctor := LeanPool.ManySortedBirkhoff.imageFunctor
alias imageFunctor_map := LeanPool.ManySortedBirkhoff.imageFunctor_map
alias imageFunctor_obj := LeanPool.ManySortedBirkhoff.imageFunctor_obj

/-- The surjection of `M` onto the image. -/
@[reducible] alias toImageFunctor := LeanPool.ManySortedBirkhoff.toImageFunctor

/-- The inclusion of the image. -/
@[reducible] alias imageFunctorι := LeanPool.ManySortedBirkhoff.imageFunctorι

alias isModel_imageFunctor := LeanPool.ManySortedBirkhoff.isModel_imageFunctor

end Models

/-! ## Classes of models stable under products and submodels -/

section Classes

variable {R : Type u} [SmallCategory R] [HasFiniteProducts R] (P : ObjectProperty (R ⥤ Type u))

/-- `P` is a class of models of `R` stable under small products and under submodels (in
particular, under isomorphisms). -/
@[reducible] alias IsStableClass := LeanPool.ManySortedBirkhoff.IsStableClass

omit [HasFiniteProducts R] in
variable {P} in
theorem IsStableClass.isModel (self : IsStableClass P) :
    type_of% (@LeanPool.ManySortedBirkhoff.IsStableClass.isModel _ _ _ self) :=
  LeanPool.ManySortedBirkhoff.IsStableClass.isModel self

omit [HasFiniteProducts R] in
variable {P} in
theorem IsStableClass.pi (self : IsStableClass P) :
    type_of% (@LeanPool.ManySortedBirkhoff.IsStableClass.pi _ _ _ self) :=
  LeanPool.ManySortedBirkhoff.IsStableClass.pi self

omit [HasFiniteProducts R] in
variable {P} in
theorem IsStableClass.sub (self : IsStableClass P) :
    type_of% (@LeanPool.ManySortedBirkhoff.IsStableClass.sub _ _ _ self) :=
  LeanPool.ManySortedBirkhoff.IsStableClass.sub self

alias IsStableClass.mk := LeanPool.ManySortedBirkhoff.IsStableClass.mk

/-- `P` is a class of models of `R` stable under small products, submodels and quotients. -/
@[reducible] alias IsBirkhoffClass := LeanPool.ManySortedBirkhoff.IsBirkhoffClass

omit [HasFiniteProducts R] in
variable {P} in
theorem IsBirkhoffClass.quot (self : IsBirkhoffClass P) :
    type_of% (@LeanPool.ManySortedBirkhoff.IsBirkhoffClass.quot _ _ _ self) :=
  LeanPool.ManySortedBirkhoff.IsBirkhoffClass.quot self

omit [HasFiniteProducts R] in
variable {P} in
theorem IsBirkhoffClass.toIsStableClass (self : IsBirkhoffClass P) :
    type_of% (@LeanPool.ManySortedBirkhoff.IsBirkhoffClass.toIsStableClass _ _ _ self) :=
  LeanPool.ManySortedBirkhoff.IsBirkhoffClass.toIsStableClass self

alias IsBirkhoffClass.mk := LeanPool.ManySortedBirkhoff.IsBirkhoffClass.mk

variable {P}

/-- 4gynb9uTEE4-24671 (6:51:11) [prop] Let `P` be a class of models of a theory defined by finite
products, stable under products and submodels. Every model `M` has a largest quotient `Q` in `P`,
which is its reflection in `P`: the arrows from `M` to an object of `P` factor uniquely
through `Q` ... -/
@[buffalo "4gynb9uTEE4-24671"]
theorem birkhoff_reflection (hP : IsStableClass P) (M : R ⥤ Type u) (hM : IsModel M) :
    ∃ (Q : R ⥤ Type u) (π : M ⟶ Q), P Q ∧ (∀ r, Function.Surjective (π.app r)) ∧
      ∀ (N : R ⥤ Type u) (φ : M ⟶ N), P N → ∃! ψ : Q ⟶ N, π ≫ ψ = φ :=
  LeanPool.ManySortedBirkhoff.reflection_of_isStableClass hP M hM

/-- ... so that the inclusion of the full subcategory `P` in the category of models has a left
adjoint. -/
@[buffalo "4gynb9uTEE4-24671"]
theorem birkhoff_isRightAdjoint (hP : IsStableClass P) :
    (ObjectProperty.ιOfLE hP.isModel).IsRightAdjoint :=
  LeanPool.ManySortedBirkhoff.isRightAdjoint_of_isStableClass hP

/-! ## Birkhoff's theorem -/

/-- The pair `(f, g)` is an equation satisfied by the members of `P`. -/
@[reducible] alias IsEquation := LeanPool.ManySortedBirkhoff.IsEquation

section Powers

variable {x : R} {M : R ⥤ Type u}

/-- The element of `M(x ^ ι) = M(x) ^ ι` defined by a family of elements of `M(x)`. -/
def powElem (hM : IsModel M) {ι : Type u} [Finite ι] (y : ι → M.obj x) :
    M.obj (∏ᶜ fun _ : ι => x) :=
  (hM.exists_elem (productIsProduct _) y).choose

theorem powElem_spec (hM : IsModel M) {ι : Type u} [Finite ι] (y : ι → M.obj x) (i : ι) :
    M.map (Pi.π (fun _ : ι => x) i) (powElem hM y) = y i :=
  (hM.exists_elem (productIsProduct _) y).choose_spec i

variable (x) in
/-- The arrow `x ^ ι ⟶ x ^ κ` defined by a map `κ → ι`. -/
def powMap {ι κ : Type u} [Finite ι] [Finite κ] (σ : κ → ι) :
    (∏ᶜ fun _ : ι => x) ⟶ ∏ᶜ fun _ : κ => x :=
  Pi.lift (fun k => Pi.π (fun _ : ι => x) (σ k))

theorem map_powMap (hM : IsModel M) {ι κ : Type u} [Finite ι] [Finite κ] (σ : κ → ι)
    (y : ι → M.obj x) : M.map (powMap x σ) (powElem hM y) = powElem hM (fun k => y (σ k)) := by
  refine hM.ext_elem (productIsProduct _) (fun k => ?_)
  have h : powMap x σ ≫ Pi.π (fun _ : κ => x) k = Pi.π (fun _ : ι => x) (σ k) := by
    simp [powMap]
  have h' := ConcreteCategory.congr_hom (congrArg M.map h) (powElem hM y)
  rw [M.map_comp] at h'
  exact (h'.trans (powElem_spec hM y (σ k))).trans (powElem_spec hM (fun k => y (σ k)) k).symm

end Powers

/-- 4gynb9uTEE4-24608 (6:50:08) [thm] **Birkhoff's theorem.** Let `R` be a theory defined by finite
products with one base object `x`: every object of `R` is a finite power of `x`. A class of models
of `R` stable under products, submodels and quotients is defined by equations. -/
@[buffalo "4gynb9uTEE4-24608"]
theorem birkhoff (hP : IsBirkhoffClass P) (x : R)
    (hx : ∀ r : R, ∃ (n : ℕ) (p : Fin n → (r ⟶ x)), Nonempty (IsLimit (Fan.mk r p)))
    (M : R ⥤ Type u) :
    P M ↔ IsModel M ∧ ∀ {r s : R} (f g : r ⟶ s), IsEquation P f g → M.map f = M.map g :=
  LeanPool.ManySortedBirkhoff.birkhoff_one_sort hP x hx M

/-! ## The quotient theory -/

alias instCongruenceIsEquation := LeanPool.ManySortedBirkhoff.instCongruenceIsEquation

/-- The theory `R'` obtained from `R` by equalizing the pairs of arrows which are equations of
`P`. -/
@[reducible] alias QuotientTheory := LeanPool.ManySortedBirkhoff.QuotientTheory

/-- `R ⥤ R'` commutes with finite products. -/
alias quotientTheory_isLimit := LeanPool.ManySortedBirkhoff.quotientTheory_isLimit

alias quotientTheory_finiteProducts := LeanPool.ManySortedBirkhoff.quotientTheory_finiteProducts

/-- 4gynb9uTEE4-24866 (6:54:26) [prop] Let `P` be a class of models of `R` defined by equations
(for instance a Birkhoff class, if `R` has one base object, by `birkhoff`). The category `R'`
obtained by equalizing the equations of `P` has finite products, `R ⥤ R'` commutes with them, is
bijective on objects and surjective on arrows, and the restriction along `R ⥤ R'` is an equivalence
of the category of models of `R'` with the full subcategory `P` of that of the models of `R`. -/
@[buffalo "4gynb9uTEE4-24866"]
theorem quotient_models_isEquivalence
    (hP : ∀ M, P M ↔ IsModel M ∧ ∀ {r s : R} (f g : r ⟶ s), IsEquation P f g → M.map f = M.map g) :
    HasFiniteProducts (QuotientTheory P) ∧
    PreservesFiniteProducts (Quotient.functor (IsEquation P)) ∧
    Function.Bijective (Quotient.functor (IsEquation P)).obj ∧
    (Quotient.functor (IsEquation P)).Full ∧
    ∃ h, (P.lift ((IsModel (R := QuotientTheory P)).ι ⋙
      (whiskeringLeft R (QuotientTheory P) (Type u)).obj (Quotient.functor (IsEquation P)))
        h).IsEquivalence := LeanPool.ManySortedBirkhoff.quotient_models_isEquivalence hP

end Classes

end

end Buffalo.Topos.Envelope
