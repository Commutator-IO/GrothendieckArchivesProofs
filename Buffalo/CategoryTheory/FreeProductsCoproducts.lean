/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.UnboundedSteps
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Grothendieck.Attr

/-!
# The free category with given products and coproducts, and a basic category without bounded steps

## Main results

* `FreePC.isEnvelope_unit`: for families of small sets `a k` and `b k`, the free category on a small
  set `I` with products indexed by the `a k` and coproducts indexed by the `b k` exists, with small
  sets of morphisms. The families may be large: for instance the products of two objects and all
  small coproducts, or all small products and all small coproducts.
* `exists_isDBasic_not_bounded`: for the products of two objects and all small coproducts, the free
  category on four objects is a basic category in which no small family of objects generates in a
  small number of steps. No hypothesis of existence is left.

The shapes are discrete here, and the envelope is described by formal trees. For an arbitrary class
of shapes, the existence of the envelope is proved by another method in
`Buffalo/CategoryTheory/EnvelopesEveryClass.lean`, with the result for finite limits and all small
colimits.

## The proof

The objects are the trees of formal products and coproducts, the morphisms are the formal ones,
modulo the axioms (`FreePC.Rel`). The universal property is then immediate, but the sets of
morphisms are quotients of large sets. That they are small comes from the elimination of the
compositions: every morphism is described by rules in which no arbitrary intermediate object occurs
(`FreePC.N_mk`). This is a classical method: see Cockett and Seely for finite products and
coproducts, and the appendix of Alderliefste's paper for all classes of shapes.

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 8:08:14
* the companion article on problem three, `docs/problem-three/article.tex`, Question 8.2
* Alderliefste, hexagon:2612.04454, version 2 (https://hexagonmath.org/2612.04454v2; AI-produced
  research programme, not checked by a human), Theorem 1.1 and Proposition A.1
* J. R. B. Cockett, R. A. G. Seely, *Finite sum-product logic*, Theory Appl. Categ. 8 (2001), 63-99
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public section

universe v

open CategoryTheory Limits

namespace Buffalo.RelativeLimits

noncomputable section

/-- The class of the products indexed by the sets `a k` and of the coproducts indexed by the sets
`b k`. -/
def ShapeClass.discrete {K L : Type (v + 1)} (a : K → Type v) (b : L → Type v) :
    ShapeClass.{v, v + 1} where
  LimIndex := K
  limShape k := Discrete (a k)
  limCat _ := inferInstance
  ColimIndex := L
  colimShape k := Discrete (b k)
  colimCat _ := inferInstance

namespace FreePC

variable {K L : Type (v + 1)} (a : K → Type v) (b : L → Type v) (I : Type v)

/-- The objects of the free category: iterated formal products and coproducts of elements
of `I`. -/
inductive Tree : Type (v + 1)
  | atom (x : I) : Tree
  | prod (k : K) (X : a k → Tree) : Tree
  | sum (k : L) (X : b k → Tree) : Tree

variable {a b I}

/-- The formal morphisms. -/
inductive Raw : Tree a b I → Tree a b I → Type (v + 1)
  | id (X : Tree a b I) : Raw X X
  | comp {X Y Z : Tree a b I} (f : Raw X Y) (g : Raw Y Z) : Raw X Z
  | proj (k : K) (X : a k → Tree a b I) (i : a k) : Raw (.prod k X) (X i)
  | lift {Z : Tree a b I} (k : K) (X : a k → Tree a b I) (f : ∀ i, Raw Z (X i)) :
      Raw Z (.prod k X)
  | inj (k : L) (X : b k → Tree a b I) (i : b k) : Raw (X i) (.sum k X)
  | desc {Z : Tree a b I} (k : L) (X : b k → Tree a b I) (f : ∀ i, Raw (X i) Z) :
      Raw (.sum k X) Z

/-- The equality of formal morphisms: the axioms of categories, of products and of coproducts. -/
inductive Rel : ∀ {X Y : Tree a b I}, Raw X Y → Raw X Y → Prop
  | refl {X Y : Tree a b I} (f : Raw X Y) : Rel f f
  | symm {X Y : Tree a b I} {f g : Raw X Y} : Rel f g → Rel g f
  | trans {X Y : Tree a b I} {f g h : Raw X Y} : Rel f g → Rel g h → Rel f h
  | comp {X Y Z : Tree a b I} {f f' : Raw X Y} {g g' : Raw Y Z} :
      Rel f f' → Rel g g' → Rel (.comp f g) (.comp f' g')
  | id_comp {X Y : Tree a b I} (f : Raw X Y) : Rel (.comp (.id X) f) f
  | comp_id {X Y : Tree a b I} (f : Raw X Y) : Rel (.comp f (.id Y)) f
  | assoc {X Y Z W : Tree a b I} (f : Raw X Y) (g : Raw Y Z) (h : Raw Z W) :
      Rel (.comp (.comp f g) h) (.comp f (.comp g h))
  | lift_proj {Z : Tree a b I} (k : K) (X : a k → Tree a b I) (f : ∀ i, Raw Z (X i)) (i : a k) :
      Rel (.comp (.lift k X f) (.proj k X i)) (f i)
  | prod_ext {Z : Tree a b I} (k : K) (X : a k → Tree a b I) (f g : Raw Z (.prod k X)) :
      (∀ i, Rel (.comp f (.proj k X i)) (.comp g (.proj k X i))) → Rel f g
  | inj_desc {Z : Tree a b I} (k : L) (X : b k → Tree a b I) (f : ∀ i, Raw (X i) Z) (i : b k) :
      Rel (.comp (.inj k X i) (.desc k X f)) (f i)
  | sum_ext {Z : Tree a b I} (k : L) (X : b k → Tree a b I) (f g : Raw (.sum k X) Z) :
      (∀ i, Rel (.comp (.inj k X i) f) (.comp (.inj k X i) g)) → Rel f g

/-- The relation, as a setoid. -/
def relSetoid (X Y : Tree a b I) : Setoid (Raw X Y) := ⟨Rel, .refl, .symm, .trans⟩

instance : Category.{v + 1} (Tree a b I) where
  Hom X Y := Quotient (relSetoid X Y)
  id X := Quotient.mk _ (.id X)
  comp := Quotient.map₂ .comp fun _ _ h _ _ h' => .comp h h'
  id_comp := by
    rintro _ _ ⟨f⟩
    exact Quotient.sound (.id_comp f)
  comp_id := by
    rintro _ _ ⟨f⟩
    exact Quotient.sound (.comp_id f)
  assoc := by
    rintro _ _ _ _ ⟨f⟩ ⟨g⟩ ⟨h⟩
    exact Quotient.sound (.assoc f g h)

/-- The class of a formal morphism. -/
def mk {X Y : Tree a b I} (f : Raw X Y) : X ⟶ Y := Quotient.mk (relSetoid X Y) f

theorem mk_comp {X Y Z : Tree a b I} (f : Raw X Y) (g : Raw Y Z) :
    mk (.comp f g) = mk f ≫ mk g := rfl

theorem mk_id (X : Tree a b I) : mk (.id X) = 𝟙 X := rfl

theorem exists_mk {X Y : Tree a b I} (f : X ⟶ Y) : ∃ g, mk g = f := Quotient.exists_rep f

/-- The projections of a formal product. -/
def π (k : K) (X : a k → Tree a b I) (i : a k) : Tree.prod k X ⟶ X i := mk (.proj k X i)

/-- The injections of a formal coproduct. -/
def ι (k : L) (X : b k → Tree a b I) (i : b k) : X i ⟶ Tree.sum k X := mk (.inj k X i)

theorem prod_hom_ext {k : K} {X : a k → Tree a b I} {Z : Tree a b I} {f g : Z ⟶ Tree.prod k X}
    (h : ∀ i, f ≫ π k X i = g ≫ π k X i) : f = g := by
  obtain ⟨f, rfl⟩ := exists_mk f
  obtain ⟨g, rfl⟩ := exists_mk g
  exact Quotient.sound (.prod_ext k X f g fun i => Quotient.exact (h i))

theorem sum_hom_ext {k : L} {X : b k → Tree a b I} {Z : Tree a b I} {f g : Tree.sum k X ⟶ Z}
    (h : ∀ i, ι k X i ≫ f = ι k X i ≫ g) : f = g := by
  obtain ⟨f, rfl⟩ := exists_mk f
  obtain ⟨g, rfl⟩ := exists_mk g
  exact Quotient.sound (.sum_ext k X f g fun i => Quotient.exact (h i))

theorem mk_lift_π {Z : Tree a b I} (k : K) (X : a k → Tree a b I) (f : ∀ i, Raw Z (X i))
    (i : a k) : mk (.lift k X f) ≫ π k X i = mk (f i) := Quotient.sound (.lift_proj k X f i)

theorem ι_mk_desc {Z : Tree a b I} (k : L) (X : b k → Tree a b I) (f : ∀ i, Raw (X i) Z)
    (i : b k) : ι k X i ≫ mk (.desc k X f) = mk (f i) := Quotient.sound (.inj_desc k X f i)

/-- The formal products are products. -/
def prodIsLimit (k : K) (X : a k → Tree a b I) : IsLimit (Fan.mk (Tree.prod k X) (π k X)) :=
  Fan.IsLimit.mk _ (fun s => mk (.lift k X fun i => (exists_mk (s.proj i)).choose))
    (fun s i => (mk_lift_π k X _ i).trans (exists_mk (s.proj i)).choose_spec)
    fun s _ hm => prod_hom_ext fun i => (hm i).trans
      ((mk_lift_π k X _ i).trans (exists_mk (s.proj i)).choose_spec).symm

/-- The formal coproducts are coproducts. -/
def sumIsColimit (k : L) (X : b k → Tree a b I) : IsColimit (Cofan.mk (Tree.sum k X) (ι k X)) :=
  Cofan.IsColimit.mk _ (fun s => mk (.desc k X fun i => (exists_mk (s.inj i)).choose))
    (fun s i => (ι_mk_desc k X _ i).trans (exists_mk (s.inj i)).choose_spec)
    fun s _ hm => sum_hom_ext fun i => (hm i).trans
      ((ι_mk_desc k X _ i).trans (exists_mk (s.inj i)).choose_spec).symm

/-! ## The sets of morphisms are small -/

/-- The morphisms which have a description without composition through an arbitrary object. -/
inductive N : ∀ {X Y : Tree a b I}, (X ⟶ Y) → Prop
  | id (x : I) : N (𝟙 (Tree.atom x))
  | lift {k : K} {X : a k → Tree a b I} {Z : Tree a b I} (f : Z ⟶ Tree.prod k X) :
      (∀ i, N (f ≫ π k X i)) → N f
  | desc {k : L} {X : b k → Tree a b I} {Z : Tree a b I} (f : Tree.sum k X ⟶ Z) :
      (∀ i, N (ι k X i ≫ f)) → N f
  | proj {k : K} {X : a k → Tree a b I} {Z : Tree a b I} (i : a k) (u : X i ⟶ Z) :
      N u → N (π k X i ≫ u)
  | inj {k : L} {X : b k → Tree a b I} {Z : Tree a b I} (i : b k) (u : Z ⟶ X i) :
      N u → N (u ≫ ι k X i)

/-- The components of a morphism which starts from a coproduct are described. -/
def SourceInv : ∀ {X Y : Tree a b I}, (X ⟶ Y) → Prop
  | .sum k X, _, f => ∀ i, N (ι k X i ≫ f)
  | .atom _, _, _ => True
  | .prod _ _, _, _ => True

theorem N.sourceInv {X Y : Tree a b I} {f : X ⟶ Y} (h : N f) : SourceInv f := by
  induction h with
  | id x => trivial
  | proj i u h ih => trivial
  | desc f h ih => exact h
  | @lift k X Z f h ih =>
    cases Z with
    | atom x => trivial
    | prod k' X' => trivial
    | sum k' X' => exact fun i => .lift _ fun j => by simpa using ih j i
  | @inj k X Z i u h ih =>
    cases Z with
    | atom x => trivial
    | prod k' X' => trivial
    | sum k' X' => exact fun j => by simpa using N.inj i _ (ih j)

/-- Composition through `M` preserves the described morphisms. -/
def CompAt (M : Tree a b I) : Prop :=
  ∀ {X Y : Tree a b I} (f : X ⟶ M) (g : M ⟶ Y), N f → N g → N (f ≫ g)

/-- Composition through the immediate subtrees of `M` preserves the described morphisms. -/
def CompBelow : Tree a b I → Prop
  | .atom _ => True
  | .prod _ X => ∀ i, CompAt (X i)
  | .sum _ X => ∀ i, CompAt (X i)

/-- The target is a product and the components of the morphism are described. -/
def TargetInv : ∀ {X Y : Tree a b I}, (X ⟶ Y) → Prop
  | _, .prod k X, f => ∀ i, N (f ≫ π k X i)
  | _, .atom _, _ => False
  | _, .sum _ _, _ => False

theorem N.comp_of_lift {M Y : Tree a b I} {g : M ⟶ Y} (hg : N g) : CompBelow M →
    ∀ {X : Tree a b I} (f : X ⟶ M), TargetInv f → N (f ≫ g) := by
  induction hg with
  | id x => exact fun _ _ _ h => h.elim
  | desc f h ih => exact fun _ _ _ h => h.elim
  | lift g h ih => exact fun hM _ f hf => .lift _ fun i => by simpa using ih i hM f hf
  | inj i u h ih => exact fun hM _ f hf => by simpa using N.inj i _ (ih hM f hf)
  | proj i u h ih => exact fun hM _ f hf => by simpa using hM i _ u (hf i) h

theorem N.comp_of_below {X M : Tree a b I} {f : X ⟶ M} (hf : N f) : CompBelow M →
    ∀ {Y : Tree a b I} (g : M ⟶ Y), N g → N (f ≫ g) := by
  induction hf with
  | id x => exact fun _ _ g hg => by simpa using hg
  | desc f h ih => exact fun hM _ g hg => .desc _ fun i => by simpa using ih i hM g hg
  | proj i u h ih => exact fun hM _ g hg => by simpa using N.proj i _ (ih hM g hg)
  | lift f h ih => exact fun hM _ g hg => hg.comp_of_lift hM f h
  | inj i u h ih => exact fun hM _ g hg => by simpa using hM i u _ h (hg.sourceInv i)

theorem compAt (M : Tree a b I) : CompAt M := by
  induction M with
  | atom x => exact fun f g hf hg => hf.comp_of_below trivial g hg
  | prod k X ih => exact fun f g hf hg => hf.comp_of_below ih g hg
  | sum k X ih => exact fun f g hf hg => hf.comp_of_below ih g hg

theorem N_id (X : Tree a b I) : N (𝟙 X) := by
  induction X with
  | atom x => exact .id x
  | prod k X ih => exact .lift _ fun i => by simpa using N.proj i _ (ih i)
  | sum k X ih => exact .desc _ fun i => by simpa using N.inj i _ (ih i)

theorem N_mk {X Y : Tree a b I} (f : Raw X Y) : N (mk f) := by
  induction f with
  | id X => exact N_id X
  | comp f g hf hg => exact compAt _ _ _ hf hg
  | proj k X i => exact (congrArg N (Category.comp_id (π k X i))).mp (.proj i _ (N_id (X i)))
  | inj k X i => exact (congrArg N (Category.id_comp (ι k X i))).mp (.inj i _ (N_id (X i)))
  | lift k X f ih => exact .lift _ fun i => (mk_lift_π k X f i).symm ▸ ih i
  | desc k X f ih => exact .desc _ fun i => (ι_mk_desc k X f i).symm ▸ ih i

/-- The last rule used in the description of a morphism whose source is not a coproduct and whose
target is not a product. -/
def LastRule : ∀ {X Y : Tree a b I}, (X ⟶ Y) → Prop
  | .atom x, .atom y, f => ∃ h : x = y, f = eqToHom (congrArg Tree.atom h)
  | .prod k X, .atom _, f => ∃ (i : a k) (u : _), f = π k X i ≫ u
  | .atom _, .sum k X, f => ∃ (i : b k) (u : _), f = u ≫ ι k X i
  | .prod k X, .sum k' X', f =>
      (∃ (i : a k) (u : _), f = π k X i ≫ u) ∨ ∃ (i : b k') (u : _), f = u ≫ ι k' X' i
  | .sum _ _, _, _ => True
  | .atom _, .prod _ _, _ => True
  | .prod _ _, .prod _ _, _ => True

theorem N.lastRule {X Y : Tree a b I} {f : X ⟶ Y} (h : N f) : LastRule f := by
  cases h with
  | id x => exact ⟨rfl, rfl⟩
  | desc f h => trivial
  | lift f h => cases X <;> trivial
  | proj i u h =>
    cases Y with
    | atom x => exact ⟨i, u, rfl⟩
    | prod k X => trivial
    | sum k X => exact .inl ⟨i, u, rfl⟩
  | inj i u h =>
    cases X with
    | atom x => exact ⟨i, u, rfl⟩
    | prod k X => exact .inr ⟨i, u, rfl⟩
    | sum k X => trivial

theorem lastRule {X Y : Tree a b I} (f : X ⟶ Y) : LastRule f := by
  obtain ⟨f, rfl⟩ := exists_mk f
  exact (N_mk f).lastRule

theorem small_hom (X Y : Tree a b I) : Small.{v} (X ⟶ Y) := by
  induction X generalizing Y with
  | sum k X ih =>
    have := fun i => ih i Y
    exact small_of_injective (f := fun (f : Tree.sum k X ⟶ Y) i => ι k X i ≫ f)
      fun f g h => sum_hom_ext fun i => congrFun h i
  | atom x =>
    induction Y with
    | prod k Y ih =>
      exact small_of_injective (f := fun (f : Tree.atom x ⟶ Tree.prod k Y) i => f ≫ π k Y i)
        fun f g h => prod_hom_ext fun i => congrFun h i
    | atom y =>
      have : Subsingleton (Tree.atom x ⟶ (Tree.atom y : Tree a b I)) := ⟨fun f g => by
        obtain ⟨_, hf⟩ := lastRule f
        obtain ⟨_, hg⟩ := lastRule g
        exact hf.trans hg.symm⟩
      infer_instance
    | sum k Y ih =>
      refine small_of_surjective (f := fun p : Σ i, Tree.atom x ⟶ Y i => p.2 ≫ ι k Y p.1) ?_
      intro f
      obtain ⟨i, u, h⟩ := lastRule f
      exact ⟨⟨i, u⟩, h.symm⟩
  | prod k X ihX =>
    induction Y with
    | prod k' Y ih =>
      exact small_of_injective (f := fun (f : Tree.prod k X ⟶ Tree.prod k' Y) i => f ≫ π k' Y i)
        fun f g h => prod_hom_ext fun i => congrFun h i
    | atom y =>
      have := fun i => ihX i (Tree.atom y)
      refine small_of_surjective (f := fun p : Σ i, X i ⟶ Tree.atom y => π k X p.1 ≫ p.2) ?_
      intro f
      obtain ⟨i, u, h⟩ := lastRule f
      exact ⟨⟨i, u⟩, h.symm⟩
    | sum k' Y ih =>
      have := fun i => ihX i (Tree.sum k' Y)
      refine small_of_surjective (f := Sum.elim
        (fun p : Σ i, X i ⟶ Tree.sum k' Y => π k X p.1 ≫ p.2)
        (fun p : Σ i, Tree.prod k X ⟶ Y i => p.2 ≫ ι k' Y p.1)) ?_
      intro f
      rcases lastRule f with ⟨i, u, h⟩ | ⟨i, u, h⟩
      · exact ⟨.inl ⟨i, u⟩, h.symm⟩
      · exact ⟨.inr ⟨i, u⟩, h.symm⟩

instance : LocallySmall.{v} (Tree a b I) := ⟨small_hom⟩

/-! ## The universal property -/

section Extension

variable {C : Type*} [Category* C] (hC : ∀ k, HasLimitsOfShape (Discrete (a k)) C)
  (hC' : ∀ k, HasColimitsOfShape (Discrete (b k)) C) (G : I → C)

include hC hC' in
/-- The value of an object. -/
def evalObj : Tree a b I → C
  | .atom x => G x
  | .prod k X => have := hC k; ∏ᶜ fun i => evalObj (X i)
  | .sum k X => have := hC' k; ∐ fun i => evalObj (X i)

/-- The value of a formal morphism. -/
def evalRaw : ∀ {X Y : Tree a b I}, Raw X Y → (evalObj hC hC' G X ⟶ evalObj hC hC' G Y)
  | _, _, .id X => 𝟙 _
  | _, _, .comp f g => evalRaw f ≫ evalRaw g
  | _, _, .proj k X i => have := hC k; Pi.π (fun i => evalObj hC hC' G (X i)) i
  | _, _, .lift k X f => have := hC k; Pi.lift fun i => evalRaw (f i)
  | _, _, .inj k X i => have := hC' k; Sigma.ι (fun i => evalObj hC hC' G (X i)) i
  | _, _, .desc k X f => have := hC' k; Sigma.desc fun i => evalRaw (f i)

theorem evalRaw_eq {X Y : Tree a b I} {f g : Raw X Y} (h : Rel f g) :
    evalRaw hC hC' G f = evalRaw hC hC' G g := by
  induction h with
  | refl f => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp _ _ ih ih' => simp only [evalRaw, ih, ih']
  | id_comp f => simp only [evalRaw, Category.id_comp]
  | comp_id f => simp only [evalRaw, Category.comp_id]
  | assoc f g h => simp only [evalRaw, Category.assoc]
  | lift_proj k X f i =>
    have := hC k
    exact Pi.lift_comp_π _ i
  | prod_ext k X f g _ ih =>
    have := hC k
    exact Pi.hom_ext _ _ ih
  | inj_desc k X f i =>
    have := hC' k
    exact Sigma.ι_comp_desc _ i
  | sum_ext k X f g _ ih =>
    have := hC' k
    exact Sigma.hom_ext _ _ ih

/-- The extension of a family of objects to the free category. -/
def eval : Tree a b I ⥤ C where
  obj := evalObj hC hC' G
  map := Quotient.lift (evalRaw hC hC' G) fun _ _ h => evalRaw_eq hC hC' G h
  map_id _ := rfl
  map_comp := by
    rintro _ _ _ ⟨f⟩ ⟨g⟩
    rfl

end Extension

/-- A fan over formal products is a limit in the free category, so that a functor which sends the
formal products to products preserves the products. -/
theorem preservesProducts {C : Type*} [Category* C] (F : Tree a b I ⥤ C) (k : K)
    (h : ∀ X : a k → Tree a b I, Nonempty (IsLimit (Fan.mk _ fun i => F.map (π k X i)))) :
    PreservesLimitsOfShape (Discrete (a k)) F := by
  have (X : a k → Tree a b I) : PreservesLimit (Discrete.functor X) F :=
    preservesLimit_of_preserves_limit_cone (prodIsLimit k X)
      ((isLimitMapConeFanMkEquiv F X _).symm (h X).some)
  exact preservesLimitsOfShape_of_discrete F

theorem preservesCoproducts {C : Type*} [Category* C] (F : Tree a b I ⥤ C) (k : L)
    (h : ∀ X : b k → Tree a b I, Nonempty (IsColimit (Cofan.mk _ fun i => F.map (ι k X i)))) :
    PreservesColimitsOfShape (Discrete (b k)) F := by
  have (X : b k → Tree a b I) : PreservesColimit (Discrete.functor X) F :=
    preservesColimit_of_preserves_colimit_cocone (sumIsColimit k X)
      ((isColimitMapCoconeCofanMkEquiv F X _).symm (h X).some)
  exact preservesColimitsOfShape_of_discrete F

section Transformations

variable {C : Type*} [Category* C] {F F' : Tree a b I ⥤ C}
  (hF : ∀ k, PreservesColimitsOfShape (Discrete (b k)) F)
  (hF' : ∀ k, PreservesLimitsOfShape (Discrete (a k)) F')

include hF' in
theorem fan_hom_ext {k : K} {X : a k → Tree a b I} {Z : C} {f g : Z ⟶ F'.obj (.prod k X)}
    (h : ∀ i, f ≫ F'.map (π k X i) = g ≫ F'.map (π k X i)) : f = g := by
  have := hF' k
  exact Fan.IsLimit.hom_ext (isLimitFanMkObjOfIsLimit F' X _ (prodIsLimit k X)) _ _ h

include hF in
theorem cofan_hom_ext {k : L} {X : b k → Tree a b I} {Z : C} {f g : F.obj (.sum k X) ⟶ Z}
    (h : ∀ i, F.map (ι k X i) ≫ f = F.map (ι k X i) ≫ g) : f = g := by
  have := hF k
  exact Cofan.IsColimit.hom_ext (isColimitCofanMkObjOfIsColimit F X _ (sumIsColimit k X)) _ _ h

include hF' in
theorem exists_fan_lift {k : K} {X : a k → Tree a b I} {Z : C} (f : ∀ i, Z ⟶ F'.obj (X i)) :
    ∃ g : Z ⟶ F'.obj (.prod k X), ∀ i, g ≫ F'.map (π k X i) = f i := by
  have := hF' k
  let h := isLimitFanMkObjOfIsLimit F' X _ (prodIsLimit k X)
  exact ⟨Fan.IsLimit.lift h f, fun i => Fan.IsLimit.fac h f i⟩

include hF in
theorem exists_cofan_desc {k : L} {X : b k → Tree a b I} {Z : C} (f : ∀ i, F.obj (X i) ⟶ Z) :
    ∃ g : F.obj (.sum k X) ⟶ Z, ∀ i, F.map (ι k X i) ≫ g = f i := by
  have := hF k
  let h := isColimitCofanMkObjOfIsColimit F X _ (sumIsColimit k X)
  exact ⟨Cofan.IsColimit.desc h f, fun i => Cofan.IsColimit.fac h f i⟩

/-- The components of the extension of a transformation. -/
def ext (σ : ∀ x, F.obj (.atom x) ⟶ F'.obj (.atom x)) : ∀ X, F.obj X ⟶ F'.obj X
  | .atom x => σ x
  | .prod k X => (exists_fan_lift hF' (k := k) fun i => F.map (π k X i) ≫ ext σ (X i)).choose
  | .sum k X => (exists_cofan_desc hF (k := k) fun i => ext σ (X i) ≫ F'.map (ι k X i)).choose

theorem ext_prod (σ : ∀ x, F.obj (.atom x) ⟶ F'.obj (.atom x)) (k : K) (X : a k → Tree a b I)
    (i : a k) : ext hF hF' σ (.prod k X) ≫ F'.map (π k X i) =
      F.map (π k X i) ≫ ext hF hF' σ (X i) := by
  rw [ext]
  exact (exists_fan_lift hF' (k := k) fun i => F.map (π k X i) ≫ ext hF hF' σ (X i)).choose_spec i

theorem ext_sum (σ : ∀ x, F.obj (.atom x) ⟶ F'.obj (.atom x)) (k : L) (X : b k → Tree a b I)
    (i : b k) : F.map (ι k X i) ≫ ext hF hF' σ (.sum k X) =
      ext hF hF' σ (X i) ≫ F'.map (ι k X i) := by
  rw [ext]
  exact (exists_cofan_desc hF (k := k)
    fun i => ext hF hF' σ (X i) ≫ F'.map (ι k X i)).choose_spec i

theorem ext_naturality (σ : ∀ x, F.obj (.atom x) ⟶ F'.obj (.atom x)) {X Y : Tree a b I}
    (f : Raw X Y) : F.map (mk f) ≫ ext hF hF' σ Y = ext hF hF' σ X ≫ F'.map (mk f) := by
  induction f with
  | id X => simp [mk_id]
  | comp f g hf hg =>
    simp only [mk_comp, F.map_comp, F'.map_comp, Category.assoc, hg, reassoc_of% hf]
  | proj k X i => exact (ext_prod hF hF' σ k X i).symm
  | inj k X i => exact ext_sum hF hF' σ k X i
  | lift k X f ih =>
    refine fan_hom_ext hF' fun i => ?_
    rw [Category.assoc, Category.assoc, ext_prod, ← F.map_comp_assoc, ← F'.map_comp, mk_lift_π,
      ih i]
  | desc k X f ih =>
    refine cofan_hom_ext hF fun i => ?_
    rw [← F.map_comp_assoc, reassoc_of% ext_sum, ← F'.map_comp, ι_mk_desc, ih i]

include hF hF' in
/-- A transformation between two functors, the first of which preserves the coproducts and the
second the products, is given by its components at the elements of `I`. -/
theorem existsUnique_natTrans (σ : ∀ x, F.obj (.atom x) ⟶ F'.obj (.atom x)) :
    ∃! τ : F ⟶ F', ∀ x, τ.app (.atom x) = σ x := by
  refine ⟨{ app := ext hF hF' σ, naturality := fun X Y f => ?_ }, fun x => rfl, fun τ hτ => ?_⟩
  · obtain ⟨f, rfl⟩ := exists_mk f
    exact ext_naturality hF hF' σ f
  · refine NatTrans.ext (funext fun X => ?_)
    change τ.app X = ext hF hF' σ X
    induction X with
    | atom x => exact hτ x
    | prod k X ih =>
      refine fan_hom_ext hF' fun i => ?_
      rw [ext_prod, ← τ.naturality, ih i]
    | sum k X ih =>
      refine cofan_hom_ext hF fun i => ?_
      rw [ext_sum, τ.naturality, ih i]

end Transformations

/-! ## The envelope -/

theorem hasDLimits_tree : HasDLimits (ShapeClass.discrete a b) (Tree a b I) where
  hasLimitsOfShape k := ⟨fun G =>
    have : HasLimit (Discrete.functor (G.obj ∘ Discrete.mk)) := ⟨⟨_, prodIsLimit k _⟩⟩
    hasLimit_of_iso Discrete.natIsoFunctor.symm⟩
  hasColimitsOfShape k := ⟨fun G =>
    have : HasColimit (Discrete.functor (G.obj ∘ Discrete.mk)) := ⟨⟨_, sumIsColimit k _⟩⟩
    hasColimit_of_iso Discrete.natIsoFunctor⟩

variable (a b I) in
/-- The free category, with sets of morphisms in the small universe. -/
abbrev Free : Type (v + 1) := ShrinkHoms (Tree a b I)

variable (a b I) in
/-- The elements of `I`, as objects of the free category. -/
def unit : Discrete I ⥤ Free a b I :=
  Discrete.functor Tree.atom ⋙ (ShrinkHoms.equivalence (Tree a b I)).functor

theorem eval_isDFunctor {C : Type (v + 1)} [Category.{v} C]
    [h : HasDLimits (ShapeClass.discrete a b) C] (G : I → C) :
    IsDFunctor (ShapeClass.discrete a b) (eval h.hasLimitsOfShape h.hasColimitsOfShape G) :=
  ⟨fun k => preservesProducts _ k fun X =>
      have : HasLimitsOfShape (Discrete (a k)) C := h.hasLimitsOfShape k
      ⟨productIsProduct fun i => evalObj h.hasLimitsOfShape h.hasColimitsOfShape G (X i)⟩,
    fun k => preservesCoproducts _ k fun X =>
      have : HasColimitsOfShape (Discrete (b k)) C := h.hasColimitsOfShape k
      ⟨coproductIsCoproduct fun i => evalObj h.hasLimitsOfShape h.hasColimitsOfShape G (X i)⟩⟩

variable (a b I) in
/-- **The free category with products indexed by the sets `a k` and coproducts indexed by the sets
`b k` exists, with small sets of morphisms.** -/
theorem isEnvelope_unit : IsEnvelope (ShapeClass.discrete a b) (unit a b I) where
  hasDLimits := by
    have := hasDLimits_tree (a := a) (b := b) (I := I)
    let E := ShrinkHoms.equivalence (Tree a b I)
    exact ⟨fun k => have := this.hasLimitsOfShape k
        Adjunction.hasLimitsOfShape_of_equivalence E.inverse,
      fun k => have := this.hasColimitsOfShape k
        Adjunction.hasColimitsOfShape_of_equivalence E.inverse⟩
  exists_lift C _ hC G := by
    let E := ShrinkHoms.equivalence (Tree a b I)
    have hE : IsDFunctor (ShapeClass.discrete a b) E.inverse :=
      ⟨fun _ => inferInstance, fun _ => inferInstance⟩
    let r := eval hC.hasLimitsOfShape hC.hasColimitsOfShape fun x => G.obj ⟨x⟩
    refine ⟨E.inverse ⋙ r, hE.comp _ (eval_isDFunctor _), ⟨?_⟩⟩
    exact Discrete.natIso fun x => r.mapIso (E.unitIso.symm.app (.atom x.as))
  bijective C _ _ r r' hr hr' := by
    let E := ShrinkHoms.equivalence (Tree a b I)
    have hE : IsDFunctor (ShapeClass.discrete a b) E.functor :=
      ⟨fun _ => inferInstance, fun _ => inferInstance⟩
    have h₁ : Function.Bijective (fun τ : r ⟶ r' => Functor.whiskerLeft E.functor τ) :=
      let W := (Functor.whiskeringLeft _ _ C).obj E.functor
      ⟨W.map_injective (X := r) (Y := r'), W.map_surjective (X := r) (Y := r')⟩
    refine Function.Bijective.comp (g := fun τ : E.functor ⋙ r ⟶ E.functor ⋙ r' =>
      (Functor.whiskerLeft (Discrete.functor Tree.atom) τ :
        unit a b I ⋙ r ⟶ unit a b I ⋙ r')) ?_ h₁
    have key := existsUnique_natTrans (hE.comp _ hr).2 (hE.comp _ hr').1
    constructor
    · intro τ τ' h
      obtain ⟨_, _, h₂⟩ := key fun x => τ'.app (.atom x)
      exact (h₂ τ fun x => NatTrans.congr_app h ⟨x⟩).trans (h₂ τ' fun _ => rfl).symm
    · intro σ
      obtain ⟨τ, h, _⟩ := key fun x => σ.app ⟨x⟩
      exact ⟨τ, NatTrans.ext (funext fun x => h x.as)⟩

end FreePC

/-- The products of two objects and all small coproducts. -/
def ShapeClass.binaryProductsCoproducts : ShapeClass.{v, v + 1} :=
  ShapeClass.discrete (fun _ : PUnit.{v + 2} => ULift.{v} Bool) (fun J : Type v => J)

/-- PqCQM3Pcl6Q-29294 (8:08:14) [rem, partial] **For the products of two objects and all small
coproducts, there is a basic category in which no small family of objects generates in a small
number of steps**: for every small family `i` of objects and every small ordinal `α`, some object is
not at the stage `α` of the saturation of `i`. The category is the free one on four objects, and
its existence is not a hypothesis. The bounded number of operations expected in the index entry thus
fails for this class. -/
@[buffalo "PqCQM3Pcl6Q-29294"]
theorem exists_isDBasic_not_bounded :
    ∃ (R : Type (v + 1)) (_ : Category.{v} R) (I : Type v) (i₀ : I → R),
      IsDBasic ShapeClass.binaryProductsCoproducts.{v} i₀ ∧
      ∀ (I' : Type v) (i : I' → R) (α : Ordinal.{v}),
        ∃ X, ¬ satur ShapeClass.binaryProductsCoproducts.{v} i α X := by
  have hj := FreePC.isEnvelope_unit (fun _ : PUnit.{v + 2} => ULift.{v} Bool)
    (fun J : Type v => J) (ULift.{v} (Fin 4))
  refine ⟨_, _, _, _, hj.isDBasic, fun I' i α => ?_⟩
  have : Nontrivial (ULift.{v} Bool) := ⟨⟨true⟩, ⟨false⟩, by simp⟩
  have : Nontrivial (CategoryTheory.ConnectedComponents
      (ShapeClass.binaryProductsCoproducts.{v}.limShape ⟨⟩)) :=
    (surjective_components_discrete (ULift.{v} Bool)).nontrivial
  exact IsEnvelope.exists_not_satur (D := .binaryProductsCoproducts.{v}) hj
    Equiv.ulift.symm.toEmbedding ⟨⟩ (fun κ => ⟨κ.out,
    (Cardinal.mk_out κ).ge.trans
      (Cardinal.mk_le_of_surjective (surjective_components_discrete κ.out))⟩) i α

end

end Buffalo.RelativeLimits
