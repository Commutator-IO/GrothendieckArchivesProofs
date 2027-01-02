/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Limits.Yoneda
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Basic.Finite.Sigma
import Grothendieck.Attr

/-!
# The theory of groups, for the categories with finite products

Let `FreeGrp` be the category of the finitely generated free groups, that is, of the groups
`FreeGroup α` for the finite sets `α`, with all the morphisms of groups. We prove that the functors
`FreeGrpᵒᵖ ⥤ C` which commute with finite products form a category equivalent to the category of the
groups of `C`, for every category `C` with finite products: the theory of groups, on the categories
with finite products, is represented by the opposite of `FreeGrp`. The equivalence is the value at
the free group with one generator.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 0:45:46
-/

@[expose] public section

universe v u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

namespace Buffalo.TheoryOfGroups

noncomputable section

/-! ## The finitely generated free groups -/

/-- The finitely generated free groups, given by a finite set of generators. -/
structure FreeGrp : Type 1 where
  /-- The set of the generators. -/
  gen : Type
  [finite : Finite gen]

attribute [instance] FreeGrp.finite

instance : Category FreeGrp where
  Hom a b := FreeGroup a.gen →* FreeGroup b.gen
  id _ := MonoidHom.id _
  comp f g := g.comp f

/-- The inclusion in the category of groups. -/
def incl : FreeGrp ⥤ GrpCat.{0} where
  obj a := GrpCat.of (FreeGroup a.gen)
  map f := GrpCat.ofHom f

instance : incl.Full := ⟨fun f => ⟨f.hom, rfl⟩⟩

instance : incl.Faithful := ⟨fun h => congrArg GrpCat.Hom.hom h⟩

/-- An arrow, as a morphism of groups. -/
abbrev toHom {a b : FreeGrp} (f : a ⟶ b) : FreeGroup a.gen →* FreeGroup b.gen := f

/-- The free group with generators `α`. -/
abbrev F (α : Type) [Finite α] : FreeGrp := ⟨α⟩

/-- The arrow defined by the images of the generators. -/
def ofGen {α : Type} [Finite α] {b : FreeGrp} (u : α → FreeGroup b.gen) : F α ⟶ b :=
  FreeGroup.lift u

theorem toHom_ofGen {α : Type} [Finite α] {b : FreeGrp} (u : α → FreeGroup b.gen) (x : α) :
    toHom (ofGen u) (FreeGroup.of x) = u x := FreeGroup.lift_apply_of

theorem hom_ext {a b : FreeGrp} {f g : a ⟶ b}
    (h : ∀ x, toHom f (FreeGroup.of x) = toHom g (FreeGroup.of x)) : f = g :=
  FreeGroup.ext_hom _ _ h

/-- The arrow from the free group with one generator defined by a word. -/
def hat {b : FreeGrp} (w : FreeGroup b.gen) : F Unit ⟶ b := ofGen fun _ => w

theorem hat_comp {a b : FreeGrp} (w : FreeGroup a.gen) (f : a ⟶ b) :
    hat w ≫ f = hat (toHom f w) :=
  hom_ext fun x => (congrArg (toHom f) (toHom_ofGen _ x)).trans
    (toHom_ofGen (fun _ : Unit => toHom f w) x).symm

theorem hat_of : hat (FreeGroup.of ()) = 𝟙 (F Unit) := hom_ext fun x => toHom_ofGen _ x

/-! ## Functors with values in the sets -/

section Sets

variable (A : FreeGrpᵒᵖ ⥤ Type v)

/-- The underlying set. -/
abbrev car : Type v := A.obj (op (F Unit))

variable {A} in
/-- The element of the underlying set defined by a word, for an `α`-tuple `c`. -/
def act {b : FreeGrp} (c : A.obj (op b)) (w : FreeGroup b.gen) : car A := A.map (hat w).op c

/-- `A` transforms the free group with generators `α` into the set of the `α`-tuples. -/
def IsPower : Prop :=
  ∀ b : FreeGrp, Function.Bijective fun (c : A.obj (op b)) (x : b.gen) => act c (FreeGroup.of x)

variable {A}

theorem act_map {a b : FreeGrp} (f : a ⟶ b) (c : A.obj (op b)) (w : FreeGroup a.gen) :
    act (A.map f.op c) w = act c (toHom f w) := by
  refine (ConcreteCategory.congr_hom (A.map_comp f.op (hat w).op) c).symm.trans ?_
  exact congrArg (fun g => A.map (Quiver.Hom.op g) c) (hat_comp w f)

theorem act_of (c : car A) : act c (FreeGroup.of ()) = c :=
  (congrArg (fun g => A.map (Quiver.Hom.op g) c) hat_of).trans
    (ConcreteCategory.congr_hom (A.map_id _) c)

variable (hA : IsPower A)

include hA

theorem act_ext {b : FreeGrp} {c c' : A.obj (op b)}
    (h : ∀ x, act c (FreeGroup.of x) = act c' (FreeGroup.of x)) : c = c' :=
  (hA b).1 (funext h)

/-- The tuple with given components. -/
def tuple {α : Type} [Finite α] (a : α → car A) : A.obj (op (F α)) := ((hA (F α)).2 a).choose

theorem act_tuple {α : Type} [Finite α] (a : α → car A) (x : α) :
    act (tuple hA a) (FreeGroup.of x) = a x := congrFun ((hA (F α)).2 a).choose_spec x

/-- The multiplication. -/
def mul (a b : car A) : car A :=
  act (tuple hA fun x : Bool => bif x then a else b) (FreeGroup.of true * FreeGroup.of false)

/-- The unit. -/
def one : car A := act (tuple hA (Empty.elim : Empty → car A)) 1

omit hA in
/-- The inverse. -/
def inv (a : car A) : car A := act a (FreeGroup.of ())⁻¹

theorem mul_act {b : FreeGrp} (c : A.obj (op b)) (u w : FreeGroup b.gen) :
    mul hA (act c u) (act c w) = act c (u * w) := by
  let φ : F Bool ⟶ b := ofGen fun x : Bool => bif x then u else w
  have h : (tuple hA fun x : Bool => bif x then act c u else act c w) = A.map φ.op c := by
    refine act_ext hA fun x => (act_tuple hA _ x).trans ?_
    rw [act_map, toHom_ofGen]
    cases x <;> rfl
  unfold mul
  rw [h, act_map, map_mul, toHom_ofGen, toHom_ofGen]
  rfl

theorem one_eq_act {b : FreeGrp} (c : A.obj (op b)) : one hA = act c 1 := by
  let φ : F Empty ⟶ b := ofGen Empty.elim
  have h : tuple hA (Empty.elim : Empty → car A) = A.map φ.op c := act_ext hA fun x => x.elim
  unfold one
  rw [h, act_map, map_one]

omit hA in
theorem inv_act {b : FreeGrp} (c : A.obj (op b)) (u : FreeGroup b.gen) :
    inv (act c u) = act c u⁻¹ := by
  refine (act_map (hat u) c _).trans ?_
  rw [map_inv]
  exact congrArg (fun w => act c w⁻¹) (toHom_ofGen _ _)

/-- The underlying set of `A` is a group. -/
abbrev group : Group (car A) where
  mul := mul hA
  one := one hA
  inv := inv
  mul_assoc a b c := by
    let t := tuple hA ![a, b, c]
    have h (i : Fin 3) : act t (FreeGroup.of i) = ![a, b, c] i := act_tuple hA _ i
    change mul hA (mul hA a b) c = mul hA a (mul hA b c)
    rw [show a = _ from (h 0).symm, show b = _ from (h 1).symm, show c = _ from (h 2).symm]
    simp only [mul_act, mul_assoc]
  one_mul a := by
    change mul hA (one hA) a = a
    have := mul_act hA a 1 (FreeGroup.of ())
    rwa [one_mul, act_of, ← one_eq_act hA] at this
  mul_one a := by
    change mul hA a (one hA) = a
    have := mul_act hA a (FreeGroup.of ()) 1
    rwa [mul_one, act_of, ← one_eq_act hA] at this
  inv_mul_cancel a := by
    change mul hA (inv a) a = one hA
    have := mul_act hA a (FreeGroup.of ())⁻¹ (FreeGroup.of ())
    rwa [inv_mul_cancel, act_of, ← one_eq_act hA] at this

omit hA in
theorem act_naturality {B : FreeGrpᵒᵖ ⥤ Type v} (θ : A ⟶ B) {b : FreeGrp} (c : A.obj (op b))
    (w : FreeGroup b.gen) : θ.app _ (act c w) = act (θ.app _ c) w :=
  NatTrans.naturality_apply θ (hat w).op c

/-- A natural transformation induces a morphism of groups. -/
theorem app_mul {B : FreeGrpᵒᵖ ⥤ Type v} (hB : IsPower B) (θ : A ⟶ B) (a b : car A) :
    θ.app _ (mul hA a b) = mul hB (θ.app _ a) (θ.app _ b) := by
  let t := tuple hA fun x : Bool => bif x then a else b
  have h₁ : act t (FreeGroup.of true) = a := act_tuple hA _ true
  have h₂ : act t (FreeGroup.of false) = b := act_tuple hA _ false
  rw [← h₁, ← h₂, mul_act, act_naturality, act_naturality, act_naturality, mul_act]

/-- For a functor which transforms the free groups into powers, the elements of `A(b)` are the
morphisms from `b` to the group of `A`. -/
theorem bijective_hom (b : FreeGrp) (H : Type*) [Group H] (e : car A ≃ H)
    (he : ∀ x y, e (mul hA x y) = e x * e y) (g : FreeGroup b.gen →* H) :
    ∃! c : A.obj (op b), ∀ w, e (act c w) = g w := by
  let c := tuple hA fun x : b.gen => e.symm (g (FreeGroup.of x))
  let m (c : A.obj (op b)) : FreeGroup b.gen →* H :=
    MonoidHom.mk' (fun w => e (act c w)) fun u w => by rw [← mul_act hA, he]
  refine ⟨c, fun w => ?_, fun c' hc' => act_ext hA fun x => ?_⟩
  · refine DFunLike.congr_fun (FreeGroup.ext_hom (m c) g fun x => ?_) w
    exact (congrArg e (act_tuple hA _ x)).trans (e.apply_symm_apply _)
  · refine e.injective ((hc' _).trans ?_)
    exact ((congrArg e (act_tuple hA _ x)).trans (e.apply_symm_apply _)).symm

end Sets

/-! ## Finite products -/

section Products

/-- The free group with one generator generates `a` by finite sums. -/
def genCofan (a : FreeGrp) : Cofan fun _ : a.gen => F Unit :=
  Cofan.mk a fun x => hat (FreeGroup.of x)

/-- `a` is the sum of copies of the free group with one generator. -/
def genCofanIsColimit (a : FreeGrp) : IsColimit (genCofan a) :=
  Cofan.IsColimit.mk _ (fun s => ofGen fun x => toHom (s.inj x) (FreeGroup.of ()))
    (fun s x => hom_ext fun y => by
      have h₁ := congrArg (toHom (ofGen fun x => toHom (s.inj x) (FreeGroup.of ())))
        (toHom_ofGen (fun _ : Unit => FreeGroup.of x) y)
      exact h₁.trans (toHom_ofGen (fun x => toHom (s.inj x) (FreeGroup.of ())) x))
    (fun s m hm => hom_ext fun x => by
      have h₁ := congrArg (toHom m) (toHom_ofGen (fun _ : Unit => FreeGroup.of x) ())
      have h₂ := congrArg (fun f => toHom f (FreeGroup.of ())) (hm x)
      exact (h₁.symm.trans h₂).trans
        (toHom_ofGen (fun x => toHom (s.inj x) (FreeGroup.of ())) x).symm)

theorem mem_sections {J : Type} {K : (Discrete J)ᵒᵖ ⥤ Type v} (s : ∀ j, K.obj j) :
    s ∈ K.sections := by
  rintro ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ f
  obtain rfl : j = i := Discrete.eq_of_hom f.unop
  obtain rfl : f = 𝟙 _ := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  exact ConcreteCategory.congr_hom (K.map_id _) _

theorem mem_sections' {J : Type} {K : Discrete J ⥤ Type v} (s : ∀ j, K.obj j) :
    s ∈ K.sections := by
  rintro ⟨i⟩ ⟨j⟩ f
  obtain rfl : i = j := Discrete.eq_of_hom f
  obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
  exact ConcreteCategory.congr_hom (K.map_id _) _

theorem isPower_of_preservesFiniteProducts (A : FreeGrpᵒᵖ ⥤ Type v) [PreservesFiniteProducts A] :
    IsPower A := by
  intro b
  have : PreservesLimitsOfShape (Discrete b.gen)ᵒᵖ A :=
    preservesLimitsOfShape_of_equiv (Discrete.opposite b.gen).symm A
  have h := (Types.isLimit_iff _).1 ⟨isLimitOfPreserves A (genCofanIsColimit b).op⟩
  constructor
  · intro c c' hc
    let s (j : (Discrete b.gen)ᵒᵖ) := act c (FreeGroup.of j.unop.as)
    exact (h s (mem_sections _)).unique (fun j => rfl) fun j => (congrFun hc j.unop.as).symm
  · intro a
    obtain ⟨c, hc, -⟩ := h (fun j => a j.unop.as)
      (mem_sections (K := (Discrete.functor fun _ => F Unit).op ⋙ A) fun j => a j.unop.as)
    exact ⟨c, funext fun x => hc (op ⟨x⟩)⟩

/-- Conversely, a functor which transforms the free groups into powers commutes with finite
products. -/
theorem preservesFiniteProducts_of_isPower (A : FreeGrpᵒᵖ ⥤ Type v) (hA : IsPower A) :
    PreservesFiniteProducts A := by
  refine ⟨fun n => ⟨fun {K} => ?_⟩⟩
  let k (i : Fin n) : FreeGrp := (K.obj ⟨i⟩).unop
  let S := Σ i : Fin n, (k i).gen
  have (i : Fin n) : Finite (k i).gen := (k i).finite
  have : Finite S := inferInstanceAs (Finite (Σ i : Fin n, (k i).gen))
  let p (i : Fin n) : k i ⟶ F S := ofGen fun x => FreeGroup.of ⟨i, x⟩
  let c : Cone K := ⟨op (F S), Discrete.natTrans fun i => (p i.as).op⟩
  let v (s : Cone K) (x : S) : FreeGroup s.pt.unop.gen :=
    toHom (s.π.app ⟨x.1⟩).unop (FreeGroup.of x.2)
  let l (s : Cone K) : F S ⟶ s.pt.unop := ofGen (v s)
  have hl (s : Cone K) (i : Fin n) (x : (k i).gen) : toHom (p i ≫ l s) (FreeGroup.of x) =
      toHom (s.π.app ⟨i⟩).unop (FreeGroup.of x) :=
    (congrArg (toHom (l s)) (toHom_ofGen (fun x => FreeGroup.of (⟨i, x⟩ : S)) x)).trans
      (toHom_ofGen (v s) ⟨i, x⟩)
  have hc : IsLimit c :=
    { lift := fun s => (l s).op
      fac := fun s ⟨i⟩ => Quiver.Hom.unop_inj (hom_ext fun x => hl s i x)
      uniq := fun s m hm => Quiver.Hom.unop_inj (hom_ext fun ⟨i, x⟩ => by
        have h₁ := congrArg (toHom m.unop) (toHom_ofGen (fun x => FreeGroup.of (⟨i, x⟩ : S)) x)
        have h₂ := congrArg (fun f => toHom f.unop (FreeGroup.of x)) (hm ⟨i⟩)
        exact (h₁.symm.trans h₂).trans
          (toHom_ofGen (v s) ⟨i, x⟩).symm) }
  have hp (i : Fin n) (x : (k i).gen) (a : A.obj (op (F S))) :
      act (A.map (p i).op a) (FreeGroup.of x) = act a (FreeGroup.of ⟨i, x⟩) :=
    (act_map (p i) a _).trans (congrArg (act a) (toHom_ofGen _ x))
  refine preservesLimit_of_preserves_limit_cone hc ((Types.isLimit_iff _).2 fun s _ => ?_).some
  refine ⟨tuple hA fun x : S => act (b := k x.1) (s ⟨x.1⟩) (FreeGroup.of x.2), fun ⟨i⟩ => ?_,
    fun a ha => act_ext hA fun ⟨i, x⟩ => ?_⟩
  · exact act_ext (b := k i) hA fun x => (hp i x _).trans (act_tuple hA _ _)
  · refine ((hp i x a).symm.trans ?_).trans (act_tuple hA _ _).symm
    exact congrArg (fun b => act (b := k i) b (FreeGroup.of x)) (ha ⟨i⟩)

end Products

/-! ## The equivalence -/

section Equivalence

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]

/-- The functors `FreeGrpᵒᵖ ⥤ C` which commute with finite products. -/
abbrev Models := ObjectProperty.FullSubcategory fun P : FreeGrpᵒᵖ ⥤ C => PreservesFiniteProducts P

variable {C}

/-- The functor `Hom(X, P(-))`. -/
abbrev at' (P : FreeGrpᵒᵖ ⥤ C) (X : C) : FreeGrpᵒᵖ ⥤ Type v := P ⋙ coyoneda.obj (op X)

omit [CartesianMonoidalCategory C] in
theorem isPower_at (P : Models C) (X : C) : IsPower (at' P.obj X) :=
  have := P.property
  isPower_of_preservesFiniteProducts _

/-- The group `Hom(X, P(ℤ))`. -/
def Pts (P : Models C) (X : C) : Type v := X ⟶ P.obj.obj (op (F Unit))

instance (P : Models C) (X : C) : Group (Pts P X) := group (isPower_at P X)

/-- Composition with an arrow of `C`. -/
def Pts.map (P : Models C) {X Y : C} (f : Y ⟶ X) : Pts P X →* Pts P Y :=
  MonoidHom.mk' (fun g => f ≫ g) (app_mul (isPower_at P X) (isPower_at P Y)
    (Functor.whiskerLeft P.obj (coyoneda.map f.op)))

/-- Composition with a morphism of functors. -/
def Pts.app {P Q : Models C} (τ : P ⟶ Q) (X : C) : Pts P X →* Pts Q X :=
  MonoidHom.mk' (fun g => g ≫ τ.hom.app _) (app_mul (isPower_at P X) (isPower_at Q X)
    (Functor.whiskerRight τ.hom (coyoneda.obj (op X))))

/-- The presheaf of groups `X ↦ Hom(X, P(ℤ))`. -/
def presheaf (P : Models C) : Cᵒᵖ ⥤ GrpCat.{v} where
  obj X := GrpCat.of (Pts P X.unop)
  map f := GrpCat.ofHom (Pts.map P f.unop)
  map_id _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Category.id_comp _)
  map_comp _ _ := GrpCat.hom_ext (MonoidHom.ext fun _ => Category.assoc _ _ _)

/-- It is represented by `P(ℤ)`. -/
def representableBy (P : Models C) :
    (presheaf P ⋙ forget _).RepresentableBy (P.obj.obj (op (F Unit))) where
  homEquiv := Equiv.refl _
  homEquiv_comp _ _ := rfl

/-- The group object `P(ℤ)`. -/
instance grpObj (P : Models C) : GrpObj (P.obj.obj (op (F Unit))) :=
  GrpObj.ofRepresentableBy _ (presheaf P) (representableBy P)

open scoped MonObj

theorem mul_eq (P : Models C) {X : C} (a b : X ⟶ P.obj.obj (op (F Unit))) :
    a * b = mul (isPower_at P X) a b :=
  ((yonedaGrpObjIsoOfRepresentableBy _ (presheaf P) (representableBy P)).hom.app
    (op X)).hom.map_mul a b

/-- A morphism between groups which commutes with the multiplications. -/
theorem isMonHom_of_mul {M N : C} [GrpObj M] [GrpObj N] (f : M ⟶ N)
    (h : ∀ (X : C) (a b : X ⟶ M), (a * b) ≫ f = (a ≫ f) * (b ≫ f)) : IsMonHom f where
  one_hom := by
    have := h (𝟙_ C) 1 1
    rw [mul_one] at this
    have h₁ : (1 : 𝟙_ C ⟶ M) ≫ f = 1 := left_eq_mul.1 this
    simpa [Hom.one_def] using h₁
  mul_hom := by
    have := h (M ⊗ M) (fst M M) (snd M M)
    simpa [Hom.mul_def] using this

/-- A morphism of functors defines a morphism of groups. -/
theorem isMonHom_app {P Q : Models C} (τ : P ⟶ Q) : IsMonHom (τ.hom.app (op (F Unit))) :=
  isMonHom_of_mul _ fun X a b => by
    rw [mul_eq, mul_eq]
    exact (Pts.app τ X).map_mul a b

variable (C) in
/-- The value at `ℤ`, from the functors which commute with finite products to the groups of `C`. -/
def eval : Models C ⥤ Grp C where
  obj P := Grp.mk (P.obj.obj (op (F Unit)))
  map τ := haveI := isMonHom_app τ; Grp.homMk'' (τ.hom.app (op (F Unit)))
    (IsMonHom.one_hom _) (IsMonHom.mul_hom _)
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (eval C).Faithful where
  map_injective {P Q τ τ'} h := by
    have h₁ : τ.hom.app (op (F Unit)) = τ'.hom.app (op (F Unit)) := congrArg (fun f => f.hom.hom) h
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun b => ?_))
    refine act_ext (b := b.unop) (isPower_at Q (P.obj.obj b)) fun x => ?_
    refine (τ.hom.naturality (hat (FreeGroup.of x)).op).symm.trans ?_
    exact (congrArg (P.obj.map (hat (FreeGroup.of x)).op ≫ ·) h₁).trans
      (τ'.hom.naturality (hat (FreeGroup.of x)).op)

instance : (eval C).Full where
  map_surjective {P Q} g := by
    let g' : P.obj.obj (op (F Unit)) ⟶ Q.obj.obj (op (F Unit)) := g.hom.hom
    have hg : IsMonHom g' := g.hom.isMonHom_hom
    have key (b : FreeGrp) : ∃! c : P.obj.obj (op b) ⟶ Q.obj.obj (op b),
        ∀ w, c ≫ Q.obj.map (hat w).op = P.obj.map (hat w).op ≫ g' := by
      let X := P.obj.obj (op b)
      let γ : FreeGroup b.gen →* Pts Q X :=
        MonoidHom.mk' (fun w => P.obj.map (hat w).op ≫ g') fun u w => by
          have h₁ := mul_act (isPower_at P X) (𝟙 X) u w
          have h₂ (w : FreeGroup b.gen) : act (A := at' P.obj X) (𝟙 X) w = P.obj.map (hat w).op :=
            Category.id_comp _
          rw [h₂, h₂, h₂, ← mul_eq] at h₁
          rw [← h₁, MonObj.mul_comp]
          exact mul_eq Q _ _
      exact bijective_hom (isPower_at Q X) b (Pts Q X) (Equiv.refl _) (fun _ _ => rfl) γ
    choose c hc hc' using key
    refine ⟨ObjectProperty.homMk { app := fun b => c b.unop, naturality := fun a b φ => ?_ }, ?_⟩
    · refine act_ext (b := b.unop) (isPower_at Q (P.obj.obj a)) fun x => ?_
      change (P.obj.map φ ≫ c b.unop) ≫ Q.obj.map (hat _).op =
        (c a.unop ≫ Q.obj.map φ) ≫ Q.obj.map (hat _).op
      have h {A : FreeGrpᵒᵖ ⥤ C} : A.map φ ≫ A.map (hat (FreeGroup.of x)).op =
          A.map (hat (toHom φ.unop (FreeGroup.of x))).op := by
        rw [← A.map_comp, ← hat_comp]
        rfl
      rw [Category.assoc, Category.assoc, hc, h, hc, ← Category.assoc, h]
    · refine Grp.hom_ext _ _ ?_
      have h := hc (F Unit) (FreeGroup.of ())
      rw [hat_of] at h
      change c (F Unit) ≫ Q.obj.map (𝟙 _) = P.obj.map (𝟙 _) ≫ g' at h
      rwa [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
        Category.id_comp] at h

/-! ### The functor defined by a group -/

section OfGroup

variable (G : C) [GrpObj G]

/-- The power of `G` indexed by the generators. -/
abbrev pow (b : FreeGrp) : C := ∏ᶜ fun _ : b.gen => G

/-- The value of a word. -/
def word {b : FreeGrp} (w : FreeGroup b.gen) : pow G b ⟶ G :=
  FreeGroup.lift (fun x => Pi.π (fun _ : b.gen => G) x) w

theorem word_of {b : FreeGrp} (x : b.gen) :
    word G (FreeGroup.of x) = Pi.π (fun _ : b.gen => G) x := FreeGroup.lift_apply_of

theorem comp_word_mul {b : FreeGrp} {X : C} (f : X ⟶ pow G b) (u w : FreeGroup b.gen) :
    f ≫ word G (u * w) = (f ≫ word G u) * (f ≫ word G w) := by
  rw [← MonObj.comp_mul]
  exact congrArg (f ≫ ·) (map_mul _ _ _)

theorem comp_word {b : FreeGrp} {X : C} (f : X ⟶ pow G b) (w : FreeGroup b.gen) :
    f ≫ word G w = FreeGroup.lift (fun x => f ≫ Pi.π (fun _ : b.gen => G) x) w := by
  let m : FreeGroup b.gen →* (X ⟶ G) :=
    MonoidHom.mk' (fun w => f ≫ word G w) (comp_word_mul G f)
  refine DFunLike.congr_fun (FreeGroup.ext_hom m _ fun x => ?_) w
  exact (congrArg (f ≫ ·) FreeGroup.lift_apply_of).trans FreeGroup.lift_apply_of.symm

/-- The action of an arrow. -/
def powMap {a b : FreeGrp} (φ : a ⟶ b) : pow G b ⟶ pow G a :=
  Pi.lift fun x => word G (toHom φ (FreeGroup.of x))

theorem powMap_π {a b : FreeGrp} (φ : a ⟶ b) (x : a.gen) :
    powMap G φ ≫ Pi.π (fun _ : a.gen => G) x = word G (toHom φ (FreeGroup.of x)) :=
  limit.lift_π _ _

theorem powMap_word {a b : FreeGrp} (φ : a ⟶ b) (w : FreeGroup a.gen) :
    powMap G φ ≫ word G w = word G (toHom φ w) := by
  let m : FreeGroup b.gen →* (pow G b ⟶ G) := FreeGroup.lift fun x => Pi.π (fun _ => G) x
  refine (comp_word G _ _).trans ?_
  refine DFunLike.congr_fun (FreeGroup.ext_hom _ (m.comp (toHom φ)) fun x => ?_) w
  exact FreeGroup.lift_apply_of.trans (powMap_π G φ x)

/-- The functor `b ↦ G^b`. -/
def powFunctor : FreeGrpᵒᵖ ⥤ C where
  obj b := pow G b.unop
  map φ := powMap G φ.unop
  map_id b := by
    refine Pi.hom_ext _ _ fun x => ?_
    exact (powMap_π G (𝟙 b.unop) x).trans ((word_of G x).trans (Category.id_comp _).symm)
  map_comp φ ψ := by
    refine Pi.hom_ext _ _ fun x => ?_
    refine (powMap_π G (ψ.unop ≫ φ.unop) x).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (congrArg (powMap G φ.unop ≫ ·) (powMap_π G ψ.unop x)).symm
    exact (powMap_word G φ.unop _).symm

/-- The projection `G^1 ⟶ G`. -/
abbrev proj : pow G (F Unit) ⟶ G := Pi.π (fun _ : Unit => G) ()

theorem act_proj {X : C} {b : FreeGrp} (c : X ⟶ pow G b) (w : FreeGroup b.gen) :
    act (A := at' (powFunctor G) X) c w ≫ proj G = c ≫ word G w := by
  refine (Category.assoc _ _ _).trans (congrArg (c ≫ ·) ?_)
  exact (powMap_π G (hat w) ()).trans (congrArg (word G) (toHom_ofGen _ _))

theorem isPower_powFunctor (X : C) : IsPower (at' (powFunctor G) X) := by
  have h₀ {b : FreeGrp} (c : X ⟶ pow G b) (x : b.gen) :
      act (A := at' (powFunctor G) X) c (FreeGroup.of x) ≫ proj G = c ≫ Pi.π _ x :=
    (act_proj G c _).trans (congrArg (c ≫ ·) (word_of G x))
  intro b
  constructor
  · intro c c' h
    refine Pi.hom_ext _ _ fun x => ?_
    exact (h₀ c x).symm.trans ((congrArg (· ≫ proj G) (congrFun h x)).trans (h₀ c' x))
  · intro a
    refine ⟨Pi.lift fun x => (a x : X ⟶ pow G (F Unit)) ≫ proj G, funext fun x => ?_⟩
    refine Pi.hom_ext _ _ fun _ => ?_
    exact (h₀ _ x).trans (limit.lift_π _ _)

instance preservesFiniteProducts_powFunctor : PreservesFiniteProducts (powFunctor G) :=
  ⟨fun _ => ⟨⟨fun hc => ⟨coyonedaJointlyReflectsLimits _ _ fun X =>
    have := preservesFiniteProducts_of_isPower _ (isPower_powFunctor G X.unop)
    isLimitOfPreserves (at' (powFunctor G) X.unop) hc⟩⟩⟩⟩

/-- The projection is an isomorphism. -/
def projIso : pow G (F Unit) ≅ G where
  hom := proj G
  inv := Pi.lift fun _ => 𝟙 G
  hom_inv_id := Pi.hom_ext _ _ fun _ => by
    refine (Category.assoc _ _ _).trans ((congrArg (proj G ≫ ·) (limit.lift_π _ _)).trans ?_)
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  inv_hom_id := limit.lift_π _ _

end OfGroup

instance : (eval C).EssSurj where
  mem_essImage G := by
    let P : Models C := ⟨powFunctor G.X, preservesFiniteProducts_powFunctor G.X⟩
    let e : P.obj.obj (op (F Unit)) ≅ G.X := projIso G.X
    let _ : GrpObj (P.obj.obj (op (F Unit))) := grpObj P
    have : IsMonHom e.hom := isMonHom_of_mul _ fun X a b => by
      rw [mul_eq]
      let t := tuple (isPower_at P X) fun x : Bool => bif x then a else b
      have h₁ : act t (FreeGroup.of true) = a := act_tuple _ _ true
      have h₂ : act t (FreeGroup.of false) = b := act_tuple _ _ false
      rw [← h₁, ← h₂, mul_act]
      refine (act_proj G.X t _).trans ((comp_word_mul G.X t _ _).trans ?_)
      exact (congrArg₂ (· * ·) (act_proj G.X t _) (act_proj G.X t _)).symm
    exact ⟨P, ⟨Grp.mkIso' e⟩⟩

/-- 4gynb9uTEE4-2746 (0:45:46) [ex] On the categories `C` with finite products, the theory of groups
is represented by the opposite of the category of the finitely generated free groups: the value at
the free group with one generator is an equivalence, from the functors `FreeGrpᵒᵖ ⥤ C` which commute
with finite products to the groups of `C`. -/
@[buffalo "4gynb9uTEE4-2746"]
theorem eval_isEquivalence : (eval C).IsEquivalence where

end Equivalence

end

end Buffalo.TheoryOfGroups
