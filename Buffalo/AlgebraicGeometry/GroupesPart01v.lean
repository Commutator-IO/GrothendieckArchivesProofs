/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.Data.Fin.VecNotation
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 01 (v): transport of algebraic structures

Entry `_lTf_L0yvrU-135` of `docs/buffalo-groupes/index.tex`.

An algebraic structure is given by operations with finitely many arguments, between objects of
several sorts, and by identities (`Theory`). Such a structure on objects `X s` of a category with
finite products is a structure of the same species on the sets `Hom(T, X s)`, functorial in `T`
(`Structure`), or equivalently a family of morphisms `∏ X s_i ⟶ X s` which satisfy the identities
(`structureEquiv`). A functor `F` commuting with finite products carries the structure on the `X s`
to a structure of the same species on the `F (X s)` (`Structure.map`), and the homomorphisms to
homomorphisms (`Structure.IsHom.map`). The reason is that an identity in the variables `x_1, …, x_n`
holds as soon as it holds for the projections of `X s_1 × … × X s_n`, a product which `F` preserves.

The rings are of this kind: the models of `ringTheory` on a set are the rings (`isModel_ringOps`,
`ringOfModel`, `ringOps_ringOfModel`, `isOpsHom_ringOps_iff`), so that `F` carries ring objects to
ring objects (`RingObject.map`). Modules and group actions are in `GroupesPart01w`. For the
structures whose axioms use other finite limits, such as the categories, see `mapModel` in
`GroupesPart01f`.

## References

* the Buffalo lectures on algebraic groups (1973), video `_lTf_L0yvrU`
-/

@[expose] public noncomputable section

open CategoryTheory Limits

namespace Buffalo.Groupes.Part01

universe w v u v' u'

/-- The symbols of operations of an algebraic structure with several underlying sets, indexed by the
type `S` of sorts: an operation `o` has a finite family of arguments, of sorts `dom o i`, and its
value is of sort `cod o`. -/
structure Signature (S : Type) where
  /-- the operations -/
  Op : Type
  /-- the index of the arguments -/
  Arg : Op → Type
  finite : ∀ o, Finite (Arg o)
  /-- the sorts of the arguments -/
  dom : ∀ o, Arg o → S
  /-- the sort of the value -/
  cod : Op → S

attribute [instance] Signature.finite

variable {S : Type}

/-- The terms in variables `x_i`, `i : I`, of sorts `Γ i`. -/
inductive Term (Sg : Signature S) {I : Type} (Γ : I → S) : S → Type
  | var (i : I) : Term Sg Γ (Γ i)
  | app (o : Sg.Op) (t : ∀ i, Term Sg Γ (Sg.dom o i)) : Term Sg Γ (Sg.cod o)

/-- An algebraic theory: operations and identities between terms in finitely many variables. -/
structure Theory (S : Type) extends Signature S where
  /-- the axioms -/
  Ax : Type
  /-- the index of the variables of an axiom -/
  Var : Ax → Type
  finiteVar : ∀ a, Finite (Var a)
  /-- the sorts of the variables -/
  ctx : ∀ a, Var a → S
  /-- the sort of the two sides -/
  sort : Ax → S
  /-- the left hand side -/
  lhs : ∀ a, Term toSignature (ctx a) (sort a)
  /-- the right hand side -/
  rhs : ∀ a, Term toSignature (ctx a) (sort a)

attribute [instance] Theory.finiteVar

/-- The operations, on sets `X s`. -/
abbrev Ops (Sg : Signature S) (X : S → Type w) :=
  ∀ o : Sg.Op, (∀ i, X (Sg.dom o i)) → X (Sg.cod o)

/-- The value of a term. -/
def Term.eval {Sg : Signature S} {X : S → Type w} (m : Ops Sg X) {I : Type} {Γ : I → S}
    (ρ : ∀ i, X (Γ i)) : ∀ {s : S}, Term Sg Γ s → X s
  | _, .var i => ρ i
  | _, .app o t => m o fun i => (t i).eval m ρ

/-- The maps `f s : X s → Y s` commute with the operations. -/
def IsOpsHom {Sg : Signature S} {X : S → Type w} {Y : S → Type*} (m : Ops Sg X) (n : Ops Sg Y)
    (f : ∀ s, X s → Y s) : Prop :=
  ∀ o x, f _ (m o x) = n o fun i => f _ (x i)

theorem IsOpsHom.eval {Sg : Signature S} {X : S → Type w} {Y : S → Type*} {m : Ops Sg X}
    {n : Ops Sg Y} {f : ∀ s, X s → Y s} (hf : IsOpsHom m n f) {I : Type} {Γ : I → S}
    (ρ : ∀ i, X (Γ i)) {s : S} (t : Term Sg Γ s) :
    f s (t.eval m ρ) = t.eval n fun i => f _ (ρ i) := by
  induction t with
  | var i => rfl
  | app o t ih =>
    refine (hf o _).trans (congrArg (n o) (funext fun i => ih i))

/-- The operations satisfy the axioms of the theory. -/
def IsModel (𝒯 : Theory S) {X : S → Type w} (m : Ops 𝒯.toSignature X) : Prop :=
  ∀ a (ρ : ∀ i, X (𝒯.ctx a i)), (𝒯.lhs a).eval m ρ = (𝒯.rhs a).eval m ρ

section Category

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- A structure of the given species on a family of objects `X s` of a category, in terms of
generalized elements: operations on the sets `Hom(T, X s)`, functorial in `T`, which satisfy the
axioms. -/
@[ext]
structure Structure (𝒯 : Theory S) (X : S → C) where
  /-- the operations -/
  ops : ∀ T : C, Ops 𝒯.toSignature fun s => T ⟶ X s
  comp : ∀ {T T' : C} (g : T' ⟶ T), IsOpsHom (ops T) (ops T') fun _ x => g ≫ x
  isModel : ∀ T, IsModel 𝒯 (ops T)

variable [HasFiniteProducts C] [HasFiniteProducts D] {𝒯 : Theory S} {X : S → C}

/-- The operation `o` as a morphism from the product of the arguments. -/
def Structure.op (M : Structure 𝒯 X) (o : 𝒯.Op) :
    (∏ᶜ fun i => X (𝒯.dom o i)) ⟶ X (𝒯.cod o) :=
  M.ops _ o fun i => Pi.π _ i

theorem Structure.ops_eq (M : Structure 𝒯 X) (T : C) (o : 𝒯.Op) (x : ∀ i, T ⟶ X (𝒯.dom o i)) :
    M.ops T o x = Pi.lift x ≫ M.op o := by
  refine Eq.trans ?_ (M.comp (Pi.lift x) o _).symm
  simp

/-- A structure is the same as operations `∏ X (dom o i) ⟶ X (cod o)` satisfying the identities. -/
def structureEquiv : Structure 𝒯 X ≃
    {op : ∀ o, (∏ᶜ fun i => X (𝒯.dom o i)) ⟶ X (𝒯.cod o) //
      ∀ T, IsModel 𝒯 (X := fun s => T ⟶ X s) fun o x => Pi.lift x ≫ op o} where
  toFun M := ⟨M.op, fun T => by
    have : (fun o x => Pi.lift x ≫ M.op o) = M.ops T := by
      funext o x
      exact (M.ops_eq T o x).symm
    rw [this]
    exact M.isModel T⟩
  invFun op :=
    { ops := fun T o x => Pi.lift x ≫ op.val o
      comp := fun g o x => by
        refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ op.val o) ?_)
        ext i
        simp
      isModel := op.property }
  left_inv M := by
    refine Structure.ext (funext fun T => funext fun o => funext fun x => ?_)
    exact (M.ops_eq T o x).symm
  right_inv op := by
    refine Subtype.ext (funext fun o => ?_)
    have h : Pi.lift (fun i => Pi.π (fun i => X (𝒯.dom o i)) i) = 𝟙 _ := by
      ext
      simp
    exact (congrArg (· ≫ op.val o) h).trans (Category.id_comp _)

variable (F : C ⥤ D) [PreservesFiniteProducts F]

/-- The image of a family of morphisms into the `X i`. -/
def descend {I : Type} [Finite I] (Y : I → C) {T : D} (x : ∀ i, T ⟶ F.obj (Y i)) :
    T ⟶ F.obj (∏ᶜ Y) :=
  Pi.lift x ≫ (PreservesProduct.iso F Y).inv

@[reassoc (attr := simp)]
theorem descend_map {I : Type} [Finite I] (Y : I → C) {T : D} (x : ∀ i, T ⟶ F.obj (Y i)) (i : I) :
    descend F Y x ≫ F.map (Pi.π Y i) = x i := by
  rw [descend, Category.assoc]
  have : (PreservesProduct.iso F Y).inv ≫ F.map (Pi.π Y i) = Pi.π _ i := by
    rw [Iso.inv_comp_eq]
    simp
  rw [this]
  simp

theorem descend_unique {I : Type} [Finite I] (Y : I → C) {T : D} {f g : T ⟶ F.obj (∏ᶜ Y)}
    (h : ∀ i, f ≫ F.map (Pi.π Y i) = g ≫ F.map (Pi.π Y i)) : f = g := by
  rw [← cancel_mono (PreservesProduct.iso F Y).hom]
  ext i
  simpa using h i

/-- The operations on the images `F (X s)`. -/
def mapOps (M : Structure 𝒯 X) (T : D) : Ops 𝒯.toSignature fun s => T ⟶ F.obj (X s) :=
  fun o x => descend F _ x ≫ F.map (M.op o)

theorem mapOps_comp (M : Structure 𝒯 X) {T T' : D} (g : T' ⟶ T) :
    IsOpsHom (mapOps F M T) (mapOps F M T') fun _ x => g ≫ x := by
  intro o x
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F.map (M.op o)) ?_)
  exact descend_unique F _ fun i => by simp

/-- The map `Hom(T, X s) → Hom(F T, F (X s))` commutes with the operations. -/
theorem isOpsHom_mapOps (M : Structure 𝒯 X) (T : C) :
    IsOpsHom (M.ops T) (mapOps F M (F.obj T)) fun _ x => F.map x := by
  intro o x
  change F.map _ = descend F _ (fun i => F.map (x i)) ≫ F.map (M.op o)
  rw [M.ops_eq, F.map_comp]
  refine congrArg (· ≫ F.map (M.op o)) ?_
  exact descend_unique F _ fun i => by simp [← F.map_comp]

/-- _lTf_L0yvrU-135 (0:02:15) [prop] A functor commuting with the finite products used to write the
axioms of an algebraic structure carries the structures of this species to structures of the same
species. -/
@[buffalo "_lTf_L0yvrU-135"]
def Structure.map (M : Structure 𝒯 X) : Structure 𝒯 fun s => F.obj (X s) where
  ops := mapOps F M
  comp := mapOps_comp F M
  isModel T a ρ := by
    let P := ∏ᶜ fun i => X (𝒯.ctx a i)
    let u : T ⟶ F.obj P := descend F _ ρ
    have key : ∀ {s : S} (t : Term 𝒯.toSignature (𝒯.ctx a) s), t.eval (mapOps F M T) ρ =
        u ≫ F.map (t.eval (M.ops P) fun i => Pi.π _ i) := by
      intro s t
      rw [(isOpsHom_mapOps F M P).eval (fun i => Pi.π _ i) t, (mapOps_comp F M u).eval _ t]
      congr 1
      funext i
      exact (descend_map F _ ρ i).symm
    rw [key, key, M.isModel P a]

/-- A morphism of structures: morphisms `f s : X s ⟶ Y s` commuting with the operations. -/
def Structure.IsHom {Y : S → C} (M : Structure 𝒯 X) (N : Structure 𝒯 Y) (f : ∀ s, X s ⟶ Y s) :
    Prop :=
  ∀ T, IsOpsHom (M.ops T) (N.ops T) fun s x => x ≫ f s

/-- The functor carries the morphisms of structures to morphisms of structures. -/
theorem Structure.IsHom.map {Y : S → C} {M : Structure 𝒯 X} {N : Structure 𝒯 Y}
    {f : ∀ s, X s ⟶ Y s} (h : M.IsHom N f) : (M.map F).IsHom (N.map F) fun s => F.map (f s) := by
  intro T o x
  change (descend F _ x ≫ F.map (M.op o)) ≫ F.map (f _) = descend F _ _ ≫ F.map (N.op o)
  have h₁ : M.op o ≫ f _ = N.ops _ o fun i => Pi.π _ i ≫ f _ := h _ o _
  rw [Category.assoc, ← F.map_comp, h₁, N.ops_eq, F.map_comp, ← Category.assoc]
  refine congrArg (· ≫ F.map (N.op o)) ?_
  exact descend_unique F _ fun i => by
    rw [descend_map, Category.assoc, ← F.map_comp, Limits.limit.lift_π]
    exact (congrArg (_ ≫ ·) (F.map_comp _ _)).trans (descend_map_assoc F _ x i _)

end Category

/-! ## Groups, rings, modules, actions

The identities are written for arbitrary operations on arbitrary types, so that the same formulas
give the terms of the theories and their values. -/

section Axioms

/-- The axioms of the groups. -/
inductive GroupAx | assoc | one_mul | inv_mul

/-- The left hand sides. -/
def GroupAx.lhs {X : Type*} (e : X) (n : X → X) (m : X → X → X) (x y t : X) : GroupAx → X
  | .assoc => m (m x y) t
  | .one_mul => m e x
  | .inv_mul => m (n x) x

/-- The right hand sides. -/
def GroupAx.rhs {X : Type*} (e : X) (m : X → X → X) (x y t : X) : GroupAx → X
  | .assoc => m x (m y t)
  | .one_mul => x
  | .inv_mul => e

/-- The axioms of the rings. -/
inductive RingAx | add (a : GroupAx) | add_comm | mul_assoc | one_mul | mul_one | mul_add | add_mul

/-- The left hand sides. -/
def RingAx.lhs {X : Type*} (z e : X) (n : X → X) (a m : X → X → X) (x y t : X) : RingAx → X
  | .add i => i.lhs z n a x y t
  | .add_comm => a x y
  | .mul_assoc => m (m x y) t
  | .one_mul => m e x
  | .mul_one => m x e
  | .mul_add => m x (a y t)
  | .add_mul => m (a x y) t

/-- The right hand sides. -/
def RingAx.rhs {X : Type*} (z : X) (a m : X → X → X) (x y t : X) : RingAx → X
  | .add i => i.rhs z a x y t
  | .add_comm => a y x
  | .mul_assoc => m x (m y t)
  | .one_mul => x
  | .mul_one => x
  | .mul_add => a (m x y) (m x t)
  | .add_mul => a (m x t) (m y t)

section Map

variable {X Y : Type*} (f : X → Y) {z e : X} {n : X → X} {a m : X → X → X} {z' e' : Y} {n' : Y → Y}
  {a' m' : Y → Y → Y} (hz : f z = z') (he : f e = e') (hn : ∀ x, f (n x) = n' (f x))
  (ha : ∀ x y, f (a x y) = a' (f x) (f y)) (hm : ∀ x y, f (m x y) = m' (f x) (f y))

include hz hn ha in
theorem GroupAx.map_lhs (i : GroupAx) (x y t : X) :
    f (i.lhs z n a x y t) = i.lhs z' n' a' (f x) (f y) (f t) := by
  cases i <;> simp [GroupAx.lhs, hz, hn, ha]

include hz ha in
theorem GroupAx.map_rhs (i : GroupAx) (x y t : X) :
    f (i.rhs z a x y t) = i.rhs z' a' (f x) (f y) (f t) := by
  cases i <;> simp [GroupAx.rhs, hz, ha]

include hz he hn ha hm in
theorem RingAx.map_lhs (i : RingAx) (x y t : X) :
    f (i.lhs z e n a m x y t) = i.lhs z' e' n' a' m' (f x) (f y) (f t) := by
  cases i <;> simp [RingAx.lhs, he, ha, hm, GroupAx.map_lhs f hz hn ha]

include hz ha hm in
theorem RingAx.map_rhs (i : RingAx) (x y t : X) :
    f (i.rhs z a m x y t) = i.rhs z' a' m' (f x) (f y) (f t) := by
  cases i <;> simp [RingAx.rhs, ha, hm, GroupAx.map_rhs f hz ha]

end Map

end Axioms

/-! ### Rings -/

/-- The operations of the rings. -/
inductive RingOp | zero | one | neg | add | mul

/-- The number of arguments. -/
def RingOp.Arg : RingOp → Type
  | .zero | .one => Empty
  | .neg => Unit
  | .add | .mul => Bool

instance (o : RingOp) : Finite o.Arg := by
  cases o <;> (dsimp only [RingOp.Arg]; infer_instance)

/-- Two arguments of the same type. -/
abbrev two {X : Type*} (x y : X) : Bool → X := fun b => Bool.rec x y b

theorem comp_two {X Y : Type*} (f : X → Y) (x y : X) :
    (fun b => f (two x y b)) = two (f x) (f y) := by
  funext b
  cases b <;> rfl

/-- The signature of the rings. -/
abbrev ringSig : Signature Unit where
  Op := RingOp
  Arg := RingOp.Arg
  finite _ := inferInstance
  dom _ _ := ()
  cod _ := ()

section RingTerms

variable {X : Type*} (m : ∀ o : RingOp, (o.Arg → X) → X)

/-- The zero given by operations with the arities of the rings. -/
abbrev rZero : X := m .zero nofun
/-- The unit. -/
abbrev rOne : X := m .one nofun
/-- The opposite. -/
abbrev rNeg (x : X) : X := m .neg fun _ => x
/-- The sum. -/
abbrev rAdd (x y : X) : X := m .add (two x y)
/-- The product. -/
abbrev rMul (x y : X) : X := m .mul (two x y)

variable {m} {Y : Type*} {m' : ∀ o : RingOp, (o.Arg → Y) → Y} {f : X → Y}

theorem map_ringLhs (hf : ∀ o x, f (m o x) = m' o fun i => f (x i)) (i : RingAx) (x y t : X) :
    f (i.lhs (rZero m) (rOne m) (rNeg m) (rAdd m) (rMul m) x y t) =
      i.lhs (rZero m') (rOne m') (rNeg m') (rAdd m') (rMul m') (f x) (f y) (f t) := by
  refine RingAx.map_lhs f ?_ ?_ ?_ ?_ ?_ i x y t
  · exact (hf _ _).trans (congrArg (m' .zero) (funext nofun))
  · exact (hf _ _).trans (congrArg (m' .one) (funext nofun))
  · exact fun x => hf _ _
  · exact fun x y => (hf _ _).trans (congrArg (m' .add) (comp_two f x y))
  · exact fun x y => (hf _ _).trans (congrArg (m' .mul) (comp_two f x y))

theorem map_ringRhs (hf : ∀ o x, f (m o x) = m' o fun i => f (x i)) (i : RingAx) (x y t : X) :
    f (i.rhs (rZero m) (rAdd m) (rMul m) x y t) =
      i.rhs (rZero m') (rAdd m') (rMul m') (f x) (f y) (f t) := by
  refine RingAx.map_rhs f ?_ ?_ ?_ i x y t
  · exact (hf _ _).trans (congrArg (m' .zero) (funext nofun))
  · exact fun x y => (hf _ _).trans (congrArg (m' .add) (comp_two f x y))
  · exact fun x y => (hf _ _).trans (congrArg (m' .mul) (comp_two f x y))

end RingTerms

/-- The theory of the rings. -/
def ringTheory : Theory Unit where
  toSignature := ringSig
  Ax := RingAx
  Var _ := Fin 3
  finiteVar _ := inferInstance
  ctx _ _ := ()
  sort _ := ()
  lhs i :=
    let m : ∀ o : RingOp, (o.Arg → Term ringSig (fun _ : Fin 3 => ()) ()) →
      Term ringSig (fun _ : Fin 3 => ()) () := fun o t => Term.app (Sg := ringSig) o t
    i.lhs (rZero m) (rOne m) (rNeg m) (rAdd m) (rMul m) (.var 0) (.var 1) (.var 2)
  rhs i :=
    let m : ∀ o : RingOp, (o.Arg → Term ringSig (fun _ : Fin 3 => ()) ()) →
      Term ringSig (fun _ : Fin 3 => ()) () := fun o t => Term.app (Sg := ringSig) o t
    i.rhs (rZero m) (rAdd m) (rMul m) (.var 0) (.var 1) (.var 2)

section RingModel

variable {X : Type w}

/-- The operations satisfy the axioms of the rings, for all values of the variables. -/
theorem isModel_ringTheory_iff (m : ∀ o : RingOp, (o.Arg → X) → X) :
    IsModel ringTheory (X := fun _ => X) m ↔ ∀ (i : RingAx) (x y t : X),
      i.lhs (rZero m) (rOne m) (rNeg m) (rAdd m) (rMul m) x y t =
        i.rhs (rZero m) (rAdd m) (rMul m) x y t := by
  have h₁ : ∀ (i : RingAx) (ρ : Fin 3 → X), (ringTheory.lhs i).eval (X := fun _ => X) m ρ =
      i.lhs (rZero m) (rOne m) (rNeg m) (rAdd m) (rMul m) (ρ 0) (ρ 1) (ρ 2) := fun i ρ =>
    map_ringLhs (f := Term.eval (Sg := ringSig) (X := fun _ => X) m ρ) (fun _ _ => rfl) i _ _ _
  have h₂ : ∀ (i : RingAx) (ρ : Fin 3 → X), (ringTheory.rhs i).eval (X := fun _ => X) m ρ =
      i.rhs (rZero m) (rAdd m) (rMul m) (ρ 0) (ρ 1) (ρ 2) := fun i ρ =>
    map_ringRhs (f := Term.eval (Sg := ringSig) (X := fun _ => X) m ρ) (fun _ _ => rfl) i _ _ _
  refine ⟨fun h i x y t => ?_, fun h i ρ => ?_⟩
  · exact ((h₁ i ![x, y, t]).symm.trans (h i _)).trans (h₂ i _)
  · exact ((h₁ i ρ).trans (h i _ _ _)).trans (h₂ i ρ).symm

variable (X) in
/-- The operations of a ring. -/
def ringOps [Ring X] : ∀ o : RingOp, (o.Arg → X) → X
  | .zero, _ => 0
  | .one, _ => 1
  | .neg, x => - x ()
  | .add, x => x false + x true
  | .mul, x => x false * x true

theorem isModel_ringOps [Ring X] : IsModel ringTheory (X := fun _ => X) (ringOps X) := by
  rw [isModel_ringTheory_iff]
  intro i x y t
  rcases i with (_ | _ | _) | _ | _ | _ | _ | _ | _
  · exact add_assoc x y t
  · exact zero_add x
  · exact neg_add_cancel x
  · exact add_comm x y
  · exact mul_assoc x y t
  · exact one_mul x
  · exact mul_one x
  · exact mul_add x y t
  · exact add_mul x y t

/-- The ring given by a model of the theory. -/
abbrev ringOfModel (m : ∀ o : RingOp, (o.Arg → X) → X)
    (h : IsModel ringTheory (X := fun _ => X) m) : Ring X :=
  have h' := (isModel_ringTheory_iff m).1 h
  letI : Zero X := ⟨rZero m⟩
  letI : One X := ⟨rOne m⟩
  letI : Neg X := ⟨rNeg m⟩
  letI : Add X := ⟨rAdd m⟩
  letI : Mul X := ⟨rMul m⟩
  Ring.ofMinimalAxioms (h' (.add .assoc)) (fun x => h' (.add .one_mul) x x x)
    (fun x => h' (.add .inv_mul) x x x) (h' .mul_assoc) (fun x => h' .one_mul x x x)
    (fun x => h' .mul_one x x x) (h' .mul_add) (h' .add_mul)

theorem ringOps_ringOfModel (m : ∀ o : RingOp, (o.Arg → X) → X)
    (h : IsModel ringTheory (X := fun _ => X) m) :
    letI := ringOfModel m h
    ringOps X = m := by
  funext o x
  cases o
  · exact congrArg (m .zero) (funext nofun)
  · exact congrArg (m .one) (funext nofun)
  · rfl
  · exact congrArg (m .add) (funext fun b => by cases b <;> rfl)
  · exact congrArg (m .mul) (funext fun b => by cases b <;> rfl)

/-- The homomorphisms of rings are the maps commuting with the operations. -/
theorem isOpsHom_ringOps_iff {Y : Type*} [Ring X] [Ring Y] (f : X → Y) :
    (∀ o x, f (ringOps X o x) = ringOps Y o fun i => f (x i)) ↔ ∃ φ : X →+* Y, ⇑φ = f := by
  constructor
  · intro h
    exact ⟨{ toFun := f
             map_zero' := h .zero nofun
             map_one' := h .one nofun
             map_add' := fun x y => h .add (two x y)
             map_mul' := fun x y => h .mul (two x y) }, rfl⟩
  · rintro ⟨φ, rfl⟩ o x
    cases o <;> simp [ringOps]

end RingModel

section RingTransport

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] [HasFiniteProducts C]
  [HasFiniteProducts D]

/-- A ring structure on an object `X`, as a ring structure on the sets `Hom(T, X)` functorial in
`T`. -/
structure RingObject (X : C) where
  /-- the ring of the points with values in `T` -/
  ring : ∀ T : C, Ring (T ⟶ X)
  comp : ∀ {T T' : C} (g : T' ⟶ T), ∃ φ : (T ⟶ X) →+* (T' ⟶ X), ∀ x, φ x = g ≫ x

/-- The structure defined by a ring object. -/
def RingObject.toStructure {X : C} (R : RingObject X) : Structure ringTheory fun _ => X where
  ops T := letI := R.ring T; ringOps (T ⟶ X)
  comp {T T'} g := by
    let _ := R.ring T
    let _ := R.ring T'
    obtain ⟨φ, hφ⟩ := R.comp g
    exact (isOpsHom_ringOps_iff _).2 ⟨φ, funext hφ⟩
  isModel T := letI := R.ring T; isModel_ringOps

/-- The ring object defined by a structure. -/
def ringObjectOfStructure {X : C} (M : Structure ringTheory fun _ => X) : RingObject X where
  ring T := ringOfModel (M.ops T) (M.isModel T)
  comp {T T'} g := by
    let _ := ringOfModel (M.ops T) (M.isModel T)
    let _ := ringOfModel (M.ops T') (M.isModel T')
    have e₁ : ringOps (T ⟶ X) = M.ops T := ringOps_ringOfModel _ (M.isModel T)
    have e₂ : ringOps (T' ⟶ X) = M.ops T' := ringOps_ringOfModel _ (M.isModel T')
    obtain ⟨φ, hφ⟩ := (isOpsHom_ringOps_iff (fun x : T ⟶ X => g ≫ x)).1 (by
      rw [e₁, e₂]
      exact M.comp g)
    exact ⟨φ, congrFun hφ⟩

variable (F : C ⥤ D) [PreservesFiniteProducts F]

/-- _lTf_L0yvrU-135 (0:02:15) [prop] A functor commuting with finite products carries ring objects
to ring objects. -/
@[buffalo "_lTf_L0yvrU-135"]
def RingObject.map {X : C} (R : RingObject X) : RingObject (F.obj X) :=
  ringObjectOfStructure (R.toStructure.map F)

theorem RingObject.exists_ringHom_map {X : C} (R : RingObject X) (T : C) :
    letI := R.ring T
    letI := (R.map F).ring (F.obj T)
    ∃ φ : (T ⟶ X) →+* (F.obj T ⟶ F.obj X), ∀ x, φ x = F.map x := by
  let _ := R.ring T
  let _ := (R.map F).ring (F.obj T)
  have e : ringOps (F.obj T ⟶ F.obj X) = (R.toStructure.map F).ops (F.obj T) :=
    ringOps_ringOfModel _ ((R.toStructure.map F).isModel _)
  obtain ⟨φ, hφ⟩ := (isOpsHom_ringOps_iff (fun x : T ⟶ X => F.map x)).1 (by
    rw [e]
    exact isOpsHom_mapOps F R.toStructure T)
  exact ⟨φ, congrFun hφ⟩

end RingTransport

end Buffalo.Groupes.Part01
