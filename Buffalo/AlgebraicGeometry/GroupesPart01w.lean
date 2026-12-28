/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.GroupesPart01v
public import Mathlib.Algebra.Module.MinimalAxioms
public import Mathlib.Basic.Finite.Sum
import Grothendieck.Attr

/-!
# Buffalo, algebraic groups, Part 01 (w): transport of modules and of group actions

Entry `_lTf_L0yvrU-135` of `docs/buffalo-groupes/index.tex`.

The modules over a ring and the actions of a group on a set are algebraic structures with two sorts
in the sense of `GroupesPart01v`: the scalars, or the elements of the group, and the elements on
which they act. We write their theories, `moduleTheory` and `actionTheory`, show that the models on
sets are the modules and the group actions, and deduce that a functor commuting with finite products
carries a module over a ring object, or an action of a group object, to one in the other category.

## Main results

* `ModuleObject.map`, `ModuleObject.exists_hom_map`: the case of the modules.
* `ActionObject.map`, `ActionObject.map_smul`: the case of the group actions.

## References

* the Buffalo lectures on algebraic groups (1973), video `_lTf_L0yvrU`
-/

@[expose] public noncomputable section

open CategoryTheory Limits

namespace Buffalo.Groupes.Part01

universe w v u v' u'

/-! ## Modules and actions: the axioms -/

/-- The axioms of the modules, besides those of the ring of scalars. -/
inductive ModuleAx | add (a : GroupAx) | add_comm | one_smul | mul_smul | smul_add | add_smul

/-- The left hand sides. -/
def ModuleAx.lhs {R X : Type*} (e : R) (a m : R → R → R) (z : X) (n : X → X) (b : X → X → X)
    (l : R → X → X) (r r' : R) (x y t : X) : ModuleAx → X
  | .add i => i.lhs z n b x y t
  | .add_comm => b x y
  | .one_smul => l e x
  | .mul_smul => l (m r r') x
  | .smul_add => l r (b x y)
  | .add_smul => l (a r r') x

/-- The right hand sides. -/
def ModuleAx.rhs {R X : Type*} (z : X) (b : X → X → X) (l : R → X → X) (r r' : R) (x y t : X) :
    ModuleAx → X
  | .add i => i.rhs z b x y t
  | .add_comm => b y x
  | .one_smul => x
  | .mul_smul => l r (l r' x)
  | .smul_add => b (l r x) (l r y)
  | .add_smul => b (l r x) (l r' x)

/-- The axioms of the actions, besides those of the group. -/
inductive ActionAx | one_smul | mul_smul

/-- The left hand sides. -/
def ActionAx.lhs {G X : Type*} (e : G) (m : G → G → G) (l : G → X → X) (g g' : G) (x : X) :
    ActionAx → X
  | .one_smul => l e x
  | .mul_smul => l (m g g') x

/-- The right hand sides. -/
def ActionAx.rhs {G X : Type*} (l : G → X → X) (g g' : G) (x : X) : ActionAx → X
  | .one_smul => x
  | .mul_smul => l g (l g' x)

section Map

variable {X Y : Type*} (f : X → Y) {e : X} {a m : X → X → X} {e' : Y}
  {a' m' : Y → Y → Y} (he : f e = e') (ha : ∀ x y, f (a x y) = a' (f x) (f y))
  (hm : ∀ x y, f (m x y) = m' (f x) (f y))

variable {V W : Type*} (g : V → W) {zv : V} {nv : V → V} {b : V → V → V} {l : X → V → V} {zw : W}
  {nw : W → W} {b' : W → W → W} {l' : Y → W → W} (hzv : g zv = zw) (hnv : ∀ x, g (nv x) = nw (g x))
  (hb : ∀ x y, g (b x y) = b' (g x) (g y)) (hl : ∀ r x, g (l r x) = l' (f r) (g x))

include he ha hm hzv hnv hb hl in
theorem ModuleAx.map_lhs (i : ModuleAx) (r r' : X) (x y t : V) :
    g (i.lhs e a m zv nv b l r r' x y t) =
      i.lhs e' a' m' zw nw b' l' (f r) (f r') (g x) (g y) (g t) := by
  cases i <;> simp [ModuleAx.lhs, he, ha, hm, hb, hl, GroupAx.map_lhs g hzv hnv hb]

include hzv hb hl in
theorem ModuleAx.map_rhs (i : ModuleAx) (r r' : X) (x y t : V) :
    g (i.rhs zv b l r r' x y t) = i.rhs zw b' l' (f r) (f r') (g x) (g y) (g t) := by
  cases i <;> simp [ModuleAx.rhs, hb, hl, GroupAx.map_rhs g hzv hb]

include he hm hl in
theorem ActionAx.map_lhs (i : ActionAx) (r r' : X) (x : V) :
    g (i.lhs e m l r r' x) = i.lhs e' m' l' (f r) (f r') (g x) := by
  cases i <;> simp [ActionAx.lhs, he, hm, hl]

include hl in
theorem ActionAx.map_rhs (i : ActionAx) (r r' : X) (x : V) :
    g (i.rhs l r r' x) = i.rhs l' (f r) (f r') (g x) := by
  cases i <;> simp [ActionAx.rhs, hl]

end Map

/-! ## Modules -/

/-- The two sorts: the operators (scalars, elements of the group) and the set on which they act. -/
inductive TwoSort | scalar | carrier

/-- The operations of a module over a ring. -/
inductive ModuleOp | ring (o : RingOp) | zero | neg | add | smul

/-- The arguments. -/
def ModuleOp.Arg : ModuleOp → Type
  | .ring o => o.Arg
  | .zero => Empty
  | .neg => Unit
  | .add | .smul => Bool

instance (o : ModuleOp) : Finite o.Arg := by
  cases o <;> (dsimp only [ModuleOp.Arg]; infer_instance)

/-- The sorts of the arguments: the first argument of the external operation is a scalar. -/
def ModuleOp.dom : ∀ o : ModuleOp, o.Arg → TwoSort
  | .ring _, _ => .scalar
  | .zero, _ => .carrier
  | .neg, _ => .carrier
  | .add, _ => .carrier
  | .smul, b => bif b then .carrier else .scalar

/-- The sort of the value. -/
def ModuleOp.cod : ModuleOp → TwoSort
  | .ring _ => .scalar
  | .zero | .neg | .add | .smul => .carrier

/-- The signature of the modules. -/
abbrev moduleSig : Signature TwoSort where
  Op := ModuleOp
  Arg := ModuleOp.Arg
  finite _ := inferInstance
  dom := ModuleOp.dom
  cod := ModuleOp.cod

section ModuleTerms

variable {X : TwoSort → Type*} (m : ∀ o : ModuleOp, (∀ i, X (o.dom i)) → X o.cod)

/-- The operations of the ring of scalars. -/
abbrev mRing (o : RingOp) (x : o.Arg → X .scalar) : X .scalar := m (.ring o) x
/-- The zero of the module. -/
abbrev mZero : X .carrier := m .zero nofun
/-- The opposite. -/
abbrev mNeg (x : X .carrier) : X .carrier := m .neg fun _ => x
/-- The sum. -/
abbrev mAdd (x y : X .carrier) : X .carrier := m .add (two x y)
/-- The external operation. -/
abbrev mSmul (r : X .scalar) (x : X .carrier) : X .carrier :=
  m .smul fun b => match b with
    | false => r
    | true => x

/-- The left hand sides of the axioms of the modules. -/
abbrev mLhs (i : ModuleAx) (r r' : X .scalar) (x y t : X .carrier) : X .carrier :=
  i.lhs (rOne (mRing m)) (rAdd (mRing m)) (rMul (mRing m)) (mZero m) (mNeg m) (mAdd m) (mSmul m)
    r r' x y t

/-- The right hand sides. -/
abbrev mRhs (i : ModuleAx) (r r' : X .scalar) (x y t : X .carrier) : X .carrier :=
  i.rhs (mZero m) (mAdd m) (mSmul m) r r' x y t

variable {m} {Y : TwoSort → Type*} {m' : ∀ o : ModuleOp, (∀ i, Y (o.dom i)) → Y o.cod}
  {f : ∀ s, X s → Y s}

theorem map_mSmul (hf : ∀ o x, f _ (m o x) = m' o fun i => f _ (x i)) (r : X .scalar)
    (x : X .carrier) : f _ (mSmul m r x) = mSmul m' (f _ r) (f _ x) :=
  (hf .smul _).trans (congrArg (m' .smul) (funext fun b => by cases b <;> rfl))

theorem map_mLhs (hf : ∀ o x, f _ (m o x) = m' o fun i => f _ (x i)) (i : ModuleAx)
    (r r' : X .scalar) (x y t : X .carrier) :
    f _ (mLhs m i r r' x y t) = mLhs m' i (f _ r) (f _ r') (f _ x) (f _ y) (f _ t) := by
  refine ModuleAx.map_lhs (f .scalar) ?_ ?_ ?_ (f .carrier) ?_ ?_ ?_ ?_ i r r' x y t
  · exact (hf (.ring .one) _).trans (congrArg (m' (.ring .one)) (funext nofun))
  · exact fun x y => (hf (.ring .add) _).trans
      (congrArg (m' (.ring .add)) (comp_two (f .scalar) x y))
  · exact fun x y => (hf (.ring .mul) _).trans
      (congrArg (m' (.ring .mul)) (comp_two (f .scalar) x y))
  · exact (hf .zero _).trans (congrArg (m' .zero) (funext nofun))
  · exact fun x => hf .neg _
  · exact fun x y => (hf .add _).trans (congrArg (m' .add) (comp_two (f .carrier) x y))
  · exact map_mSmul hf

theorem map_mRhs (hf : ∀ o x, f _ (m o x) = m' o fun i => f _ (x i)) (i : ModuleAx)
    (r r' : X .scalar) (x y t : X .carrier) :
    f _ (mRhs m i r r' x y t) = mRhs m' i (f _ r) (f _ r') (f _ x) (f _ y) (f _ t) := by
  refine ModuleAx.map_rhs (f .scalar) (f .carrier) ?_ ?_ ?_ i r r' x y t
  · exact (hf .zero _).trans (congrArg (m' .zero) (funext nofun))
  · exact fun x y => (hf .add _).trans (congrArg (m' .add) (comp_two (f .carrier) x y))
  · exact map_mSmul hf

end ModuleTerms

/-- The sorts of the variables: two scalars and three elements of the module; the axioms of the ring
use three scalars. -/
abbrev twoCtx : Fin 3 ⊕ Fin 3 → TwoSort := Sum.elim (fun _ => .scalar) fun _ => .carrier

/-- The variables which are scalars. -/
abbrev sVar (Sg : Signature TwoSort) (j : Fin 3) : Term Sg twoCtx .scalar := .var (Sum.inl j)

/-- The variables which are elements of the module. -/
abbrev cVar (Sg : Signature TwoSort) (j : Fin 3) : Term Sg twoCtx .carrier := .var (Sum.inr j)

/-- The operations on the terms. -/
abbrev moduleTermOps (o : ModuleOp) (t : ∀ i, Term moduleSig twoCtx (o.dom i)) :
    Term moduleSig twoCtx o.cod := Term.app (Sg := moduleSig) o t

/-- The theory of the modules over a ring. -/
def moduleTheory : Theory TwoSort where
  toSignature := moduleSig
  Ax := RingAx ⊕ ModuleAx
  Var _ := Fin 3 ⊕ Fin 3
  finiteVar _ := inferInstance
  ctx _ := twoCtx
  sort := Sum.elim (fun _ => .scalar) fun _ => .carrier
  lhs
    | .inl i => i.lhs (rZero (mRing moduleTermOps)) (rOne (mRing moduleTermOps))
        (rNeg (mRing moduleTermOps)) (rAdd (mRing moduleTermOps)) (rMul (mRing moduleTermOps))
        (sVar _ 0) (sVar _ 1) (sVar _ 2)
    | .inr i => mLhs moduleTermOps i (sVar _ 0) (sVar _ 1)
        (cVar _ 0) (cVar _ 1) (cVar _ 2)
  rhs
    | .inl i => i.rhs (rZero (mRing moduleTermOps)) (rAdd (mRing moduleTermOps))
        (rMul (mRing moduleTermOps)) (sVar _ 0) (sVar _ 1) (sVar _ 2)
    | .inr i => mRhs moduleTermOps i (sVar _ 0) (sVar _ 1)
        (cVar _ 0) (cVar _ 1) (cVar _ 2)

section ModuleModel

variable {X : TwoSort → Type w}

theorem isModel_moduleTheory_iff (m : ∀ o : ModuleOp, (∀ i, X (o.dom i)) → X o.cod) :
    IsModel moduleTheory m ↔ IsModel ringTheory (X := fun _ => X .scalar) (mRing m) ∧
      ∀ (i : ModuleAx) (r r' : X .scalar) (x y t : X .carrier),
        mLhs m i r r' x y t = mRhs m i r r' x y t := by
  rw [isModel_ringTheory_iff]
  have hf : ∀ ρ o t, Term.eval (Sg := moduleSig) (Γ := twoCtx) m ρ (moduleTermOps o t) =
    m o fun i => Term.eval (Sg := moduleSig) m ρ (t i) := fun _ _ _ => rfl
  have h₁ : ∀ (i : RingAx) (ρ : ∀ j, X (twoCtx j)), (moduleTheory.lhs (.inl i)).eval m ρ =
      i.lhs (rZero (mRing m)) (rOne (mRing m)) (rNeg (mRing m)) (rAdd (mRing m)) (rMul (mRing m))
        (ρ (.inl 0)) (ρ (.inl 1)) (ρ (.inl 2)) := fun i ρ =>
    map_ringLhs (f := Term.eval (s := .scalar) (Sg := moduleSig) m ρ)
      (fun o x => hf ρ (.ring o) x) i _ _ _
  have h₂ : ∀ (i : RingAx) (ρ : ∀ j, X (twoCtx j)), (moduleTheory.rhs (.inl i)).eval m ρ =
      i.rhs (rZero (mRing m)) (rAdd (mRing m)) (rMul (mRing m))
        (ρ (.inl 0)) (ρ (.inl 1)) (ρ (.inl 2)) := fun i ρ =>
    map_ringRhs (f := Term.eval (s := .scalar) (Sg := moduleSig) m ρ)
      (fun o x => hf ρ (.ring o) x) i _ _ _
  have h₃ : ∀ (i : ModuleAx) (ρ : ∀ j, X (twoCtx j)), (moduleTheory.lhs (.inr i)).eval m ρ =
      mLhs m i (ρ (.inl 0)) (ρ (.inl 1)) (ρ (.inr 0)) (ρ (.inr 1)) (ρ (.inr 2)) := fun i ρ =>
    map_mLhs (X := Term moduleSig twoCtx) (m := moduleTermOps) (m' := m)
      (f := fun _ => Term.eval (Sg := moduleSig) m ρ) (hf ρ) i _ _ _ _ _
  have h₄ : ∀ (i : ModuleAx) (ρ : ∀ j, X (twoCtx j)), (moduleTheory.rhs (.inr i)).eval m ρ =
      mRhs m i (ρ (.inl 0)) (ρ (.inl 1)) (ρ (.inr 0)) (ρ (.inr 1)) (ρ (.inr 2)) := fun i ρ =>
    map_mRhs (X := Term moduleSig twoCtx) (m := moduleTermOps) (m' := m)
      (f := fun _ => Term.eval (Sg := moduleSig) m ρ) (hf ρ) i _ _ _ _ _
  constructor
  · intro h
    constructor
    · intro i x y t
      let ρ : ∀ j, X (twoCtx j) := fun j => match j with
        | .inl 0 => x
        | .inl 1 => y
        | .inl 2 => t
        | .inr _ => mZero m
      exact ((h₁ i ρ).symm.trans (h (.inl i) ρ)).trans (h₂ i ρ)
    · intro i r r' x y t
      let ρ : ∀ j, X (twoCtx j) := fun j => match j with
        | .inl 0 => r
        | .inl _ => r'
        | .inr 0 => x
        | .inr 1 => y
        | .inr 2 => t
      exact ((h₃ i ρ).symm.trans (h (.inr i) ρ)).trans (h₄ i ρ)
  · rintro ⟨h, h'⟩ (i | i) ρ
    · exact ((h₁ i ρ).trans (h i _ _ _)).trans (h₂ i ρ).symm
    · exact ((h₃ i ρ).trans (h' i _ _ _ _ _)).trans (h₄ i ρ).symm

variable (X) in
/-- The operations of a module. -/
def moduleOps [Ring (X .scalar)] [AddCommGroup (X .carrier)] [Module (X .scalar) (X .carrier)] :
    ∀ o : ModuleOp, (∀ i, X (o.dom i)) → X o.cod
  | .ring o, x => ringOps (X .scalar) o x
  | .zero, _ => (0 : X .carrier)
  | .neg, x => let y : X .carrier := x (); -y
  | .add, x => let y : X .carrier := x false; let z : X .carrier := x true; y + z
  | .smul, x => let r : X .scalar := x false; let y : X .carrier := x true; r • y

theorem isModel_moduleOps [Ring (X .scalar)] [AddCommGroup (X .carrier)]
    [Module (X .scalar) (X .carrier)] : IsModel moduleTheory (moduleOps X) := by
  refine (isModel_moduleTheory_iff _).2 ⟨isModel_ringOps, ?_⟩
  intro i r r' x y t
  rcases i with (_ | _ | _) | _ | _ | _ | _ | _
  · exact add_assoc x y t
  · exact zero_add x
  · exact neg_add_cancel x
  · exact add_comm x y
  · exact one_smul _ x
  · exact mul_smul r r' x
  · exact smul_add r x y
  · exact add_smul r r' x

/-- The additive group of the module given by a model. -/
abbrev addCommGroupOfModel (m : ∀ o : ModuleOp, (∀ i, X (o.dom i)) → X o.cod)
    (h : IsModel moduleTheory m) : AddCommGroup (X .carrier) :=
  have h' := ((isModel_moduleTheory_iff m).1 h).2
  let r := rOne (mRing m)
  letI : Zero (X .carrier) := ⟨mZero m⟩
  letI : Neg (X .carrier) := ⟨mNeg m⟩
  letI : Add (X .carrier) := ⟨mAdd m⟩
  { AddGroup.ofLeftAxioms (G := X .carrier) (fun x y t => h' (.add .assoc) r r x y t)
      (fun x => h' (.add .one_mul) r r x x x) (fun x => h' (.add .inv_mul) r r x x x) with
    add_comm := fun x y => h' .add_comm r r x y x }

/-- The ring of scalars of the module given by a model. -/
abbrev scalarOfModel (m : ∀ o : ModuleOp, (∀ i, X (o.dom i)) → X o.cod)
    (h : IsModel moduleTheory m) : Ring (X .scalar) :=
  ringOfModel (mRing m) ((isModel_moduleTheory_iff m).1 h).1

/-- The module given by a model. -/
abbrev moduleOfModel (m : ∀ o : ModuleOp, (∀ i, X (o.dom i)) → X o.cod)
    (h : IsModel moduleTheory m) :
    letI := scalarOfModel m h
    letI := addCommGroupOfModel m h
    Module (X .scalar) (X .carrier) :=
  have h' := ((isModel_moduleTheory_iff m).1 h).2
  letI := scalarOfModel m h
  letI := addCommGroupOfModel m h
  letI : SMul (X .scalar) (X .carrier) := ⟨mSmul m⟩
  Module.ofMinimalAxioms (fun r x y => h' .smul_add r r x y x)
    (fun r r' x => h' .add_smul r r' x x x) (fun r r' x => h' .mul_smul r r' x x x)
    (fun x => h' .one_smul (rOne (mRing m)) (rOne (mRing m)) x x x)

theorem moduleOps_moduleOfModel (m : ∀ o : ModuleOp, (∀ i, X (o.dom i)) → X o.cod)
    (h : IsModel moduleTheory m) :
    letI := scalarOfModel m h
    letI := addCommGroupOfModel m h
    letI := moduleOfModel m h
    moduleOps X = m := by
  funext o x
  rcases o with o | _ | _ | _ | _
  · exact congrFun (congrFun (ringOps_ringOfModel _ ((isModel_moduleTheory_iff m).1 h).1) o) x
  · exact congrArg (m .zero) (funext nofun)
  · rfl
  · exact congrArg (m .add) (funext fun b => by cases b <;> rfl)
  · exact congrArg (m .smul) (funext fun b => by cases b <;> rfl)

/-- The maps commuting with the operations are the semilinear maps. -/
theorem isOpsHom_moduleOps_iff {Y : TwoSort → Type*} [Ring (X .scalar)] [AddCommGroup (X .carrier)]
    [Module (X .scalar) (X .carrier)] [Ring (Y .scalar)] [AddCommGroup (Y .carrier)]
    [Module (Y .scalar) (Y .carrier)] (f : ∀ s, X s → Y s) :
    (∀ o x, f _ (moduleOps X o x) = moduleOps Y o fun i => f _ (x i)) ↔
      ∃ (φ : X .scalar →+* Y .scalar) (ψ : X .carrier →+ Y .carrier),
        (∀ r x, ψ (r • x) = φ r • ψ x) ∧ ⇑φ = f .scalar ∧ ⇑ψ = f .carrier := by
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := (isOpsHom_ringOps_iff (f .scalar)).1 fun o x => h (.ring o) x
    refine ⟨φ, { toFun := f .carrier
                 map_zero' := h .zero nofun
                 map_add' := fun x y => h .add (two x y) }, fun r x => ?_, hφ, rfl⟩
    rw [hφ]
    exact h .smul fun b => match b with
      | false => r
      | true => x
  · rintro ⟨φ, ψ, h, hφ, hψ⟩ o x
    rcases o with o | _ | _ | _ | _
    · exact (isOpsHom_ringOps_iff (f .scalar)).2 ⟨φ, hφ⟩ o x
    · exact (congrFun hψ 0).symm.trans ψ.map_zero
    · have h₁ : ∀ y, f .carrier (-y) = -f .carrier y := by
        rw [← hψ]
        exact ψ.map_neg
      exact h₁ _
    · have h₁ : ∀ y z, f .carrier (y + z) = f .carrier y + f .carrier z := by
        rw [← hψ]
        exact ψ.map_add
      exact h₁ _ _
    · have h₁ : ∀ r y, f .carrier (r • y) = f .scalar r • f .carrier y := by
        rw [← hψ, ← hφ]
        exact h
      exact h₁ _ _

end ModuleModel

section ModuleTransport

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] [HasFiniteProducts C]
  [HasFiniteProducts D]

/-- The structure of a module `X .carrier` over a ring `X .scalar`, for two objects of a category,
as a module structure on `Hom(T, X .carrier)` over the ring `Hom(T, X .scalar)`, functorial in
`T`. -/
structure ModuleObject (X : TwoSort → C) where
  /-- the ring of scalars -/
  ring : ∀ T : C, Ring (T ⟶ X .scalar)
  /-- the additive group -/
  addCommGroup : ∀ T : C, AddCommGroup (T ⟶ X .carrier)
  /-- the module -/
  module : ∀ T : C, Module (T ⟶ X .scalar) (T ⟶ X .carrier)
  comp : ∀ {T T' : C} (g : T' ⟶ T), ∃ (φ : (T ⟶ X .scalar) →+* (T' ⟶ X .scalar))
    (ψ : (T ⟶ X .carrier) →+ (T' ⟶ X .carrier)), (∀ r x, ψ (r • x) = φ r • ψ x) ∧
      (∀ r, φ r = g ≫ r) ∧ ∀ x, ψ x = g ≫ x

/-- The structure defined by a module. -/
def ModuleObject.toStructure {X : TwoSort → C} (M : ModuleObject X) : Structure moduleTheory X where
  ops T :=
    letI := M.ring T
    letI := M.addCommGroup T
    letI := M.module T
    moduleOps fun s => T ⟶ X s
  comp {T T'} g := by
    let _ := M.ring T
    let _ := M.addCommGroup T
    let _ := M.module T
    let _ := M.ring T'
    let _ := M.addCommGroup T'
    let _ := M.module T'
    obtain ⟨φ, ψ, h, hφ, hψ⟩ := M.comp g
    exact (isOpsHom_moduleOps_iff (X := fun s => T ⟶ X s) (Y := fun s => T' ⟶ X s)
      (fun _ x => g ≫ x)).2 ⟨φ, ψ, h, funext hφ, funext hψ⟩
  isModel T :=
    letI := M.ring T
    letI := M.addCommGroup T
    letI := M.module T
    isModel_moduleOps

/-- The module defined by a structure. -/
def moduleObjectOfStructure {X : TwoSort → C} (M : Structure moduleTheory X) : ModuleObject X where
  ring T := scalarOfModel (X := fun s => T ⟶ X s) (M.ops T) (M.isModel T)
  addCommGroup T := addCommGroupOfModel (X := fun s => T ⟶ X s) (M.ops T) (M.isModel T)
  module T := moduleOfModel (X := fun s => T ⟶ X s) (M.ops T) (M.isModel T)
  comp {T T'} g := by
    let _ := scalarOfModel (X := fun s => T ⟶ X s) (M.ops T) (M.isModel T)
    let _ := addCommGroupOfModel (X := fun s => T ⟶ X s) (M.ops T) (M.isModel T)
    let _ := moduleOfModel (X := fun s => T ⟶ X s) (M.ops T) (M.isModel T)
    let _ := scalarOfModel (X := fun s => T' ⟶ X s) (M.ops T') (M.isModel T')
    let _ := addCommGroupOfModel (X := fun s => T' ⟶ X s) (M.ops T') (M.isModel T')
    let _ := moduleOfModel (X := fun s => T' ⟶ X s) (M.ops T') (M.isModel T')
    have e₁ : moduleOps (fun s => T ⟶ X s) = M.ops T := moduleOps_moduleOfModel _ (M.isModel T)
    have e₂ : moduleOps (fun s => T' ⟶ X s) = M.ops T' := moduleOps_moduleOfModel _ (M.isModel T')
    obtain ⟨φ, ψ, h, hφ, hψ⟩ := (isOpsHom_moduleOps_iff (X := fun s => T ⟶ X s)
      (Y := fun s => T' ⟶ X s) (fun _ x => g ≫ x)).1 (by
        rw [e₁, e₂]
        exact M.comp g)
    exact ⟨φ, ψ, h, congrFun hφ, congrFun hψ⟩

variable (F : C ⥤ D) [PreservesFiniteProducts F]

/-- _lTf_L0yvrU-135 (0:02:15) [prop] A functor commuting with finite products carries modules over a
ring object to modules over a ring object. -/
@[buffalo "_lTf_L0yvrU-135"]
def ModuleObject.map {X : TwoSort → C} (M : ModuleObject X) : ModuleObject fun s => F.obj (X s) :=
  moduleObjectOfStructure (M.toStructure.map F)

theorem ModuleObject.exists_hom_map {X : TwoSort → C} (M : ModuleObject X) (T : C) :
    letI := M.ring T
    letI := M.addCommGroup T
    letI := M.module T
    letI := (M.map F).ring (F.obj T)
    letI := (M.map F).addCommGroup (F.obj T)
    letI := (M.map F).module (F.obj T)
    ∃ (φ : (T ⟶ X .scalar) →+* (F.obj T ⟶ F.obj (X .scalar)))
      (ψ : (T ⟶ X .carrier) →+ (F.obj T ⟶ F.obj (X .carrier))),
        (∀ r x, ψ (r • x) = φ r • ψ x) ∧ (∀ r, φ r = F.map r) ∧ ∀ x, ψ x = F.map x := by
  let _ := M.ring T
  let _ := M.addCommGroup T
  let _ := M.module T
  let _ := (M.map F).ring (F.obj T)
  let _ := (M.map F).addCommGroup (F.obj T)
  let _ := (M.map F).module (F.obj T)
  have e : moduleOps (fun s => F.obj T ⟶ F.obj (X s)) = (M.toStructure.map F).ops (F.obj T) :=
    moduleOps_moduleOfModel _ ((M.toStructure.map F).isModel _)
  obtain ⟨φ, ψ, h, hφ, hψ⟩ := (isOpsHom_moduleOps_iff (X := fun s => T ⟶ X s)
    (Y := fun s => F.obj T ⟶ F.obj (X s)) (fun _ x => F.map x)).1 (by
      rw [e]
      exact isOpsHom_mapOps F M.toStructure T)
  exact ⟨φ, ψ, h, congrFun hφ, congrFun hψ⟩

end ModuleTransport

/-! ## Group actions -/

/-- The operations of a group acting on a set. -/
inductive ActionOp | one | inv | mul | smul

/-- The arguments. -/
def ActionOp.Arg : ActionOp → Type
  | .one => Empty
  | .inv => Unit
  | .mul | .smul => Bool

instance (o : ActionOp) : Finite o.Arg := by
  cases o <;> (dsimp only [ActionOp.Arg]; infer_instance)

/-- The sorts of the arguments. -/
def ActionOp.dom : ∀ o : ActionOp, o.Arg → TwoSort
  | .one, _ | .inv, _ | .mul, _ => .scalar
  | .smul, b => bif b then .carrier else .scalar

/-- The sort of the value. -/
def ActionOp.cod : ActionOp → TwoSort
  | .one | .inv | .mul => .scalar
  | .smul => .carrier

/-- The signature of the group actions. -/
abbrev actionSig : Signature TwoSort where
  Op := ActionOp
  Arg := ActionOp.Arg
  finite _ := inferInstance
  dom := ActionOp.dom
  cod := ActionOp.cod

section ActionTerms

variable {X : TwoSort → Type*} (m : ∀ o : ActionOp, (∀ i, X (o.dom i)) → X o.cod)

/-- The neutral element. -/
abbrev aOne : X .scalar := m .one nofun
/-- The inverse. -/
abbrev aInv (x : X .scalar) : X .scalar := m .inv fun _ => x
/-- The product. -/
abbrev aMul (x y : X .scalar) : X .scalar := m .mul (two x y)
/-- The action. -/
abbrev aSmul (r : X .scalar) (x : X .carrier) : X .carrier :=
  m .smul fun b => match b with
    | false => r
    | true => x

variable {m} {Y : TwoSort → Type*} {m' : ∀ o : ActionOp, (∀ i, Y (o.dom i)) → Y o.cod}
  {f : ∀ s, X s → Y s} (hf : ∀ o x, f _ (m o x) = m' o fun i => f _ (x i))

include hf

theorem map_aOne : f _ (aOne m) = aOne m' := (hf .one _).trans (congrArg (m' .one) (funext nofun))

theorem map_aMul (x y : X .scalar) : f _ (aMul m x y) = aMul m' (f _ x) (f _ y) :=
  (hf .mul _).trans (congrArg (m' .mul) (comp_two (f .scalar) x y))

theorem map_aSmul (r : X .scalar) (x : X .carrier) :
    f _ (aSmul m r x) = aSmul m' (f _ r) (f _ x) :=
  (hf .smul _).trans (congrArg (m' .smul) (funext fun b => by cases b <;> rfl))

theorem map_groupLhs (i : GroupAx) (x y t : X .scalar) :
    f _ (i.lhs (aOne m) (aInv m) (aMul m) x y t) =
      i.lhs (aOne m') (aInv m') (aMul m') (f _ x) (f _ y) (f _ t) :=
  GroupAx.map_lhs (f .scalar) (map_aOne hf) (n := aInv m) (n' := aInv m') (fun _ => hf .inv _)
    (map_aMul hf) i x y t

theorem map_groupRhs (i : GroupAx) (x y t : X .scalar) :
    f _ (i.rhs (aOne m) (aMul m) x y t) = i.rhs (aOne m') (aMul m') (f _ x) (f _ y) (f _ t) :=
  GroupAx.map_rhs (f .scalar) (map_aOne hf) (map_aMul hf) i x y t

theorem map_actionLhs (i : ActionAx) (r r' : X .scalar) (x : X .carrier) :
    f _ (i.lhs (aOne m) (aMul m) (aSmul m) r r' x) =
      i.lhs (aOne m') (aMul m') (aSmul m') (f _ r) (f _ r') (f _ x) :=
  ActionAx.map_lhs (f .scalar) (map_aOne hf) (map_aMul hf) (f .carrier) (map_aSmul hf) i r r' x

theorem map_actionRhs (i : ActionAx) (r r' : X .scalar) (x : X .carrier) :
    f _ (i.rhs (aSmul m) r r' x) = i.rhs (aSmul m') (f _ r) (f _ r') (f _ x) :=
  ActionAx.map_rhs (f .scalar) (f .carrier) (map_aSmul hf) i r r' x

end ActionTerms

/-- The operations on the terms. -/
abbrev actionTermOps {I : Type} (Γ : I → TwoSort) (o : ActionOp)
    (t : ∀ i, Term actionSig Γ (o.dom i)) : Term actionSig Γ o.cod := Term.app (Sg := actionSig) o t

/-- The sorts of the variables of the axioms of an action: two elements of the group and an element
of the set. -/
def actionCtx : Fin 3 → TwoSort
  | 0 | 1 => .scalar
  | 2 => .carrier

/-- A variable which is an element of the group, for the axioms of the groups. -/
abbrev gVar (j : Fin 3) : Term actionSig (fun _ : Fin 3 => TwoSort.scalar) .scalar :=
  .var (Sg := actionSig) (Γ := fun _ : Fin 3 => TwoSort.scalar) j

/-- The theory of the group actions. -/
def actionTheory : Theory TwoSort where
  toSignature := actionSig
  Ax := GroupAx ⊕ ActionAx
  Var _ := Fin 3
  finiteVar _ := inferInstance
  ctx := Sum.elim (fun _ _ => .scalar) fun _ => actionCtx
  sort := Sum.elim (fun _ => .scalar) fun _ => .carrier
  lhs
    | .inl i => i.lhs (aOne (actionTermOps _)) (aInv (actionTermOps _)) (aMul (actionTermOps _))
        (gVar 0) (gVar 1) (gVar 2)
    | .inr i => i.lhs (aOne (actionTermOps actionCtx)) (aMul (actionTermOps _))
        (aSmul (actionTermOps _)) (.var (Γ := actionCtx) 0) (.var (Γ := actionCtx) 1)
        (.var (Γ := actionCtx) 2)
  rhs
    | .inl i => i.rhs (aOne (actionTermOps _)) (aMul (actionTermOps _)) (gVar 0) (gVar 1) (gVar 2)
    | .inr i => i.rhs (aSmul (actionTermOps _)) (.var (Γ := actionCtx) 0) (.var (Γ := actionCtx) 1)
        (.var (Γ := actionCtx) 2)

section ActionModel

variable {X : TwoSort → Type w}

theorem isModel_actionTheory_iff (m : ∀ o : ActionOp, (∀ i, X (o.dom i)) → X o.cod) :
    IsModel actionTheory m ↔
      (∀ (i : GroupAx) (x y t : X .scalar),
        i.lhs (aOne m) (aInv m) (aMul m) x y t = i.rhs (aOne m) (aMul m) x y t) ∧
      ∀ (i : ActionAx) (r r' : X .scalar) (x : X .carrier),
        i.lhs (aOne m) (aMul m) (aSmul m) r r' x = i.rhs (aSmul m) r r' x := by
  have hf : ∀ {I : Type} {Γ : I → TwoSort} (ρ : ∀ i, X (Γ i)) o t,
      Term.eval (Sg := actionSig) (Γ := Γ) m ρ (actionTermOps Γ o t) =
        m o fun i => Term.eval (Sg := actionSig) m ρ (t i) := fun _ _ _ => rfl
  have h₁ : ∀ (i : GroupAx) (ρ : Fin 3 → X .scalar), (actionTheory.lhs (.inl i)).eval m ρ =
      i.lhs (aOne m) (aInv m) (aMul m) (ρ 0) (ρ 1) (ρ 2) := fun i ρ =>
    map_groupLhs (X := Term actionSig fun _ : Fin 3 => TwoSort.scalar) (m := actionTermOps _)
      (m' := m) (f := fun _ => Term.eval (Sg := actionSig) m ρ) (hf ρ) i _ _ _
  have h₂ : ∀ (i : GroupAx) (ρ : Fin 3 → X .scalar), (actionTheory.rhs (.inl i)).eval m ρ =
      i.rhs (aOne m) (aMul m) (ρ 0) (ρ 1) (ρ 2) := fun i ρ =>
    map_groupRhs (X := Term actionSig fun _ : Fin 3 => TwoSort.scalar) (m := actionTermOps _)
      (m' := m) (f := fun _ => Term.eval (Sg := actionSig) m ρ) (hf ρ) i _ _ _
  have h₃ : ∀ (i : ActionAx) (ρ : ∀ j, X (actionCtx j)), (actionTheory.lhs (.inr i)).eval m ρ =
      i.lhs (aOne m) (aMul m) (aSmul m) (ρ 0) (ρ 1) (ρ 2) := fun i ρ =>
    map_actionLhs (X := Term actionSig actionCtx) (m := actionTermOps _) (m' := m)
      (f := fun _ => Term.eval (Sg := actionSig) m ρ) (hf ρ) i _ _ _
  have h₄ : ∀ (i : ActionAx) (ρ : ∀ j, X (actionCtx j)), (actionTheory.rhs (.inr i)).eval m ρ =
      i.rhs (aSmul m) (ρ 0) (ρ 1) (ρ 2) := fun i ρ =>
    map_actionRhs (X := Term actionSig actionCtx) (m := actionTermOps _) (m' := m)
      (f := fun _ => Term.eval (Sg := actionSig) m ρ) (hf ρ) i _ _ _
  constructor
  · intro h
    constructor
    · intro i x y t
      exact ((h₁ i ![x, y, t]).symm.trans (h (.inl i) ![x, y, t])).trans (h₂ i ![x, y, t])
    · intro i r r' x
      let ρ : ∀ j, X (actionCtx j) := fun j => match j with
        | 0 => r
        | 1 => r'
        | 2 => x
      exact ((h₃ i ρ).symm.trans (h (.inr i) ρ)).trans (h₄ i ρ)
  · rintro ⟨h, h'⟩ (i | i) ρ
    · exact ((h₁ i ρ).trans (h i _ _ _)).trans (h₂ i ρ).symm
    · exact ((h₃ i ρ).trans (h' i _ _ _)).trans (h₄ i ρ).symm

variable (X) in
/-- The operations of a group and of its action. -/
def actionOps [Group (X .scalar)] [MulAction (X .scalar) (X .carrier)] :
    ∀ o : ActionOp, (∀ i, X (o.dom i)) → X o.cod
  | .one, _ => (1 : X .scalar)
  | .inv, x => let y : X .scalar := x (); let z : X .scalar := y⁻¹; z
  | .mul, x => let y : X .scalar := x false; let z : X .scalar := x true; y * z
  | .smul, x => let r : X .scalar := x false; let y : X .carrier := x true; r • y

theorem isModel_actionOps [Group (X .scalar)] [MulAction (X .scalar) (X .carrier)] :
    IsModel actionTheory (actionOps X) := by
  refine (isModel_actionTheory_iff _).2 ⟨fun i x y t => ?_, fun i r r' x => ?_⟩
  · rcases i with _ | _ | _
    · exact mul_assoc x y t
    · exact one_mul x
    · exact inv_mul_cancel x
  · rcases i with _ | _
    · exact one_smul _ x
    · exact mul_smul r r' x

/-- The group given by a model. -/
abbrev groupOfModel (m : ∀ o : ActionOp, (∀ i, X (o.dom i)) → X o.cod)
    (h : IsModel actionTheory m) : Group (X .scalar) :=
  have h' := ((isModel_actionTheory_iff m).1 h).1
  letI : One (X .scalar) := ⟨aOne m⟩
  letI : Inv (X .scalar) := ⟨aInv m⟩
  letI : Mul (X .scalar) := ⟨aMul m⟩
  Group.ofLeftAxioms (h' .assoc) (fun x => h' .one_mul x x x) (fun x => h' .inv_mul x x x)

/-- The action given by a model. -/
abbrev actionOfModel (m : ∀ o : ActionOp, (∀ i, X (o.dom i)) → X o.cod)
    (h : IsModel actionTheory m) :
    letI := groupOfModel m h
    MulAction (X .scalar) (X .carrier) :=
  have h' := ((isModel_actionTheory_iff m).1 h).2
  letI := groupOfModel m h
  { smul := aSmul m
    one_smul := fun x => h' .one_smul (aOne m) (aOne m) x
    mul_smul := fun r r' x => h' .mul_smul r r' x }

theorem actionOps_actionOfModel (m : ∀ o : ActionOp, (∀ i, X (o.dom i)) → X o.cod)
    (h : IsModel actionTheory m) :
    letI := groupOfModel m h
    letI := actionOfModel m h
    actionOps X = m := by
  funext o x
  rcases o with _ | _ | _ | _
  · exact congrArg (m .one) (funext nofun)
  · rfl
  · exact congrArg (m .mul) (funext fun b => by cases b <;> rfl)
  · exact congrArg (m .smul) (funext fun b => by cases b <;> rfl)

/-- The maps commuting with the operations are the homomorphisms of groups with an equivariant
map. -/
theorem isOpsHom_actionOps_iff {Y : TwoSort → Type*} [Group (X .scalar)]
    [MulAction (X .scalar) (X .carrier)] [Group (Y .scalar)] [MulAction (Y .scalar) (Y .carrier)]
    (f : ∀ s, X s → Y s) :
    (∀ o x, f _ (actionOps X o x) = actionOps Y o fun i => f _ (x i)) ↔
      (∃ φ : X .scalar →* Y .scalar, ⇑φ = f .scalar) ∧
        ∀ (r : X .scalar) (x : X .carrier), f .carrier (r • x) = f .scalar r • f .carrier x := by
  constructor
  · intro h
    refine ⟨⟨{ toFun := f .scalar
               map_one' := h .one nofun
               map_mul' := fun x y => h .mul (two x y) }, rfl⟩, fun r x => ?_⟩
    exact h .smul fun b => match b with
      | false => r
      | true => x
  · rintro ⟨⟨φ, hφ⟩, h⟩ o x
    rcases o with _ | _ | _ | _
    · exact (congrFun hφ 1).symm.trans φ.map_one
    · have h₁ : ∀ y, f .scalar y⁻¹ = (f .scalar y)⁻¹ := by
        rw [← hφ]
        exact φ.map_inv
      exact h₁ _
    · have h₁ : ∀ y z, f .scalar (y * z) = f .scalar y * f .scalar z := by
        rw [← hφ]
        exact φ.map_mul
      exact h₁ _ _
    · exact h _ _

end ActionModel

section ActionTransport

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] [HasFiniteProducts C]
  [HasFiniteProducts D]

/-- The structure of a group `X .scalar` acting on `X .carrier`, for two objects of a category, as
an action of the group `Hom(T, X .scalar)` on `Hom(T, X .carrier)`, functorial in `T`. -/
structure ActionObject (X : TwoSort → C) where
  /-- the group -/
  group : ∀ T : C, Group (T ⟶ X .scalar)
  /-- the action -/
  action : ∀ T : C, MulAction (T ⟶ X .scalar) (T ⟶ X .carrier)
  comp : ∀ {T T' : C} (g : T' ⟶ T),
    (∃ φ : (T ⟶ X .scalar) →* (T' ⟶ X .scalar), ∀ r, φ r = g ≫ r) ∧
      ∀ (r : T ⟶ X .scalar) (x : T ⟶ X .carrier), g ≫ (r • x) = (g ≫ r) • (g ≫ x)

/-- The structure defined by an action. -/
def ActionObject.toStructure {X : TwoSort → C} (M : ActionObject X) : Structure actionTheory X where
  ops T :=
    letI := M.group T
    letI := M.action T
    actionOps fun s => T ⟶ X s
  comp {T T'} g := by
    let _ := M.group T
    let _ := M.action T
    let _ := M.group T'
    let _ := M.action T'
    obtain ⟨⟨φ, hφ⟩, h⟩ := M.comp g
    exact (isOpsHom_actionOps_iff (X := fun s => T ⟶ X s) (Y := fun s => T' ⟶ X s)
      (fun _ x => g ≫ x)).2 ⟨⟨φ, funext hφ⟩, h⟩
  isModel T :=
    letI := M.group T
    letI := M.action T
    isModel_actionOps

/-- The action defined by a structure. -/
def actionObjectOfStructure {X : TwoSort → C} (M : Structure actionTheory X) : ActionObject X where
  group T := groupOfModel (X := fun s => T ⟶ X s) (M.ops T) (M.isModel T)
  action T := actionOfModel (X := fun s => T ⟶ X s) (M.ops T) (M.isModel T)
  comp {T T'} g := by
    let _ := groupOfModel (X := fun s => T ⟶ X s) (M.ops T) (M.isModel T)
    let _ := actionOfModel (X := fun s => T ⟶ X s) (M.ops T) (M.isModel T)
    let _ := groupOfModel (X := fun s => T' ⟶ X s) (M.ops T') (M.isModel T')
    let _ := actionOfModel (X := fun s => T' ⟶ X s) (M.ops T') (M.isModel T')
    have e₁ : actionOps (fun s => T ⟶ X s) = M.ops T := actionOps_actionOfModel _ (M.isModel T)
    have e₂ : actionOps (fun s => T' ⟶ X s) = M.ops T' := actionOps_actionOfModel _ (M.isModel T')
    obtain ⟨⟨φ, hφ⟩, h⟩ := (isOpsHom_actionOps_iff (X := fun s => T ⟶ X s)
      (Y := fun s => T' ⟶ X s) (fun _ x => g ≫ x)).1 (by
        rw [e₁, e₂]
        exact M.comp g)
    exact ⟨⟨φ, congrFun hφ⟩, h⟩

variable (F : C ⥤ D) [PreservesFiniteProducts F]

/-- _lTf_L0yvrU-135 (0:02:15) [prop] A functor commuting with finite products carries the actions of
a group object on an object to actions of a group object on an object. -/
@[buffalo "_lTf_L0yvrU-135"]
def ActionObject.map {X : TwoSort → C} (M : ActionObject X) : ActionObject fun s => F.obj (X s) :=
  actionObjectOfStructure (M.toStructure.map F)

theorem ActionObject.map_smul {X : TwoSort → C} (M : ActionObject X) (T : C) :
    letI := M.group T
    letI := M.action T
    letI := (M.map F).group (F.obj T)
    letI := (M.map F).action (F.obj T)
    (∃ φ : (T ⟶ X .scalar) →* (F.obj T ⟶ F.obj (X .scalar)), ∀ r, φ r = F.map r) ∧
      ∀ (r : T ⟶ X .scalar) (x : T ⟶ X .carrier), F.map (r • x) = F.map r • F.map x := by
  let _ := M.group T
  let _ := M.action T
  let _ := (M.map F).group (F.obj T)
  let _ := (M.map F).action (F.obj T)
  have e : actionOps (fun s => F.obj T ⟶ F.obj (X s)) = (M.toStructure.map F).ops (F.obj T) :=
    actionOps_actionOfModel _ ((M.toStructure.map F).isModel _)
  obtain ⟨⟨φ, hφ⟩, h⟩ := (isOpsHom_actionOps_iff (X := fun s => T ⟶ X s)
    (Y := fun s => F.obj T ⟶ F.obj (X s)) (fun _ x => F.map x)).1 (by
      rw [e]
      exact isOpsHom_mapOps F M.toStructure T)
  exact ⟨⟨φ, congrFun hφ⟩, h⟩

end ActionTransport

end Buffalo.Groupes.Part01
