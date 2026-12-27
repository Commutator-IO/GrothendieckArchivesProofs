/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.CategoryTheory.Alderliefste2612_01498Elements
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Submonoid.MulAction
public import Mathlib.Computability.Primrec.List
public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# The monoid of the self-maps of an infinite set is a strict test category

I. Carcacía-Campos, *One monoid to realize them all: a master monoid for homotopy types*,
arXiv:2611.32655, version 2, Proposition 5.14 and Corollary 5.15. It bears on the test categories of
*Pursuing Stacks*, § 44.

A monoid `M` is seen as a category with one object, `Body M`, where the composite of `f` followed by
`g` is `g * f`. The proof is the paper's: the criterion used is
`isStrictTestCategory_of_separatingInterval` of `Literature.PursuingStacks.TotallyAspheric`. It is
written for a monoid acting faithfully on a set, with the bijections that the paper uses
(`PairingData`), so that it applies to both statements.

## Main results

* `PairingData.isStrictTestCategory`: the general form, for every basic localizer `W`.
* `isStrictTestCategory_end`: **Proposition 5.14**, for `Function.End X`, `X` infinite.
* `isStrictTestCategory_primrec`: **Corollary 5.15**, for the monoid of the primitive recursive
  functions `ℕ → ℕ`. The bijection `ℕ × ℕ ≃ ℕ` is Mathlib's `Nat.pair`, not that of Cantor.

## What is not checked

* That the opposite monoid is a « master monoid », and the other results of the paper on the spaces
  realised by the actions of a monoid.
-/

@[expose] public section

universe u

namespace Literature.PursuingStacks

open CategoryTheory CategoryTheory.Limits Opposite LeanPool.HomotopyTheoryOfCategories
open Literature.Alderliefste2612_01498

/-- The category with one object whose arrows are the elements of `M`. Mathlib's `SingleObj M` has
its object in `Type`, and a small category has to have its objects in the universe of its arrows. -/
inductive Body (M : Type u) : Type u
  /-- the object -/
  | star

namespace Body

variable {M : Type u} [Monoid M]

instance : SmallCategory (Body M) where
  Hom _ _ := M
  id _ := 1
  comp f g := g * f
  id_comp f := mul_one f
  comp_id f := one_mul f
  assoc f g h := (mul_assoc h g f).symm

end Body

variable {W : MorphismProperty Cat.{u, u}}

/-- A presheaf with a universal element is `W`-aspheric. -/
lemma isAsphericalPresheaf_of_existsUnique (hW : IsBasicLocalizer W) {A : Type u} [SmallCategory A]
    {F : Aᵒᵖ ⥤ Type u} {a : A} (x : F.obj (op a))
    (h : ∀ (b : A) (y : F.obj (op b)), ∃! m : b ⟶ a, F.map m.op x = y) :
    IsAsphericalPresheaf W F := by
  rw [isAsphericalPresheaf_iff (equivInv hW)]
  have : HasTerminal (El F) := (IsTerminal.ofUniqueHom (X := (⟨a, x⟩ : El F))
    (fun y => El.Hom.mk (a := y) (b := ⟨a, x⟩) (h y.pt y.elt).choose (h y.pt y.elt).choose_spec.1)
    fun y m => El.hom_ext ((h y.pt y.elt).choose_spec.2 m.base m.map_elt)).hasTerminal
  exact hW.aspherical_of_hasTerminal _

section Action

variable (M : Type u) [Monoid M]

/-- The map `f` is the action of an element of `M`. -/
def IsRealized {X : Type u} [MulAction M X] (f : X → X) : Prop := ∃ m : M, ∀ x, m • x = f x

/-- The bijections `X × X ≃ X` and `X × {0, 1} ≃ X` of the paper, compatible with the maps that are
given by the elements of `M`. The points `code 0` and `code 1` say which maps to `{0, 1}` are
admitted. -/
structure PairingData (X : Type u) [MulAction M X] where
  /-- the bijection `β` -/
  pair : X × X ≃ X
  /-- the bijection `γ` -/
  tag : X × Bool ≃ X
  /-- the two points -/
  code : Bool → X
  const : ∀ x : X, IsRealized M fun _ : X => x
  pair_mem : ∀ m n : M, IsRealized M fun x : X => pair (m • x, n • x)
  pair_fst : IsRealized M fun x => (pair.symm x).1
  pair_snd : IsRealized M fun x => (pair.symm x).2
  tag_mem : ∀ (m : M) (φ : X → Bool), IsRealized M (fun x => code (φ x)) →
    IsRealized M fun x : X => tag (m • x, φ x)
  tag_fst : IsRealized M fun x => (tag.symm x).1
  tag_snd : IsRealized M fun x => code (tag.symm x).2

end Action

namespace PairingData

variable {M : Type u} [Monoid M] {X : Type u} [MulAction M X]

lemma _root_.Literature.PursuingStacks.IsRealized.comp {f : X → X} (hf : IsRealized M f) (m : M) :
    IsRealized M fun x => f (m • x) := by
  obtain ⟨n, hn⟩ := hf
  exact ⟨n * m, fun x => by rw [mul_smul, hn]⟩

/-- The interval: the maps `X → {0, 1}` that are admitted, with the action by composition. -/
def interval (D : PairingData M X) : SeparatingInterval (Body M) where
  I :=
    { obj := fun _ => { φ : X → Bool // IsRealized M fun x => D.code (φ x) }
      map := fun {_ _} m => ↾fun φ => ⟨fun x => φ.val ((show M from m.unop) • x), φ.property.comp _⟩
      map_id := fun _ => by
        ext φ x
        exact congrArg φ.val (one_smul M x)
      map_comp := fun m n => by
        ext φ x
        exact congrArg φ.val (mul_smul (show M from m.unop) (show M from n.unop) x) }
  e₀ _ := ⟨fun _ => false, D.const _⟩
  e₁ _ := ⟨fun _ => true, D.const _⟩
  map_e₀ _ := rfl
  map_e₁ _ := rfl
  ne _ h := Bool.false_ne_true (congrFun (congrArg Subtype.val h) (D.code false))

variable [FaithfulSMul M X]

/-- **The general form of Proposition 5.14.** If `M` acts faithfully on `X`, contains the constant
maps, and is stable under the bijections `X × X ≃ X` and `X × {0, 1} ≃ X` and the components of
their inverses, the category `Body M` is a strict test category, for every basic localizer. -/
theorem isStrictTestCategory (D : PairingData M X) (hW : IsBasicLocalizer W) :
    IsStrictTestCategory (Body M) W := by
  have hA : IsAspherical W (Body M) := by
    obtain ⟨z, hz⟩ := D.const (D.code false)
    let i : Discrete PUnit.{u + 1} ⥤ Body M := (Functor.const _).obj Body.star
    let α : 𝟭 (Body M) ⟶ Functor.star (Body M) ⋙ i :=
      { app := fun _ => z
        naturality := fun _ _ m => by
          change z * m = 1 * z
          rw [one_mul]
          exact eq_of_smul_eq_smul fun x : X => by rw [mul_smul, hz, hz] }
    exact hW.retract i.toCatHom (Functor.star _).toCatHom
      (congrArg Functor.toCatHom (Functor.punit_ext' _ _))
      ((mem_iff_of_natTrans hW α).1 (hW.id_mem (Cat.of (Body M))))
  have hP (a b : Body M) :
      IsAsphericalPresheaf W (FunctorToTypes.prod (yoneda.obj a) (yoneda.obj b)) := by
    obtain ⟨p, hp⟩ := D.pair_fst
    obtain ⟨q, hq⟩ := D.pair_snd
    refine isAsphericalPresheaf_of_existsUnique hW (a := Body.star) (p, q) ?_
    rintro ⟨⟩ ⟨m, n⟩
    change M at m n
    obtain ⟨k, hk⟩ := D.pair_mem m n
    refine ⟨k, Prod.ext ?_ ?_, fun k' hk' => ?_⟩
    · change p * k = m
      exact eq_of_smul_eq_smul fun x : X => by simp only [mul_smul, hp, hk, Equiv.symm_apply_apply]
    · change q * k = n
      exact eq_of_smul_eq_smul fun x : X => by simp only [mul_smul, hq, hk, Equiv.symm_apply_apply]
    · change M at k'
      have h1 : p * k' = m := congrArg Prod.fst hk'
      have h2 : q * k' = n := congrArg Prod.snd hk'
      refine eq_of_smul_eq_smul fun x : X => ?_
      simp only [hk, ← h1, ← h2, mul_smul, hp, hq, Prod.mk.eta, Equiv.apply_symm_apply]
  have hI (a : Body M) :
      IsAsphericalPresheaf W (FunctorToTypes.prod (yoneda.obj a) D.interval.I) := by
    obtain ⟨p, hp⟩ := D.tag_fst
    refine isAsphericalPresheaf_of_existsUnique hW (a := Body.star)
      (p, (⟨fun x => (D.tag.symm x).2, D.tag_snd⟩ :
        { φ : X → Bool // IsRealized M fun x => D.code (φ x) })) ?_
    rintro ⟨⟩ ⟨m, φ⟩
    change M at m
    change { φ : X → Bool // IsRealized M fun x => D.code (φ x) } at φ
    obtain ⟨φ, hφ⟩ := φ
    obtain ⟨k, hk⟩ := D.tag_mem m φ hφ
    refine ⟨k, Prod.ext ?_ (Subtype.ext (funext fun x => ?_)), fun k' hk' => ?_⟩
    · change p * k = m
      exact eq_of_smul_eq_smul fun x : X => by simp only [mul_smul, hp, hk, Equiv.symm_apply_apply]
    · change (D.tag.symm (k • x)).2 = φ x
      simp only [hk, Equiv.symm_apply_apply]
    · change M at k'
      have h1 : p * k' = m := congrArg Prod.fst hk'
      have h2 (x : X) : (D.tag.symm (k' • x)).2 = φ x :=
        congrFun (congrArg Subtype.val (congrArg Prod.snd hk')) x
      refine eq_of_smul_eq_smul fun x : X => ?_
      simp only [hk, ← h1, ← h2, mul_smul, hp, Prod.mk.eta, Equiv.apply_symm_apply]
  have hJ : IsAsphericalPresheaf W D.interval.I :=
    (isAsphericalPresheaf_iff_of_mem hW _ (mem_prod_snd hW (I := yoneda.obj Body.star)
      (fun a => hP _ a) D.interval.I)).1 (hI _)
  exact isStrictTestCategory_of_separatingInterval hW ⟨hA, hP⟩ D.interval hJ

end PairingData

/-! ### The two examples -/

/-- **Proposition 5.14.** For an infinite set `X`, the monoid of all the maps `X → X`, seen as a
category with one object, is a strict test category, for every basic localizer. -/
theorem isStrictTestCategory_end (hW : IsBasicLocalizer W) (X : Type u) [Infinite X] :
    IsStrictTestCategory (Body (Function.End X)) W := by
  have real (f : X → X) : IsRealized (Function.End X) f := ⟨f, fun _ => rfl⟩
  have h1 : Nonempty (X × X ≃ X) := by
    rw [← Cardinal.eq, Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self]
    exact Cardinal.aleph0_le_mk X
  have h2 : Nonempty (X × Bool ≃ X) := by
    have h3 := Cardinal.aleph0_le_mk X
    refine Cardinal.eq.1 ((Cardinal.mk_prod X Bool).trans ?_)
    rw [Cardinal.mk_bool, Cardinal.lift_ofNat, Cardinal.lift_uzero]
    exact Cardinal.mul_eq_left h3 (Cardinal.ofNat_lt_aleph0.le.trans h3) two_ne_zero
  obtain ⟨β⟩ := h1
  obtain ⟨γ⟩ := h2
  have x : X := Classical.arbitrary X
  exact PairingData.isStrictTestCategory (M := Function.End X) (X := X)
    { pair := β
      tag := γ
      code := fun _ => x
      const := fun _ => real _
      pair_mem := fun _ _ => real _
      pair_fst := real _
      pair_snd := real _
      tag_mem := fun _ _ _ => real _
      tag_fst := real _
      tag_snd := real _ } hW

/-- The monoid of the primitive recursive functions `ℕ → ℕ`, under composition. -/
def primrecMonoid : Submonoid (Function.End ℕ) where
  carrier := { f | Primrec (f : ℕ → ℕ) }
  mul_mem' {f g} hf hg :=
    show Primrec fun x => (f : ℕ → ℕ) ((g : ℕ → ℕ) x) from
      Primrec.comp (f := (f : ℕ → ℕ)) (g := (g : ℕ → ℕ)) hf hg
  one_mem' := Primrec.id

/-- **Corollary 5.15.** The monoid of the primitive recursive functions, seen as a category with one
object, is a strict test category, for every basic localizer. -/
theorem isStrictTestCategory_primrec {W : MorphismProperty Cat.{0, 0}} (hW : IsBasicLocalizer W) :
    IsStrictTestCategory (Body primrecMonoid) W := by
  have real (f : ℕ → ℕ) (hf : Primrec f) : IsRealized primrecMonoid f :=
    ⟨⟨f, hf⟩, fun _ => rfl⟩
  have hu : Primrec Nat.unpair := Primrec.unpair
  have : FaithfulSMul primrecMonoid ℕ := ⟨fun h => Subtype.ext (funext h)⟩
  refine PairingData.isStrictTestCategory (M := primrecMonoid) (X := ℕ)
    { pair := Nat.pairEquiv
      tag := (Equiv.prodComm ℕ Bool).trans Equiv.boolProdNatEquivNat
      code := fun b => bif b then 1 else 0
      const := fun x => real _ (Primrec.const x)
      pair_mem := fun m n => real _ (Primrec₂.natPair.comp m.property n.property)
      pair_fst := real _ (Primrec.fst.comp hu)
      pair_snd := real _ (Primrec.snd.comp hu)
      tag_mem := fun m φ hφ => real _ ?_
      tag_fst := real _ Primrec.nat_div2
      tag_snd := real _ (Primrec.cond Primrec.nat_bodd (Primrec.const 1) (Primrec.const 0)) } hW
  obtain ⟨n, hn⟩ := hφ
  have h1 : Primrec fun x => 2 * m.val x + n.val x :=
    Primrec.nat_add.comp (Primrec.nat_double.comp m.property) n.property
  refine h1.of_eq fun x => ?_
  have h2 : n.val x = bif φ x then 1 else 0 := hn x
  rw [h2]
  exact (Nat.bit_val (φ x) _).symm

end Literature.PursuingStacks
