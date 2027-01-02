/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Buffalo.CategoryTheory.ToposPart05a
public import Buffalo.CategoryTheory.ToposPart05c
public import Buffalo.CategoryTheory.ToposPart05d
import Grothendieck.Attr

/-!
# Buffalo, topos theory: examples of theories and of free structures

* `powerset_isEquivalence`: `Setᵒᵖ` is equivalent to the category of complete atomic Boolean
  algebras (4gynb9uTEE4-13577);
* `localizationTop_isGroupoid`, `connectedComponents_bijective`: `I[I⁻¹]` is a groupoid with the
  same connected components as `I` (4gynb9uTEE4-9256);
* `existsUnique_mul`, `existsUnique_comul`: the unique monoid and comonoid structures of an object
  of a semi-additive category (PqCQM3Pcl6Q-36465);
* `envelopingGroupAdj`: the enveloping group of a monoid (4gynb9uTEE4-6306).

## References

* the Buffalo lectures on topos theory (1973), videos `PqCQM3Pcl6Q` and `4gynb9uTEE4`
-/

@[expose] public section

universe v u

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

open Buffalo.Topos.Part05

noncomputable section

/-! ## Complete atomic Boolean algebras -/

/-- The category of complete atomic Boolean algebras and of the maps commuting with all infima and
suprema. -/
structure CABA : Type (u + 1) where
  /-- The underlying type. -/
  carrier : Type u
  /-- The structure. -/
  [str : CompleteAtomicBooleanAlgebra carrier]

attribute [instance] CABA.str

instance : Category.{u} CABA.{u} where
  Hom A B := CompleteLatticeHom A.carrier B.carrier
  id A := CompleteLatticeHom.id A.carrier
  comp f g := g.comp f

/-- The functor `X ↦ 𝒫(X)`. -/
def powerset : (Type u)ᵒᵖ ⥤ CABA.{u} where
  obj X := ⟨Set X.unop⟩
  map f := CompleteLatticeHom.setPreimage f.unop

/-- An isomorphism of ordered sets between complete lattices commutes with infima and suprema. -/
def orderIsoHom {α β : Type u} [CompleteLattice α] [CompleteLattice β] (e : α ≃o β) :
    CompleteLatticeHom α β where
  toFun := e
  map_sInf' S := by rw [e.map_sInf, sInf_image]
  map_sSup' S := by rw [e.map_sSup, sSup_image]

/-- 4gynb9uTEE4-13577 (3:46:17) [prop] `Setᵒᵖ` is equivalent to the category of complete atomic
Boolean algebras, by `X ↦ 𝒫(X)`. -/
@[buffalo "4gynb9uTEE4-13577"]
instance powerset_isEquivalence : powerset.{u}.IsEquivalence where
  faithful := ⟨fun {X Y f g} h => Quiver.Hom.unop_inj (by
    ext x
    exact congrFun ((setPreimage_bijective Y.unop X.unop).1 h) x)⟩
  full := ⟨fun {X Y} φ => by
    obtain ⟨f, hf⟩ := (setPreimage_bijective Y.unop X.unop).2 φ
    exact ⟨Quiver.Hom.op (↾f), hf⟩⟩
  essSurj := ⟨fun A => by
    let e := CompleteAtomicBooleanAlgebra.toSetOfIsAtom (α := A.carrier)
    refine ⟨op {a : A.carrier // IsAtom a}, ⟨?_⟩⟩
    exact
      { hom := orderIsoHom e.symm
        inv := orderIsoHom e
        hom_inv_id := CompleteLatticeHom.ext (fun x => e.apply_symm_apply x)
        inv_hom_id := CompleteLatticeHom.ext (fun x => e.symm_apply_apply x) }⟩

/-! ## The fundamental groupoid of a category -/

section Groupoid

variable (I : Type u) [Category.{v} I]

/-- 4gynb9uTEE4-9256 (2:34:16) [ex] For groupoids, the envelope of `I` is `I[I⁻¹]`, by
`groupoid_lift`: it is a groupoid, with the same connected components as `I`. -/
@[buffalo "4gynb9uTEE4-9256"]
theorem localizationTop_isGroupoid :
    IsGroupoid (⊤ : MorphismProperty I).Localization ∧
      Function.Bijective (mapConnectedComponents (⊤ : MorphismProperty I).Q) := by
  refine ⟨inferInstance, Function.bijective_iff_has_inverse.2 ?_⟩
  let F : I ⥤ Discrete (ConnectedComponents I) := ConnectedComponents.functorToDiscrete _ id
  let G : (⊤ : MorphismProperty I).Localization ⥤ Discrete (ConnectedComponents I) :=
    groupoid_lift F
  have hG (i : I) : (G.obj ((⊤ : MorphismProperty I).Q.obj i)).as = Quotient.mk'' i :=
    congrArg Discrete.as (Functor.congr_obj (groupoid_lift_fac F) i)
  let g : ConnectedComponents (⊤ : MorphismProperty I).Localization → ConnectedComponents I :=
    ConnectedComponents.liftFunctor _ G
  refine ⟨g, ?_, ?_⟩
  · rintro ⟨i⟩
    exact hG i
  · rintro ⟨x⟩
    obtain ⟨i, hi⟩ := (Localization.Construction.objEquiv (⊤ : MorphismProperty I)).surjective x
    rw [Localization.Construction.objEquiv_apply] at hi
    subst hi
    exact congrArg (mapConnectedComponents (⊤ : MorphismProperty I).Q) (hG i)

end Groupoid

/-! ## Semi-additive categories -/

section Semiadditive

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasBinaryBiproducts C]

attribute [local instance] SemiadditiveOfBinaryBiproducts.addCommMonoidHomOfHasBinaryBiproducts

theorem lift_id_zero (X : C) : biprod.lift (𝟙 X) 0 = (biprod.inl : X ⟶ X ⊞ X) := by
  ext <;> simp

theorem lift_zero_id (X : C) : biprod.lift 0 (𝟙 X) = (biprod.inr : X ⟶ X ⊞ X) := by
  ext <;> simp

/-- PqCQM3Pcl6Q-36465 (10:07:45) [prop] In a semi-additive category every object `X` carries a
unique monoid structure: there is a unique `m : X ⊞ X ⟶ X` having the zero arrow (the only arrow
from the zero object) as a unit on both sides, namely the sum of the two projections ... -/
@[buffalo "PqCQM3Pcl6Q-36465"]
theorem existsUnique_mul (X : C) :
    (∃! m : X ⊞ X ⟶ X, biprod.lift (𝟙 X) 0 ≫ m = 𝟙 X ∧ biprod.lift 0 (𝟙 X) ≫ m = 𝟙 X) ∧
      ∀ m : X ⊞ X ⟶ X, biprod.lift (𝟙 X) 0 ≫ m = 𝟙 X → biprod.lift 0 (𝟙 X) ≫ m = 𝟙 X →
        m = biprod.fst + biprod.snd := by
  simp only [lift_id_zero, lift_zero_id]
  have key (m : X ⊞ X ⟶ X) (h₁ : biprod.inl ≫ m = 𝟙 X) (h₂ : biprod.inr ≫ m = 𝟙 X) :
      m = biprod.desc (𝟙 X) (𝟙 X) := by
    ext
    · rw [h₁, biprod.inl_desc]
    · rw [h₂, biprod.inr_desc]
  have hs : (biprod.fst + biprod.snd : X ⊞ X ⟶ X) = biprod.desc (𝟙 X) (𝟙 X) := by
    have h : biprod.lift biprod.fst biprod.snd = 𝟙 (X ⊞ X) := by ext <;> simp
    rw [SemiadditiveOfBinaryBiproducts.add_eq_left_addition, h, Category.id_comp]
  exact ⟨⟨biprod.desc (𝟙 X) (𝟙 X), by simp, fun m hm => key m hm.1 hm.2⟩,
    fun m h₁ h₂ => (key m h₁ h₂).trans hs.symm⟩

/-- ... this law is associative and commutative (on the arrows `T ⟶ X` it is the addition of
`hom_add_comm`, for which the arrows of `C` are homomorphisms), that is, every arrow `f : X ⟶ Y`
is a homomorphism of monoids ... -/
@[buffalo "PqCQM3Pcl6Q-36465"]
theorem mul_natural {X Y : C} (f : X ⟶ Y) :
    biprod.desc (𝟙 X) (𝟙 X) ≫ f = biprod.map f f ≫ biprod.desc (𝟙 Y) (𝟙 Y) := by
  ext <;> simp

theorem lift_comp_mul {T X : C} (a b : T ⟶ X) :
    biprod.lift a b ≫ biprod.desc (𝟙 X) (𝟙 X) = a + b :=
  (SemiadditiveOfBinaryBiproducts.add_eq_left_addition a b).symm

/-- ... and, dually, `X` carries a unique comonoid structure `d : X ⟶ X ⊞ X`, the diagonal. -/
@[buffalo "PqCQM3Pcl6Q-36465"]
theorem existsUnique_comul (X : C) :
    ∃! d : X ⟶ X ⊞ X, d ≫ biprod.desc (𝟙 X) 0 = 𝟙 X ∧ d ≫ biprod.desc 0 (𝟙 X) = 𝟙 X := by
  have h₁ : biprod.desc (𝟙 X) 0 = (biprod.fst : X ⊞ X ⟶ X) := by ext <;> simp
  have h₂ : biprod.desc 0 (𝟙 X) = (biprod.snd : X ⊞ X ⟶ X) := by ext <;> simp
  rw [h₁, h₂]
  refine ⟨biprod.lift (𝟙 X) (𝟙 X), by simp, fun d hd => ?_⟩
  ext
  · rw [hd.1, biprod.lift_fst]
  · rw [hd.2, biprod.lift_snd]

end Semiadditive

/-! ## The enveloping group of a monoid -/

section Enveloping

variable (M : Type u) [Monoid M]

/-- The relations `[a][b] = [ab]`. -/
def envelopingRel : Set (FreeGroup M) := {r | ∃ a b, r = .of a * .of b * (.of (a * b))⁻¹}

/-- The enveloping group of a monoid `M`: generators `[a]`, `a ∈ M`, relations `[a][b] = [ab]`. -/
abbrev EnvelopingGroup : Type u := PresentedGroup (envelopingRel M)

theorem envelopingGroup_of_mul (a b : M) : (PresentedGroup.of (a * b) : EnvelopingGroup M) =
    PresentedGroup.of a * PresentedGroup.of b := by
  have h : PresentedGroup.mk (envelopingRel M) (.of a * .of b * (.of (a * b))⁻¹) = 1 :=
    (PresentedGroup.mk_eq_one_iff).2 (Subgroup.subset_normalClosure ⟨a, b, rfl⟩)
  rw [map_mul, _root_.map_inv, mul_inv_eq_one, map_mul] at h
  exact h.symm

/-- The canonical homomorphism from a monoid to its enveloping group. -/
def toEnvelopingGroup : M →* EnvelopingGroup M where
  toFun := PresentedGroup.of
  map_mul' := envelopingGroup_of_mul M
  map_one' := by
    have h := envelopingGroup_of_mul M 1 1
    rw [mul_one] at h
    exact (mul_eq_left.1 h.symm)

/-- The universal property of the enveloping group. -/
def envelopingGroupEquiv (G : Type u) [Group G] : (EnvelopingGroup M →* G) ≃ (M →* G) where
  toFun φ := φ.comp (toEnvelopingGroup M)
  invFun ψ := PresentedGroup.toGroup (f := ψ) (by
    rintro _ ⟨a, b, rfl⟩
    simp)
  left_inv φ := PresentedGroup.ext (fun x => by simp [toEnvelopingGroup])
  right_inv ψ := by
    ext x
    simp [toEnvelopingGroup]

/-- 4gynb9uTEE4-6306 (1:45:06) [ex] The inclusion of the groups in the monoids has a left adjoint,
the enveloping group of a monoid. -/
@[buffalo "4gynb9uTEE4-6306"]
def envelopingGroupAdj : (Adjunction.leftAdjointOfEquiv (F_obj := fun N : MonCat.{u} =>
      GrpCat.of (EnvelopingGroup N)) (G := forget₂ GrpCat.{u} MonCat.{u})
      (fun N G => (ConcreteCategory.homEquiv.trans (envelopingGroupEquiv N G)).trans
        ConcreteCategory.homEquiv.symm) (fun _ _ _ _ _ => rfl)) ⊣
    forget₂ GrpCat.{u} MonCat.{u} :=
  Adjunction.adjunctionOfEquivLeft _ _

end Enveloping

end

end Buffalo.Topos.Envelope
