/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.FinitePresentation
public import Buffalo.CategoryTheory.ToposPart05b
public import Mathlib.CategoryTheory.Presentable.StrongGenerator
public import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
public import Mathlib.FieldTheory.Cardinality
import Grothendieck.Attr

/-!
# A functor on groups which commutes with limits and is not accessible

For every infinite cardinal `c` there is a simple group `S c` with at least `c` elements: we take
`PSL₂` of a field with `c` elements. A group `G` with fewer than `c` elements has no nontrivial
morphism `S c → G`. So the product `F(G)` of all the `Hom(S c, G)`, over the class of the infinite
cardinals, is a small set, and `F` is a functor from the groups to the small sets. It commutes with
the small limits, it is not representable, and it is not accessible.

## Main results

* `isAccessibleCategory_grpCat`: the category of groups is accessible, with small colimits;
* `simpleGroups_preservesLimits`, `simpleGroups_not_isCorepresentable`,
  `simpleGroups_not_isAccessible`.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 1:15:31
* [SGA 4], exposé I, 8
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite Cardinal

namespace Buffalo.Topos.Envelope

noncomputable section

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-! ## The category of groups is accessible -/

/-- The groups isomorphic to the free group with one generator. -/
abbrev freeGroupOne : ObjectProperty GrpCat.{u} := .ofObj fun _ : PUnit.{u + 1} =>
  GrpCat.of (FreeGroup PUnit.{u + 1})

theorem isStrongGenerator_freeGroupOne : freeGroupOne.{u}.IsStrongGenerator := by
  have hx {X : GrpCat.{u}} (x : X) : ∃ f : GrpCat.of (FreeGroup PUnit.{u + 1}) ⟶ X,
      f.hom (FreeGroup.of PUnit.unit) = x :=
    ⟨GrpCat.ofHom (FreeGroup.lift fun _ => x), FreeGroup.lift_apply_of⟩
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨fun X Y f g h => ?_, fun X Y i _ h => ?_⟩
  · ext x
    obtain ⟨k, rfl⟩ := hx x
    exact ConcreteCategory.congr_hom (h _ ⟨PUnit.unit⟩ k) (FreeGroup.of PUnit.unit)
  · refine (ConcreteCategory.isIso_iff_bijective i).2
      ⟨(GrpCat.mono_iff_injective i).1 inferInstance, fun y => ?_⟩
    obtain ⟨k, rfl⟩ := hx y
    obtain ⟨l, rfl⟩ := h _ ⟨PUnit.unit⟩ k
    exact ⟨l.hom (FreeGroup.of PUnit.unit), rfl⟩

instance isCardinalLocallyPresentable_grpCat :
    IsCardinalLocallyPresentable GrpCat.{u} aleph0.{u} := by
  refine (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator GrpCat.{u} aleph0.{u}).2
    ⟨freeGroupOne, inferInstance, isStrongGenerator_freeGroupOne, ?_⟩
  rintro _ ⟨_⟩
  exact freeGroup_isFinitelyPresentable PUnit

instance isAccessibleCategory_grpCat : IsAccessibleCategory.{u} GrpCat.{u} :=
  have : IsLocallyPresentable.{u} GrpCat.{u} := ⟨aleph0, inferInstance, inferInstance⟩
  inferInstance

/-! ## Large simple groups -/

/-- The infinite cardinals. -/
abbrev InfCard : Type (u + 1) := {c : Cardinal.{u} // ℵ₀ ≤ c}

instance (c : InfCard.{u}) : Infinite c.val.out := by
  rw [Cardinal.infinite_iff, Cardinal.mk_out]
  exact c.property

/-- A field with `c` elements. -/
instance fieldOut (c : InfCard.{u}) : Field c.val.out := Infinite.nonempty_field.some

/-- The simple group `PSL₂` of a field with `c` elements. -/
abbrev simpleGroup (c : InfCard.{u}) : Type u :=
  Matrix.ProjectiveSpecialLinearGroup (Fin 2) c.val.out

instance isSimpleGroup_simpleGroup (c : InfCard.{u}) : IsSimpleGroup (simpleGroup c) := by
  refine Matrix.ProjectiveSpecialLinearGroup.rank_two_simple' ?_
  classical
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1, -1} : Finset c.val.out)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  exact ⟨a, ha.1, fun h => (mul_self_eq_one_iff.1 ((sq a).symm.trans h)).elim ha.2.1 ha.2.2⟩

theorem le_mk_simpleGroup (c : InfCard.{u}) : c.val ≤ #(simpleGroup c) := by
  let T (a : c.val.out) : Matrix.SpecialLinearGroup (Fin 2) c.val.out :=
    Matrix.SpecialLinearGroup.transvection zero_ne_one a
  have hT : Function.Injective fun a => (QuotientGroup.mk (T a) : simpleGroup c) := by
    intro a b h
    obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 (QuotientGroup.eq.1 h)
    have h₁ : (T b).val = (T a).val * Matrix.scalar (Fin 2) r := by
      rw [hr, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
    have h₀₀ : 1 = r := by
      simpa [T, Matrix.SpecialLinearGroup.transvection, Matrix.transvection] using
        congrFun (congrFun h₁ 0) 0
    have h₀₁ : b = a * r := by
      simpa [T, Matrix.SpecialLinearGroup.transvection, Matrix.transvection] using
        congrFun (congrFun h₁ 0) 1
    rw [h₀₁, ← h₀₀, mul_one]
  exact (Cardinal.mk_out _).symm.le.trans (Cardinal.mk_le_of_injective hT)

theorem hom_simpleGroup_eq_one {G : Type u} [Group G] (c : InfCard.{u}) (h : #G < c.val)
    (f : simpleGroup c →* G) : f = 1 := by
  rcases f.normal_ker.eq_bot_or_eq_top with hk | hk
  · have := Cardinal.mk_le_of_injective ((MonoidHom.ker_eq_bot_iff f).1 hk)
    exact absurd ((le_mk_simpleGroup c).trans this) (not_le.2 h)
  · exact (MonoidHom.ker_eq_top_iff).1 hk

/-! ## The functor -/

instance small_family (G : GrpCat.{u}) : Small.{u} (∀ c : InfCard.{u}, simpleGroup c →* G) := by
  have : Small.{u} {c : InfCard.{u} // c.val ≤ #G} :=
    small_of_injective (β := Set.Iic (#G)) (f := fun c => ⟨c.val.val, c.property⟩) fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun x : Set.Iic (#G) => x.val) h))
  refine small_of_injective (β := ∀ c : {c : InfCard.{u} // c.val ≤ #G}, simpleGroup c.val →* G)
    (f := fun φ c => φ c.val) fun φ ψ h => funext fun c => ?_
  by_cases hc : c.val ≤ #G
  · exact congrFun h ⟨c, hc⟩
  · exact (hom_simpleGroup_eq_one c (not_le.1 hc) _).trans
      (hom_simpleGroup_eq_one c (not_le.1 hc) _).symm

/-- The functor `G ↦ ∏ Hom(S c, G)`, over the class of the infinite cardinals. -/
def simpleGroups : GrpCat.{u} ⥤ Type u where
  obj G := Shrink.{u} (∀ c : InfCard.{u}, simpleGroup c →* G)
  map f := TypeCat.ofHom fun φ => equivShrink _ fun c => f.hom.comp ((equivShrink _).symm φ c)
  map_id G := by ext φ; simp
  map_comp f g := by
    ext φ
    simp [MonoidHom.comp_assoc]

/-- The components of an element. -/
def comp {G : GrpCat.{u}} (φ : simpleGroups.obj G) (c : InfCard.{u}) : simpleGroup c →* G :=
  (equivShrink _).symm φ c

theorem comp_map {G H : GrpCat.{u}} (f : G ⟶ H) (φ : simpleGroups.obj G) (c : InfCard.{u}) :
    comp (simpleGroups.map f φ) c = f.hom.comp (comp φ c) :=
  congrFun ((equivShrink _).symm_apply_apply _) c

/-- An element, by its components. -/
def ofComp {G : GrpCat.{u}} (φ : ∀ c : InfCard.{u}, simpleGroup c →* G) : simpleGroups.obj G :=
  equivShrink _ φ

theorem comp_ofComp {G : GrpCat.{u}} (φ : ∀ c : InfCard.{u}, simpleGroup c →* G)
    (c : InfCard.{u}) : comp (ofComp φ) c = φ c :=
  congrFun ((equivShrink _).symm_apply_apply _) c

theorem comp_ext {G : GrpCat.{u}} {φ ψ : simpleGroups.obj G} (h : ∀ c, comp φ c = comp ψ c) :
    φ = ψ := (equivShrink _).symm.injective (funext h)

instance simpleGroups_preservesLimits : PreservesLimitsOfSize.{u, u} simpleGroups.{u} where
  preservesLimitsOfShape {J} _ := ⟨fun {K} => ⟨fun {t} ht => by
    refine (Types.isLimit_iff _).2 fun s hs => ?_
    let l (c : InfCard.{u}) : Cone K :=
      { pt := GrpCat.of (simpleGroup c)
        π := { app := fun j => GrpCat.ofHom (comp (s j) c)
               naturality := fun i j f => by
                 refine (Category.id_comp _).trans (GrpCat.hom_ext ?_)
                 exact ((congrArg (comp · c) (hs f)).symm.trans (comp_map _ _ c)) } }
    refine ⟨ofComp fun c => (ht.lift (l c)).hom, fun j => comp_ext fun c => ?_, fun φ hφ =>
      comp_ext fun c => ?_⟩
    · refine (comp_map _ _ c).trans ?_
      rw [comp_ofComp]
      exact congrArg GrpCat.Hom.hom (ht.fac (l c) j)
    · rw [comp_ofComp]
      refine congrArg GrpCat.Hom.hom (ht.uniq (l c) (GrpCat.ofHom (comp φ c)) fun j => ?_)
      refine GrpCat.hom_ext ?_
      exact (comp_map _ _ c).symm.trans (congrArg (comp · c) (hφ j))⟩⟩

theorem simpleGroups_not_isCorepresentable : ¬ simpleGroups.{u}.IsCorepresentable := by
  classical
  intro h
  let P := simpleGroups.{u}.coreprX
  let e : coyoneda.obj (op P) ≅ simpleGroups.{u} := simpleGroups.{u}.coreprW
  let U : simpleGroups.obj P := e.hom.app P (𝟙 P)
  let c : InfCard.{u} := ⟨max ℵ₀ (Order.succ (#P)), le_max_left _ _⟩
  have hc : #P < c.val := (Order.lt_succ _).trans_le (le_max_right _ _)
  let y : simpleGroups.obj (GrpCat.of (simpleGroup c)) :=
    ofComp (Function.update (fun _ => 1) c (MonoidHom.id _))
  obtain ⟨f, hf⟩ : ∃ f : P ⟶ GrpCat.of (simpleGroup c), simpleGroups.map f U = y := by
    refine ⟨e.inv.app _ y, ?_⟩
    refine (NatTrans.naturality_apply e.hom (e.inv.app _ y) (𝟙 P)).symm.trans ?_
    have : (coyoneda.obj (op P)).map (e.inv.app _ y) (𝟙 P) = e.inv.app _ y :=
      Category.id_comp (e.inv.app _ y : P ⟶ GrpCat.of (simpleGroup c))
    rw [this]
    simp
  have h₁ := (congrArg (comp · c) hf).symm.trans (comp_map f U c)
  have h₂ : comp y c = MonoidHom.id _ := (comp_ofComp _ c).trans (Function.update_self _ _ _)
  rw [hom_simpleGroup_eq_one c hc (comp U c), MonoidHom.comp_one, h₂] at h₁
  obtain ⟨a, ha⟩ := exists_ne (1 : simpleGroup c)
  exact ha (DFunLike.congr_fun h₁ a)

/-- 4gynb9uTEE4-4531 (1:15:31) [ex] On the category of groups, the product of the functors
represented by a class of simple groups of unbounded cardinality has small values, commutes with
small limits, and is neither representable nor accessible. (The simple groups are here the groups
`PSL₂` of infinite fields, a choice of ours.) -/
@[buffalo "4gynb9uTEE4-4531"]
theorem simpleGroups_not_isAccessible : PreservesLimitsOfSize.{u, u} simpleGroups.{u} ∧
    ¬ simpleGroups.{u}.IsCorepresentable ∧ ¬ Functor.IsAccessible.{u} simpleGroups.{u} :=
  ⟨inferInstance, simpleGroups_not_isCorepresentable, fun h =>
    simpleGroups_not_isCorepresentable ((Part05.corepresentable_iff _).2 ⟨inferInstance, h⟩)⟩

end

end Buffalo.Topos.Envelope
