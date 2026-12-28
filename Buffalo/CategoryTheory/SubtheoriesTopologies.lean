/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposSubtopoiPoints
public import Buffalo.CategoryTheory.ToposObjectSubtopoi
import Grothendieck.Attr

/-!
# Buffalo, topos theory: topologies and subtheories

Let `C` be a small category with finite limits and `J` a topology on `C`. The theory represented by
the topos `Sh(C, J)` attaches to a topos `E` the category of the inverse images `Sh(C, J) ⥤ E`. A
subtheory is defined by a set `A` of axioms, each of which says that a given sieve of `C` is sent to
an epimorphic family: it attaches to `E` the full subcategory of the inverse images satisfying these
axioms. The subtheories, ordered by inclusion, correspond to the topologies on `C` finer than `J`,
ordered in the reverse way (`topologyOrderIsoSubtheory`), and the subtheory corresponding to `J'` is
the theory represented by the subtopos `Sh(C, J')` (`subtheory_represented`).

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 0:23:02
-/

@[expose] public section

universe v

open CategoryTheory Limits Opposite

namespace Buffalo.Topos.Classify

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness LeanPool.ToposTheoreticBridges

noncomputable section

/-- A topos, as a category satisfying Giraud's axioms. -/
structure GiraudCat : Type (v + 2) where
  /-- The objects. -/
  carrier : Type (v + 1)
  [cat : Category.{v} carrier]
  isGiraudTopos : IsGiraudTopos carrier

attribute [instance] GiraudCat.cat

variable {C : Type v} [SmallCategory C]

/-- The sieves sent to epimorphic families by the canonical functor from `C` to `Sh(C, J)` are the
covering sieves. -/
theorem sendsSieve_genObj_iff (J : GrothendieckTopology C) {X : C} (S : Sieve X) :
    SendsSieve (genObj J) S ↔ S ∈ J X := by
  refine ⟨fun h => ?_, fun h Z u w huw => genObj_sendsCovers J S h u w huw⟩
  let Ω : Sheaf J (Type v) := ⟨(Functor.closedSieves J).toFunctor,
    (isSheaf_iff_isSheaf_of_type _ _).2 (classifier_isSheaf J)⟩
  let a : Ω.obj.obj (op X) := ⟨J.close S, J.close_isClosed S⟩
  let b : Ω.obj.obj (op X) := ⟨(⊤ : Sieve X), fun _ _ _ => trivial⟩
  have h1 : (genEquiv J X Ω).symm a = (genEquiv J X Ω).symm b := h _ _ fun Y f hf => by
    apply (genEquiv J Y Ω).injective
    rw [genEquiv_map, genEquiv_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    refine Subtype.ext ?_
    change (J.close S).pullback f = (⊤ : Sieve X).pullback f
    rw [Sieve.pullback_top, Sieve.pullback_eq_top_of_mem _ (J.le_close S _ hf)]
  exact (J.close_eq_top_iff_mem S).1 (congrArg Subtype.val ((genEquiv J X Ω).symm.injective h1))

variable (J : GrothendieckTopology C)

/-- A set of axioms on the inverse images `Sh(C, J) ⥤ E`: a set of sieves of `C`, which should be
sent to epimorphic families. -/
abbrev SieveAxioms (C : Type v) [SmallCategory C] : Type v := ∀ X : C, Set (Sieve X)

/-- The inverse images `Sh(C, J) ⥤ E`, for `E` a topos, which satisfy the axioms `A`. -/
def modelsOf (A : SieveAxioms C) : ∀ E : GiraudCat.{v},
    ObjectProperty (InvIm (Sheaf J (Type v)) E.carrier) :=
  fun _ G => ∀ X, ∀ S ∈ A X, SendsSieve (genObj J ⋙ G.obj) S

/-- The subtheories of the theory represented by `Sh(C, J)`: the families of full subcategories of
the categories of inverse images `Sh(C, J) ⥤ E`, for all topoi `E`, which are defined by a set of
axioms. They are ordered by inclusion. -/
abbrev Subtheory : Type _ :=
  {P : ∀ E : GiraudCat.{v}, ObjectProperty (InvIm (Sheaf J (Type v)) E.carrier) //
    ∃ A : SieveAxioms C, P = modelsOf J A}

variable {J} in
lemma modelsOf_le_iff {J₁ J₂ : GrothendieckTopology C} (h₁ : J ≤ J₁) :
    modelsOf J (fun X => (J₁ X : Set (Sieve X))) ≤ modelsOf J (fun X => (J₂ X : Set (Sieve X))) ↔
      J₂ ≤ J₁ := by
  refine ⟨fun h X S hS => ?_, fun h E G hG X S hS => hG X S (h X hS)⟩
  let G : InvIm (Sheaf J (Type v)) (Sheaf J₁ (Type v)) := ⟨_, sheafify_isInverseImage h₁⟩
  let e : genObj J ⋙ G.obj ≅ genObj J₁ := Functor.isoWhiskerLeft yoneda (genObjLE h₁)
  have h1 : SendsCovers J₁ _ (genObj J ⋙ G.obj) := (genObj_sendsCovers J₁).of_iso J₁ e.symm
  have h2 := h ⟨Sheaf J₁ (Type v), sheaf_isGiraudTopos _⟩ G
    (fun X S hS Z u w huw => h1 S hS u w huw) X S hS
  refine (sendsSieve_genObj_iff J₁ S).1 fun Z u w huw => ?_
  rw [← cancel_epi (e.hom.app X)]
  refine h2 _ _ fun Y f hf => ?_
  rw [← Category.assoc, ← Category.assoc, e.hom.naturality, Category.assoc, Category.assoc,
    huw f hf]

lemma exists_topology [HasFiniteLimits C] (A : SieveAxioms C) :
    ∃ J' : GrothendieckTopology C, J ≤ J' ∧
      modelsOf J A = modelsOf J (fun X => (J' X : Set (Sieve X))) := by
  let 𝒮 : SieveAxioms C := fun X => {S | S ∈ J X ∨ S ∈ A X}
  refine ⟨axiomTopology 𝒮, fun X S hS => mem_axiomTopology (𝒮 := 𝒮) (.inl hS), ?_⟩
  funext E G
  have := G.property.1
  have := G.property.2
  have : PreservesFiniteLimits (genObj J ⋙ G.obj) := comp_preservesFiniteLimits _ _
  refine propext ⟨fun h X S hS Z u w huw => ?_, fun h X S hS =>
    h X S (mem_axiomTopology (𝒮 := 𝒮) (.inr hS))⟩
  refine (sendsCovers_axiomTopology E.isGiraudTopos (genObj J ⋙ G.obj) 𝒮).2 ?_ S hS u w huw
  rintro X S (hS | hS)
  · exact fun Z u w huw => (genObj_sendsCovers J).comp J G.obj S hS u w huw
  · exact h X S hS

/-- ORG14LNb5gE-1382 (0:23:02) [prop], clause on the theories: the subtheories of the theory
represented by `Sh(C, J)`, `C` being a small category with finite limits, correspond to the
topologies on `C` finer than `J`. To `J'` corresponds the subtheory whose axioms are “the covering
families of `J'` are sent to epimorphic families”; a finer topology gives a smaller subtheory. -/
@[buffalo "ORG14LNb5gE-1382"]
def topologyOrderIsoSubtheory [HasFiniteLimits C] : (Set.Ici J)ᵒᵈ ≃o Subtheory J where
  toEquiv := Equiv.ofBijective
    (fun J' => ⟨modelsOf J (fun X => ((OrderDual.ofDual J').val X : Set (Sieve X))), _, rfl⟩)
    ⟨fun J₁ J₂ h => by
      have h' := congrArg Subtype.val h
      exact OrderDual.ofDual.injective (Subtype.ext (le_antisymm
        ((modelsOf_le_iff (OrderDual.ofDual J₂).property).1 h'.ge)
        ((modelsOf_le_iff (OrderDual.ofDual J₁).property).1 h'.le))),
    fun ⟨P, A, hA⟩ => by
      obtain ⟨J', h, h'⟩ := exists_topology J A
      exact ⟨OrderDual.toDual ⟨J', h⟩, Subtype.ext (h'.symm.trans hA.symm)⟩⟩
  map_rel_iff' := fun {J₁ _} => modelsOf_le_iff (OrderDual.ofDual J₁).property

/-- ORG14LNb5gE-1382 (0:23:02) [prop] The subtopoi of `Sh(C, J)` and the subtheories of the theory
it represents correspond to each other. -/
@[buffalo "ORG14LNb5gE-1382"]
def subtoposOrderIsoSubtheory [HasFiniteLimits C] :
    Subtopos (Sheaf J (Type v)) ≃o Subtheory J :=
  (subtoposOrderIso J).symm.trans (topologyOrderIsoSubtheory J)

/-- ORG14LNb5gE-1382 (0:23:02) [prop] The subtheory corresponding to a topology `J'` finer than `J`
is the theory represented by the subtopos `Sh(C, J')`: for every topos `E`, composition with the
associated sheaf functor `Sh(C, J) ⥤ Sh(C, J')` is an equivalence from the category of the inverse
images `Sh(C, J') ⥤ E` to that of the models in `E` of this subtheory. -/
@[buffalo "ORG14LNb5gE-1382"]
theorem subtheory_represented [HasFiniteLimits C] (J' : Set.Ici J) (E : GiraudCat.{v}) :
    ∃ e : InvIm (Sheaf J'.val (Type v)) E.carrier ≌
      ((topologyOrderIsoSubtheory J (OrderDual.toDual J')).val E).FullSubcategory,
      Nonempty (e.functor ⋙ ObjectProperty.ι _ ≅
        InvIm.precomp (sheafify_isInverseImage J'.property)) :=
  have := subtoposRestrict_isEquivalence J'.property E.isGiraudTopos
  ⟨(subtoposRestrict J'.property E.carrier).asEquivalence, ⟨Iso.refl _⟩⟩

end

end Buffalo.Topos.Classify
