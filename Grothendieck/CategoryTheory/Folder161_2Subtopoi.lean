/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.ToposTheoreticBridges.Subtopos
import Grothendieck.Attr

/-!
# Folder 161-2, p. 48: open subtopoi of a presheaf topos, as topologies, and the gluing condition

Issue #336, step 2. On p. 48 of folder 161-2 Grothendieck states a criterion for two subtopoi
`V`, `W` of a topos `B` to be glued along opens into a subtopos classifying the morphisms that
factor locally through `V` or `W`. The edition makes it precise (grothendieck-project,
`docs/bridges/en/n5c-characteristic.tex`, Theorem « Folder 161-2, p. 48, made precise »; the
edition's own proof, not checked by a specialist): the condition is that there are subterminal
objects `U'`, `U''` of `B` with

  `W ∧ o(U') ≤ V`, `V ∧ o(U'') ≤ W`, `V ∨ W ≤ o(U' ∨ U'')`.

Its order-theoretic core, in any distributive lattice, is `Grothendieck.Folder161_2.recollement_iff`
(`Grothendieck/Order/Folder161_2Join.lean`). This file puts it on the subtopoi of a presheaf topos
`Ĉ`, for `C` a category, through Grothendieck topologies.

**Subtopoi as topologies.** By lean-pool's `LeanPool.ToposTheoreticBridges.subtoposOrderIso`, the
subtopoi of `Sheaf J (Type u)` (here `J = ⊥`, so `Sheaf ⊥ (Type u)` is the presheaf topos) are
the topologies finer than `J`, in the reverse order. So a join `V ∨ W` of subtopoi is the infimum
`J_V ⊓ J_W` of their topologies, and a meet `V ∧ W` is the supremum `J_V ⊔ J_W`
(`isLUB_subtoposOfTopology_inf`, `isGLB_subtoposOfTopology_sup`). lean-pool orders `Subtopos`
only as a partial order; these two lemmas say that the join and meet of two subtopoi exist and
are given by the topologies.

**Open subtopoi.** A subterminal object of `Ĉ` is a set `U` of objects of `C` closed under maps
into it (`PresheafSubterminal`). Its open subtopos `o(U)` is the subtopos of the topology
`openTopology U`, in which a sieve on `X` covers iff it contains every arrow `Y ⟶ X` with
`Y ∈ U`. Its sheaves are the presheaves that are trivial off `U`, i.e. presheaves on `U`; that
identification is not formalised here, only the topology.

## Main results

* `openTopology`, `mem_openTopology`, `openTopology_sup`: `o(U') ∨ o(U'') = o(U' ∨ U'')`, as
  `openTopology (U' ⊔ U'') = openTopology U' ⊓ openTopology U''`;
* `sup_openTopology`: the meet `Y ∧ o(U)` of a subtopos with an open one, explicitly: a sieve `S`
  on `X` covers for `J ⊔ openTopology U` iff `S.pullback f ∈ J` for every `f : Y ⟶ X` with
  `Y ∈ U` (`restrictTopology`);
* `inf_sup_openTopology`, `sup_inf_openTopology`: the two distributive laws that the gluing
  lemma needs, `(V ∨ W) ∧ o(U) = (V ∧ o(U)) ∨ (W ∧ o(U))` and
  `V ∨ (o(U') ∧ o(U'')) = (V ∨ o(U')) ∧ (V ∨ o(U''))` in subtopos terms;
* `GluingCondition`: condition (3) of the made-precise theorem, in terms of topologies;
* `gluingCondition_iff`: the page-48 equivalence of (2) and (3) on subtopoi of `Ĉ`, the
  instance of `recollement_iff` (its proof, with the distributive laws above in place of a
  distributive lattice, which the lattice of topologies is not known to be in Mathlib);
* `subtoposOfTopology`, `subtoposOfTopology_le_iff`, `isLUB_subtoposOfTopology_inf`,
  `isGLB_subtoposOfTopology_sup`: the translation through `subtoposOrderIso`.

## Not formalised

The gluing problem itself (that the solution, when it exists, is `V ∨ W`, and that it classifies
the morphisms locally in `V` or `W`): it needs geometric morphisms into `Ĉ`, their factorisation
through a subtopos and its locality on an open cover of the source (issue #336, step 4). That
is done in `Grothendieck/CategoryTheory/Folder161_2Gluing.lean` (`classifies_iff`,
`exists_classifies_iff`). The lattice of all topologies is not shown distributive; only the laws
involving an open are proved.

## References

* A. Grothendieck, Folder 161-2, pp. 47–49 (finding
  `161-2-definite-characteristic-join-of-subtopoi`)
* P. T. Johnstone, *Sketches of an Elephant*, §A4.5 (open subtopoi, the coframe of subtopoi)
-/

@[expose] public section

open CategoryTheory

universe u

namespace Grothendieck.Folder161_2

/-- A subterminal object of the presheaf topos on `C`: a set of objects of `C` closed under maps
into it (a presheaf with values in subsingletons is determined by where it is nonempty). -/
@[ext]
structure PresheafSubterminal (C : Type*) [Category C] where
  /-- The objects on which the subterminal presheaf is the point. -/
  carrier : Set C
  /-- If `Z` is in the subterminal object and `Y ⟶ Z`, so is `Y`. -/
  mem_of_hom : ∀ {Y Z : C}, (Y ⟶ Z) → Z ∈ carrier → Y ∈ carrier

namespace PresheafSubterminal

variable {C : Type*} [Category C]

/-- The union of two subterminal objects (their join in the lattice of subobjects of `1`). -/
instance : Max (PresheafSubterminal C) where
  max U V := ⟨U.carrier ∪ V.carrier, fun f h => h.imp (U.mem_of_hom f) (V.mem_of_hom f)⟩

@[simp]
theorem carrier_sup (U V : PresheafSubterminal C) : (U ⊔ V).carrier = U.carrier ∪ V.carrier :=
  rfl

/-- The sieve on `X` of the arrows whose source lies in `U`: the pullback of `U ⊆ 1` to `X`. -/
def sieve (U : PresheafSubterminal C) (X : C) : Sieve X where
  arrows Y _ := Y ∈ U.carrier
  downward_closed {_ _} _ hf g := U.mem_of_hom g hf

@[simp]
theorem sieve_apply (U : PresheafSubterminal C) {X Y : C} (f : Y ⟶ X) :
    U.sieve X f ↔ Y ∈ U.carrier :=
  Iff.rfl

end PresheafSubterminal

variable {C : Type*} [Category C]

/-- **The open topology of a subterminal object `U`**, whose subtopos is the open subtopos
`o(U)`: a sieve on `X` covers iff it contains every arrow `Y ⟶ X` with `Y ∈ U`. -/
def openTopology (U : PresheafSubterminal C) : GrothendieckTopology C where
  sieves X := {S | ∀ ⦃Y⦄ (f : Y ⟶ X), Y ∈ U.carrier → S f}
  top_mem' := by
    intro _ _ _ _
    trivial
  pullback_stable' := by
    intro _ _ _ g hS _ f hY
    exact hS (f ≫ g) hY
  transitive' := by
    intro _ _ hS R hR Y f hY
    simpa using hR (hS f hY) (𝟙 Y) hY

theorem mem_openTopology {U : PresheafSubterminal C} {X : C} {S : Sieve X} :
    S ∈ openTopology U X ↔ ∀ ⦃Y⦄ (f : Y ⟶ X), Y ∈ U.carrier → S f :=
  Iff.rfl

theorem sieve_mem_openTopology (U : PresheafSubterminal C) (X : C) :
    U.sieve X ∈ openTopology U X :=
  fun _ _ hY => hY

/-- Membership in an infimum of two topologies. -/
theorem mem_inf_iff {J K : GrothendieckTopology C} {X : C} {S : Sieve X} :
    S ∈ (J ⊓ K) X ↔ S ∈ J X ∧ S ∈ K X := by
  rw [← sInf_pair, GrothendieckTopology.mem_sInf]
  simp

/-- **`o(U') ∨ o(U'') = o(U' ∨ U'')`**, in topologies: the join of two open subtopoi is the open
subtopos of the union. -/
theorem openTopology_sup (U V : PresheafSubterminal C) :
    openTopology (U ⊔ V) = openTopology U ⊓ openTopology V := by
  ext X S
  rw [mem_inf_iff, mem_openTopology, mem_openTopology, mem_openTopology]
  exact ⟨fun h => ⟨fun _ f hY => h f (Or.inl hY), fun _ f hY => h f (Or.inr hY)⟩,
    fun h _ f hY => hY.elim (h.left f) (h.right f)⟩

/-- The topology of the meet `Y ∧ o(U)` of the subtopos of `J` with the open subtopos `o(U)`:
`S` covers `X` iff its pullback along every `f : Y ⟶ X` with `Y ∈ U` is `J`-covering. It is
`J ⊔ openTopology U` (`sup_openTopology`). -/
def restrictTopology (J : GrothendieckTopology C) (U : PresheafSubterminal C) :
    GrothendieckTopology C where
  sieves X := {S | ∀ ⦃Y⦄ (f : Y ⟶ X), Y ∈ U.carrier → S.pullback f ∈ J Y}
  top_mem' := by
    intro _ _ _ _
    simp
  pullback_stable' := by
    intro _ _ S g hS _ f hY
    rw [← Sieve.pullback_comp]
    exact hS (f ≫ g) hY
  transitive' := by
    intro _ S hS R hR Y f hY
    refine J.transitive (hS f hY) _ fun Z g hg => ?_
    rw [← Sieve.pullback_comp]
    simpa using hR hg (𝟙 Z) (U.mem_of_hom g hY)

theorem mem_restrictTopology {J : GrothendieckTopology C} {U : PresheafSubterminal C} {X : C}
    {S : Sieve X} :
    S ∈ restrictTopology J U X ↔ ∀ ⦃Y⦄ (f : Y ⟶ X), Y ∈ U.carrier → S.pullback f ∈ J Y :=
  Iff.rfl

/-- **The meet of a subtopos with an open subtopos**: `J ⊔ openTopology U` is
`restrictTopology J U`. -/
theorem sup_openTopology (J : GrothendieckTopology C) (U : PresheafSubterminal C) :
    J ⊔ openTopology U = restrictTopology J U := by
  refine le_antisymm (sup_le (fun X S hS Y f _ => J.pullback_stable f hS)
    (fun X S hS Y f hY => J.covering_of_eq_top (S.pullback_eq_top_of_mem (hS f hY))))
    (fun X S hS => ?_)
  refine (J ⊔ openTopology U).transitive
    ((le_sup_right : openTopology U ≤ J ⊔ openTopology U) X (sieve_mem_openTopology U X)) S
    fun Y f hY => ?_
  exact (le_sup_left : J ≤ J ⊔ openTopology U) Y (hS f hY)

theorem mem_sup_openTopology {J : GrothendieckTopology C} {U : PresheafSubterminal C} {X : C}
    {S : Sieve X} :
    S ∈ (J ⊔ openTopology U) X ↔ ∀ ⦃Y⦄ (f : Y ⟶ X), Y ∈ U.carrier → S.pullback f ∈ J Y := by
  rw [sup_openTopology]
  exact mem_restrictTopology

/-- **Distributivity over an open, first law**: `(V ∨ W) ∧ o(U) = (V ∧ o(U)) ∨ (W ∧ o(U))`, in
topologies. -/
theorem inf_sup_openTopology (J K : GrothendieckTopology C) (U : PresheafSubterminal C) :
    J ⊓ K ⊔ openTopology U = (J ⊔ openTopology U) ⊓ (K ⊔ openTopology U) := by
  ext X S
  simp only [mem_inf_iff, mem_sup_openTopology]
  exact ⟨fun h => ⟨fun _ f hY => (h f hY).left, fun _ f hY => (h f hY).right⟩,
    fun h _ f hY => ⟨h.left f hY, h.right f hY⟩⟩

/-- **Distributivity over an open, second law**: `V ∨ (o(U') ∧ o(U'')) = (V ∨ o(U')) ∧
(V ∨ o(U''))`, in topologies. -/
theorem sup_inf_openTopology (J : GrothendieckTopology C) (U V : PresheafSubterminal C) :
    J ⊔ openTopology U ⊓ openTopology V = (J ⊔ openTopology U) ⊓ (J ⊔ openTopology V) := by
  rw [← openTopology_sup]
  ext X S
  simp only [mem_inf_iff, mem_sup_openTopology, PresheafSubterminal.carrier_sup]
  exact ⟨fun h => ⟨fun _ f hY => h f (Or.inl hY), fun _ f hY => h f (Or.inr hY)⟩,
    fun h _ f hY => hY.elim (h.left f) (h.right f)⟩

/-- **Condition (3) of the gluing criterion (p. 48, made precise)**, for the subtopoi `V`, `W` of
the presheaf topos given by the topologies `JV`, `JW` and subterminal objects `U'`, `U''`:
`W ∧ o(U') ≤ V`, `V ∧ o(U'') ≤ W` and `V ∨ W ≤ o(U' ∨ U'')`, the order being reversed. -/
@[montpellier "161-2, 48"]
def GluingCondition (JV JW : GrothendieckTopology C) (U' U'' : PresheafSubterminal C) : Prop :=
  JV ≤ JW ⊔ openTopology U' ∧ JW ≤ JV ⊔ openTopology U'' ∧
    openTopology (U' ⊔ U'') ≤ JV ⊓ JW

/-- **Page 48, the two forms of the gluing condition, on subtopoi of a presheaf topos.** With
`Z = V ∨ W` (topology `JV ⊓ JW`): `Z` is the union of its opens `Z ∧ o(U')` and `Z ∧ o(U'')`,
contained in `V` and in `W` respectively, iff `GluingCondition JV JW U' U''`. This is
`recollement_iff` for the subtopoi, proved with `inf_sup_openTopology` and
`sup_inf_openTopology` in place of a distributive lattice. -/
@[montpellier "161-2, 48"]
theorem gluingCondition_iff (JV JW : GrothendieckTopology C) (U' U'' : PresheafSubterminal C) :
    ((JV ⊓ JW ⊔ openTopology U') ⊓ (JV ⊓ JW ⊔ openTopology U'') = JV ⊓ JW ∧
        JV ≤ JV ⊓ JW ⊔ openTopology U' ∧ JW ≤ JV ⊓ JW ⊔ openTopology U'') ↔
      GluingCondition JV JW U' U'' := by
  refine ⟨fun ⟨h, h', h''⟩ => ⟨h'.trans (sup_le_sup_right inf_le_right _),
    h''.trans (sup_le_sup_right inf_le_left _), ?_⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨?_, ?_, ?_⟩⟩
  · rw [openTopology_sup, ← h]
    exact inf_le_inf le_sup_right le_sup_right
  · rw [← sup_inf_openTopology, ← openTopology_sup]
    exact sup_eq_left.2 h₃
  · rw [inf_sup_openTopology]
    exact le_inf le_sup_left h₁
  · rw [inf_sup_openTopology]
    exact le_inf h₂ le_sup_left

section Subtopoi

open LeanPool.ToposTheoreticBridges

variable {C : Type u} [SmallCategory C]

/-- The subtopos of the presheaf topos `Sheaf ⊥ (Type u)` given by a topology `J` on `C`, the
`J`-sheaves, through lean-pool's `subtoposOrderIso`. -/
noncomputable def subtoposOfTopology (J : GrothendieckTopology C) :
    Subtopos (Sheaf (⊥ : GrothendieckTopology C) (Type u)) :=
  subtoposOrderIso ⊥ (OrderDual.toDual ⟨J, Set.mem_Ici.2 bot_le⟩)

/-- Subtopoi are ordered opposite to their topologies. -/
theorem subtoposOfTopology_le_iff {J K : GrothendieckTopology C} :
    subtoposOfTopology J ≤ subtoposOfTopology K ↔ K ≤ J := by
  unfold subtoposOfTopology
  rw [OrderIso.le_iff_le, OrderDual.toDual_le_toDual, Subtype.mk_le_mk]

/-- Every subtopos of the presheaf topos is the subtopos of some topology. -/
theorem exists_subtoposOfTopology_eq (S : Subtopos (Sheaf (⊥ : GrothendieckTopology C) (Type u))) :
    ∃ J, subtoposOfTopology J = S :=
  ⟨(OrderDual.ofDual ((subtoposOrderIso ⊥).symm S)).val, by
    unfold subtoposOfTopology
    exact (subtoposOrderIso ⊥).apply_symm_apply S⟩

/-- **The join of two subtopoi exists and is given by the infimum of their topologies**: the
subtopos of `J ⊓ K` is the least upper bound of those of `J` and `K`. -/
theorem isLUB_subtoposOfTopology_inf (J K : GrothendieckTopology C) :
    IsLUB {subtoposOfTopology J, subtoposOfTopology K} (subtoposOfTopology (J ⊓ K)) := by
  refine ⟨?_, fun S hS => ?_⟩
  · rintro _ (rfl | rfl)
    · exact subtoposOfTopology_le_iff.2 inf_le_left
    · exact subtoposOfTopology_le_iff.2 inf_le_right
  · obtain ⟨L, rfl⟩ := exists_subtoposOfTopology_eq S
    exact subtoposOfTopology_le_iff.2 (le_inf (subtoposOfTopology_le_iff.1 (hS (Or.inl rfl)))
      (subtoposOfTopology_le_iff.1 (hS (Or.inr rfl))))

/-- **The meet of two subtopoi exists and is given by the supremum of their topologies.** -/
theorem isGLB_subtoposOfTopology_sup (J K : GrothendieckTopology C) :
    IsGLB {subtoposOfTopology J, subtoposOfTopology K} (subtoposOfTopology (J ⊔ K)) := by
  refine ⟨?_, fun S hS => ?_⟩
  · rintro _ (rfl | rfl)
    · exact subtoposOfTopology_le_iff.2 le_sup_left
    · exact subtoposOfTopology_le_iff.2 le_sup_right
  · obtain ⟨L, rfl⟩ := exists_subtoposOfTopology_eq S
    exact subtoposOfTopology_le_iff.2 (sup_le (subtoposOfTopology_le_iff.1 (hS (Or.inl rfl)))
      (subtoposOfTopology_le_iff.1 (hS (Or.inr rfl))))

/-- **`o(U') ∨ o(U'') = o(U' ∨ U'')` for subtopoi**: the open subtopos of `U' ∨ U''` is the least
upper bound of the open subtopoi of `U'` and `U''`. -/
theorem isLUB_subtoposOfTopology_openTopology (U V : PresheafSubterminal C) :
    IsLUB {subtoposOfTopology (openTopology U), subtoposOfTopology (openTopology V)}
      (subtoposOfTopology (openTopology (U ⊔ V))) :=
  openTopology_sup U V ▸ isLUB_subtoposOfTopology_inf _ _

end Subtopoi

end Grothendieck.Folder161_2
