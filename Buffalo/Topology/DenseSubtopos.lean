/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.SubtopoiSites
import Grothendieck.Attr

/-!
# Buffalo, topos theory: a subtopos which does not come from a subspace

On a topological space `Y`, declare that a family of open subsets of `U` covers `U` when its union
is dense in `U`. The sheaves for this topology form a subtopos of `Sh(Y)`. If `Y` is not empty and
if its points are closed and not open, for instance if `Y` is the real line, this subtopos is not
the image of `Sh(X)` for any continuous map `X → Y`: the direct image of the sheaf of all the
functions on `X` with two values is not separated for this topology as soon as `X` has a point.

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 0:17:39
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace Buffalo.Topos.Envelope

open Buffalo.Topos.Part03 Buffalo.Topos.Part06 LeanPool.ToposTheoreticBridges

noncomputable section

/-- The topology on the open subsets of `Y` for which the covering families of `U` are the families
whose union is dense in `U`. -/
def denseUnionTopology (Y : TopCat.{u}) : GrothendieckTopology (Opens Y) where
  sieves U := {S | ∀ p ∈ U, ∀ V : Opens Y, p ∈ V →
    ∃ (W : Opens Y) (g : W ⟶ U), S g ∧ ∃ q ∈ W, q ∈ V}
  top_mem' U p hp V hV := ⟨U, 𝟙 U, trivial, p, hp, hV⟩
  pullback_stable' U U' S f hS p hp V hV := by
    obtain ⟨W, g, hg, q, hq, hqV⟩ := hS p (f.le hp) (V ⊓ U') ⟨hV, hp⟩
    exact ⟨W ⊓ U', homOfLE inf_le_right, S.downward_closed hg (homOfLE inf_le_left), q,
      ⟨hq, hqV.2⟩, hqV.1⟩
  transitive' U S hS R hR p hp V hV := by
    obtain ⟨W, g, hg, q, hq, hqV⟩ := hS p hp V hV
    obtain ⟨W', g', hg', h⟩ := hR hg q hq V hqV
    exact ⟨W', g' ≫ g, hg', h⟩

lemma le_denseUnionTopology (Y : TopCat.{u}) :
    Opens.grothendieckTopology Y ≤ denseUnionTopology Y := fun U S hS p hp V hV => by
  obtain ⟨W, g, hg, hW⟩ := hS p hp
  exact ⟨W, g, hg, p, hW, hV⟩

/-- The subtopos of `Sh(Y)` formed by the sheaves for `denseUnionTopology Y`. -/
def denseUnionSubtopos (Y : TopCat.{u}) :
    Subtopos (Sheaf (Opens.grothendieckTopology Y) (Type u)) :=
  finerTopologyOrderIso _ (OrderDual.toDual ⟨_, le_denseUnionTopology Y⟩)

lemma denseUnionSubtopos_prop_iff {Y : TopCat.{u}}
    (F : Sheaf (Opens.grothendieckTopology Y) (Type u)) :
    (denseUnionSubtopos Y).prop F ↔ Presieve.IsSheaf (denseUnionTopology Y) F.obj :=
  (subtoposOrderIso_apply_prop_iff _ F).trans (isSheaf_iff_isSheaf_of_type _ _)

lemma empty_mem_denseUnionSubtopos (Y : TopCat.{u}) :
    (denseUnionSubtopos Y).prop (opensSheaf ⊥) := by
  refine (denseUnionSubtopos_prop_iff _).2 fun U S hS x _ => ?_
  have h : U ≤ ⊥ := fun p hp => by
    obtain ⟨W, g, hg, q, hq, -⟩ := hS p hp U hp
    exact ((leOfHom (x g hg)) hq :)
  exact ⟨homOfLE h, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- The sheaf of all the functions with two values. -/
def twoSheaf (X : TopCat.{u}) : Sheaf (Opens.grothendieckTopology X) (Type u) :=
  ⟨X.presheafToTypes fun _ => ULift.{u} Bool, TopCat.Presheaf.toTypes_isSheaf X _⟩

/-- ORG14LNb5gE-1059 (0:17:39) [prop], last clause: the subspaces of `Y` do not give all the
subtopoi of `Sh(Y)`. If `Y` is not empty and if its points are closed and not open, the subtopos
defined by the topology for which the covering families are those with a dense union is not the
image of the direct image functor of a continuous map `f : X → Y`. -/
@[buffalo "ORG14LNb5gE-1059"]
theorem denseUnionSubtopos_ne {Y : TopCat.{u}} [T1Space Y] [Nonempty Y]
    (hY : ∀ y : Y, ¬ IsOpen {y}) {X : TopCat.{u}} (f : X ⟶ Y) :
    (denseUnionSubtopos Y).prop ≠ (topMorOfContinuous f).dir.essImage := by
  intro h
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · have h1 := empty_mem_denseUnionSubtopos Y
    rw [h] at h1
    obtain ⟨F, ⟨e⟩⟩ := h1
    have hbot : (Opens.map f).obj ⊤ = ⊥ := Opens.ext (Set.eq_empty_of_isEmpty _)
    have hu : Unique (F.obj.obj (op ⊥)) :=
      Types.isTerminalEquivUnique _ (TopCat.Sheaf.isTerminalOfEmpty F)
    let s : F.obj.obj (op ((Opens.map f).obj ⊤)) := hbot ▸ hu.default
    have t : (⊤ : Opens Y) ⟶ ⊥ := e.hom.hom.app (op ⊤) s
    exact leOfHom t (show Classical.arbitrary Y ∈ ⊤ from trivial)
  · have h1 : (topMorOfContinuous f).dir.essImage ((topMorOfContinuous f).dir.obj (twoSheaf X)) :=
      ⟨_, ⟨Iso.refl _⟩⟩
    rw [← h, denseUnionSubtopos_prop_iff] at h1
    let S : Sieve (⊤ : Opens Y) :=
      { arrows := fun W _ => f x ∉ W
        downward_closed := fun h g hg => h (g.le hg) }
    have hS : S ∈ denseUnionTopology Y ⊤ := fun p _ V hV => by
      have h2 : ∃ q ∈ V, q ≠ f x := by
        by_contra h3
        push Not at h3
        refine hY (f x) ?_
        have h4 : (V : Set Y) = {f x} := Set.eq_singleton_iff_unique_mem.2 ⟨h3 p hV ▸ hV, h3⟩
        exact h4 ▸ V.isOpen
      obtain ⟨q, hq, hqx⟩ := h2
      exact ⟨⟨{f x}ᶜ, isClosed_singleton.isOpen_compl⟩, homOfLE le_top, fun h => h rfl, q, hqx, hq⟩
    let a : (Opens.map f).obj ⊤ → ULift.{u} Bool := fun _ => ⟨true⟩
    let b : (Opens.map f).obj ⊤ → ULift.{u} Bool := by
      classical exact fun z => ⟨decide (f z.val ≠ f x)⟩
    have h5 : a = b := (h1 S hS).isSeparatedFor.ext (t₁ := a) (t₂ := b) fun W g hg => by
      funext z
      have hz : f z.val ≠ f x := fun e => hg (e ▸ z.property)
      exact congrArg ULift.up (@decide_eq_true _ (_) hz).symm
    have h6 := congrArg ULift.down (congrFun h5 ⟨x, trivial⟩)
    simp [a, b] at h6

/-- On the real line there is a subtopos of the topos of sheaves which is not the image of the
topos of sheaves of a subspace, nor of any space over the line. -/
theorem exists_subtopos_real : ∃ S : Subtopos (TopCat.Sheaf Type (TopCat.of ℝ)),
    ∀ (X : TopCat.{0}) (f : X ⟶ TopCat.of ℝ), S.prop ≠ (topMorOfContinuous f).dir.essImage :=
  have : T1Space (TopCat.of ℝ) := inferInstanceAs (T1Space ℝ)
  have : Nonempty (TopCat.of ℝ) := inferInstanceAs (Nonempty ℝ)
  ⟨denseUnionSubtopos _, fun _ f => denseUnionSubtopos_ne (fun y => not_isOpen_singleton (X := ℝ) y)
    f⟩

end

end Buffalo.Topos.Envelope
