/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.RankPullbackFree
public import StacksFrontier.AlgebraicGeometry.PicardScheme.PicardSequenceSplitExact.DescentGluing
public import StacksFrontier.AlgebraicGeometry.Divisors.Norm.Basic
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 08: descent of locally free modules, with the rank

## Main results

* `Buffalo.AG.Part08.finiteLocallyFreeRank_pullback`: the rank of an inverse image.
* `Buffalo.AG.Part08.prop_3556_scheme`: for a faithfully flat quasi-compact base change, a
  quasi-coherent module is locally free of finite type, of rank `n`, or invertible, if and only if
  its inverse image is.
* `Buffalo.AG.Part08.prop_3752_scheme`: locally free of finite type means flat of finite
  presentation.

## References

* the Buffalo lectures on algebraic geometry (1973), video `vuys5SNs2eQ` (0:59:16, 1:02:32)
* Stacks Project, tags 05B2, 05P2 and 0B8L
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TopologicalSpace

universe u

namespace Buffalo.AG.Part08

/-- The inverse image of a module which is locally free of finite type is locally free of finite
type. -/
theorem isFiniteLocallyFree_pullback {Y X : Scheme.{u}} (g : Y ⟶ X) (M : X.Modules)
    (h : SheafOfModules.IsFiniteLocallyFree.{u, u, u} M) :
    SheafOfModules.IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback g).obj M) := by
  obtain ⟨q, hq, hf⟩ := h.exists_isFiniteLocallyFreeData
  obtain ⟨q', hq', e, -, hI⟩ :=
    Stacks.Divisors.local_generators_pullback g.base g.toRingCatSheafHom M q hq
  refine ⟨q', hq', ⟨fun i => ⟨?_⟩⟩⟩
  rw [hI i]
  exact (hf.isFiniteType (e i)).finite

/-- The rank of the inverse image `g^* M` at `y` is the rank of `M` at `g y`. -/
theorem finiteLocallyFreeRank_pullback {Y X : Scheme.{u}} (g : Y ⟶ X) (M : X.Modules)
    [SheafOfModules.IsFiniteLocallyFree.{u, u, u} M]
    [SheafOfModules.IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback g).obj M)] (y : Y) :
    finiteLocallyFreeRank ((Scheme.Modules.pullback g).obj M) y =
      finiteLocallyFreeRank M (g y) := by
  obtain ⟨V, hV, -, I, ⟨eI⟩, ⟨eV⟩⟩ :=
    exists_free_nbhd_of_mem_rankStratum M _ (g y) ((mem_rankStratum M).2 rfl)
  obtain ⟨W, hW, -, J, ⟨eJ⟩, ⟨eW⟩⟩ :=
    exists_free_nbhd_of_mem_rankStratum ((Scheme.Modules.pullback g).obj M) _ y
      ((mem_rankStratum _).2 rfl)
  have hy : y ∈ g ⁻¹ᵁ V := hV
  have hcard : Nat.card J = Nat.card I := congrArg Cardinal.toNat <|
    LocallyFreeRank.Trivialization.rank_eq_of_mem Y.toTopCat Y.sheaf
      (LocallyFreeRank.scheme_stalksNontrivial Y) ((Scheme.Modules.pullback g).obj M) y hW hy
      (trivializationOfRestrictIso _ _ J (restrictIsoFreeOfOverIso _ W J eW))
      (trivializationOfRestrictIso _ _ I
        (restrictPullbackIsoFree M g V I (restrictIsoFreeOfOverIso M V I eV)))
  rwa [Nat.card_congr eI, Nat.card_congr eJ, Nat.card_fin, Nat.card_fin] at hcard

/-- vuys5SNs2eQ-3556 (0:59:16) [prop] Let `g : Y ⟶ X` be faithfully flat and quasi-compact and `F` a
quasi-coherent module on `X`. Then `F` is locally free of finite type, resp. locally free of finite
type and of rank `n`, resp. invertible, if and only if `g^* F` is. -/
@[buffalo "vuys5SNs2eQ-3556"]
theorem prop_3556_scheme {Y X : Scheme.{u}} (g : Y ⟶ X) [Flat g] [Surjective g] [QuasiCompact g]
    (F : X.Modules) [hF : F.IsQuasicoherent] :
    (SheafOfModules.IsFiniteLocallyFree.{u, u, u} F ↔
      SheafOfModules.IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback g).obj F)) ∧
    (∀ n : ℕ, (∃ _ : SheafOfModules.IsFiniteLocallyFree.{u, u, u} F,
        ∀ x, finiteLocallyFreeRank F x = n) ↔
      ∃ _ : SheafOfModules.IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback g).obj F),
        ∀ y, finiteLocallyFreeRank ((Scheme.Modules.pullback g).obj F) y = n) ∧
    (Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property F ↔
      Stacks.SheafOfModules.IsInvertible Y.presheaf Y.ringCatSheaf.property
        ((Scheme.Modules.pullback g).obj F)) := by
  let 𝒰 : X.Cover Scheme.fpqcPrecoverage.{u} :=
    { I₀ := PUnit.{u + 1}
      X := fun _ => Y
      f := fun _ => g
      mem₀ := by
        change Presieve.ofArrows (fun _ : PUnit.{u + 1} => Y) (fun _ => g) ∈ _
        rw [Presieve.ofArrows_pUnit]
        exact g.singleton_mem_fpqcPrecoverage }
  have h₁ : SheafOfModules.IsFiniteLocallyFree.{u, u, u} F ↔
      SheafOfModules.IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback g).obj F) :=
    ⟨isFiniteLocallyFree_pullback g F, fun h => isFiniteLocallyFree_of_pullback_fpqcCover F 𝒰
      fun _ => h⟩
  refine ⟨h₁, fun n => ⟨?_, ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rintro ⟨h, hn⟩
    have h' := h₁.1 h
    exact ⟨h', fun y => (finiteLocallyFreeRank_pullback g F y).trans (hn _)⟩
  · rintro ⟨h', hn⟩
    have h := h₁.2 h'
    refine ⟨h, fun x => ?_⟩
    obtain ⟨y, rfl⟩ := g.surjective x
    exact (finiteLocallyFreeRank_pullback g F y).symm.trans (hn y)
  · exact Stacks.InvertiblePullback.isInvertible_pullback_ringCatSheaf g F
  · exact Stacks.Picard.isInvertible_of_pullback_fpqcCover F hF 𝒰 fun _ => h

/-- vuys5SNs2eQ-3752 (1:02:32) [prop] A module on a scheme is locally free of finite type if and
only if it is flat and of finite presentation; for quasi-coherent modules this property, and the
rank, descend along a faithfully flat quasi-compact morphism. -/
@[buffalo "vuys5SNs2eQ-3752"]
theorem prop_3752_scheme {X : Scheme.{u}} (F : X.Modules) :
    (SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) F ↔
      SheafOfModules.IsFlat.{u, u, u, u} (O := X.sheaf) F ∧ F.IsFinitePresentation) ∧
    ∀ {Y : Scheme.{u}} (g : Y ⟶ X) [Flat g] [Surjective g] [QuasiCompact g] [F.IsQuasicoherent]
      (_ : SheafOfModules.IsFiniteLocallyFree.{u, u, u} ((Scheme.Modules.pullback g).obj F)),
      ∃ _ : SheafOfModules.IsFiniteLocallyFree.{u, u, u} F,
        ∀ y, finiteLocallyFreeRank F (g y) =
          finiteLocallyFreeRank ((Scheme.Modules.pullback g).obj F) y := by
  refine ⟨SheafOfModules.isFiniteLocallyFree_iff_isFlat_and_isFinitePresentation F, ?_⟩
  intro Y g _ _ _ _ h'
  have h := (prop_3556_scheme g F).1.2 h'
  exact ⟨h, fun y => (finiteLocallyFreeRank_pullback g F y).symm⟩

end Buffalo.AG.Part08
