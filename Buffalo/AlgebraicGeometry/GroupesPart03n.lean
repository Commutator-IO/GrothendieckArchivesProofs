/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ReducedProduct
public import Buffalo.AlgebraicGeometry.GroupesPart03m
import Grothendieck.Attr

/-!
# Buffalo lectures, algebraic groups, part 3: orbit maps after reduction

Entry `3ULFIl_2Wis-16295` of `docs/buffalo-groupes/index.tex` (session of 9 July 1973).

## Main results

* `orbit_flat_reduced`: over a perfect field, an orbit map `G → X` which reaches a maximal point
  of `X` induces a flat morphism `G_red → X_red`.

## Implementation notes

Over a perfect field `G_red` is a subgroup of `G`, and the product of two reduced schemes is
reduced, so `G_red` acts on `X_red`; the result is `orbit_flat` for this action.

## References

* the Buffalo lectures on algebraic groups (1973), video `3ULFIl_2Wis`
-/

@[expose] public section

namespace Buffalo.Groupes.Part03

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry CartesianMonoidalCategory
  MonoidalCategory MonObj Topology TopologicalSpace

universe u

variable {k : Type u} [Field k]

/-- The ideal of the reduction of a scheme. -/
noncomputable abbrev redIdeal (X : Over (Spec (.of k))) : X.left.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⊤

/-- A morphism from a reduced scheme factors through the reduction of its target. -/
theorem exists_lift_nilradical {T : Over (Spec (.of k))} [IsReduced T.left]
    {X : Over (Spec (.of k))} (f : T ⟶ X) :
    ∃ g : T ⟶ Over.mk ((redIdeal X).subschemeι ≫ X.hom),
      g ≫ Over.homMk (redIdeal X).subschemeι = f := by
  have h : (redIdeal X).subschemeι.ker ≤ f.left.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, show redIdeal X = X.left.nilradical by
      rw [redIdeal, Scheme.nilradical, ← Scheme.IdealSheafData.vanishingIdeal_support,
        Scheme.IdealSheafData.support_bot], Scheme.Hom.ker, Scheme.IdealSheafData.le_ofIdeals_iff]
    intro U x hx
    change x ∈ nilradical Γ(X.left, U) at hx
    exact (IsNilpotent.map (mem_nilradical.mp hx) (f.left.app U).hom).eq_zero
  refine ⟨Over.homMk (IsClosedImmersion.lift _ f.left h) ?_, ?_⟩
  · change _ ≫ _ ≫ _ = _
    rw [IsClosedImmersion.lift_fac_assoc, Over.w]
  · ext1
    exact IsClosedImmersion.lift_fac _ _ _

variable (X : Over (Spec (.of k)))

/-- The reduction of a scheme over a field. -/
noncomputable def red : Over (Spec (.of k)) := Over.mk ((redIdeal X).subschemeι ≫ X.hom)

/-- The closed immersion of the reduction. -/
noncomputable def redι : red X ⟶ X := Over.homMk (redIdeal X).subschemeι

instance : IsClosedImmersion (redι X).left :=
  inferInstanceAs (IsClosedImmersion (redIdeal X).subschemeι)

instance : Mono (redι X) := (Over.forget _).mono_of_mono_map
  (inferInstanceAs (Mono (redIdeal X).subschemeι))

instance : IsReduced (red X).left := by
  change IsReduced (redIdeal X).subscheme
  infer_instance

theorem redι_surjective : Surjective (redι X).left := by
  refine ⟨fun x ↦ ?_⟩
  have : Set.range (redIdeal X).subschemeι = Set.univ := by
    rw [Scheme.IdealSheafData.range_subschemeι]
    simp
  exact (this.symm ▸ Set.mem_univ x : x ∈ Set.range (redIdeal X).subschemeι)

section Action

variable {G H : Over (Spec (.of k))} [GrpObj G] [GrpObj H] [ModObj G X]

/-- The action of `H` on the reduction of `X`, for a reduced group `H` over a perfect field with a
homomorphism to a group acting on `X`. -/
theorem exists_action_red [PerfectField k] [IsReduced H.left] (i : H ⟶ G) [IsMonHom i] :
    ∃ _ : ModObj H (red X), (γ[H, red X] : H ⊗ red X ⟶ red X) ≫ redι X =
      (fst H (red X) ≫ i) • (snd H (red X) ≫ redι X) := by
  have hr : IsReduced (H ⊗ red X).left :=
    isReduced_pullback_over_perfectField H.hom (red X).hom
  obtain ⟨a, ha⟩ := exists_lift_nilradical ((fst H (red X) ≫ i) • (snd H (red X) ≫ redι X))
  change H ⊗ red X ⟶ red X at a
  change a ≫ redι X = _ at ha
  -- the action on points
  have key : ∀ {T : Over (Spec (.of k))} (h : T ⟶ H) (y : T ⟶ red X),
      (lift h y ≫ a) ≫ redι X = (h ≫ i) • (y ≫ redι X) := fun h y ↦ by
    rw [Category.assoc, ha, ModObj.comp_smul]
    simp
  refine ⟨{ smul := a, one_smul := ?_, mul_smul := ?_ }, ha⟩
  · rw [← cancel_mono (redι X)]
    change (η ▷ red X ≫ a) ≫ _ = (λ_ (red X)).hom ≫ _
    have h1 : η[H] ▷ red X = lift 1 (snd _ _) := by
      ext1
      · rw [whiskerRight_fst, lift_fst, Hom.one_def]
        exact congrArg (· ≫ η[H]) (toUnit_unique _ _)
      · simp
    rw [h1, key, one_comp, one_smul]
    rfl
  · rw [← cancel_mono (redι X)]
    change (μ ▷ red X ≫ a) ≫ _ = ((α_ H H (red X)).hom ≫ H ◁ a ≫ a) ≫ _
    have h1 : μ[H] ▷ red X = lift ((fst _ _ ≫ fst _ _) * (fst _ _ ≫ snd _ _)) (snd _ _) := by
      ext1
      · rw [lift_fst, ← comp_mul, whiskerRight_fst]
        simp [Hom.mul_def]
      · simp
    have h2 : (α_ H H (red X)).hom ≫ H ◁ a = lift (fst _ _ ≫ fst _ _)
        (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ a) := by
      ext1
      · simp
      · rw [lift_snd, Category.assoc, whiskerLeft_snd, ← Category.assoc]
        congr 1
        ext1 <;> simp
    rw [h1, key, ← Category.assoc, h2, key, key, mul_comp, mul_smul]

variable {X}

/-- 3ULFIl_2Wis-16295 (4:31:35) [prop] Over a perfect field, if the map `G → X`, `g ↦ g x`, reaches
a maximal point of `X`, the morphism `G_red → X_red` which it induces is flat. -/
@[buffalo "3ULFIl_2Wis-16295"]
theorem orbit_flat_reduced [PerfectField k] (x : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (h : ∃ y ∈ genericPoints X.left, y ∈ Set.range (orbit G x).left) :
    ∃ f : red G ⟶ red X, f ≫ redι X = redι G ≫ orbit G x ∧ Flat f.left := by
  obtain ⟨H, e, he⟩ := Part02.reduced_subgroup (k := k) ⟨G⟩
  let i : H.carrier.X ⟶ G := H.ι.hom.hom
  let e : red G ≅ H.carrier.X := e
  change redι G = e.hom ≫ i at he
  have h0 : IsReduced ((Over.forget (Spec (.of k))).obj (red G)) :=
    inferInstanceAs (IsReduced (red G).left)
  have h1 : IsReduced H.carrier.X.left :=
    isReduced_of_isOpenImmersion ((Over.forget _).mapIso e).inv
  obtain ⟨_, ha⟩ := exists_action_red X i
  have h2 : IsReduced (𝟙_ (Over (Spec (.of k)))).left :=
    inferInstanceAs (IsReduced (Spec (.of k)))
  obtain ⟨x', hx'⟩ := exists_lift_nilradical x
  change 𝟙_ _ ⟶ red X at x'
  change x' ≫ redι X = x at hx'
  have h3 : orbit H.carrier.X x' ≫ redι X = i ≫ orbit G x := by
    have h4 : orbit H.carrier.X x' = lift (𝟙 _) (toUnit _ ≫ x') ≫ γ[H.carrier.X, red X] := rfl
    rw [h4, Category.assoc, ha, orbit, ModObj.comp_smul, ModObj.comp_smul]
    simp [hx']
  obtain ⟨y, hy, g, rfl⟩ := h
  obtain ⟨g', rfl⟩ := (redι_surjective G).surj g
  have h5 : (redι X).left ((orbit H.carrier.X x').left (e.hom.left g')) =
      (orbit G x).left ((redι G).left g') := by
    simp only [← Scheme.Hom.comp_apply, ← Over.comp_left, he, Category.assoc, h3]
  have h6 : Flat (orbit H.carrier.X x').left := by
    refine orbit_flat H.carrier.X x' ⟨_, mem_genericPoints_iff.2 fun z hz ↦ ?_, e.hom.left g', rfl⟩
    refine (redι X).left.isEmbedding.injective ?_
    rw [h5]
    exact mem_genericPoints_iff.1 hy _ (h5 ▸ hz.map (redι X).left.continuous)
  have h7 : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget _).map e.hom))
  refine ⟨e.hom ≫ orbit H.carrier.X x', by rw [Category.assoc, h3, he, Category.assoc], ?_⟩
  rw [Over.comp_left]
  infer_instance

end Action

end Buffalo.Groupes.Part03
