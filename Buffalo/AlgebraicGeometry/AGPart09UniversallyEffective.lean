/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart09StableOpenStacks
public import StacksFrontier.AlgebraicGeometry.Descent.Scheme.DescendedScheme
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 09: effective descent data and universally effective relations

Let `g : S' ⟶ S` be a faithfully flat quasi-compact morphism and `D` a descent datum relative to
`g`, with underlying scheme `X'` and relation `q₁, q₂ : X'' ⟶ X'`.

## Main results

* `Buffalo.AG.Part09.IsUniversallyEffective`: the relation `X'' ⇉ X'` is universally effective: a
  quotient `X' ⟶ X` exists with `X'' = X' ×_X X'`, and `X' ⟶ X` is an effective epimorphism after
  every base change.
* `Buffalo.AG.Part09.prop_16055_scheme`: `D` is effective if and only if the relation `X'' ⇉ X'` is
  universally effective.

## References

* the Buffalo lectures on algebraic geometry (1973), video `vuys5SNs2eQ` (4:27:35)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.DescentDatum

universe u

namespace Buffalo.AG.Part09

/-- A pair of morphisms `d₀, d₁ : R ⟶ X'` is a universally effective equivalence relation if there
is a morphism `p : X' ⟶ X` such that `R = X' ×_X X'` and such that `p` is an effective epimorphism
(`X` is the quotient of `X'` by `R`) and remains so after every base change `T ⟶ X`. -/
def IsUniversallyEffective {R X' : Scheme.{u}} (d₀ d₁ : R ⟶ X') : Prop :=
  ∃ (X : Scheme.{u}) (p : X' ⟶ X), IsPullback d₀ d₁ p p ∧
    ∀ {T Q : Scheme.{u}} (h : T ⟶ X) (a : Q ⟶ T) (b : Q ⟶ X'), IsPullback a b h p → EffectiveEpi a

variable {S S' : Scheme.{u}} {g : S' ⟶ S} (D : DescentDatum g)

/-- The structure morphism of `X''` over the second factor `S'`, read on `X'`. -/
theorem q₂_over_hom : q₂ D ≫ D.over.hom = pullback.snd (D.over.hom ≫ g) g := by
  rw [q₂, Category.assoc]
  exact DescentData.gluingPullbackIso_hom_snd D () ()

theorem q₁_over_hom : q₁ D ≫ D.over.hom ≫ g = q₂ D ≫ D.over.hom ≫ g := by
  rw [← Category.assoc (q₂ D), q₂_over_hom]
  exact pullback.condition

/-- Two points of `X'` with the same image in `S'` which are equivalent for the relation `X''` are
equal. -/
theorem eq_of_over_hom_eq {T : Scheme.{u}} (z : T ⟶ pullback (D.over.hom ≫ g) g)
    (h : z ≫ q₁ D ≫ D.over.hom = z ≫ q₂ D ≫ D.over.hom) : z ≫ q₁ D = z ≫ q₂ D := by
  have hz : z = (z ≫ q₁ D) ≫
      pullback.lift (𝟙 D.over.left) D.over.hom (Category.id_comp (D.over.hom ≫ g)) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id]
      rfl
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, h, q₂_over_hom]
  conv_rhs => rw [hz]
  rw [Category.assoc, lift_q₂, Category.comp_id]

/-- vuys5SNs2eQ-16055 (4:27:35) [prop] Let `g : S' ⟶ S` be faithfully flat and quasi-compact. A
descent datum on an `S'`-scheme `X'` is effective if and only if the equivalence relation
`X'' ⇉ X'` which it defines is universally effective: the quotient `X` of `X'` by `X''` exists,
`X'' = X' ×_X X'`, and this remains true after every base change `T ⟶ X`. -/
@[buffalo "vuys5SNs2eQ-16055"]
theorem prop_16055_scheme [Flat g] [Surjective g] [QuasiCompact g] :
    D.IsEffective ↔ IsUniversallyEffective (q₁ D) (q₂ D) := by
  rw [D.isEffective_iff_nonempty_descended]
  constructor
  · rintro ⟨Q⟩
    have hinv : q₂ D ≫ Q.proj = q₁ D ≫ Q.proj := by
      rw [q₂, Category.assoc]
      exact Q.proj_invariant
    refine ⟨Q.base.left, Q.proj, ?_, fun {T R} h a b hab => ?_⟩
    · have h₁ : IsPullback (q₂ D ≫ D.over.hom) (q₁ D) g (Q.proj ≫ Q.base.hom) := by
        rw [q₂_over_hom, ← Q.isPullback.w]
        exact (IsPullback.of_hasPullback (D.over.hom ≫ g) g).flip
      exact (h₁.of_right hinv Q.isPullback).flip
    · have : Flat Q.proj := MorphismProperty.of_isPullback (P := @Flat) Q.isPullback ‹_›
      have : Surjective Q.proj := MorphismProperty.of_isPullback (P := @Surjective) Q.isPullback ‹_›
      have : QuasiCompact Q.proj :=
        MorphismProperty.of_isPullback (P := @QuasiCompact) Q.isPullback ‹_›
      have : Flat a := MorphismProperty.of_isPullback (P := @Flat) hab.flip ‹_›
      have : Surjective a := MorphismProperty.of_isPullback (P := @Surjective) hab.flip ‹_›
      have : QuasiCompact a := MorphismProperty.of_isPullback (P := @QuasiCompact) hab.flip ‹_›
      infer_instance
  · rintro ⟨X, p, H, hp⟩
    have hpe : EffectiveEpi p := hp (𝟙 X) p (𝟙 _) (IsPullback.of_vert_isIso ⟨by simp⟩)
    let hX : X ⟶ S := EffectiveEpi.desc p (D.over.hom ≫ g) fun {T} g₁ g₂ e => by
      have h := congrArg (H.lift g₁ g₂ e ≫ ·) (q₁_over_hom D)
      simpa only [← Category.assoc, H.lift_fst, H.lift_snd] using h
    have hpX : p ≫ hX = D.over.hom ≫ g := EffectiveEpi.fac p _ _
    let u : D.over.left ⟶ pullback hX g := pullback.lift p D.over.hom hpX
    have hu₁ : u ≫ pullback.fst hX g = p := pullback.lift_fst _ _ _
    have hu₂ : u ≫ pullback.snd hX g = D.over.hom := pullback.lift_snd _ _ _
    have : Mono u := by
      refine ⟨fun a b hab => ?_⟩
      have h₁ : a ≫ p = b ≫ p := by rw [← hu₁, reassoc_of% hab]
      have h₂ : a ≫ D.over.hom = b ≫ D.over.hom := by rw [← hu₂, reassoc_of% hab]
      have h₃ := eq_of_over_hom_eq D (H.lift a b h₁) (by
        rw [H.lift_fst_assoc, H.lift_snd_assoc, h₂])
      rwa [H.lift_fst, H.lift_snd] at h₃
    have hsq : IsPullback (q₂ D ≫ u) (q₁ D) (pullback.fst hX g) p := by
      refine IsPullback.of_right (h₁₂ := pullback.snd hX g) (h₂₂ := hX) (v₁₃ := g) ?_ ?_
        (IsPullback.of_hasPullback hX g).flip
      · rw [Category.assoc, hu₂, q₂_over_hom, hpX]
        exact (IsPullback.of_hasPullback (D.over.hom ≫ g) g).flip
      · rw [Category.assoc, hu₁, H.w]
    have : EffectiveEpi (q₂ D ≫ u) := hp _ _ _ hsq
    have : StrongEpi u := strongEpi_of_strongEpi (q₂ D) u
    have : IsIso u := isIso_of_mono_of_strongEpi u
    refine ⟨{ base := Over.mk hX, proj := p, isPullback := ?_, proj_invariant := ?_ }⟩
    · exact (IsPullback.of_iso (IsPullback.of_hasPullback hX g).flip (asIso u).symm (Iso.refl _)
        (Iso.refl _) (Iso.refl _) (by simp [← hu₂]) (by simp [← hu₁]) (by simp) (by simp))
    · rw [← Category.assoc]
      exact H.w.symm

end Buffalo.AG.Part09
