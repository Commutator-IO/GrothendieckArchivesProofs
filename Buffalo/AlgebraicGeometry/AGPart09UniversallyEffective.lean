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

Let `g : S' ⟶ S` be a morphism and `D` a descent datum relative to `g`, with underlying scheme `X'`
and relation `q₁, q₂ : X'' ⟶ X'`.

## Main results

* `Buffalo.AG.Part09.IsUniversallyEffective`: the relation `X'' ⇉ X'` is universally effective: a
  quotient `X' ⟶ X` exists with `X'' = X' ×_X X'`, and `X' ⟶ X` is an effective epimorphism after
  every base change.
* `Buffalo.AG.Part09.isEffective_of_isUniversallyEffective`: if the relation `X'' ⇉ X'` is
  universally effective, then `D` is effective. There is no condition on `g`.
* `Buffalo.AG.Part09.prop_16055_scheme`: for `g` faithfully flat and quasi-compact, `D` is effective
  if and only if the relation `X'' ⇉ X'` is universally effective.
* `Buffalo.AG.Part09.prop_16055_iff`: for a given `g`, this equivalence holds for all descent data
  if and only if the relation `S' ×_S S' ⇉ S'` is universally effective.

## Implementation notes

The last result says which condition on `g` is needed. The descent datum of `S` itself is always
effective, and its relation is `S' ×_S S' ⇉ S'`; so the equivalence needs that this relation is
universally effective, and this is enough. A faithfully flat quasi-compact `g` has this property.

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

/-- If the relation `X'' ⇉ X'` of a descent datum `D` is universally effective, then `D` is
effective. There is no condition on the morphism `g`. -/
theorem isEffective_of_isUniversallyEffective (h : IsUniversallyEffective (q₁ D) (q₂ D)) :
    D.IsEffective := by
  rw [D.isEffective_iff_nonempty_descended]
  obtain ⟨X, p, H, hp⟩ := h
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

/-- Two morphisms `p` and `p'` with the same source, which identify the same pairs of points, have
the same kernel pair. -/
theorem isPullback_of_forall {R Z X X₁ : Scheme.{u}} {d₀ d₁ : R ⟶ Z} {p : Z ⟶ X} {p' : Z ⟶ X₁}
    (H : IsPullback d₀ d₁ p p)
    (h : ∀ {T : Scheme.{u}} (a b : T ⟶ Z), a ≫ p = b ≫ p ↔ a ≫ p' = b ≫ p') :
    IsPullback d₀ d₁ p' p' :=
  ⟨⟨(h d₀ d₁).1 H.w⟩, ⟨PullbackCone.IsLimit.mk _
    (fun c => H.lift c.fst c.snd ((h _ _).2 c.condition))
    (fun _ => H.lift_fst _ _ _) (fun _ => H.lift_snd _ _ _)
    fun _ _ h₁ h₂ => H.hom_ext (h₁.trans (H.lift_fst _ _ _).symm)
      (h₂.trans (H.lift_snd _ _ _).symm)⟩⟩

/-- Two morphisms with the same kernel pair identify the same pairs of points. -/
theorem comp_eq_comp_iff {R Z X X₁ T : Scheme.{u}} {d₀ d₁ : R ⟶ Z} {p : Z ⟶ X} {p' : Z ⟶ X₁}
    (H : IsPullback d₀ d₁ p p) (H' : IsPullback d₀ d₁ p' p') (a b : T ⟶ Z) :
    a ≫ p = b ≫ p ↔ a ≫ p' = b ≫ p' := by
  constructor
  · intro h
    rw [← H.lift_fst a b h, Category.assoc, H'.w, ← Category.assoc, H.lift_snd]
  · intro h
    rw [← H'.lift_fst a b h, Category.assoc, H.w, ← Category.assoc, H'.lift_snd]

/-- For a descended scheme, `X''` is the kernel pair of the projection `X' ⟶ X`. -/
theorem isPullback_proj (Q : D.Descended) : IsPullback (q₁ D) (q₂ D) Q.proj Q.proj :=
  Q.isPullback_legs.flip

/-- If the relation `S' ×_S S' ⇉ S'` is universally effective, then the relation `X'' ⇉ X'` of an
effective descent datum relative to `g : S' ⟶ S` is universally effective. -/
theorem isUniversallyEffective_of_isEffective
    (hg : IsUniversallyEffective (pullback.fst g g) (pullback.snd g g)) (hD : D.IsEffective) :
    IsUniversallyEffective (q₁ D) (q₂ D) := by
  obtain ⟨Q⟩ := D.isEffective_iff_nonempty_descended.1 hD
  obtain ⟨S₁, p₀, H₀, hp₀⟩ := hg
  have hpe : EffectiveEpi p₀ := hp₀ (𝟙 S₁) p₀ (𝟙 _) (IsPullback.of_vert_isIso ⟨by simp⟩)
  have hiff : ∀ {T : Scheme.{u}} (a b : T ⟶ S'), a ≫ g = b ≫ g ↔ a ≫ p₀ = b ≫ p₀ :=
    fun a b => comp_eq_comp_iff (IsPullback.of_hasPullback g g) H₀ a b
  let m : S₁ ⟶ S := EffectiveEpi.desc p₀ g fun a b e => (hiff a b).2 e
  have hm : p₀ ≫ m = g := EffectiveEpi.fac p₀ _ _
  have hw : Q.proj ≫ Q.base.hom = (D.over.hom ≫ p₀) ≫ m := by
    rw [Category.assoc, hm]
    exact Q.isPullback.w.symm
  let p₁ : D.over.left ⟶ pullback Q.base.hom m := pullback.lift Q.proj (D.over.hom ≫ p₀) hw
  have h₁ : p₁ ≫ pullback.fst Q.base.hom m = Q.proj := pullback.lift_fst _ _ _
  have h₂ : p₁ ≫ pullback.snd Q.base.hom m = D.over.hom ≫ p₀ := pullback.lift_snd _ _ _
  have hsq : IsPullback p₁ D.over.hom (pullback.snd Q.base.hom m) p₀ := by
    refine IsPullback.of_right (h₁₂ := pullback.fst Q.base.hom m) (h₂₂ := m)
      (v₁₃ := Q.base.hom) ?_ h₂ (IsPullback.of_hasPullback Q.base.hom m)
    rw [h₁, hm]
    exact Q.isPullback.flip
  refine ⟨_, p₁, isPullback_of_forall (isPullback_proj D Q) fun a b => ⟨fun h => ?_, fun h => ?_⟩,
    fun h a b hab => hp₀ _ a _ (hab.paste_vert hsq)⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, h₁, h]
    · rw [Category.assoc, Category.assoc, h₂, ← Category.assoc, ← Category.assoc, ← hiff,
        Category.assoc, Category.assoc, Q.isPullback.w, reassoc_of% h]
  · rw [← h₁, reassoc_of% h]

/-- The relation `S' ×_S S' ⇉ S'` of a faithfully flat quasi-compact morphism is universally
effective, with quotient `S`. -/
theorem isUniversallyEffective_of_flat [Flat g] [Surjective g] [QuasiCompact g] :
    IsUniversallyEffective (pullback.fst g g) (pullback.snd g g) := by
  refine ⟨S, g, IsPullback.of_hasPullback g g, fun h a b hab => ?_⟩
  have : Flat a := MorphismProperty.of_isPullback (P := @Flat) hab.flip ‹_›
  have : Surjective a := MorphismProperty.of_isPullback (P := @Surjective) hab.flip ‹_›
  have : QuasiCompact a := MorphismProperty.of_isPullback (P := @QuasiCompact) hab.flip ‹_›
  infer_instance

/-- vuys5SNs2eQ-16055 (4:27:35) [prop] Let `g : S' ⟶ S` be faithfully flat and quasi-compact. A
descent datum on an `S'`-scheme `X'` is effective if and only if the equivalence relation
`X'' ⇉ X'` which it defines is universally effective: the quotient `X` of `X'` by `X''` exists,
`X'' = X' ×_X X'`, and this remains true after every base change `T ⟶ X`. -/
@[buffalo "vuys5SNs2eQ-16055"]
theorem prop_16055_scheme [Flat g] [Surjective g] [QuasiCompact g] :
    D.IsEffective ↔ IsUniversallyEffective (q₁ D) (q₂ D) :=
  ⟨isUniversallyEffective_of_isEffective D isUniversallyEffective_of_flat,
    isEffective_of_isUniversallyEffective D⟩

/-- vuys5SNs2eQ-16055 (4:27:35) [prop] (the condition on `g`) Let `g : S' ⟶ S` be a morphism of
schemes. The following are equivalent: every descent datum relative to `g` is effective if and only
if the equivalence relation which it defines is universally effective; the equivalence relation
`S' ×_S S' ⇉ S'` is universally effective. -/
@[buffalo "vuys5SNs2eQ-16055"]
theorem prop_16055_iff (g : S' ⟶ S) :
    (∀ D : DescentDatum g, D.IsEffective ↔ IsUniversallyEffective (q₁ D) (q₂ D)) ↔
      IsUniversallyEffective (pullback.fst g g) (pullback.snd g g) := by
  refine ⟨fun h => ?_, fun hg D => ⟨isUniversallyEffective_of_isEffective D hg,
    isEffective_of_isUniversallyEffective D⟩⟩
  let D : DescentDatum g := (DescentData.canonicalFunctor g).obj (Over.mk (𝟙 S))
  let Q : D.Descended := Descended.ofIso (U := Over.mk (𝟙 S)) (Iso.refl _)
  let r : D.over.left ⟶ S := Q.proj
  have hQ : IsPullback D.over.hom r g (𝟙 S) := Q.isPullback
  have hr : IsPullback (q₁ D) (q₂ D) r r := isPullback_proj D Q
  have he : IsIso D.over.hom := hQ.isIso_fst_of_isIso
  obtain ⟨X, p, H, hp⟩ := (h D).1 Q.isEffective
  refine ⟨X, inv D.over.hom ≫ p, isPullback_of_forall (IsPullback.of_hasPullback g g)
    fun {T} a b => ?_, fun h a b hab => ?_⟩
  · have hi : inv D.over.hom ≫ r = g := by
      rw [IsIso.inv_comp_eq, hQ.w, Category.comp_id]
    have := comp_eq_comp_iff hr H (a ≫ inv D.over.hom) (b ≫ inv D.over.hom)
    simpa only [Category.assoc, hi] using this
  · have hv : IsPullback (inv D.over.hom ≫ p) (inv D.over.hom) (𝟙 X) p :=
      IsPullback.of_vert_isIso ⟨by simp⟩
    exact hp _ a _ (hab.paste_vert hv)

end Buffalo.AG.Part09
