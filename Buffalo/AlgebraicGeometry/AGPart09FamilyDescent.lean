/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import StacksFrontier.AlgebraicGeometry.Descent.EffectivityAlongCoproduct
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 09: descent relative to a family

Let `S'_i ⟶ S` be a family of morphisms of schemes and `S' = ∐ S'_i`.

## Main results

* `Buffalo.AG.Part09.prop_20831_square`: `S' ×_S S' = ∐ S'_i ×_S S'_j`.
* `Buffalo.AG.Part09.prop_20831_over`: an `S'`-scheme is the coproduct of its inverse images on the
  `S'_i`, and the inverse image on `S'_i` of a coproduct of `S'_i`-schemes is the given one.
* `Buffalo.AG.Part09.prop_20831_scheme`: descent data relative to the family are the descent data
  relative to `S' ⟶ S`, and one is effective if and only if the other is.

The equivalence is that of the Stacks development (tag 023X).

## References

* the Buffalo lectures on algebraic geometry (1973), video `3ULFIl_2Wis` (5:47:11)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe v u

namespace Buffalo.AG.Part09

variable {I : Type v} [Small.{u} I] {S : Scheme.{u}} {X : I → Scheme.{u}}

/-- 3ULFIl_2Wis-20831 (5:47:11) [prop] (the fibre square) For a family `S'_i ⟶ S` of schemes and
`S' = ∐ S'_i`, the scheme `S' ×_S S'` is the coproduct of the `S'_i ×_S S'_j`. -/
@[buffalo "3ULFIl_2Wis-20831"]
theorem prop_20831_square (f : ∀ i, X i ⟶ S) :
    Nonempty (IsColimit (Cofan.mk (pullback (Sigma.desc f) (Sigma.desc f))
      fun p : I × I => pullback.map (f p.1) (f p.2) (Sigma.desc f) (Sigma.desc f) (Sigma.ι X p.1)
        (Sigma.ι X p.2) (𝟙 S) (by simp) (by simp))) :=
  (isUniversalColimit_sigmaCofan X).nonempty_isColimit_prod_of_isPullback
    (isUniversalColimit_sigmaCofan X) f f (Sigma.desc f) (Sigma.desc f)
    (fun i j => IsPullback.of_hasPullback (f i) (f j)) (IsPullback.of_hasPullback _ _)
    (Iso.refl _) (fun i => Sigma.ι_comp_desc _ _) (fun i => Sigma.ι_comp_desc _ _)
    (fun i j => by simp [Cofan.inj]) (fun i j => by simp [Cofan.inj])

/-- The inverse image on `X i` of a coproduct of schemes over the `X i` is the `i`-th scheme. -/
theorem isPullback_sigma {V : I → Scheme.{u}} (h : ∀ i, V i ⟶ X i) (i : I) :
    IsPullback (h i) (Sigma.ι V i) (Sigma.ι X i) (Limits.Sigma.map h) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (by simp)
  have e (j : I) (z : V j) : Limits.Sigma.map h (Sigma.ι V j z) = Sigma.ι X j (h j z) :=
    congrArg (fun g : V j ⟶ ∐ X => g z) (Sigma.ι_map h j)
  ext y
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨j, z, rfl⟩ := (AlgebraicGeometry.sigmaOpenCover V).exists_eq y
    have heq : Sigma.ι X i x = Sigma.ι X j (h j z) := Eq.trans hx (e j z)
    have hij : i = j := congrArg Sigma.fst ((AlgebraicGeometry.sigmaι_eq_iff X i j x (h j z)).1 heq)
    subst hij
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨h i z, (e i z).symm⟩

/-- 3ULFIl_2Wis-20831 (5:47:11) [prop] (schemes over a coproduct) A scheme `W` over `S' = ∐ S'_i`
is the coproduct of its inverse images on the `S'_i`; the inverse image on `S'_i` of the coproduct
of a family of `S'_i`-schemes `V_i` is `V_i`. -/
@[buffalo "3ULFIl_2Wis-20831"]
theorem prop_20831_over (X : I → Scheme.{u}) :
    (∀ W : Over (∐ X), IsIso (Sigma.desc fun i => pullback.fst W.hom (Sigma.ι X i))) ∧
      ∀ (V : I → Scheme.{u}) (h : ∀ i, V i ⟶ X i) (i : I),
        IsPullback (Sigma.ι V i) (h i) (Limits.Sigma.map h) (Sigma.ι X i) := by
  refine ⟨fun W => ?_, fun V h i => (isPullback_sigma h i).flip⟩
  have hsq := isPullback_sigmaDesc_sigmaMap (fun i => Sigma.ι X i) W
  have hid : Sigma.desc (fun i => Sigma.ι X i) = 𝟙 (∐ X) := by
    refine Sigma.hom_ext _ _ fun i => ?_
    rw [Sigma.ι_comp_desc, Category.comp_id]
  rw [hid] at hsq
  exact hsq.isIso_fst_of_isIso

/-- 3ULFIl_2Wis-20831 (5:47:11) [prop] For a family `S'_i ⟶ S` and `S' = ∐ S'_i`, the category of
descent data of schemes relative to the family is equivalent to the category of descent data
relative to `S' ⟶ S`, and a descent datum relative to the family is effective if and only if the
corresponding one is. -/
@[buffalo "3ULFIl_2Wis-20831"]
theorem prop_20831_scheme (f : ∀ i, X i ⟶ S) :
    ∃ e : DescentData f ≌ DescentData (fun _ : Unit => Sigma.desc f),
      ∀ D : DescentData f, D.IsFamilyEffective ↔ (e.functor.obj D).IsFamilyEffective := by
  refine ⟨(DescentData.familyCoproductEquivalence f).equivalence, fun D =>
    ⟨?_, DescentData.isFamilyEffective_of_coproduct f⟩⟩
  rintro ⟨W, ⟨e⟩⟩
  exact ⟨W, ⟨(DescentData.canonicalCoproductIso f W).symm ≪≫
    (DescentData.familyCoproductEquivalence f).equivalence.functor.mapIso e⟩⟩

end Buffalo.AG.Part09
