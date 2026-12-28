/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart06j
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 06: the identity component over an arbitrary field

A connected scheme over a field `K` with a rational point stays connected over the algebraic closure
of `K`; so its product with itself is connected if it is locally of finite type. It follows that the
connected component `G⁰` of the unit of a group scheme `G` of finite type over an arbitrary field is
an open and closed subgroup scheme. This extends `Buffalo.AG.Part06.prop_6032_algClosed`, whose
proof is followed.

## References

* the Buffalo lectures on algebraic geometry (1973), 25 June 1973, video `Oqhr-Gt66es`, 1:40:32
  (`docs/buffalo-ag/index.tex`)
* [Stacks Project](https://stacks.math.columbia.edu), tags 04KV and 0B7R
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace Buffalo.AG.Part06

/-! ### Connected schemes with a rational point -/

section RationalPoint

variable {K : Type u} [Field K] {X : Scheme.{u}}

variable (K) in
/-- The morphism from the spectrum of the algebraic closure. -/
noncomputable def closureStr : Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))

instance : IsIntegralHom (closureStr K) := by
  refine (IsIntegralHom.SpecMap_iff).2 ?_
  exact algebraMap_isIntegral_iff.2 inferInstance

instance : UniversallyOpen (closureStr K) := by
  have : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  infer_instance

instance : Surjective (closureStr K) := by
  have : Subsingleton (Spec (.of K)) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
  exact ⟨fun x => ⟨IsLocalRing.closedPoint (AlgebraicClosure K), Subsingleton.elim _ _⟩⟩

/-- Only one point of `X ×_K K̄` is over a rational point of `X`. -/
theorem eq_of_fst_eq (f : X ⟶ Spec (.of K)) (s : Spec (.of K) ⟶ X) (hs : s ≫ f = 𝟙 _)
    (o : Spec (.of K)) {z z' : ↥(pullback f (closureStr K))}
    (hz : pullback.fst f (closureStr K) z = s o) (hz' : pullback.fst f (closureStr K) z' = s o) :
    z = z' := by
  let b := closureStr K
  have hw : (b ≫ s) ≫ f = 𝟙 _ ≫ b := by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]
  let i : Spec (.of (AlgebraicClosure K)) ⟶ pullback f b := pullback.lift (b ≫ s) (𝟙 _) hw
  have h : IsPullback i b (pullback.fst f b) s := by
    refine IsPullback.of_right (h₁₂ := pullback.snd f b) (h₂₂ := f) (v₁₃ := b) ?_
      (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback f b).flip
    rw [hs, show i ≫ pullback.snd f b = 𝟙 _ from pullback.lift_snd _ _ _]
    exact IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, Category.id_comp]⟩
  obtain ⟨q, hq, -⟩ := Scheme.exists_preimage_of_isPullback h z o hz
  obtain ⟨q', hq', -⟩ := Scheme.exists_preimage_of_isPullback h z' o hz'
  have hqq : q = q' := Subsingleton.elim (α := PrimeSpectrum (AlgebraicClosure K)) _ _
  exact hq.symm.trans ((congrArg i.base hqq).trans hq')

/-- A connected scheme over a field with a rational point is connected over the algebraic
closure. -/
theorem preconnectedSpace_closure [PreconnectedSpace X] (f : X ⟶ Spec (.of K))
    (s : Spec (.of K) ⟶ X) (hs : s ≫ f = 𝟙 _) :
    PreconnectedSpace ↥(pullback f (closureStr K)) := by
  let p := pullback.fst f (closureStr K)
  let o : Spec (.of K) := IsLocalRing.closedPoint K
  have hA : ∀ A : Set ↥(pullback f (closureStr K)), IsClopen A → A.Nonempty →
      ∃ z ∈ A, p z = s o := by
    intro A hA hne
    have h1 : IsClopen (p '' A) := ⟨p.isClosedMap _ hA.1, p.isOpenMap _ hA.2⟩
    have h2 : p '' A = Set.univ := h1.eq_univ (hne.image _)
    exact (Set.ext_iff.1 h2 (s o)).2 trivial
  refine preconnectedSpace_iff_clopen.2 fun A h => ?_
  by_contra! hne
  obtain ⟨z, hz, hz1⟩ := hA A h hne.1
  obtain ⟨z', hz', hz1'⟩ := hA Aᶜ h.compl (Set.nonempty_compl.2 hne.2)
  exact hz' (eq_of_fst_eq f s hs o hz1 hz1' ▸ hz)

/-- If `X` is a connected scheme locally of finite type over a field, with a rational point, then
`X × X` is connected. -/
theorem preconnectedSpace_pullback_self [PreconnectedSpace X] (f : X ⟶ Spec (.of K))
    [LocallyOfFiniteType f] (s : Spec (.of K) ⟶ X) (hs : s ≫ f = 𝟙 _) :
    PreconnectedSpace ↥(pullback f f) := by
  let b := closureStr K
  let p := pullback.fst f b
  let g := pullback.snd f b
  have h0 : PreconnectedSpace ↥(pullback f b) := preconnectedSpace_closure f s hs
  have h1 : PreconnectedSpace ↥(pullback g g) := preconnectedSpace_pullback g g
  have hw : (pullback.fst g g ≫ p) ≫ f = (pullback.snd g g ≫ p) ≫ f := by
    rw [Category.assoc, Category.assoc, show p ≫ f = g ≫ b from pullback.condition,
      ← Category.assoc, ← Category.assoc, pullback.condition]
  let r : pullback g g ⟶ pullback f f :=
    pullback.lift (pullback.fst g g ≫ p) (pullback.snd g g ≫ p) hw
  have h2 : IsPullback r (pullback.fst g g) (pullback.fst f f) p := by
    refine IsPullback.of_right (h₁₂ := pullback.snd f f) (h₂₂ := f) (v₁₃ := f) ?_
      (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback f f).flip
    have h3 := (IsPullback.of_hasPullback g g).flip.paste_horiz (IsPullback.of_hasPullback f b)
    rw [show r ≫ pullback.snd f f = pullback.snd g g ≫ p from pullback.lift_snd _ _ _,
      show p ≫ f = g ≫ b from pullback.condition]
    exact h3
  have hp : Surjective p := inferInstance
  have hr : Surjective r := MorphismProperty.of_isPullback (P := @Surjective) h2.flip hp
  exact ⟨hr.surj.range_eq ▸ isPreconnected_range r.continuous⟩

end RationalPoint

/-! ### The identity component -/

section IdentityComponent

variable {K : Type u} [Field K] {G : Scheme.{u}} (f : G ⟶ Spec (.of K))

/-- The unit of `G`, as a point. -/
noncomputable def identityPoint [GrpObj (Over.mk f)] : G :=
  (η[Over.mk f]).left (IsLocalRing.closedPoint K)

variable [LocallyOfFiniteType f] [QuasiCompact f] [GrpObj (Over.mk f)]

/-- Oqhr-Gt66es-6032 (1:40:32) [prop] For a group scheme `G` of finite type over a field, the
connected component `G⁰` of the unit is an open and closed subscheme `U`, which is a subgroup
scheme, and `G` has only finitely many connected components. Partial: the quotient `G/G⁰` is not
constructed. -/
@[buffalo "Oqhr-Gt66es-6032"]
theorem prop_6032_field :
    Finite (ConnectedComponents G) ∧
    ∃ U : G.Opens, (U : Set G) = connectedComponent (identityPoint f) ∧ IsClosed (U : Set G) ∧
      ∃ _ : GrpObj (Over.mk (U.ι ≫ f)),
        IsMonHom (Over.homMk U.ι : Over.mk (U.ι ≫ f) ⟶ Over.mk f) := by
  have hG1 : IsLocallyNoetherian G := LocallyOfFiniteType.isLocallyNoetherian f
  have hG2 : CompactSpace G := QuasiCompact.compactSpace_of_compactSpace f
  have hG3 : IsNoetherian G := { }
  refine ⟨finite_connectedComponents_of_noetherian, ?_⟩
  let e := identityPoint f
  let U : G.Opens := ⟨connectedComponent e, isOpen_connectedComponent_of_noetherian e⟩
  refine ⟨U, rfl, isClosed_connectedComponent, ?_⟩
  let H : Over (Spec (.of K)) := Over.mk (U.ι ≫ f)
  let j : H ⟶ Over.mk f := Over.homMk U.ι
  have hj : Mono j := inferInstanceAs
    (Mono (Over.homMk U.ι : Over.mk (U.ι ≫ f) ⟶ Over.mk f))
  have hUc : ConnectedSpace U.toScheme :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponent (x := e))
  let eU : U.toScheme := ⟨e, mem_connectedComponent⟩
  -- the morphisms to `G` with values in `U` factor through `H`
  have hfac : ∀ {T : Over (Spec (.of K))} (t : T ⟶ Over.mk f),
      (∀ z, t.left z ∈ U) → ∃ t', t' ≫ j = t := by
    intro T t ht
    have hr : Set.range t.left ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      exact ht z
    let l : T.left ⟶ U.toScheme := IsOpenImmersion.lift U.ι t.left hr
    have hl : l ≫ U.ι = t.left := IsOpenImmersion.lift_fac _ _ _
    have hw : l ≫ (U.ι ≫ f) = T.hom := by
      rw [← Category.assoc, hl]
      exact Over.w t
    exact ⟨Over.homMk l hw, Over.OverMorphism.ext hl⟩
  -- a morphism from a connected scheme that takes a value in `U` has all its values in `U`
  have hconn : ∀ {T : Scheme.{u}} [PreconnectedSpace T] (t : T ⟶ G) (z₀ : T), t z₀ = e →
      ∀ z, t z ∈ U := by
    intro T _ t z₀ hz₀ z
    have h1 : _root_.IsPreconnected (Set.range t) := isPreconnected_range t.continuous
    exact h1.subset_connectedComponent ⟨z₀, hz₀⟩ ⟨z, rfl⟩
  let z₀ : Spec (.of K) := IsLocalRing.closedPoint K
  have hsub : ∀ z : Spec (.of K), z = z₀ := fun z =>
    Subsingleton.elim (α := PrimeSpectrum K) z z₀
  have h1 : ∃ u, u ≫ j = η[Over.mk f] := by
    refine hfac _ fun z => ?_
    rw [show z = z₀ from hsub z]
    exact mem_connectedComponent
  obtain ⟨u, hu⟩ := h1
  have hue : ∀ {T : Over (Spec (.of K))} (a b : 𝟙_ (Over (Spec (.of K))) ⟶ T), a = b →
      a.left z₀ = b.left z₀ := fun a b h => by rw [h]
  have hcomp : ∀ {A B : Over (Spec (.of K))} (a : 𝟙_ (Over (Spec (.of K))) ⟶ A) (b : A ⟶ B),
      b.left (a.left z₀) = (a ≫ b).left z₀ := fun a b =>
    (Scheme.Hom.comp_apply a.left b.left z₀).symm
  refine exists_grpObj_of_mono j ⟨u, hu⟩ (hfac _ ?_) (hfac _ ?_)
  · have hP : PreconnectedSpace ↥((H ⊗ H).left) :=
      have : PreconnectedSpace U.toScheme := hUc.toPreconnectedSpace
      preconnectedSpace_pullback_self (U.ι ≫ f) u.left (Over.w u)
    refine hconn ((j ⊗ₘ j) ≫ μ[Over.mk f]).left ((lift u u).left z₀) ?_
    refine (hcomp _ _).trans (hue _ _ ?_)
    rw [← Category.assoc, lift_map, hu]
    have h2 := lift_comp_one_left (B := Over.mk f) (𝟙 (𝟙_ (Over (Spec (.of K))))) η[Over.mk f]
    rwa [Category.id_comp] at h2
  · have hP : PreconnectedSpace ↥H.left := hUc.toPreconnectedSpace
    refine hconn (j ≫ GrpObj.inv).left (u.left z₀) ?_
    refine (hcomp _ _).trans (hue _ _ ?_)
    rw [← Category.assoc, hu]
    have h2 : (1 : 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk f) = η[Over.mk f] := by
      rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
    have h3 := inv_one (G := 𝟙_ (Over (Spec (.of K))) ⟶ Over.mk f)
    rw [Hom.inv_def, h2] at h3
    exact h3

end IdentityComponent

end Buffalo.AG.Part06
