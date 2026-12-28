/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart07a
public import Buffalo.AlgebraicGeometry.AGPart07c
public import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Defs.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Open.OverField
import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Defs.Integral
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedBaseChange
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedFiniteSeparable
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ConnectedSeparablyClosed
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleBaseChange
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparableClosure
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ReducedBaseChange
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ReducedProduct
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ReducedPurelyInseparable
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 07: schemes over a field

`AGPart07a` and `AGPart07c` proved the entries on geometric integrality, geometric connectedness
and universal homeomorphisms only in part. They are completed here, from Mathlib and
AxiomMath/Stacks (Apache-2.0).

## Main results

* `prop_19691_tfae`: `k` is algebraically closed iff the tensor product of two integral
  `k`-algebras is integral, iff the same with an extension, iff `k' ⊗_k k'` is integral for `k'`
  finite over `k`.
* `prop_19761_tfae`: geometric integrality is tested on products with integral schemes, on all
  extensions, on one algebraically closed extension, or on finite extensions.
* `prop_19891_iff`: geometric integrality is invariant under extension of the base field and stable
  under products.
* `prop_19954_sepClosed`, `prop_20476_sepClosed`: over a separably closed field, products of
  connected schemes and base changes of connected schemes are connected.
* `prop_20993_tfae`, `prop_20993_converse`, `prop_21315_iff`: the criteria of geometric
  connectedness, and its descent along an extension of the base field.
* `prop_37016_all`, `prop_20413_all`: every scheme over a field is universally open.
* `prop_35012_iff`: the universal homeomorphisms are the integral, radicial, surjective morphisms.
* `prop_20091_all`, `ex_35146_universal`: purely inseparable extensions.

## Not formalised

Nothing of these entries is left out. The rings and the schemes live in the universe of `k`.

## References

* the Buffalo lectures on algebraic geometry (1973), 6 July 1973, video `Oqhr-Gt66es`
* Stacks Project, tags 0363, 0383, 0384, 0389, 054N, 054P, 04DF
-/

public section

open TensorProduct AlgebraicGeometry CategoryTheory Limits

universe u

namespace Buffalo.AG.Part07

section Integral

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))

/-- Every scheme over a field is universally open over it. -/
@[buffalo "Oqhr-Gt66es-37016"]
theorem prop_37016_all : UniversallyOpen f := universallyOpen_of_field k f

/-- Oqhr-Gt66es-20413 (5:40:13) [prop] For `Y` nonempty, the projection `X ×_k Y → X` is
surjective and open, hence a topological quotient map. No finiteness hypothesis on `Y`. -/
@[buffalo "Oqhr-Gt66es-20413"]
theorem prop_20413_all [Nonempty Y] :
    Surjective (pullback.fst f g) ∧ IsOpenMap (pullback.fst f g) ∧
      Topology.IsQuotientMap (pullback.fst f g) := by
  have h := (prop_20413 f g).1
  have : UniversallyOpen g := universallyOpen_of_field k g
  exact ⟨h, (pullback.fst f g).isOpenMap,
    (pullback.fst f g).isOpenMap.isQuotientMap (pullback.fst f g).continuous h.surj⟩

/-- The product of a geometrically integral `k`-scheme and of an integral one is integral. -/
theorem isIntegral_pullback_of_geometricallyIntegral [GeometricallyIntegral f] [IsIntegral Y] :
    IsIntegral (pullback f g) := by
  have : UniversallyOpen f := universallyOpen_of_field k f
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  exact ⟨inferInstance, isReduced_pullback f g⟩

/-- Over an algebraically closed field, an integral scheme is geometrically integral. -/
theorem geometricallyIntegral_of_isAlgClosed [IsAlgClosed k] [IsIntegral X] :
    GeometricallyIntegral f := by
  have : GeometricallyReduced f := geometricallyReduced_of_isReduced f
  have : GeometricallyIrreducible f :=
    geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k X f
  exact .of_geometricallyReduced_of_geometricallyIrreducible f

/-- Oqhr-Gt66es-19891 (5:31:31) [prop] Geometric integrality is invariant under extension of the
base field (it holds for `X` over `k` if and only if it holds for `X_{k'}` over `k'`) and stable
under the product of two `k`-schemes. -/
@[buffalo "Oqhr-Gt66es-19891"]
theorem prop_19891_iff :
    (∀ (K : Type u) [Field K] [Algebra k K],
      GeometricallyIntegral f ↔ GeometricallyIntegral (baseChange f K)) ∧
    (GeometricallyIntegral f → GeometricallyIntegral g →
      GeometricallyIntegral (pullback.fst f g ≫ f)) := by
  refine ⟨fun K _ _ => ⟨fun _ => inferInstance, fun h => ?_⟩, fun _ _ => ?_⟩
  · have : GeometricallyReduced f :=
      (geometricallyReduced_iff_baseChange_fieldExtension k K f).2
        (inferInstanceAs (GeometricallyReduced (baseChange f K)))
    have : GeometricallyIrreducible f :=
      (geometricallyIrreducible_iff_baseChange_fieldExtension k K f).2
        (inferInstanceAs (GeometricallyIrreducible (baseChange f K)))
    exact .of_geometricallyReduced_of_geometricallyIrreducible f
  · have : UniversallyOpen f := universallyOpen_of_field k f
    have : UniversallyOpen g := universallyOpen_of_field k g
    have : GeometricallyReduced (pullback.fst f g ≫ f) :=
      geometricallyReduced_pullback_over_field f g
    have : GeometricallyIrreducible (pullback.fst f g ≫ f) := .comp _ _
    exact .of_geometricallyReduced_of_geometricallyIrreducible _

/-- A scheme whose base changes to the finite extensions of `k` are reduced is geometrically
reduced. -/
theorem geometricallyReduced_of_forall_finite
    (H : ∀ (K : Type u) [Field K] [Algebra k K] [FiniteDimensional k K],
      IsReduced (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))))) :
    GeometricallyReduced f := by
  rw [geometricallyReduced_iff_forall_isGeometricallyReducedAt]
  intro x
  obtain ⟨p, hp⟩ := CharP.exists k
  by_cases h0 : p = 0
  · subst h0
    have : CharZero k := CharP.charP_to_charZero k
    have : IsReduced X := by
      have := H k
      have : IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k))) :=
        inferInstanceAs (IsIso (Spec.map (𝟙 (CommRingCat.of k))))
      exact isReduced_of_isOpenImmersion
        (inv (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k k)))))
    exact isGeometricallyReducedAt_of_isReduced f x
  · refine ((isGeometricallyReducedAt_tfae p h0 f x).out 1 2).2 ?_
    intro K _ _ _ _ _ x' _
    have := H K
    infer_instance

/-- Oqhr-Gt66es-19761 (5:29:21) [prop] For a `k`-scheme `X` and an algebraically closed extension
`K₁` of `k`, the following are equivalent: `X ×_k Y` is integral for every integral `Y`; `X_{k'}`
is integral for every extension `k'`; `X_{K₁}` is integral; `X_{k'}` is integral for every finite
extension `k'`; and `X` is geometrically integral in the sense of Mathlib. -/
@[buffalo "Oqhr-Gt66es-19761"]
theorem prop_19761_tfae (K₁ : Type u) [Field K₁] [Algebra k K₁] [IsAlgClosed K₁] :
    List.TFAE [
      ∀ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of k)) [IsIntegral Y], IsIntegral (pullback f g),
      ∀ (K : Type u) [Field K] [Algebra k K],
        IsIntegral (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))),
      IsIntegral (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K₁)))),
      ∀ (K : Type u) [Field K] [Algebra k K] [FiniteDimensional k K],
        IsIntegral (pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))),
      GeometricallyIntegral f] := by
  tfae_have 5 → 1 := fun _ Y g _ => isIntegral_pullback_of_geometricallyIntegral f g
  tfae_have 1 → 2 := fun H K _ _ => H _ _
  tfae_have 2 → 3 := fun H => H K₁
  tfae_have 2 → 4 := fun H K _ _ _ => H K
  tfae_have 3 → 5 := fun H =>
    ((prop_19891_iff f f).1 K₁).2 (geometricallyIntegral_of_isAlgClosed (baseChange f K₁))
  tfae_have 4 → 5 := fun H => by
    have : GeometricallyReduced f := geometricallyReduced_of_forall_finite f fun K _ _ _ =>
      have := H K; inferInstance
    have : GeometricallyIrreducible f := by
      refine ((geometricallyIrreducible_tfae_of_isSepClosure k X f (SeparableClosure k)).out 1 2).2
        ?_
      intro K _ _ _ _
      have := H K
      infer_instance
    exact .of_geometricallyReduced_of_geometricallyIrreducible f
  tfae_finish

/-- Oqhr-Gt66es-19691 (5:28:11) [prop] For a field `k`, the following are equivalent: `k` is
algebraically closed; the tensor product of two integral `k`-algebras is integral; `A ⊗_k k'` is
integral for `A` integral and `k'/k` an extension; `k' ⊗_k k'` is integral for every finite
extension `k'/k`. -/
@[buffalo "Oqhr-Gt66es-19691"]
theorem prop_19691_tfae (k : Type u) [Field k] :
    List.TFAE [
      IsAlgClosed k,
      ∀ (A B : Type u) [CommRing A] [IsDomain A] [Algebra k A] [CommRing B] [IsDomain B]
        [Algebra k B], IsDomain (A ⊗[k] B),
      ∀ (A K : Type u) [CommRing A] [IsDomain A] [Algebra k A] [Field K] [Algebra k K],
        IsDomain (A ⊗[k] K),
      ∀ (K : Type u) [Field K] [Algebra k K] [FiniteDimensional k K], IsDomain (K ⊗[k] K)] := by
  tfae_have 1 → 2 := fun _ A B _ _ _ _ _ _ => by
    have : IsIntegral (Spec (.of A)) := (affine_isIntegral_iff _).2 ‹_›
    have : IsIntegral (Spec (.of B)) := (affine_isIntegral_iff _).2 ‹_›
    have := geometricallyIntegral_of_isAlgClosed (Spec.map (CommRingCat.ofHom (algebraMap k A)))
    have := isIntegral_pullback_of_geometricallyIntegral
      (Spec.map (CommRingCat.ofHom (algebraMap k A)))
      (Spec.map (CommRingCat.ofHom (algebraMap k B)))
    have : Nonempty (Spec (.of (A ⊗[k] B))) :=
      ⟨(pullbackSpecIso k A B).hom (Nonempty.some inferInstance)⟩
    exact (affine_isIntegral_iff (.of (A ⊗[k] B))).1
      (isIntegral_of_isOpenImmersion (pullbackSpecIso k A B).inv)
  tfae_have 2 → 3 := fun H A K _ _ _ _ _ => H A K
  tfae_have 3 → 4 := fun H K _ _ _ => H K K
  tfae_have 4 → 1 := (prop_19691 k).2
  tfae_finish

end Integral

section Connected

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))

/-- Oqhr-Gt66es-19954 (5:32:34) [prop] Over a separably closed field, the product of two connected
schemes is connected. -/
@[buffalo "Oqhr-Gt66es-19954"]
theorem prop_19954_sepClosed [IsSepClosed k] [ConnectedSpace X] [ConnectedSpace Y] :
    ConnectedSpace ↥(pullback f g) := by
  have : GeometricallyConnected f := (geometricallyConnected_iff_connectedSpace k f).2 ‹_›
  have : UniversallyOpen f := universallyOpen_of_field k f
  exact prop_19954 f g

/-- Oqhr-Gt66es-20476 (5:41:16) [prop] If `k` is separably closed and `X` is connected and
nonempty, then `X_{k'}` is connected and nonempty for every extension `k'/k` (`ConnectedSpace`
includes nonemptiness). -/
@[buffalo "Oqhr-Gt66es-20476"]
theorem prop_20476_sepClosed [IsSepClosed k] [ConnectedSpace X] (K : Type u) [Field K]
    [Algebra k K] :
    ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
  prop_19954_sepClosed f _

/-- Oqhr-Gt66es-21315 (5:55:15) [prop] Geometric connectedness is invariant under extension of the
base field and stable under the product of two `k`-schemes. -/
@[buffalo "Oqhr-Gt66es-21315"]
theorem prop_21315_iff :
    (∀ (K : Type u) [Field K] [Algebra k K],
      GeometricallyConnected f ↔ GeometricallyConnected (baseChange f K)) ∧
    (GeometricallyConnected f → GeometricallyConnected g →
      GeometricallyConnected (pullback.snd f g ≫ g)) := by
  refine ⟨fun K _ _ => geometricallyConnected_iff_baseChange_fieldExtension k K f, fun _ _ => ?_⟩
  have : UniversallyOpen f := universallyOpen_of_field k f
  have : UniversallyOpen g := universallyOpen_of_field k g
  exact (prop_21315 f g k).1

/-- Oqhr-Gt66es-20993 (5:49:53) [prop] For a `k`-scheme `X` and a separably closed extension `K₁`
of `k`, the following are equivalent: `X ×_k Y` is connected for every connected `Y`; `X_{k'}` is
connected for every extension `k'`; `X_{K₁}` is connected; `X_{k'}` is connected for `k'/k` finite
Galois; and `X` is geometrically connected in the sense of Mathlib. Connected spaces are
nonempty. -/
@[buffalo "Oqhr-Gt66es-20993"]
theorem prop_20993_tfae (K₁ : Type u) [Field K₁] [Algebra k K₁] [IsSepClosed K₁] :
    List.TFAE [
      ∀ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of k)) [ConnectedSpace Y],
        ConnectedSpace ↥(pullback f g),
      ∀ (K : Type u) [Field K] [Algebra k K],
        ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))),
      ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K₁)))),
      ∀ (K : Type u) [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K],
        ConnectedSpace ↥(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K)))),
      GeometricallyConnected f] := by
  tfae_have 5 → 1 := fun _ Y g _ => by
    have : UniversallyOpen f := universallyOpen_of_field k f
    exact prop_19954 f g
  tfae_have 1 → 2 := fun H K _ _ => H _ _
  tfae_have 2 → 3 := fun H => H K₁
  tfae_have 2 → 4 := fun H K _ _ _ _ => H K
  tfae_have 3 → 5 := fun H =>
    (geometricallyConnected_iff_baseChange_fieldExtension k K₁ f).2
      ((geometricallyConnected_iff_connectedSpace K₁ (baseChange f K₁)).2 H)
  tfae_have 4 → 5 := fun H => by
    refine (geometricallyConnected_iff_forall_finite_separable f).2 fun K _ _ _ _ => ?_
    have : Normal k (AlgebraicClosure K) := normal_iff.2 fun x =>
      ⟨(Algebra.IsAlgebraic.isAlgebraic (R := k) x).isIntegral, IsAlgClosed.splits _⟩
    let L := IntermediateField.normalClosure k K (AlgebraicClosure K)
    have : IsGalois k L := IsGalois.normalClosure_of_isSeparable k K (AlgebraicClosure K)
    have := H L
    let e := pullbackLeftPullbackSndIso f (Spec.map (CommRingCat.ofHom (algebraMap k K)))
      (Spec.map (CommRingCat.ofHom (algebraMap K L)))
    have hcomp : Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k K)) =
          Spec.map (CommRingCat.ofHom (algebraMap k L)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    let e' := e ≪≫ pullback.congrHom rfl hcomp
    have hsurj := (prop_20413 (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap k K))))
      (Spec.map (CommRingCat.ofHom (algebraMap K L)))).1.surj
    have h2 := (hsurj.comp e'.inv.surjective)
    exact h2.connectedSpace (Scheme.Hom.continuous _ |>.comp e'.inv.continuous)
  tfae_finish

/-- Oqhr-Gt66es-20993 (5:49:53) [prop] A geometrically connected scheme is connected; the converse
holds for every `X` if and only if `k` is separably closed. -/
@[buffalo "Oqhr-Gt66es-20993"]
theorem prop_20993_converse (k : Type u) [Field k] :
    (∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of k)), GeometricallyConnected f → ConnectedSpace X) ∧
    ((∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of k)), ConnectedSpace X → GeometricallyConnected f) ↔
      IsSepClosed k) := by
  refine ⟨fun X f _ => prop_20993_conn f, fun H => ?_, fun _ X f h =>
    (geometricallyConnected_iff_connectedSpace k f).2 h⟩
  refine prop_20796 k fun K _ _ _ _ => ?_
  have hK : ConnectedSpace (Spec (.of K)) := inferInstance
  have := H _ (Spec.map (CommRingCat.ofHom (algebraMap k K))) hK
  have h := (prop_20993 (Spec.map (CommRingCat.ofHom (algebraMap k K)))
    (Spec.map (CommRingCat.ofHom (algebraMap k K)))).1.1 this K
  have h2 := (pullbackSpecIso k K K).hom.surjective.connectedSpace
    (pullbackSpecIso k K K).hom.continuous
  exact h2.toPreconnectedSpace

end Connected

section Homeomorphism

/-- Oqhr-Gt66es-35012 (9:43:32) [prop] A morphism of schemes is a universal homeomorphism if and
only if it is integral, radicial (universally injective) and surjective. Stacks 04DF. -/
@[buffalo "Oqhr-Gt66es-35012"]
theorem prop_35012_iff {X Y : Scheme.{u}} (f : X ⟶ Y) :
    UniversalHomeomorphism f ↔ IsIntegralHom f ∧ UniversallyInjective f ∧ Surjective f :=
  universalHomeomorphism_iff_integral_universallyInjective_surjective f

/-- Oqhr-Gt66es-35146 (9:45:46) [ex] For `k'/k` purely inseparable, `Spec k' → Spec k` is a
universal homeomorphism. -/
@[buffalo "Oqhr-Gt66es-35146"]
theorem ex_35146_universal (k K : Type u) [Field k] [Field K] [Algebra k K]
    [IsPurelyInseparable k K] :
    UniversalHomeomorphism (Spec.map (CommRingCat.ofHom (algebraMap k K))) := by
  refine (prop_35012_iff _).2 ⟨?_, ?_, ?_⟩
  · rw [IsIntegralHom.SpecMap_iff]
    exact algebraMap_isIntegral_iff.2 inferInstance
  · refine ((tfae_universallyInjective _).out 1 2).2 ?_
    intro L _ g₁ g₂ h
    obtain ⟨φ₁, rfl⟩ := Spec.map_surjective g₁
    obtain ⟨φ₂, rfl⟩ := Spec.map_surjective g₂
    have h' : CommRingCat.ofHom (algebraMap k K) ≫ φ₁ = CommRingCat.ofHom (algebraMap k K) ≫ φ₂ :=
      Spec.map_injective (by simpa using h)
    congr 1
    ext1
    exact IsPurelyInseparable.injective_comp_algebraMap k K L (congrArg CommRingCat.Hom.hom h')
  · exact ⟨fun y => ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩

/-- Oqhr-Gt66es-20091 (5:34:51) [prop] If `k'/k` is purely inseparable, the projection `X_{k'} → X`
is a homeomorphism for every `k`-scheme `X`, and even a universal homeomorphism. -/
@[buffalo "Oqhr-Gt66es-20091"]
theorem prop_20091_all {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (K : Type u)
    [Field K] [Algebra k K] [IsPurelyInseparable k K] :
    IsHomeomorph (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) ∧
      UniversalHomeomorphism (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) := by
  have h := ex_35146_universal k K
  obtain ⟨_, _, _⟩ := (prop_35012_iff _).1 h
  have h' : UniversalHomeomorphism
      (pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :=
    (prop_35012_iff _).2 ⟨inferInstance, MorphismProperty.of_isPullback
      (P := @UniversallyInjective) (IsPullback.of_hasPullback _ _).flip ‹_›, inferInstance⟩
  exact ⟨h'.universally_isHomeomorph _ _ _ IsPullback.of_id_snd, h'⟩

end Homeomorphism

end Buffalo.AG.Part07
