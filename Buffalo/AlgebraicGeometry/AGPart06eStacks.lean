/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart06d
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparableClosure
public import StacksFrontier.RingTheory.GeometricallyIrreducible.Criteria
public import StacksFrontier.RingTheory.GeometricallyIrreducible.Tower
public import StacksFrontier.RingTheory.Spectrum.Prime.IrreducibleFibres
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, part 06: geometric irreducibility

Separably closed fields and irreducible products, the equivalent definitions of a geometrically
irreducible scheme over a field, and descent of this property along an extension of the base field,
from the results of AxiomMath/Stacks (tags 00I7, 020J, 037K, 038I, 0G33).

## References

* the Buffalo lectures on algebraic geometry (1973), 25 June 1973, video `Oqhr-Gt66es`,
  5:04:55–5:23:27 (`docs/buffalo-ag/index.tex`)
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TensorProduct

universe u

namespace Buffalo.AG.Part06

noncomputable section

variable {k : Type u} [Field k]

/-- The morphism `Spec K ⟶ Spec k` of an extension of fields. -/
abbrev extSpec (k K : Type u) [Field k] [Field K] [Algebra k K] : Spec (.of K) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k K))

/-- Oqhr-Gt66es-18360 (5:06:00) [prop] If `k` is separably closed and `K`, `L` are extensions of
`k`, the spectrum of `K ⊗_k L` is irreducible. -/
@[buffalo "Oqhr-Gt66es-18360"]
theorem prop_18360 (k K L : Type*) [Field k] [IsSepClosed k] [Field K] [Field L] [Algebra k K]
    [Algebra k L] : IrreducibleSpace (PrimeSpectrum (K ⊗[k] L)) :=
  irreducibleSpace_primeSpectrum_tensorProduct_of_isSepClosed k K L

/-- A field `k` over which every irreducible algebra stays irreducible after extension of the base
field is separably closed. -/
theorem isSepClosed_of_forall
    (h : ∀ (A K : Type u) [CommRing A] [Field K] [Algebra k A] [Algebra k K]
      [IrreducibleSpace (PrimeSpectrum A)], IrreducibleSpace (PrimeSpectrum (A ⊗[k] K))) :
    IsSepClosed k := by
  let ks := SeparableClosure k
  have h1 : GeometricallyIrreducible (extSpec k ks) := by
    refine ((geometricallyIrreducible_tfae_of_isSepClosure k _ (extSpec k ks) ks).out 1 3).2 ?_
    have : IrreducibleSpace (PrimeSpectrum ks) := inferInstance
    exact (pullbackSpecIso k ks ks).hom.homeomorph.irreducibleSpace_iff.2 (h ks ks)
  exact (IsSepClosed.separableClosure_eq_bot_iff (F := k) (E := ks)).1
    ((separableClosure.eq_bot_iff_geometricallyIrreducible k ks).2 h1)

/-- Oqhr-Gt66es-18295 (5:04:55) [prop] For a field `k`, the following are equivalent: `k` is
separably closed; `Spec (A ⊗_k B)` is irreducible if `Spec A` and `Spec B` are; likewise for `B` an
extension of `k`; `k' ⊗_k k'` is an integral domain for every finite Galois extension `k'`. -/
@[buffalo "Oqhr-Gt66es-18295"]
theorem prop_18295_tfae (k : Type u) [Field k] :
    List.TFAE [IsSepClosed k,
      ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
        [IrreducibleSpace (PrimeSpectrum A)] [IrreducibleSpace (PrimeSpectrum B)],
        IrreducibleSpace (PrimeSpectrum (A ⊗[k] B)),
      ∀ (A K : Type u) [CommRing A] [Field K] [Algebra k A] [Algebra k K]
        [IrreducibleSpace (PrimeSpectrum A)], IrreducibleSpace (PrimeSpectrum (A ⊗[k] K)),
      ∀ (K : Type u) [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K],
        IsDomain (K ⊗[k] K)] := by
  tfae_have 1 → 2 := fun _ A B _ _ _ _ _ _ =>
    irreducibleSpace_primeSpectrum_tensorProduct_of_isSepClosed k A B
  tfae_have 2 → 3 := fun h A K _ _ _ _ _ => h A K
  tfae_have 3 → 1 := fun h => isSepClosed_of_forall h
  tfae_have 1 → 4 := by
    intro _ K _ _ _ _
    have h1 : Function.Bijective (algebraMap k K) :=
      ⟨(algebraMap k K).injective, IsSepClosed.algebraMap_surjective k K⟩
    let e : k ≃ₐ[k] K := AlgEquiv.ofBijective (Algebra.ofId k K) h1
    exact ((Algebra.TensorProduct.congr e.symm (AlgEquiv.refl (R := k) (A₁ := K))).trans
      (Algebra.TensorProduct.lid k K)).toMulEquiv.isDomain K
  tfae_have 4 → 1 := by
    intro h
    refine IsSepClosed.of_exists_root k fun p hm hirr hsep => ?_
    let K := p.SplittingField
    have : IsGalois k K := IsGalois.of_separable_splitting_field hsep
    have := h K
    have h1 : Module.finrank k K = 1 := prop_18295 k K
    have h2 : (⊥ : Subalgebra k K) = ⊤ := Subalgebra.bot_eq_top_iff_finrank_eq_one.2 h1
    have hd : (p.map (algebraMap k K)).degree ≠ 0 := by
      rw [Polynomial.degree_map]
      exact (Polynomial.degree_pos_of_irreducible hirr).ne'
    obtain ⟨y, hy⟩ := (Polynomial.SplittingField.splits p).exists_eval_eq_zero hd
    obtain ⟨x, hx⟩ : y ∈ (⊥ : Subalgebra k K) := h2 ▸ Algebra.mem_top
    refine ⟨x, (algebraMap k K).injective ?_⟩
    rw [map_zero, ← hy, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.eval₂_at_apply]
    exact congrArg (fun z => Polynomial.eval₂ (algebraMap k K) z p) hx
  tfae_finish

theorem irreducibleSpace_pullback_congr {X Y S : Scheme.{u}} (f : X ⟶ S) {g g' : Y ⟶ S}
    (e : g = g') (h : IrreducibleSpace ↥(pullback f g)) : IrreducibleSpace ↥(pullback f g') := by
  subst e
  exact h

/-- If `X_F` is irreducible, so is `X_E` for `k ⊂ E ⊂ F`. -/
theorem irreducibleSpace_of_tower {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (E F : Type u) [Field E]
    [Field F] [Algebra k E] [Algebra k F] [Algebra E F] [IsScalarTower k E F]
    [IrreducibleSpace ↥(pullback f (extSpec k F))] :
    IrreducibleSpace ↥(pullback f (extSpec k E)) := by
  have h1 : extSpec E F ≫ extSpec k E = extSpec k F := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have h2 : IrreducibleSpace ↥(pullback (pullback.snd f (extSpec k E)) (extSpec E F)) := by
    have h5 : IrreducibleSpace ↥(pullback f (extSpec k F)) := inferInstance
    replace h5 := irreducibleSpace_pullback_congr f h1.symm h5
    exact (pullbackLeftPullbackSndIso f (extSpec k E)
      (extSpec E F)).hom.homeomorph.irreducibleSpace_iff.2 h5
  have h3 : Surjective (extSpec E F) := by
    refine ⟨fun x => ⟨(⊥ : PrimeSpectrum F), ?_⟩⟩
    exact Subsingleton.elim (α := PrimeSpectrum E) _ _
  have h4 : Function.Surjective
      (pullback.fst (pullback.snd f (extSpec k E)) (extSpec E F)) := Scheme.Hom.surjective _
  exact h4.irreducibleSpace (Scheme.Hom.continuous _)

theorem irreducibleSpace_of_galois {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    (h : ∀ (k' : Type u) [Field k'] [Algebra k k'] [FiniteDimensional k k'] [IsGalois k k'],
      IrreducibleSpace ↥(pullback f (extSpec k k'))) (k' : Type u) [Field k'] [Algebra k k']
    [FiniteDimensional k k'] [Algebra.IsSeparable k k'] :
    IrreducibleSpace ↥(pullback f (extSpec k k')) := by
  have h1 := h (IntermediateField.normalClosure k k' (AlgebraicClosure k'))
  exact irreducibleSpace_of_tower f k' (IntermediateField.normalClosure k k' (AlgebraicClosure k'))

/-- Oqhr-Gt66es-18552 (5:09:12) [prop] For a scheme `X` over a field `k` and a separably closed
extension `K₁` of `k`, the following are equivalent (`X` is then geometrically irreducible):
`X ×_k Y` is irreducible for every irreducible `Y`; `X_{k'}` is irreducible for every extension
`k'`; `X_{K₁}` is irreducible; `X_{k'}` is irreducible for `k'/k` finite Galois. -/
@[buffalo "Oqhr-Gt66es-18552"]
theorem prop_18552_tfae {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (K₁ : Type u) [Field K₁]
    [Algebra k K₁] [IsSepClosed K₁] :
    List.TFAE [GeometricallyIrreducible f,
      ∀ (Y : Scheme.{u}) (g : Y ⟶ Spec (.of k)) [IrreducibleSpace Y],
        IrreducibleSpace ↥(pullback f g),
      ∀ (k' : Type u) [Field k'] [Algebra k k'], IrreducibleSpace ↥(pullback f (extSpec k k')),
      IrreducibleSpace ↥(pullback f (extSpec k K₁)),
      ∀ (k' : Type u) [Field k'] [Algebra k k'] [FiniteDimensional k k'] [IsGalois k k'],
        IrreducibleSpace ↥(pullback f (extSpec k k'))] := by
  have hT := geometricallyIrreducible_tfae_of_isSepClosure k X f (SeparableClosure k)
  tfae_have 1 → 2 := fun _ Y g _ => inferInstance
  tfae_have 2 → 3 := fun h k' _ _ => h _ _
  tfae_have 3 → 4 := fun h => h K₁
  tfae_have 4 → 1 := by
    intro h
    refine (hT.out 1 3).2 ?_
    let i : SeparableClosure k →ₐ[k] K₁ := IsSepClosed.lift
    let _ : Algebra (SeparableClosure k) K₁ := i.toRingHom.toAlgebra
    have : IsScalarTower k (SeparableClosure k) K₁ :=
      IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
    exact irreducibleSpace_of_tower f (SeparableClosure k) K₁
  tfae_have 3 → 5 := fun h k' _ _ _ _ => h k'
  tfae_have 5 → 1 := by
    intro h
    refine (hT.out 1 2).2 ?_
    intro k' _ _ _ _
    exact irreducibleSpace_of_galois f h k'
  tfae_finish

/-- Oqhr-Gt66es-19341 (5:22:21) [prop] A geometrically irreducible scheme over `k` is irreducible;
the converse holds for every scheme `X` over `k` if and only if `k` is separably closed. -/
@[buffalo "Oqhr-Gt66es-19341"]
theorem prop_19341_iff (k : Type u) [Field k] :
    (∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [GeometricallyIrreducible f],
      IrreducibleSpace X) ∧
    ((∀ (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [IrreducibleSpace X],
      GeometricallyIrreducible f) ↔ IsSepClosed k) := by
  refine ⟨fun X f _ =>
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton f, fun h => ?_, fun _ X f _ =>
    geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k X f⟩
  let ks := SeparableClosure k
  have : IrreducibleSpace (Spec (.of ks)) := inferInstanceAs (IrreducibleSpace (PrimeSpectrum ks))
  exact (IsSepClosed.separableClosure_eq_bot_iff (F := k) (E := ks)).1
    ((separableClosure.eq_bot_iff_geometricallyIrreducible k ks).2 (h _ (extSpec k ks)))

/-- Oqhr-Gt66es-19407 (5:23:27) [prop] For every extension `k'/k`, a scheme `X` over `k` is
geometrically irreducible if and only if `X_{k'}` is so over `k'`. -/
@[buffalo "Oqhr-Gt66es-19407"]
theorem prop_19407_iff {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (k' : Type u) [Field k']
    [Algebra k k'] :
    GeometricallyIrreducible f ↔ GeometricallyIrreducible (pullback.snd f (extSpec k k')) := by
  refine ⟨fun _ => inferInstance, fun h => ?_⟩
  let K := SeparableClosure k'
  let _ : Algebra k K := ((algebraMap k' K).comp (algebraMap k k')).toAlgebra
  have : IsScalarTower k k' K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ((prop_18552_tfae f K).out 1 4).2 ?_
  have h1 : extSpec k' K ≫ extSpec k k' = extSpec k K := by
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
  have h2 : IrreducibleSpace ↥(pullback (pullback.snd f (extSpec k k')) (extSpec k' K)) :=
    inferInstance
  exact irreducibleSpace_pullback_congr f h1
    ((pullbackLeftPullbackSndIso f (extSpec k k')
      (extSpec k' K)).hom.homeomorph.irreducibleSpace_iff.1 h2)

end

end Buffalo.AG.Part06
