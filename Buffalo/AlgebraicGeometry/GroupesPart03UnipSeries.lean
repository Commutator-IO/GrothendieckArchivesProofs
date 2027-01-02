/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/

module

public import Buffalo.AlgebraicGeometry.GroupesPart03UnipChoice
public import Grothendieck.Attr
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Embedding
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Reduced
public import TauCeti.RingTheory.Smooth.GeometricallyReduced
public import LeanPool.UnipotentGroups.Main

/-!
# Buffalo, algebraic groups, Part 03: unipotent groups are successive extensions of `𝔾_a`

This file ends the proof of the entry `3ULFIl_2Wis-25487` of `docs/buffalo-groupes/index.tex`: over
an algebraically closed field, a smooth connected unipotent group is a successive extension of
groups `𝔾_a`. The plan of the proof is in `GroupesPart03UnipCore.lean`.

* `IsGaExtension i q`: the sequence `1 → 𝔾_a → Spec A → Spec B → 1` given by `i : B → A` and
  `q : A → O(𝔾_a)` is exact.
* `IsIteratedGaExtension`: the successive extensions of groups `𝔾_a`.
* `isIteratedGaExtension_of_unipotent`: the theorem.

The proofs are in lean-pool, project `UnipotentGroups`, to which they were contributed from this
repository; this file keeps the names used here.
-/

@[expose] public section

namespace Buffalo.Groupes.Part03.UnipCore

open TensorProduct Coalgebra Polynomial TauCeti

universe u

-- `B[X]` has here the structure of `polyHopf`, and not the one of a monoid algebra

attribute [-instance] AddMonoidAlgebra.instCoalgebra AddMonoidAlgebra.instBialgebra
  AddMonoidAlgebra.instHopfAlgebraStruct AddMonoidAlgebra.instHopfAlgebra

variable {k : Type u} [Field k]

/-- The morphisms `i : B → A` and `q : A → O(𝔾_a)` give an exact sequence of affine groups
`1 → 𝔾_a → Spec A → Spec B → 1`: `Spec A → Spec B` is faithfully flat, `𝔾_a → Spec A` is a closed
immersion, and its image is the kernel, defined by the augmentation ideal of `B`. -/
@[reducible] alias IsGaExtension := LeanPool.UnipotentGroups.IsGaExtension

theorem IsGaExtension.faithfullyFlat {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B]
    [HopfAlgebra k B] {i : B →ₐc[k] A} {q : A →ₐc[k] SymmetricAlgebra k k} (self : IsGaExtension i
    q) :
    type_of% (@LeanPool.UnipotentGroups.IsGaExtension.faithfullyFlat _ _ _ _ _ _ _ _ _ _ self) :=
  LeanPool.UnipotentGroups.IsGaExtension.faithfullyFlat self

theorem IsGaExtension.ker_eq {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra
    k B] {i : B →ₐc[k] A} {q : A →ₐc[k] SymmetricAlgebra k k} (self : IsGaExtension i q) :
    type_of% (@LeanPool.UnipotentGroups.IsGaExtension.ker_eq _ _ _ _ _ _ _ _ _ _ self) :=
  LeanPool.UnipotentGroups.IsGaExtension.ker_eq self

theorem IsGaExtension.surjective {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B]
    [HopfAlgebra k B] {i : B →ₐc[k] A} {q : A →ₐc[k] SymmetricAlgebra k k} (self : IsGaExtension i
    q) :
    type_of% (@LeanPool.UnipotentGroups.IsGaExtension.surjective _ _ _ _ _ _ _ _ _ _ self) :=
  LeanPool.UnipotentGroups.IsGaExtension.surjective self

alias IsGaExtension.mk := LeanPool.UnipotentGroups.IsGaExtension.mk

/-- The Hopf algebras of the successive extensions of groups `𝔾_a`: the smallest class which
contains the trivial group, is stable under isomorphisms, and contains `Spec A` if there is an
exact sequence `1 → 𝔾_a → Spec A → Spec B → 1` with `Spec B` in the class. -/
@[reducible] alias IsIteratedGaExtension := LeanPool.UnipotentGroups.IsIteratedGaExtension
alias IsIteratedGaExtension.extension := LeanPool.UnipotentGroups.IsIteratedGaExtension.extension
alias IsIteratedGaExtension.iso := LeanPool.UnipotentGroups.IsIteratedGaExtension.iso
alias IsIteratedGaExtension.trivial := LeanPool.UnipotentGroups.IsIteratedGaExtension.trivial

/-- The isomorphism `k[X] ≃ O(𝔾_a)` which sends `X` to `T + c`. -/
@[reducible] alias gaEquiv := LeanPool.UnipotentGroups.gaEquiv

section Step

variable {A B : Type u} [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {j : B →ₐc[k] A} {a : A} {s : B ⊗[k] B}
  (has : defect (Bialgebra.comulAlgHom k A) a = sq j s) (hinj : Function.Injective (evX j a))

/-- The morphism `B[X] → O(𝔾_a)`. -/
@[reducible] alias toGa := LeanPool.UnipotentGroups.toGa

alias toGa_C := LeanPool.UnipotentGroups.toGa_C

alias toGa_X := LeanPool.UnipotentGroups.toGa_X

/-- The product of the counits. -/
alias lift_counit := LeanPool.UnipotentGroups.lift_counit

/-- The groups `Spec B[X] → Spec B` and `𝔾_a → Spec B[X]` give an extension by `𝔾_a`. -/
alias exists_isGaExtension := LeanPool.UnipotentGroups.exists_isGaExtension

end Step

variable {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- A proper Hopf subalgebra of the Hopf algebra of a unipotent group is not additively closed. -/
alias exists_addMod_of_unipotent := LeanPool.UnipotentGroups.exists_addMod_of_unipotent

/-- **A smooth connected unipotent group over an algebraically closed field is a successive
extension of groups `𝔾_a`**, for a domain. -/
alias isIteratedGaExtension_of_isDomain :=
  LeanPool.UnipotentGroups.isIteratedGaExtension_of_isDomain

/-- A connected reduced affine group of finite type over an algebraically closed field is
integral: by translation, a point is on only one irreducible component. -/
theorem isDomain_of_connectedSpace [IsAlgClosed k] [Algebra.FiniteType k A] [IsReduced A]
    [ConnectedSpace (PrimeSpectrum A)] : IsDomain A :=
  LeanPool.UnipotentGroups.isDomain_of_connectedSpace k

/-- **A smooth connected unipotent group over an algebraically closed field is a successive
extension of groups `𝔾_a`.** -/
@[buffalo "3ULFIl_2Wis-25487"]
theorem isIteratedGaExtension_of_unipotent [IsAlgClosed k] [Algebra.FiniteType k A]
    [Algebra.Smooth k A] [ConnectedSpace (PrimeSpectrum A)]
    (hA : geometricallyUnipotentPointsCommHopfAlgProperty k (CommHopfAlgCat.of k A)) :
    IsIteratedGaExtension k A := LeanPool.UnipotentGroups.isIteratedGaExtension_of_unipotent hA

end Buffalo.Groupes.Part03.UnipCore
