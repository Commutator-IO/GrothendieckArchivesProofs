/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import StacksFrontier.AlgebraicGeometry.FiniteFactorization.Basic
import Grothendieck.Attr

/-!
# Buffalo course, algebraic geometry, part 07: Zariski's main theorem, finite form

A separated morphism of finite type `f : X ⟶ Y` with finite fibres, `Y` being quasi-compact and
quasi-separated, is the composite of a quasi-compact open immersion and a finite morphism. Part 07
has the integral form, through the relative normalization; the finite form is Stacks 05K0, proved in
AxiomMath/Stacks.

## Main results

* `Buffalo.AG.Part07.prop_34132_finite`: the factorization.
* `Buffalo.AG.Part07.def_34132`: the quasi-finite morphisms are the morphisms of finite type with
  finite fibres.

## References

* the Buffalo lectures on algebraic geometry (1973), video `Oqhr-Gt66es` (9:28:52)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace Buffalo.AG.Part07

variable {X Y : Scheme.{u}}

/-- Oqhr-Gt66es-34132 (9:28:52) [prop] (definition) A morphism of finite type is quasi-finite, in
the sense of Mathlib's `LocallyQuasiFinite`, if and only if its fibres are finite. -/
@[buffalo "Oqhr-Gt66es-34132"]
theorem def_34132 (f : X ⟶ Y) [LocallyOfFiniteType f] [QuasiCompact f] :
    LocallyQuasiFinite f ↔ ∀ y, (f ⁻¹' {y}).Finite :=
  locallyQuasiFinite_iff_finite_preimage_singleton

/-- Oqhr-Gt66es-34132 (9:28:52) [prop] Zariski's main theorem: if `Y` is quasi-compact and
quasi-separated, a separated morphism of finite type `f : X ⟶ Y` with finite fibres factors as a
quasi-compact open immersion followed by a finite morphism. -/
@[buffalo "Oqhr-Gt66es-34132"]
theorem prop_34132_finite (f : X ⟶ Y) [LocallyOfFiniteType f] [IsSeparated f] [QuasiCompact f]
    [CompactSpace Y] [QuasiSeparatedSpace Y] (hf : ∀ y, (f ⁻¹' {y}).Finite) :
    ∃ (Z : Scheme.{u}) (j : X ⟶ Z) (p : Z ⟶ Y),
      IsOpenImmersion j ∧ QuasiCompact j ∧ IsFinite p ∧ j ≫ p = f := by
  have : LocallyQuasiFinite f := (def_34132 f).2 hf
  obtain ⟨Z, j, p, h₁, h₂, h₃, h₄⟩ :=
    Stacks.FiniteFactorization.exists_isOpenImmersion_isFinite_factorization f
  exact ⟨Z, j, p, h₁, h₂, h₃, h₄.symm⟩

end Buffalo.AG.Part07
