/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Ring
import Grothendieck.Attr

/-!
# Folder 147, page 145: an immersion which is not that of a zero section

`ℤ` acts on the plane `E²` through the powers of the matrix `(1, 1; 0, 1)`, trivially on the line
`E¹ × 0`. For the multiplicities `D' = (E¹; ℤ)` and `Y = (E²; ℤ)` the page says that the extension
of the normal bundle of `D'` by its tangent bundle does not split, so that `D'` is not placed in `Y`
like the zero section of a bundle.

The action being linear, and trivial on `D'`, the extension at every point `x` of the line is
`0 → E¹ → E² → E¹ → 0`, with `ℤ` acting on `E²` by the same matrices; a splitting of the extension
of bundles over `D'` is a family, indexed by the points of the line, of sections commuting with `ℤ`.

* `shear`: the action, `n ↦ (1, n; 0, 1)`.
* `no_equivariant_section`: no section, at any point, commutes with the generator; neither linearity
  nor regularity in `x` is used.
* `not_exists_splitting`: the statement for the families of linear sections.

The multiplicities and the bundles are not defined. The case of a zero section, which splits, is the
remark of the page and is not written.

## References

* A. Grothendieck, folder 147, p. 145, transcription `transcripts/147/batch-08.fr.tex`. The
  facsimile was read: the entries of the matrix are partly overwritten and read `(1, 1; 0, 1)`.
-/

@[expose] public section

namespace Grothendieck.Folder147

variable (K : Type*) [Field K]

/-- P. 145: the action of `n ∈ ℤ` on the plane, `(x, y) ↦ (x + ny, y)`. -/
@[montpellier "147, 145"]
def shear : Multiplicative ℤ →* ((K × K) ≃ₗ[K] (K × K)) where
  toFun n :=
    { toFun := fun p => (p.1 + (n.toAdd : K) * p.2, p.2)
      invFun := fun p => (p.1 - (n.toAdd : K) * p.2, p.2)
      map_add' := fun p q => by ext <;> simp; ring
      map_smul' := fun c p => by ext <;> simp; ring
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  map_one' := by ext <;> simp
  map_mul' m n := by
    ext <;> simp
    ring

variable {K}

theorem shear_apply (n : ℤ) (p : K × K) : shear K (.ofAdd n) p = (p.1 + n * p.2, p.2) := rfl

/-- P. 145: the action is trivial on the line `D'` and on the quotient of the plane by it. -/
@[montpellier "147, 145"]
theorem shear_trivial (n : Multiplicative ℤ) (x : K) (p : K × K) :
    shear K n (x, 0) = (x, 0) ∧ (shear K n p).2 = p.2 := by
  refine ⟨Prod.ext ?_ rfl, rfl⟩
  change x + (n.toAdd : K) * 0 = x
  rw [mul_zero, add_zero]

/-- No map `s` from the quotient to the plane is a section and commutes with the action of the
generator. -/
theorem no_equivariant_section (s : K → K × K) (h : ∀ y, (s y).2 = y) :
    ∃ y, shear K (.ofAdd 1) (s y) ≠ s y := by
  refine ⟨1, fun h1 => ?_⟩
  have h2 := congrArg Prod.fst h1
  rw [shear_apply, h, Int.cast_one, mul_one] at h2
  exact one_ne_zero (add_eq_left.1 h2)

/-- P. 145: the extension over `D' = (E¹; ℤ)` defined by the plane does not split: there is no
family `s x`, `x` in the line, of linear sections of the quotient which commute with `ℤ`. -/
@[montpellier "147, 145"]
theorem not_exists_splitting : ¬∃ s : K → K →ₗ[K] K × K,
    (∀ x y, (s x y).2 = y) ∧ ∀ (n : Multiplicative ℤ) x y, shear K n (s x y) = s x y := by
  rintro ⟨s, h, h'⟩
  obtain ⟨y, hy⟩ := no_equivariant_section (s 0) (h 0)
  exact hy (h' _ 0 y)

end Grothendieck.Folder147
