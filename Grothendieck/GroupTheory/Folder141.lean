/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 141, page 11: complex conjugation on `π⁺ = π₁(ℙ¹ ∖ {0, 1, ∞})`

Page 11 of folder 141 (a folder of loose sheets next to *La Longue Marche*) writes, under the
generators `ρ₀, ρ₁, ρ_∞` of `π⁺`, the substitution `ρ₀ ↦ ρ₀⁻¹`, `ρ_∞ ↦ ρ_∞⁻¹`, `ρ₁ ↦ ρ_∞ρ₀`,
which is how complex conjugation acts on `π₁(ℙ¹ ∖ {0, 1, ∞})` for a real base point and
loops chosen symmetrically (the page does not say so in words). With the relation
`ρ_∞ρ₁ρ₀ = 1`, `π⁺` is free on `ρ₀`, `ρ_∞`, and the substitution is an involutive
automorphism.

## Main results

* `conj`: the endomorphism of the free group on `ρ₀`, `ρ_∞` with `ρ₀ ↦ ρ₀⁻¹`, `ρ_∞ ↦ ρ_∞⁻¹`;
* `conj_rho1`: it sends `ρ₁ = ρ_∞⁻¹ρ₀⁻¹` to `ρ_∞ρ₀`; `conj_relation`: it respects
  `ρ_∞ρ₁ρ₀ = 1`;
* `conj_conj`, `conjEquiv`: it is an involution, hence an automorphism.

## Not formalised

The identification of `π⁺` with the topological fundamental group of `ℙ¹(ℂ) ∖ {0, 1, ∞}` and of
the substitution with the action of complex conjugation; the index formula `d′ − 1 = n(d − 1)`
written above it on the same page (Schreier's formula, for which Mathlib has the freeness of
subgroups of free groups but not the rank).

## References

* A. Grothendieck, cote 141, p. 11; `transcripts/141/batch-01.fr.tex`;
  `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder141

/-- `π⁺`, free on `ρ₀` (`false`) and `ρ_∞` (`true`). -/
abbrev PiPlus : Type := FreeGroup Bool

/-- `ρ₀`. -/
def rho0 : PiPlus := FreeGroup.of false

/-- `ρ_∞`. -/
def rhoInf : PiPlus := FreeGroup.of true

/-- `ρ₁`, defined by `ρ_∞ρ₁ρ₀ = 1`. -/
def rho1 : PiPlus := rhoInf⁻¹ * rho0⁻¹

lemma relation : rhoInf * rho1 * rho0 = 1 := by
  simp [rho1]

/-- The substitution of page 11: `ρ₀ ↦ ρ₀⁻¹`, `ρ_∞ ↦ ρ_∞⁻¹`. -/
@[montpellier "141, 11"]
def conj : PiPlus →* PiPlus := FreeGroup.lift fun b => (FreeGroup.of b)⁻¹

@[montpellier "141, 11"]
theorem conj_rho0 : conj rho0 = rho0⁻¹ := by simp [conj, rho0]

@[montpellier "141, 11"]
theorem conj_rhoInf : conj rhoInf = rhoInf⁻¹ := by simp [conj, rhoInf]

/-- `ρ₁ ↦ ρ_∞ρ₀`. -/
@[montpellier "141, 11"]
theorem conj_rho1 : conj rho1 = rhoInf * rho0 := by
  simp [rho1, conj_rho0, conj_rhoInf]

/-- The substitution respects the relation `ρ_∞ρ₁ρ₀ = 1`. -/
@[montpellier "141, 11"]
theorem conj_relation : conj rhoInf * conj rho1 * conj rho0 = 1 := by
  rw [← map_mul, ← map_mul, relation, map_one]

/-- The substitution is an involution. -/
@[montpellier "141, 11"]
theorem conj_conj : conj.comp conj = MonoidHom.id PiPlus := by
  ext b
  simp [conj]

/-- The substitution as an automorphism of `π⁺`. -/
@[montpellier "141, 11"]
def conjEquiv : PiPlus ≃* PiPlus :=
  MonoidHom.toMulEquiv conj conj conj_conj conj_conj

end Grothendieck.Folder141
