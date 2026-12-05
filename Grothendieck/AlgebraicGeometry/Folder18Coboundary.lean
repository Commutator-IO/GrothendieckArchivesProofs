/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.Perm.Fin
import Grothendieck.Attr

/-!
# Folder 18, pages 56 and 61: the boxed change-of-place formula is a coboundary

Finding `18-archimedean-lattice-cocycle` (`src/content/findings.ts`); transcription
`transcripts/18/batch-03.fr.tex` (p. 56) and `transcripts/18/batch-04.fr.tex` (p. 61), modernised
reading `transcripts/18/18.modern.tex`, revision of 4 December 2026
(`docs/review/revision-145/18.md`, eighth round).

Page 56 attaches to an archimedean place `v` a map `φ_v : Gal(k/k₀) → G(k)` and writes the
identity it satisfies, `φ_v(τσ) = ^τφ_v(σ) φ_v(τ)`, adding that `ψ_v = φ_v⁻¹` satisfies
`ψ_v(τσ) = ψ_v(τ) ^τψ_v(σ)`. Page 61 changes the place, `M^ℤ_w = g M^ℤ_v`, computes
`σ'_∞ = σ̇_∞ g_∞ σ̇_∞⁻¹ σ_∞ g_∞⁻¹` and boxes `φ_w(σ) = g_∞^σ φ_v(σ) g_∞⁻¹`, the exponent `σ`
inside the box (revision of 4 December 2026, a machine pass on the facsimile, not checked by a
reader).

**The convention.** The boxed formula is a coboundary for the convention of page 56 itself,
`φ(τσ) = ^τφ(σ) φ(τ)` (`IsCocycle`), and not for the usual one `φ(τσ) = φ(τ) ^τφ(σ)`
(`IsCocycleStd`). The two are exchanged by `φ ↦ φ⁻¹` (`isCocycle_iff_inv`), which is the page's
own passage to `ψ_v`; the boxed formula then becomes the usual coboundary
`ψ_w(σ) = g ψ_v(σ) (^σg)⁻¹` (`inv_coboundary`).

## Main results

* `isCocycle_coboundary`: if `φ` satisfies the identity of page 56, so does
  `σ ↦ ^σg φ(σ) g⁻¹`, for every `g`; `cohomologous_equivalence`: « `φ' (σ) = ^σg φ(σ) g⁻¹` for
  some `g` » is an equivalence relation, so the class of `φ_v` does not depend on `v` once two
  places are related as on page 61.
* `isCocycle_iff_inv`, `inv_coboundary`: page 56's `ψ = φ⁻¹` is a cocycle in the usual sense,
  and the box is the usual coboundary for `ψ`.
* `smul_eq_of_lattice` (the computation of page 61): if `L_w = g L_v` and `σ̇ L_v = s L_v`, then
  `σ̇ L_w = (σ̇ g σ̇⁻¹) s g⁻¹ L_w`; with `^σg = σ̇ g σ̇⁻¹` this is the boxed formula.
* `not_isCocycle_conj`: the plain conjugation `σ ↦ g φ(σ) g⁻¹` (the first transcription's
  reading of the box) does not preserve the identity of page 56 in general;
  `not_isCocycleStd_coboundary`: the boxed formula does not preserve the usual identity either.
  Both witnesses: `S₄` acting on itself by conjugation. `coboundary_eq_conj`: when `g` is fixed by
  the action (`g_∞ ∈ G(k₀)`), the box and the conjugation coincide.

## Hypotheses

The geometry stays outside: `G(k)` is any group with an action of `Gal(k/k₀)` (any monoid) by
automorphisms, `φ_v` any map satisfying the identity of page 56, and in `smul_eq_of_lattice` the
lattices are points of any set acted on by a group containing the semilinear `σ̇_∞`. That
`φ_v` satisfies the identity (« On vérifie aussitôt », p. 56) and that `g_∞` exists (`v`, `w`
`M`-equivalent, p. 61) are hypotheses, not proved.

## References

* A. Grothendieck, folder 18, pp. 54–61 (transcriptions `batch-03.fr.tex`, `batch-04.fr.tex`)
* J.-P. Serre, *Cohomologie galoisienne*, I §5.1 (the usual convention)
-/

@[expose] public section

namespace Grothendieck.Folder18

variable {G A : Type*} [Monoid G] [Group A] [MulDistribMulAction G A]

/-- The identity of page 56: `φ(τσ) = ^τφ(σ) φ(τ)`. -/
@[montpellier "18, 56"]
def IsCocycle (φ : G → A) : Prop := ∀ τ σ, φ (τ * σ) = τ • φ σ * φ τ

/-- The usual cocycle identity `φ(τσ) = φ(τ) ^τφ(σ)`, satisfied by `ψ_v = φ_v⁻¹` on page 56. -/
@[montpellier "18, 56"]
def IsCocycleStd (φ : G → A) : Prop := ∀ τ σ, φ (τ * σ) = φ τ * τ • φ σ

/-- The relation of the box of page 61: `φ'(σ) = ^σg φ(σ) g⁻¹` for some `g`. -/
@[montpellier "18, 61"]
def Cohomologous (φ φ' : G → A) : Prop := ∃ g : A, ∀ σ, φ' σ = σ • g * φ σ * g⁻¹

/-- **The box of page 61 is a coboundary** for the convention of page 56: if `φ` satisfies
`φ(τσ) = ^τφ(σ) φ(τ)`, so does `σ ↦ ^σg φ(σ) g⁻¹`. -/
@[montpellier "18, 56–61"]
theorem isCocycle_coboundary {φ : G → A} (hφ : IsCocycle φ) (g : A) :
    IsCocycle (fun σ => σ • g * φ σ * g⁻¹) := by
  intro τ σ
  simp only [hφ τ σ, mul_smul, smul_mul', smul_inv', mul_assoc, inv_mul_cancel_left]

/-- The usual convention has its own coboundary, `σ ↦ g⁻¹ φ(σ) ^σg` (Serre, I §5.1). -/
theorem isCocycleStd_coboundary {φ : G → A} (hφ : IsCocycleStd φ) (g : A) :
    IsCocycleStd (fun σ => g⁻¹ * φ σ * σ • g) := by
  intro τ σ
  simp only [hφ τ σ, mul_smul, smul_mul', smul_inv', mul_assoc, mul_inv_cancel_left]

/-- Page 56's passage to `ψ = φ⁻¹`: `φ` satisfies the identity of page 56 iff `ψ` satisfies the
usual one. -/
@[montpellier "18, 56"]
theorem isCocycle_iff_inv {φ : G → A} : IsCocycle φ ↔ IsCocycleStd (fun σ => (φ σ)⁻¹) := by
  refine forall₂_congr fun τ σ => ?_
  rw [smul_inv', ← mul_inv_rev, inv_inj]

/-- For `ψ = φ⁻¹`, the box reads `ψ_w(σ) = g ψ_v(σ) (^σg)⁻¹`, the usual coboundary
(`isCocycleStd_coboundary` with `g⁻¹`). -/
@[montpellier "18, 61"]
theorem inv_coboundary (φ : G → A) (g : A) (σ : G) :
    (σ • g * φ σ * g⁻¹)⁻¹ = g * (φ σ)⁻¹ * (σ • g)⁻¹ := by
  simp only [mul_inv_rev, inv_inv, mul_assoc]

/-- The relation of the box is an equivalence relation. -/
@[montpellier "18, 61"]
theorem cohomologous_equivalence : Equivalence (Cohomologous (G := G) (A := A)) where
  refl φ := ⟨1, fun σ => by simp⟩
  symm := by
    rintro φ φ' ⟨g, hg⟩
    exact ⟨g⁻¹, fun σ => by simp [hg, smul_inv', mul_assoc]⟩
  trans := by
    rintro φ φ' φ'' ⟨g, hg⟩ ⟨g', hg'⟩
    exact ⟨g' * g, fun σ => by simp [hg, hg', smul_mul', mul_assoc]⟩

/-- **The computation of page 61.** If `L_w = g L_v` and `σ̇ L_v = s L_v`, then
`σ̇ L_w = (σ̇ g σ̇⁻¹) s g⁻¹ L_w`. With `s = φ_v(σ)` (page 54: `σ̇_∞ M^ℤ_v = φ_v(σ) M^ℤ_v`) and
`^σg = σ̇ g σ̇⁻¹`, this is `φ_w(σ) = ^σg φ_v(σ) g⁻¹`. -/
@[montpellier "18, 61"]
theorem smul_eq_of_lattice {E X : Type*} [Group E] [MulAction E X] {Lv Lw : X} {g σd s : E}
    (hw : Lw = g • Lv) (hv : σd • Lv = s • Lv) :
    σd • Lw = (σd * g * σd⁻¹ * s * g⁻¹) • Lw := by
  simp only [hw, mul_smul, inv_smul_smul, ← hv]

/-- When `g` is fixed by the action (`g_∞` defined over `k₀`), the box is a conjugation. -/
@[montpellier "18, 61"]
theorem coboundary_eq_conj (φ : G → A) {g : A} (hg : ∀ σ : G, σ • g = g) (σ : G) :
    σ • g * φ σ * g⁻¹ = g * φ σ * g⁻¹ := by
  rw [hg]

/-- **The plain conjugation is not a coboundary.** For `S₄` acting on itself by inner
automorphisms, `φ(σ) = ^σh h⁻¹` satisfies the identity of page 56 and `σ ↦ g φ(σ) g⁻¹` does not
(`h = g = (2 3)`, `τ = (1 2)`, `σ = (0 1 2)`). -/
@[montpellier "18, 61"]
theorem not_isCocycle_conj :
    ∃ (φ : ConjAct (Equiv.Perm (Fin 4)) → Equiv.Perm (Fin 4)) (g : Equiv.Perm (Fin 4)),
      IsCocycle φ ∧ ¬ IsCocycle (fun σ => g * φ σ * g⁻¹) := by
  refine ⟨fun σ => σ • Equiv.swap 2 3 * 1 * (Equiv.swap 2 3)⁻¹, Equiv.swap 2 3,
    isCocycle_coboundary (fun τ σ => by simp) _, fun H => ?_⟩
  have := H (ConjAct.toConjAct (Equiv.swap 1 2))
    (ConjAct.toConjAct (Equiv.swap 0 1 * Equiv.swap 1 2))
  simp only [ConjAct.smul_def, ← ConjAct.toConjAct_mul, ConjAct.ofConjAct_toConjAct] at this
  revert this
  decide

/-- **The box is not a coboundary for the usual convention.** For `S₄` acting on itself by inner
automorphisms, `φ = 1` satisfies `φ(τσ) = φ(τ) ^τφ(σ)` and `σ ↦ ^σg g⁻¹` does not
(`g = (2 3)`, `τ = (1 2)`, `σ = (0 1 2)`). -/
@[montpellier "18, 61"]
theorem not_isCocycleStd_coboundary :
    ∃ (φ : ConjAct (Equiv.Perm (Fin 4)) → Equiv.Perm (Fin 4)) (g : Equiv.Perm (Fin 4)),
      IsCocycleStd φ ∧ ¬ IsCocycleStd (fun σ => σ • g * φ σ * g⁻¹) := by
  refine ⟨fun _ => 1, Equiv.swap 2 3, fun τ σ => by simp, fun H => ?_⟩
  have := H (ConjAct.toConjAct (Equiv.swap 1 2))
    (ConjAct.toConjAct (Equiv.swap 0 1 * Equiv.swap 1 2))
  simp only [ConjAct.smul_def, ← ConjAct.toConjAct_mul, ConjAct.ofConjAct_toConjAct] at this
  revert this
  decide

end Grothendieck.Folder18
