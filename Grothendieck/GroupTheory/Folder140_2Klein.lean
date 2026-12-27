/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 140-2, page 551: the Klein four-group acts trivially on `M_{0,4}`

Page 551 of folder 140-2 (§ 37 of *La Longue Marche*), Proposition: for `card I = 4`, the
subgroup `V(I)` of `𝔖_I` formed of `1` and the even involutions acts trivially on `M^!_{0,I}`, so
`𝔖_I` acts through `𝔖_I/V(I)`; Corollaire: for `i ∈ I`, the action of `𝔖_{I ∖ {i}} ⊂ 𝔖_I` is
deduced from that of the quotient via the canonical isomorphism `𝔖_{I ∖ {i}} ≃ 𝔖_I/V(I)`.

The coordinate on `M_{0,4}` is the cross-ratio; on points of `ℙ¹` away from `∞` (the general
case, after a translation), the Proposition is the invariance of the cross-ratio under the three
double transpositions. The page was located through the transcription of
KokunoYumeto/grothendieck-longue-marche (edition 18, `140-2_scan552`, AI-produced, checked by
no person) and read on the Montpellier facsimile; page numbers are ours.

## Main results

* `InV`, `inV_iff`: `V(4)` is `1` and the three double transpositions;
* `crossRatio_comp_of_inV`: the cross-ratio `(x₀ − x₂)(x₁ − x₃)/((x₀ − x₃)(x₁ − x₂))` of four
  elements of a field is invariant under `V(4)` (the Proposition, on affine coordinates);
* `corollaire_p551`: for every `i`, each coset of `V(4)` in `𝔖₄` has exactly one element fixing
  `i`, that is `𝔖_{I ∖ {i}} → 𝔖_I/V(I)` is bijective.

## Not formalised

`M^!_{0,I}` itself as a scheme (or stack) with its `𝔖_I`-action. The points at infinity are
treated in `Folder140_2CrossRatio`.

## References

* A. Grothendieck, cote 140-2, p. 551, Proposition and Corollaire; located
  via KokunoYumeto/grothendieck-longue-marche, edition 18; `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_2

open Equiv

/-- `V(4)`: `1` and the even involutions of `𝔖₄`. -/
@[montpellier "140-2, 551"]
def InV (σ : Perm (Fin 4)) : Prop := σ = 1 ∨ (σ * σ = 1 ∧ σ ≠ 1 ∧ Perm.sign σ = 1)

instance : DecidablePred InV := fun _ => inferInstanceAs (Decidable (_ ∨ _))

/-- `V(4)` is `1` and the three double transpositions. -/
@[montpellier "140-2, 551"]
theorem inV_iff : ∀ σ : Perm (Fin 4), InV σ ↔ σ = 1 ∨ σ = swap 0 1 * swap 2 3 ∨
    σ = swap 0 2 * swap 1 3 ∨ σ = swap 0 3 * swap 1 2 := by
  decide

/-- The cross-ratio `(x₀ − x₂)(x₁ − x₃)/((x₀ − x₃)(x₁ − x₂))`. -/
def crossRatio {K : Type*} [Field K] (x : Fin 4 → K) : K :=
  (x 0 - x 2) * (x 1 - x 3) / ((x 0 - x 3) * (x 1 - x 2))

/-- The Proposition of page 551, in affine coordinates: `V(4)` leaves the cross-ratio
invariant. -/
@[montpellier "140-2, 551"]
theorem crossRatio_comp_of_inV {K : Type*} [Field K] (x : Fin 4 → K) (σ : Perm (Fin 4))
    (hσ : InV σ) : crossRatio (x ∘ σ) = crossRatio x := by
  rcases (inV_iff σ).1 hσ with rfl | rfl | rfl | rfl <;>
    simp [crossRatio, swap_apply_of_ne_of_ne] <;> ring

set_option maxRecDepth 100000 in
/-- The Corollaire of page 551: for every `i`, each coset `τV(4)` has exactly one element fixing
`i`, so `𝔖_{I ∖ {i}} → 𝔖_I/V(I)` is bijective. -/
@[montpellier "140-2, 551"]
theorem corollaire_p551 : ∀ (i : Fin 4) (τ : Perm (Fin 4)),
    (∃ σ : Perm (Fin 4), σ i = i ∧ InV (σ⁻¹ * τ)) ∧
      ∀ σ σ' : Perm (Fin 4), σ i = i ∧ InV (σ⁻¹ * τ) ∧ σ' i = i ∧ InV (σ'⁻¹ * τ) → σ = σ' := by
  decide

end Grothendieck.Folder140_2
