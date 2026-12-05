/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Grothendieck.Attr

/-!
# Folder 43, page 74: `H^d_A` is left exact once the lower local cohomology vanishes

Finding `43-local-cohomology-concentration`. The first margin note of page 74 reads « fait pour
`H^j_A(G) = 0` si `j < i` lorsque `A` est régulier »: the representability of `G ↦ H^i_A(G)` is
reduced to its left exactness, and left exactness follows from the vanishing of the local
cohomology in the degrees below `i`. For `0 → G′ → G → G″ → 0` exact, the long exact sequence

`⋯ → H^{d−1}_A(G″) → H^d_A(G′) → H^d_A(G) → H^d_A(G″) → ⋯`

gives `0 → H^d_A(G′) → H^d_A(G) → H^d_A(G″)` as soon as `H^{d−1}_A(G″) = 0`.

**The local cohomology is not formalised here.** The functors `H^i_A`, their long exact sequence
and the vanishing below `d` are **hypotheses**: `H i : C ⥤ D` are functors between abelian
categories, and for every short exact sequence `S` the long exact sequence is given as the
exactness at `H^i(S.X₂)` and at `H^{i+1}(S.X₁)` with some connecting map. The vanishing of
`H^i_𝔪(A)` for `i ≠ d` on a regular local ring of dimension `d` (the case `G = 𝔾_a`) is proved in
`Grothendieck.RingTheory.Folder43LocalCohomology` (`isZero_localCohomology_of_ne`); it is not
imported here (that file needs StacksFrontier), and the vanishing for the other groups `G` is not
formalised. What is proved is the homological step of the margin.

## Main results

* `mono_map_of_isZero`, `exact_map_of_isZero`: if `H^{d−1}(S.X₃) = 0`, the image of `S` under
  `H^d` is left exact.
* `leftExact_of_vanishing`: if `H^j` vanishes for every `j < d`, then `H^d` sends every short
  exact sequence to a left exact one.

## References

* A. Grothendieck, folder 43, p. 74 (finding `43-local-cohomology-concentration`)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace Grothendieck.Folder43

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]

/-- The part of the long exact sequence of a family `H i : C ⥤ D` used on page 74: for every short
exact sequence `S`, the sequence `H^i(S.X₁) → H^i(S.X₂) → H^i(S.X₃)` is exact, and there is a
connecting map `δ : H^i(S.X₃) → H^{i+1}(S.X₁)` with `H^i(S.X₃) → H^{i+1}(S.X₁) → H^{i+1}(S.X₂)`
exact. A hypothesis, not a construction. -/
structure LongExact (H : ℤ → C ⥤ D) [∀ i, (H i).PreservesZeroMorphisms] : Prop where
  exact_map (S : ShortComplex C) (hS : S.ShortExact) (i : ℤ) : (S.map (H i)).Exact
  exists_delta (S : ShortComplex C) (hS : S.ShortExact) (i : ℤ) :
    ∃ (δ : (H i).obj S.X₃ ⟶ (H (i + 1)).obj S.X₁) (w : δ ≫ (H (i + 1)).map S.f = 0),
      (ShortComplex.mk δ _ w).Exact

variable {H : ℤ → C ⥤ D} [∀ i, (H i).PreservesZeroMorphisms]

/-- `43-local-cohomology-concentration` (folder 43, p. 74): if `H^{d−1}(G″) = 0`, the map
`H^d(G′) → H^d(G)` is injective (a monomorphism). The long exact sequence is a hypothesis. -/
@[montpellier "43, 74"]
theorem mono_map_of_isZero (hH : LongExact H) {S : ShortComplex C} (hS : S.ShortExact) {d : ℤ}
    (h0 : IsZero ((H (d - 1)).obj S.X₃)) : Mono ((H d).map S.f) := by
  obtain ⟨δ, w, hδ⟩ := hH.exists_delta S hS (d - 1)
  have hd : d - 1 + 1 = d := by omega
  have := hδ.mono_g (h0.eq_of_src _ _)
  convert this using 2 <;> rw [hd]

/-- `43-local-cohomology-concentration` (folder 43, p. 74), the margin note « fait pour
`H^j_A(G) = 0` si `j < i` »: if `H^{d−1}(G″) = 0`, then `0 → H^d(G′) → H^d(G) → H^d(G″)` is
exact. The long exact sequence and the vanishing are hypotheses. -/
@[montpellier "43, 74"]
theorem exact_map_of_isZero (hH : LongExact H) {S : ShortComplex C} (hS : S.ShortExact) {d : ℤ}
    (h0 : IsZero ((H (d - 1)).obj S.X₃)) :
    Mono ((H d).map S.f) ∧ (S.map (H d)).Exact :=
  ⟨mono_map_of_isZero hH hS h0, hH.exact_map S hS d⟩

/-- `43-local-cohomology-concentration` (folder 43, p. 74): if `H^j` vanishes for every `j < d`
(for `H^j_A` on a regular local ring `A` of dimension `d`, the vanishing of page 72), then `H^d`
is left exact: it sends every short exact sequence `0 → G′ → G → G″ → 0` to an exact sequence
`0 → H^d(G′) → H^d(G) → H^d(G″)`. The functors, their long exact sequence and the vanishing are
hypotheses. -/
@[montpellier "43, 74"]
theorem leftExact_of_vanishing (hH : LongExact H) {d : ℤ}
    (hvan : ∀ j < d, ∀ X, IsZero ((H j).obj X)) {S : ShortComplex C} (hS : S.ShortExact) :
    Mono ((H d).map S.f) ∧ (S.map (H d)).Exact :=
  exact_map_of_isZero hH hS (hvan _ (by omega) _)

end Grothendieck.Folder43
