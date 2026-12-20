/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder93GrothendieckKatz
import Grothendieck.Attr

/-!
# The Grothendieck–Katz `p`-curvature conjecture (folder 93, pp. 193–194)

Conjecture 7 of the edition's notes on open problems (`docs/problems/article.tex`, « The
`p`-curvature conjecture »). Page 193 remarks that a connection with finite monodromy has
vanishing `p`-curvature at almost all closed points, and page 194 asks « La réciproque est-elle
vraie ? ». The conjecture is **open**.

## The encoding

`GrothendieckKatzConjecture` is `Grothendieck.Folder93.PCurvature.PCurvatureConjecture`
(`grothendieckKatzConjecture_iff`), written per connection as `GrothendieckKatzFor`:

* **The curve.** An open subset of the affine line over a base of finite type: `A = R[x][1/g]`,
  `R` a domain of finite type over `ℤ` of characteristic `0` (a `ℤ[1/N]`-model of the base),
  `g ≠ 0`, with the derivation `D = d/dx` (`D x = 1`, `D R = 0`).
* **The connection.** `∇ = D + Γ` on the free module `Aⁿ`, `Γ` an `n × n` matrix over `A`.
  On a curve a connection is integrable.
* **The `p`-curvature.** `ψ_p = ∇_Dᵖ − ∇_{Dᵖ}` on `Aⁿ ⊗ 𝔽_p` is the reduction of
  `Γ_p = curvMat D Γ p` (`pCurvature_apply`), since `Dᵖ ≡ 0` modulo `p` on `A`
  (`iterate_mem_span_of_isLocalization`). « Vanishes for almost all `p` »
  (`PCurvatureVanishesAlmostAll`) asks that for all but finitely many primes `p` the entries of
  `Γ_p` lie in `pA`.
* **Finite monodromy.** Written as Katz writes it, as a full set of algebraic solutions
  (`HasAlgebraicSolutions`): a field `L ⊇ A` with a derivation extending `D`, and an invertible
  `Y ∈ GLₙ(L)` with entries algebraic over `A` and `D Y + Γ Y = 0`. The entries generate a
  finite extension of `Frac A`; this is triviality of the connection after a finite cover of the
  generic fibre.

## What the encoding leaves out

* Smooth `X/S` of higher dimension, curves that are not open in the line (a coordinate with
  `D x = 1` on all of `A` is assumed), and non-trivial vector bundles.
* Vanishing at almost all closed points of `S` rather than modulo almost all `p`: the two agree
  because `R/pR` is reduced for almost all `p`, which is not proved here.
* The equivalence of « full set of algebraic solutions » with finite monodromy of the
  analytic continuation over `ℂ`, which is not formalised.

## What is proved

The easy direction (`Grothendieck/AlgebraicGeometry/Folder93GrothendieckKatz.lean`) for rational
solutions in any rank (`pCurvatureVanishesAlmostAll_of_horizontal`) and for rank-one solutions of
Kummer type, `yᵐ ∈ Aˣ` (`pCurvatureVanishesAlmostAll_of_kummer`, `kummer_of_solution`), and on
the punctured line, for `a = c/x`: `ψ_p ≡ (cᵖ − c)/xᵖ` modulo `p`, vanishing for almost all `p`
when `c ∈ ℚ` (`pCurvatureVanishesAlmostAll_const_div`). For Kummer connections both sides hold
(`grothendieckKatzFor_of_kummer`). The general easy direction (algebraic solutions spread out
over a finite étale cover) and every case of the converse are not proved.

## Status

Open. Katz proved it for Gauss–Manin connections (1972). When the differential Galois group is
solvable, rank one in particular, it holds: D. and G. Chudnovsky for curves (1985), then Bost
(2001) and André (2004). Esnault and Groechenig proved it for rigid connections (2020). A proof
for generic curves of large genus has been claimed, and is not reviewed.

## References

* A. Grothendieck, Folder 93, pages 193–194.
* N. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. 18 (1972), 1–118.
* D. V. Chudnovsky, G. V. Chudnovsky, *Applications of Padé approximations to the
  Grothendieck conjecture on linear differential equations*, Lecture Notes in Math. 1135 (1985).
* J.-B. Bost, *Algebraic leaves of algebraic foliations over number fields*, Publ. Math. IHÉS 93
  (2001).
* Y. André, *Sur la conjecture des `p`-courbures de Grothendieck–Katz et un problème de Dwork*,
  in *Geometric aspects of Dwork theory* (2004).
* H. Esnault, M. Groechenig, *Rigid connections and F-isocrystals*, Acta Math. 225 (2020).
-/

@[expose] public section

namespace OpenProblems.PCurvature

open Grothendieck.Folder93.PCurvature Grothendieck.Folder93.GrothendieckKatz Polynomial

/-- The Grothendieck–Katz conjecture for one connection `∇ = D + Γ`: if its `p`-curvature
vanishes for almost all `p`, it has a full set of algebraic solutions. -/
def GrothendieckKatzFor {A : Type} [CommRing A] (D : Derivation ℤ A A) {n : ℕ}
    (Γ : Matrix (Fin n) (Fin n) A) : Prop :=
  PCurvatureVanishesAlmostAll D Γ → HasAlgebraicSolutions D Γ

/-- **The Grothendieck–Katz `p`-curvature conjecture** on open subsets of the affine line over a
base of finite type over `ℤ` (open; page 194, « La réciproque est-elle vraie ? »). -/
@[montpellier "93, 194"]
def GrothendieckKatzConjecture : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Algebra.FiniteType ℤ R]
    (g : R[X]), g ≠ 0 →
    ∀ (A : Type) [CommRing A] [Algebra R[X] A] [IsLocalization.Away g A]
      (D : Derivation ℤ A A),
    D (algebraMap R[X] A X) = 1 → (∀ r : R, D (algebraMap R[X] A (C r)) = 0) →
    ∀ (n : ℕ) (Γ : Matrix (Fin n) (Fin n) A), GrothendieckKatzFor D Γ

/-- The statement is the folder's `PCurvatureConjecture`. -/
theorem grothendieckKatzConjecture_iff : GrothendieckKatzConjecture ↔ PCurvatureConjecture :=
  pCurvatureConjecture_iff.symm

/-- A rank-one connection with a solution of Kummer type, `yᵐ ∈ Aˣ`, satisfies the conjecture
(its conclusion holds; by `pCurvatureVanishesAlmostAll_of_kummer` so does its hypothesis). -/
theorem grothendieckKatzFor_of_kummer {A : Type} [CommRing A] (D : Derivation ℤ A A)
    {L : Type} [Field L] [Algebra A L] (hinj : Function.Injective (algebraMap A L))
    (D' : Derivation ℤ L L) (hD' : ∀ a, D' (algebraMap A L a) = algebraMap A L (D a))
    (a f : A) (hf : IsUnit f) {m : ℕ} (hm : m ≠ 0) (y : L) (hym : y ^ m = algebraMap A L f)
    (hy : D' y + algebraMap A L a * y = 0) : GrothendieckKatzFor D !![a] :=
  fun _ => hasAlgebraicSolutions_of_kummer D hinj D' hD' a f hf hm y hym hy

end OpenProblems.PCurvature
