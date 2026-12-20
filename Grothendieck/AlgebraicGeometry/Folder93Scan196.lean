/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Folder 93, page 195: `p`-divisibility of `k(s)`-points against points of `pE_s`

## What page 195 says (read on the transcription, 20 December 2026)

Page 195 continues question d) of page 196 (the edition notes that page 196 precedes page 195 in
the order of writing; the machine note cited below numbers these sheets « scans 197 and 196 »).
Question d) asks, for a group scheme `E` of finite type over `S` integral, of finite type and
dominant over `Spec ℤ`, and a section `ω`, whether `ω(η)` lies in a connected subgroup of a given
kind when every `ω(s)`, `s` closed, does. Of the case « of unipotent rank zero » Grothendieck
writes, when `E` is commutative: suppose there is an integer `N` such that for every closed point
`s` of `S`, `ω(s)` lies in
`(p^N E)(s) = (p^N E_s)(s) = p^N E(s)`, i.e. that it is divisible by `p^N`
(`p` the characteristic of `k(s)`).

## The counterexample (the identity read on `k(s)`-points)

Read with `E(s) = E_s(k(s))`, the second equality and the « i.e. » fail. Take the elliptic curve
`A : y² + y = x³ - x²` over `ℤ[1/11]` (discriminant `-11`) and `s = (5)`. Multiplication by `5`
is an isogeny of `A_s`, so the image subgroup scheme `5A_s` is `A_s` itself and
`(5A_s)(𝔽₅) = A_s(𝔽₅)`, a group of order `5`; but `5 · A_s(𝔽₅) = 0`. The point `(0, 0)` lies in
`(5A_s)(𝔽₅)` and is not `5` times an `𝔽₅`-point. For `E = A × 𝐆_a`, as in the note, one gets
`5E_s = A_s × 0` and `5 · E_s(𝔽₅) = 0` likewise. The `𝐆_a` factor is not needed: the abelian
scheme `A` alone is already a counterexample. Over `ℤ[1/11]` the section `(0, 0)` (a `5`-torsion
point: the curve is `11a3`) lies in `(pA_s)(k(s)) = A_s(k(s))` at every closed `s`, but is not
divisible by `5` in `A_s(𝔽₅)`.

Read on geometric points (`k(s)` replaced by an algebraic closure) the second equality holds: a
homomorphism of algebraic groups over an algebraically closed field is surjective onto its image
on points. The page does not say which reading is meant; the counterexample refutes only the
reading on `k(s)`-points.

## Main results

The finite, checkable core over `𝔽₅ = ZMod 5`, all of it the edition's complement: since the
page does not say which reading it means, no result is attributed to it.

* `curve`, `curveℤ`, `curveℤ_Δ`, `map_curveℤ`: the integral model has discriminant `-11` and
  reduces modulo `5` to `curve`;
* `nonsingular_iff`: the affine points of `curve` over `𝔽₅` are exactly `(0,0)`, `(0,4)`,
  `(1,0)`, `(1,4)`;
* `card_point`: so `A_s(𝔽₅)` has `5` elements, with the point at infinity;
* `isAddCyclic_point`, `five_nsmul_point`: it is cyclic, and killed by `5`;
* `five_nsmul_prod`: `5` kills `E_s(𝔽₅) = A_s(𝔽₅) × 𝔽₅` as well;
* `not_divisible_identity`: `5 · E_s(𝔽₅)` is the zero subgroup while
  `A_s(𝔽₅) × 0` has `5` elements, and `((0,0), 0)` lies in the latter, not in the former.

## Not formalised

The scheme-theoretic side: that `5A_s = A_s` and `5E_s = A_s × 0` as subgroup schemes (here
`A_s(𝔽₅) × 0` is written for `(5E_s)(𝔽₅)` by hand), the first equality `(p^N E)(s) = (p^N E_s)(s)`,
and the geometric-point reading. Nor the questions d) themselves.

## References

* A. Grothendieck, Folder 93, pp. 195–197
* Kokuno, note HUA-Q21, `research/hua_open_problems/HUA-Q21/HUA_Q21.tex`,
  Proposition `prop:refute-scan196-aux` (AI-produced, checked by no person)
-/

@[expose] public section

namespace Grothendieck.Folder93.Scan196

open WeierstrassCurve WeierstrassCurve.Affine

instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The curve `y² + y = x³ - x²` over `ℤ` (Cremona `11a3`). -/
def curveℤ : WeierstrassCurve ℤ := ⟨0, -1, 1, 0, 0⟩

/-- Its discriminant is `-11`: good reduction away from `11`. -/
theorem curveℤ_Δ : curveℤ.Δ = -11 := by
  simp only [Δ, b₂, b₄, b₆, b₈, curveℤ]
  norm_num

/-- The curve `y² + y = x³ - x²` over `𝔽₅`, the fibre `A_s` at `s = (5)`. -/
def curve : WeierstrassCurve (ZMod 5) := ⟨0, -1, 1, 0, 0⟩

/-- `curve` is the reduction of `curveℤ` modulo `5`. -/
theorem map_curveℤ : curveℤ.map (Int.castRingHom (ZMod 5)) = curve := by
  ext <;> rfl

/-- The four affine `𝔽₅`-points of `y² + y = x³ - x²`, all nonsingular. -/
def affinePoints : Finset (ZMod 5 × ZMod 5) := {(0, 0), (0, 4), (1, 0), (1, 4)}

/-- The nonsingular affine points of `curve` over `𝔽₅` are `(0,0)`, `(0,4)`, `(1,0)`, `(1,4)`. -/
theorem nonsingular_iff (x y : ZMod 5) :
    curve.toAffine.Nonsingular x y ↔ (x, y) ∈ affinePoints := by
  rw [nonsingular_iff', equation_iff']
  revert x y
  decide

/-- `A_s(𝔽₅)` has `5` elements: the four affine points and the point at infinity. -/
theorem card_point : Nat.card curve.toAffine.Point = 5 := by
  have e : curve.toAffine.Point ≃ Option {xy : ZMod 5 × ZMod 5 // xy ∈ affinePoints} :=
    (Equiv.subtypeUnivEquiv (p := fun _ => True) fun _ => trivial).symm.trans
      ((nonsingularPointEquivSubtype trivial).trans
        (Equiv.optionCongr (Equiv.subtypeEquivRight fun xy => by
          rw [exists_prop, and_true, nonsingular_iff])))
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  rfl

/-- `A_s(𝔽₅)` is cyclic of order `5`. -/
theorem isAddCyclic_point : IsAddCyclic curve.toAffine.Point :=
  isAddCyclic_of_prime_card card_point

/-- Multiplication by `5` kills `A_s(𝔽₅)`. -/
theorem five_nsmul_point (P : curve.toAffine.Point) : 5 • P = 0 := by
  have h := card_nsmul_eq_zero' (G := curve.toAffine.Point) (x := P)
  rwa [card_point] at h

/-- Multiplication by `5` kills `E_s(𝔽₅) = A_s(𝔽₅) × 𝐆_a(𝔽₅)`. -/
theorem five_nsmul_prod (g : curve.toAffine.Point × ZMod 5) : 5 • g = 0 := by
  refine Prod.ext (five_nsmul_point _) ?_
  rw [Prod.smul_snd, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Prod.snd_zero]

/-- The point `(0, 0)` of `A_s(𝔽₅)`. -/
def P₀ : curve.toAffine.Point := .some 0 0 ((nonsingular_iff 0 0).mpr (by decide))

/-- **The identity `(pE_s)(s) = p E(s)` of page 195 fails on `k(s)`-points.** For
`E = A × 𝐆_a`, `A : y² + y = x³ - x²`, at `s = (5)`: `5 · E_s(𝔽₅)` is the zero subgroup, while
`A_s(𝔽₅) × 0`, the `𝔽₅`-points of `5E_s = A_s × 0`, has `5` elements; `(P₀, 0)` lies in the
latter and is not `5` times an `𝔽₅`-point. -/
theorem not_divisible_identity :
    (nsmulAddMonoidHom 5 : curve.toAffine.Point × ZMod 5 →+ _).range = ⊥ ∧
      Nat.card ((⊤ : AddSubgroup curve.toAffine.Point).prod (⊥ : AddSubgroup (ZMod 5))) = 5 ∧
      ((P₀, (0 : ZMod 5)) ∈ (⊤ : AddSubgroup curve.toAffine.Point).prod ⊥ ∧
        ∀ g : curve.toAffine.Point × ZMod 5, 5 • g ≠ (P₀, 0)) := by
  refine ⟨?_, ?_, ⟨AddSubgroup.mem_prod.mpr ⟨trivial, zero_mem _⟩, fun g hg => ?_⟩⟩
  · refine eq_bot_iff.mpr ?_
    rintro _ ⟨g, rfl⟩
    exact five_nsmul_prod g
  · rw [Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv, Nat.card_prod,
      Nat.card_congr AddSubgroup.topEquiv.toEquiv, card_point, AddSubgroup.card_bot, mul_one]
  · rw [five_nsmul_prod] at hg
    exact Point.some_ne_zero _ (congrArg Prod.fst hg).symm

end Grothendieck.Folder93.Scan196
