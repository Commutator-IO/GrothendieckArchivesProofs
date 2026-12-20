/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Alderliefste, hexagon:2612.04461: the rings `Rₙ` behind the non-coherence of `𝓔_irr`

Alderliefste (AI-produced research programme; not checked by a human), hexagon:2612.04461,
version 2 (19 December 2026, https://hexagonmath.org/2612.04461v2), *The classifying
topoi of rings with irreducible or zero-dimensional spectrum are not locally coherent*. The file
follows the machine note HUA-Q08 behind it, whose numbering it keeps: its Theorem 3.1 (`thm:irr`)
is part 1 of Theorem `main` of version 2, and the computation in `Rₙ` of its part (b) is the
paragraph « For a small explicit cover … » after the proof that no noninitial object of `Irr` is
quasi-separated (§ « Intersecting components and quasi-separation »).

Problem p:noncoh of the note on the open problems (`docs/problems/article.tex`; folder 161-2,
pp. 39, 41–42, *Algèbre universelle*): the classifying topos `𝓔_irr` of the geometric theory of
rings with prime nilradical (irreducible spectrum) is not coherent. The machine note
hexagon:2612.04461 (AI-produced, checked by no person; the edition has checked its proofs line by
line) proves, in its Theorem 3.1 (`thm:irr`), that `𝓔_irr` is not even locally coherent, for any
presentation. This file proves the ring-theoretic content of part (b) of that theorem: the
computation in the finite rings `Rₙ = (ℤ/2ⁿ)[X, Y]/(X² + 1, Y² + 1)`. These facts are the
edition's complement to the note (the statements are the note's); nothing here is stated by
Grothendieck.

## How these facts enter the argument

By part (a) of the note's theorem, `𝓔_irr` is the presheaf topos on the opposite of the category
of finitely presented rings with prime nilradical. Let `P = y(ℤ[i]) × y(ℤ[i])`, so
`P(C) = {(x, y) ∈ C² | x² + 1 = 0 = y² + 1}`, and let `Wₘ ⊆ P` be the subpresheaf of pairs with
`(x - y)ᵐ = 0` or `(x + y)ᵐ = 0`. Then `W₁ ⊆ W₂ ⊆ ⋯`, and

* `P = ⋃ₘ Wₘ`: in a ring with prime nilradical, `(x - y)(x + y) = x² - y² = 0` forces `x - y` or
  `x + y` to be nilpotent (`isNilpotent_sub_or_isNilpotent_add`);
* no `Wₙ` is all of `P`: the pair `(X, Y)` lies in `P(Rₙ)`, `Rₙ` has prime nilradical, and
  neither `(X - Y)ⁿ` nor `(X + Y)ⁿ` vanishes in `Rₙ` (`mem_P_not_mem_W`).

So `P` is a union of an increasing chain of subobjects none of which is all of `P`: `P` is not
quasi-compact, whereas `y(ℤ[i])` is; the terminal object `y(ℤ)` is supercompact, so `𝓔_irr` has no
generating family of quasi-separated objects, and is neither coherent nor locally coherent.

## Main results

* `nilradical_eq_mR`: the nilradical of `Rₙ` (`n ≠ 0`) is `𝔪ₙ = (2, X - 1, Y - 1)`;
* `nilradical_isPrime`: it is a prime ideal, so `Rₙ` has irreducible spectrum (every element of
  `Rₙ` is `0` or `1` modulo `𝔪ₙ`, `mem_mR_or_sub_one_mem`);
* `sub_sq_eq`, `one_add_mul_mul_sub`, `sub_pow_odd`, `sub_pow_even`: in any commutative ring with
  `x² + 1 = 0 = y² + 1`, `(x - y)² = -2(1 + xy)`, `(1 + xy)(x - y) = 2(x - y)`,
  `(x - y)²ᵐ⁺¹ = (-1)ᵐ 2²ᵐ (x - y)` and `(x - y)²ᵐ⁺² = (-1)ᵐ⁺¹ 2²ᵐ⁺¹ (1 + xy)`;
* `sub_pow_eq_zero_iff`, `add_pow_eq_zero_iff`: `(X - Y)ᵏ = 0` in `Rₙ` if and only if `k > n`,
  and likewise for `X + Y`: both have nilpotency index exactly `n + 1`;
* `mem_P_not_mem_W`: the conjunction used by the note;
* `isNilpotent_sub_or_isNilpotent_add`: the covering `P = ⋃ₘ Wₘ`, pointwise.

## Implementation notes

`Rₙ` is built as the note describes it, two successive monic quadratic extensions:
`Sₙ = AdjoinRoot (X² + 1)` over `ZMod (2 ^ n)` (`Sn`), then `Rₙ = AdjoinRoot (Y² + 1)` over `Sₙ`
(`Rn`). Non-vanishing is read on coordinates: over any commutative ring `A`, `a + b·root = 0` in
`A[X]/(X² + 1)` forces `a = b = 0` (`coords_eq_zero`), since a monic polynomial of degree `2`
does not divide a nonzero polynomial of degree `≤ 1`. Applied twice, `±2ᵏ⁻¹` is a coordinate of
`(X - Y)ᵏ` in the basis `1, X, Y, XY`, and `2ᵏ⁻¹ = 0` in `ℤ/2ⁿ` exactly when `k > n`.

## Not formalised

Everything about topoi: geometric theories and their classifying topoi, coherent and locally
coherent topoi, quasi-compact and quasi-separated objects, the comparison lemma of part (a)
(SGA 4 III 4.1), SGA 4 VI 2.17 and part (c). The subpresheaves `Wₘ` are not defined; their
properties are stated pointwise, ring by ring. That `Rₙ` is finitely presented over `ℤ` (so that
it is an object of the site) is not stated. Mathlib has neither classifying topoi nor coherent
topoi; non-coherence itself remains the note's, with the edition's check of its proofs.

## References

* Alderliefste, hexagon:2612.04461v2 (AI-produced, checked by no person), Theorem `main` and
  § « Intersecting components and quasi-separation »
* machine note HUA-Q08 (AI-produced, checked by no person), Theorem 3.1
  (`thm:irr`), part (b), and Remark `rem:int-control`
* the note on the open problems (`docs/problems/article.tex`), problem p:noncoh
* A. Grothendieck, folder 161-2, pp. 39, 41–42, *Algèbre universelle*
* [SGA 4] III 4.1, VI 2.17
-/

@[expose] public noncomputable section

open Polynomial

namespace Literature.Alderliefste2612_04461

section Coordinates

variable {A : Type*} [CommRing A]

theorem coords_eq_zero {a b : A}
    (h : AdjoinRoot.of (X ^ 2 + 1 : A[X]) a
      + AdjoinRoot.of (X ^ 2 + 1 : A[X]) b * AdjoinRoot.root (X ^ 2 + 1 : A[X]) = 0) :
    a = 0 ∧ b = 0 := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have e : AdjoinRoot.of (X ^ 2 + 1 : A[X]) a
      + AdjoinRoot.of (X ^ 2 + 1 : A[X]) b * AdjoinRoot.root (X ^ 2 + 1 : A[X])
      = AdjoinRoot.mk (X ^ 2 + 1 : A[X]) (C a + C b * X) := by
    simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
  rw [e, AdjoinRoot.mk_eq_zero] at h
  have hp : C a + C b * X = 0 := by
    by_contra h0
    have hm : (X ^ 2 + 1 : A[X]).Monic := by
      simpa only [map_one] using monic_X_pow_add_C (1 : A) two_ne_zero
    refine hm.not_dvd_of_natDegree_lt h0 ?_ h
    have h2 : (X ^ 2 + 1 : A[X]).natDegree = 2 := by
      simpa only [map_one] using natDegree_X_pow_add_C (n := 2) (r := (1 : A))
    rw [h2]
    have := natDegree_linear_le (a := b) (b := a)
    rw [add_comm] at this
    omega
  constructor
  · simpa using congrArg (fun p : A[X] ↦ p.coeff 0) hp
  · simpa using congrArg (fun p : A[X] ↦ p.coeff 1) hp

theorem of_eq_zero_iff {a : A} : AdjoinRoot.of (X ^ 2 + 1 : A[X]) a = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ (coords_eq_zero (b := 0) (by simpa using h)).1, fun h ↦ by rw [h, map_zero]⟩

theorem root_sq_add_one : AdjoinRoot.root (X ^ 2 + 1 : A[X]) ^ 2 + 1 = 0 := by
  have := AdjoinRoot.mk_self (f := (X ^ 2 + 1 : A[X]))
  simpa only [map_add, map_pow, map_one, AdjoinRoot.mk_X] using this

end Coordinates

section Identities

variable {T : Type*} [CommRing T] {x y : T} (hx : x ^ 2 + 1 = 0) (hy : y ^ 2 + 1 = 0)
include hx hy

theorem sub_sq_eq : (x - y) ^ 2 = -2 * (1 + x * y) := by
  linear_combination hx + hy

theorem one_add_mul_mul_sub : (1 + x * y) * (x - y) = 2 * (x - y) := by
  linear_combination y * hx - x * hy

theorem sub_pow_odd (m : ℕ) : (x - y) ^ (2 * m + 1) = (-1) ^ m * 2 ^ (2 * m) * (x - y) := by
  induction m with
  | zero => ring
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, pow_add, ih]
    linear_combination (-1) ^ m * 2 ^ (2 * m) * ((x - 3 * y) * hx + (3 * x - y) * hy)

theorem sub_pow_even (m : ℕ) :
    (x - y) ^ (2 * m + 2) = (-1) ^ (m + 1) * 2 ^ (2 * m + 1) * (1 + x * y) := by
  rw [pow_succ, sub_pow_odd hx hy]
  linear_combination (-1) ^ m * 2 ^ (2 * m) * (hx + hy)


/-- **The cover `P = ⋃ₘ Wₘ`, pointwise**: in a commutative ring with prime nilradical, if
`x² + 1 = 0 = y² + 1` then `x - y` or `x + y` is nilpotent. -/
theorem isNilpotent_sub_or_isNilpotent_add (hT : (nilradical T).IsPrime) :
    IsNilpotent (x - y) ∨ IsNilpotent (x + y) := by
  have h : (x - y) * (x + y) ∈ nilradical T := by
    rw [show (x - y) * (x + y) = 0 by linear_combination hx - hy]
    exact Ideal.zero_mem _
  rcases hT.mem_or_mem h with h | h
  · exact Or.inl (mem_nilradical.1 h)
  · exact Or.inr (mem_nilradical.1 h)

end Identities

section Rn

variable (n : ℕ)

/-- The Gaussian integers modulo `2ⁿ`, `(ℤ/2ⁿ)[X]/(X² + 1)`. -/
abbrev Sn : Type := AdjoinRoot (X ^ 2 + 1 : (ZMod (2 ^ n))[X])

/-- The ring `Rₙ = (ℤ/2ⁿ)[X, Y]/(X² + 1, Y² + 1)`, as the note presents it: two successive monic
quadratic extensions, `Rₙ = Sₙ[Y]/(Y² + 1)` with `Sₙ = (ℤ/2ⁿ)[X]/(X² + 1)`. -/
abbrev Rn : Type := AdjoinRoot (X ^ 2 + 1 : (Sn n)[X])

/-- The class of `X` in `Rₙ`. -/
def xR : Rn n := AdjoinRoot.of _ (AdjoinRoot.root _)

/-- The class of `Y` in `Rₙ`. -/
def yR : Rn n := AdjoinRoot.root _

/-- The structure map `ℤ/2ⁿ → Rₙ`. -/
def ι : ZMod (2 ^ n) →+* Rn n := (AdjoinRoot.of _).comp (AdjoinRoot.of _)

variable {n}

theorem xR_sq_add_one : xR n ^ 2 + 1 = 0 := by
  rw [xR, ← map_pow, ← map_one (AdjoinRoot.of _), ← map_add, root_sq_add_one, map_zero]

theorem yR_sq_add_one : yR n ^ 2 + 1 = 0 := root_sq_add_one

theorem ι_eq_zero_iff {c : ZMod (2 ^ n)} : ι n c = 0 ↔ c = 0 := by
  rw [ι, RingHom.comp_apply, of_eq_zero_iff, of_eq_zero_iff]

theorem two_pow_eq_zero : (2 : Rn n) ^ n = 0 := by
  have h : ((2 ^ n : ℕ) : Rn n) = 0 := by
    rw [← map_natCast (ι n), ZMod.natCast_self, map_zero]
  exact_mod_cast h

theorem nontrivial_Rn (hn : n ≠ 0) : Nontrivial (Rn n) := by
  have : Nontrivial (ZMod (2 ^ n)) :=
    ZMod.nontrivial_iff.2 (by simpa using Nat.one_lt_two_pow hn |>.ne')
  refine ⟨0, 1, fun h ↦ ?_⟩
  have h1 : ι n 1 = 0 := by rw [map_one]; exact h.symm
  exact one_ne_zero (ι_eq_zero_iff.1 h1)

theorem natCast_eq_zero_or_one {Q : Type*} [CommRing Q] (h2 : (2 : Q) = 0) (k : ℕ) :
    (k : Q) = 0 ∨ (k : Q) = 1 := by
  induction k with
  | zero => exact Or.inl Nat.cast_zero
  | succ k ih =>
    rw [Nat.cast_succ]
    rcases ih with h | h
    · right; rw [h, zero_add]
    · left; linear_combination h + h2

/-- The ideal `𝔪ₙ = (2, X - 1, Y - 1)` of `Rₙ`. -/
def mR (n : ℕ) : Ideal (Rn n) := Ideal.span {2, xR n - 1, yR n - 1}

/-- Modulo `𝔪ₙ`, every element of `Rₙ` is `0` or `1`. -/
theorem mem_mR_or_sub_one_mem (r : Rn n) : r ∈ mR n ∨ r - 1 ∈ mR n := by
  set θ := Ideal.Quotient.mk (mR n)
  have h2 : (2 : Rn n ⧸ mR n) = 0 := by
    rw [← map_ofNat θ 2]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  have hx : θ (xR n) = 1 := by
    rw [← map_one θ, Ideal.Quotient.eq]; exact Ideal.subset_span (by simp)
  have hy : θ (yR n) = 1 := by
    rw [← map_one θ, Ideal.Quotient.eq]; exact Ideal.subset_span (by simp)
  -- the image of `of a` under a ring map sending the root to `1` is the image of an element of
  -- the base ring
  have key : ∀ {B : Type} [CommRing B] (ψ : AdjoinRoot (X ^ 2 + 1 : B[X]) →+* _ ⧸ mR n),
      ψ (AdjoinRoot.root _) = 1 → ∀ s, ∃ b, ψ s = ψ (AdjoinRoot.of _ b) := by
    intro B _ ψ hψ s
    induction s using AdjoinRoot.induction_on with
    | ih p =>
      refine ⟨p.eval 1, ?_⟩
      rw [← AdjoinRoot.aeval_eq, aeval_def, AdjoinRoot.algebraMap_eq, hom_eval₂, hψ,
        eval₂_at_one, RingHom.comp_apply]
  obtain ⟨s, hs⟩ := key θ hy r
  obtain ⟨a, ha⟩ := key (θ.comp (AdjoinRoot.of _)) hx s
  rw [RingHom.comp_apply] at ha
  have hθ : θ r = 0 ∨ θ r = 1 := by
    rw [hs, ha, ← ZMod.natCast_zmod_val a, map_natCast, map_natCast]
    exact natCast_eq_zero_or_one h2 a.val
  rcases hθ with h | h
  · exact Or.inl (Ideal.Quotient.eq_zero_iff_mem.1 h)
  · right
    rw [← map_one θ, Ideal.Quotient.eq] at h
    exact h

theorem isNilpotent_xR_sub_one : IsNilpotent (xR n - 1) := by
  refine ⟨2 * n, ?_⟩
  have h : (xR n - 1) ^ 2 = -xR n * 2 := by linear_combination xR_sq_add_one (n := n)
  rw [pow_mul, h, mul_pow, two_pow_eq_zero, mul_zero]

theorem isNilpotent_yR_sub_one : IsNilpotent (yR n - 1) := by
  refine ⟨2 * n, ?_⟩
  have h : (yR n - 1) ^ 2 = -yR n * 2 := by linear_combination yR_sq_add_one (n := n)
  rw [pow_mul, h, mul_pow, two_pow_eq_zero, mul_zero]

/-- The nilradical of `Rₙ` is `𝔪ₙ = (2, X - 1, Y - 1)`. -/
theorem nilradical_eq_mR (hn : n ≠ 0) : nilradical (Rn n) = mR n := by
  have := nontrivial_Rn hn
  apply le_antisymm
  · intro r hr
    rcases mem_mR_or_sub_one_mem r with h | h
    · exact h
    · exfalso
      have hnil : IsNilpotent (r - 1) := by
        refine (mem_nilradical.1 ?_)
        refine (Ideal.span_le.2 ?_) h
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨n, two_pow_eq_zero⟩
        · exact isNilpotent_xR_sub_one
        · exact isNilpotent_yR_sub_one
      have hu : IsUnit (r - 1 + 1) := hnil.isUnit_add_one
      rw [sub_add_cancel] at hu
      exact (mem_nilradical.1 hr).not_isUnit hu
  · refine Ideal.span_le.2 ?_
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨n, two_pow_eq_zero⟩
    · exact isNilpotent_xR_sub_one
    · exact isNilpotent_yR_sub_one

/-- The nilradical of `Rₙ` is a prime ideal: `Rₙ` is a ring with irreducible spectrum. -/
theorem nilradical_isPrime (hn : n ≠ 0) : (nilradical (Rn n)).IsPrime := by
  rw [nilradical_eq_mR hn]
  have := nontrivial_Rn hn
  refine ⟨fun h ↦ ?_, fun {a b} hab ↦ ?_⟩
  · have h1 : (1 : Rn n) ∈ nilradical (Rn n) := by rw [nilradical_eq_mR hn, h]; trivial
    exact (mem_nilradical.1 h1).not_isUnit isUnit_one
  · rcases mem_mR_or_sub_one_mem a with ha | ha
    · exact Or.inl ha
    · right
      have : b = a * b - (a - 1) * b := by ring
      rw [this]
      exact sub_mem hab (Ideal.mul_mem_right _ _ ha)

/-- Coordinates of `Rₙ` over `Sₙ` in the basis `1, Y`. -/
theorem coordsR {s t : Sn n} (h : AdjoinRoot.of _ s + AdjoinRoot.of _ t * yR n = 0) :
    s = 0 ∧ t = 0 :=
  coords_eq_zero h

theorem neg_one_pow_mul_two_pow_eq_zero_iff (j e : ℕ) :
    ((-1) ^ j * 2 ^ e : ZMod (2 ^ n)) = 0 ↔ n ≤ e := by
  have h : ((2 : ZMod (2 ^ n)) ^ e) = ((2 ^ e : ℕ) : ZMod (2 ^ n)) := by push_cast; rfl
  rw [neg_one_pow_mul_eq_zero_iff, h, ZMod.natCast_eq_zero_iff,
    Nat.pow_dvd_pow_iff_le_right (by norm_num)]

/-- **The nilpotency index of `X - Y` in `Rₙ` is `n + 1`**: `(X - Y)ᵏ = 0` exactly when
`k ≥ n + 1`. -/
theorem sub_pow_eq_zero_iff (hn : n ≠ 0) (k : ℕ) : (xR n - yR n) ^ k = 0 ↔ n < k := by
  have := nontrivial_Rn hn
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · rcases m with _ | m
    · simp only [mul_zero, pow_zero, one_ne_zero, Nat.not_lt_zero]
    · rw [show 2 * (m + 1) = 2 * m + 2 by ring, sub_pow_even xR_sq_add_one yR_sq_add_one]
      set c : ZMod (2 ^ n) := (-1) ^ (m + 1) * 2 ^ (2 * m + 1) with hc
      have e : ((-1) ^ (m + 1) * 2 ^ (2 * m + 1) * (1 + xR n * yR n) : Rn n)
          = AdjoinRoot.of _ (AdjoinRoot.of _ c)
            + AdjoinRoot.of _ (AdjoinRoot.of _ c * AdjoinRoot.root _) * yR n := by
        simp only [hc, xR, map_mul, map_pow, map_neg, map_one, map_ofNat]
        ring
      have hc0 : c = 0 ↔ n ≤ 2 * m + 1 := neg_one_pow_mul_two_pow_eq_zero_iff _ _
      rw [e]
      constructor
      · intro h
        have := hc0.1 (of_eq_zero_iff.1 (coordsR h).1)
        omega
      · intro h
        rw [hc0.2 (by omega)]
        simp only [map_zero, zero_mul, add_zero]
  · rw [sub_pow_odd xR_sq_add_one yR_sq_add_one]
    set c : ZMod (2 ^ n) := (-1) ^ m * 2 ^ (2 * m) with hc
    have e : ((-1) ^ m * 2 ^ (2 * m) * (xR n - yR n) : Rn n)
        = AdjoinRoot.of _ (AdjoinRoot.of _ c * AdjoinRoot.root _)
          + AdjoinRoot.of _ (-AdjoinRoot.of _ c) * yR n := by
      simp only [hc, xR, map_mul, map_pow, map_neg, map_one, map_ofNat]
      ring
    have hc0 : c = 0 ↔ n ≤ 2 * m := neg_one_pow_mul_two_pow_eq_zero_iff _ _
    rw [e]
    constructor
    · intro h
      have := hc0.1 (of_eq_zero_iff.1 (neg_eq_zero.1 (coordsR h).2))
      omega
    · intro h
      rw [hc0.2 (by omega)]
      simp only [map_zero, zero_mul, neg_zero, add_zero]

/-- **The nilpotency index of `X + Y` in `Rₙ` is `n + 1`**: `(X + Y)ᵏ = 0` exactly when
`k ≥ n + 1`. -/
theorem add_pow_eq_zero_iff (hn : n ≠ 0) (k : ℕ) : (xR n + yR n) ^ k = 0 ↔ n < k := by
  have := nontrivial_Rn hn
  have hy : (-yR n) ^ 2 + 1 = 0 := by linear_combination yR_sq_add_one (n := n)
  rw [show xR n + yR n = xR n - -yR n by ring]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · rcases m with _ | m
    · simp only [mul_zero, pow_zero, one_ne_zero, Nat.not_lt_zero]
    · rw [show 2 * (m + 1) = 2 * m + 2 by ring, sub_pow_even xR_sq_add_one hy]
      set c : ZMod (2 ^ n) := (-1) ^ (m + 1) * 2 ^ (2 * m + 1) with hc
      have e : ((-1) ^ (m + 1) * 2 ^ (2 * m + 1) * (1 + xR n * -yR n) : Rn n)
          = AdjoinRoot.of _ (AdjoinRoot.of _ c)
            + AdjoinRoot.of _ (-(AdjoinRoot.of _ c * AdjoinRoot.root _)) * yR n := by
        simp only [hc, xR, map_mul, map_pow, map_neg, map_one, map_ofNat]
        ring
      have hc0 : c = 0 ↔ n ≤ 2 * m + 1 := neg_one_pow_mul_two_pow_eq_zero_iff _ _
      rw [e]
      constructor
      · intro h
        have := hc0.1 (of_eq_zero_iff.1 (coordsR h).1)
        omega
      · intro h
        rw [hc0.2 (by omega)]
        simp only [map_zero, zero_mul, neg_zero, add_zero]
  · rw [sub_pow_odd xR_sq_add_one hy]
    set c : ZMod (2 ^ n) := (-1) ^ m * 2 ^ (2 * m) with hc
    have e : ((-1) ^ m * 2 ^ (2 * m) * (xR n - -yR n) : Rn n)
        = AdjoinRoot.of _ (AdjoinRoot.of _ c * AdjoinRoot.root _)
          + AdjoinRoot.of _ (AdjoinRoot.of _ c) * yR n := by
      simp only [hc, xR, map_mul, map_pow, map_neg, map_one, map_ofNat]
      ring
    have hc0 : c = 0 ↔ n ≤ 2 * m := neg_one_pow_mul_two_pow_eq_zero_iff _ _
    rw [e]
    constructor
    · intro h
      have := hc0.1 (of_eq_zero_iff.1 (coordsR h).2)
      omega
    · intro h
      rw [hc0.2 (by omega)]
      simp only [map_zero, zero_mul, add_zero]

/-- **The point `(X, Y)` of `P(Rₙ)` outside `Wₙ(Rₙ)`**, as the note's Theorem 3.1(b) uses it:
`Rₙ` has prime nilradical, `X² + 1 = 0 = Y² + 1` in `Rₙ`, and neither `(X - Y)ⁿ` nor `(X + Y)ⁿ`
vanishes. -/
theorem mem_P_not_mem_W (hn : n ≠ 0) :
    (nilradical (Rn n)).IsPrime ∧ xR n ^ 2 + 1 = 0 ∧ yR n ^ 2 + 1 = 0 ∧
      (xR n - yR n) ^ n ≠ 0 ∧ (xR n + yR n) ^ n ≠ 0 :=
  ⟨nilradical_isPrime hn, xR_sq_add_one, yR_sq_add_one,
    fun h ↦ lt_irrefl n ((sub_pow_eq_zero_iff hn n).1 h),
    fun h ↦ lt_irrefl n ((add_pow_eq_zero_iff hn n).1 h)⟩

end Rn

end Literature.Alderliefste2612_04461
