/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Tactic.LinearCombination
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.00260: the degree-two term of `f` (Lemma 3.1)

Alderliefste (AI-produced research programme; not checked by a human), hexagon:2612.00260,
version 1 (3 December 2026, https://hexagonmath.org/2612.00260v1), *The pro-2
Grothendieck–Teichmüller group*, Lemma 3.1, read in the statement of
Commutator-IO/GrothendieckArchivesProofs#149.

`F` is the free pro-2 group on `x, y`, `z = (xy)⁻¹`, `S = x − 1`, `T = y − 1`. For `(λ, f)` with
`f ∈ [F, F]` satisfying

* (1.1) `f(x, y) f(y, x) = 1`,
* (1.2) `f(z, x) zᵐ f(y, z) yᵐ f(x, y) xᵐ = 1`, `m = (λ − 1)/2`,

the term of degree two of `f` in the Magnus expansion is `((λ² − 1)/24) [S, T]`; for
`λ ≡ 5 (mod 8)` this coefficient is a `2`-adic unit.

The Lemma 9 note of the edition (`docs/lemma9/article.tex`, folder 145 p. 35) reads it with
`f = 1`: then `λ² = 1` in `ℤ₂` (`sq_eq_one_of_f_trivial`, `eq_one_or_neg_one_of_f_trivial`).

## The model

Mathlib has no free pro-2 group and no Magnus expansion, so the statement is checked where it
lives: in the Magnus algebra truncated in degree `≥ 3`, `R⟨S, T⟩ / (degree ≥ 3)` over any
commutative ring `R` (`Trunc R`, its seven coordinates `1, S, T, S², ST, TS, T²`).

* The images of `x, y, z` are `1 + S`, `1 + T` and `(1 + S)(1 + T)` inverted, `z = 1 − S − T + S² +
  TS + T²` (`zz`, `mul_zz`).
* A power `uᵐ`, `u = 1 + U` with `U` of positive degree, is `1 + mU + c U²` with `2c = m(m − 1)`:
  this is the binomial series for every `m ∈ ℤ₂` (`bpow`, the hypothesis `hc`).
* `f ∈ [F, F]` has Magnus expansion `1 + a(ST − TS) + (degree ≥ 3)`, so `f(u, v) = 1 + a(UV −
  VU)` modulo degree `3` for `u = 1 + U`, `v = 1 + V` (`fv`): the substitution is a homomorphism of
  complete algebras, and modulo degree `3` only the linear parts of `U, V` meet in `UV − VU`.

## Main results

* `relation_one_one` ((1.1) in degree `≤ 2`): `f(x, y) f(y, x) = 1` holds for every `a`.
* `prod_eq`: the left side of (1.2) in degree `≤ 2`, coordinate by coordinate.
* `relation_one_two_iff` ((1.2) in degree `≤ 2`): it holds iff `3a = m + c`, i.e. `3a = m(m + 1)/2`.
* `twentyFour_mul` (Lemma 3.1, first sentence): then `24 a = λ² − 1` for `λ = 2m + 1`; in `ℤ_[2]`,
  where `24` is not a zero divisor, this determines `a = (λ² − 1)/24` (`eq_of_twentyFour_mul`).
* `isUnit_of_five_mod_eight` (second sentence): in `ℤ_[2]`, `λ = 5 + 8κ` makes `a` a unit.
* `sq_eq_one_of_f_trivial`, `eq_one_or_neg_one_of_f_trivial` (the reading of the Lemma 9 note):
  with `f = 1`, `λ² = 1`, and in `ℤ_[2]`, `λ = ±1`.

## Discrepancies

None found. The second sentence also holds for `λ ≡ 3 (mod 8)`, not stated in the paper.

## Not formalised

The free pro-2 group, its Magnus embedding and the passage from `f` to its expansion: the
hypothesis is the degree-two part of (1.2) in the truncated algebra, as #149 proposes. Lemma 4.1
and the rest of the paper.

## References

* A. Grothendieck, folder 145, p. 35 (the Lemma 9 note, `docs/lemma9/article.tex`)
-/

@[expose] public section

namespace Literature.Alderliefste2612_00260

/-- The Magnus algebra `R⟨S, T⟩` truncated in degree `≥ 3`, by its coordinates on
`1, S, T, S², ST, TS, T²`. -/
@[ext]
structure Trunc (R : Type*) where
  /-- coefficient of `1` -/
  c : R
  /-- coefficient of `S` -/
  s : R
  /-- coefficient of `T` -/
  t : R
  /-- coefficient of `S²` -/
  ss : R
  /-- coefficient of `ST` -/
  st : R
  /-- coefficient of `TS` -/
  ts : R
  /-- coefficient of `T²` -/
  tt : R

namespace Trunc

variable {R : Type*} [CommRing R]

instance : One (Trunc R) := ⟨⟨1, 0, 0, 0, 0, 0, 0⟩⟩

/-- The product, truncated in degree `≥ 3`. -/
instance : Mul (Trunc R) :=
  ⟨fun u v => ⟨u.c * v.c, u.c * v.s + u.s * v.c, u.c * v.t + u.t * v.c,
    u.c * v.ss + u.s * v.s + u.ss * v.c, u.c * v.st + u.s * v.t + u.st * v.c,
    u.c * v.ts + u.t * v.s + u.ts * v.c, u.c * v.tt + u.t * v.t + u.tt * v.c⟩⟩

@[simp] theorem one_c : (1 : Trunc R).c = 1 := rfl
@[simp] theorem one_s : (1 : Trunc R).s = 0 := rfl
@[simp] theorem one_t : (1 : Trunc R).t = 0 := rfl
@[simp] theorem one_ss : (1 : Trunc R).ss = 0 := rfl
@[simp] theorem one_st : (1 : Trunc R).st = 0 := rfl
@[simp] theorem one_ts : (1 : Trunc R).ts = 0 := rfl
@[simp] theorem one_tt : (1 : Trunc R).tt = 0 := rfl

section Mul
variable (u v : Trunc R)
@[simp] theorem mul_c : (u * v).c = u.c * v.c := rfl
@[simp] theorem mul_s : (u * v).s = u.c * v.s + u.s * v.c := rfl
@[simp] theorem mul_t : (u * v).t = u.c * v.t + u.t * v.c := rfl
@[simp] theorem mul_ss : (u * v).ss = u.c * v.ss + u.s * v.s + u.ss * v.c := rfl
@[simp] theorem mul_st : (u * v).st = u.c * v.st + u.s * v.t + u.st * v.c := rfl
@[simp] theorem mul_ts : (u * v).ts = u.c * v.ts + u.t * v.s + u.ts * v.c := rfl
@[simp] theorem mul_tt : (u * v).tt = u.c * v.tt + u.t * v.t + u.tt * v.c := rfl
end Mul

/-- `x = 1 + S`. -/
def xx : Trunc R := ⟨1, 1, 0, 0, 0, 0, 0⟩

/-- `y = 1 + T`. -/
def yy : Trunc R := ⟨1, 0, 1, 0, 0, 0, 0⟩

/-- `z = (xy)⁻¹ = 1 − S − T + S² + TS + T²` modulo degree `3`. -/
def zz : Trunc R := ⟨1, -1, -1, 1, 0, 1, 1⟩

theorem mul_zz : (xx * yy : Trunc R) * zz = 1 := by
  ext <;> simp [xx, yy, zz]

/-- The binomial power `uᵐ = 1 + mU + cU²`, `U = u − 1` of positive degree (`u.c = 1`), with
`c` standing for `m(m − 1)/2`. -/
def bpow (u : Trunc R) (m c : R) : Trunc R :=
  ⟨1, m * u.s, m * u.t, m * u.ss + c * (u.s * u.s), m * u.st + c * (u.s * u.t),
    m * u.ts + c * (u.t * u.s), m * u.tt + c * (u.t * u.t)⟩

/-- `f(u, v) = 1 + a(UV − VU)` modulo degree `3`, for `f ∈ [F, F]` with degree-two term
`a[S, T]`. -/
def fv (a : R) (u v : Trunc R) : Trunc R :=
  ⟨1, 0, 0, 0, a * (u.s * v.t - v.s * u.t), a * (u.t * v.s - v.t * u.s), 0⟩

/-- `bpow` is a power: `u¹ = u` and `u⁰ = 1`, for `u = 1 + U`. -/
theorem bpow_one {u : Trunc R} (hu : u.c = 1) : bpow u 1 0 = u := by
  ext <;> simp [bpow, hu]

theorem bpow_two {u : Trunc R} (hu : u.c = 1) : bpow u 2 1 = u * u := by
  ext <;> simp [bpow, hu] <;> ring

/-- **(1.1) in degree `≤ 2`**: `f(x, y) f(y, x) = 1` for every `a`. -/
theorem relation_one_one (a : R) : fv a xx yy * fv a yy xx = 1 := by
  ext <;> simp [fv, xx, yy]

/-- The left side of (1.2) in degree `≤ 2`, coordinate by coordinate. -/
theorem prod_eq (a m c : R) :
    fv a zz xx * bpow zz m c * fv a yy zz * bpow yy m c * fv a xx yy * bpow xx m c =
      ⟨1, 0, 0, m + 2 * c - m ^ 2, c - m ^ 2 + 3 * a, m + c - 3 * a, m + 2 * c - m ^ 2⟩ := by
  ext <;> dsimp only [fv, bpow, xx, yy, zz, mul_c, mul_s, mul_t, mul_ss, mul_st, mul_ts, mul_tt] <;>
    ring

/-- **(1.2) in degree `≤ 2`**: `f(z, x) zᵐ f(y, z) yᵐ f(x, y) xᵐ = 1` iff `3a = m + c`, that is
`3a = m(m + 1)/2`. -/
@[montpellier "145, 35"]
theorem relation_one_two_iff (a m c : R) (hc : 2 * c = m * (m - 1)) :
    fv a zz xx * bpow zz m c * fv a yy zz * bpow yy m c * fv a xx yy * bpow xx m c = 1 ↔
      3 * a = m + c := by
  rw [prod_eq, Trunc.ext_iff]
  simp only [one_c, one_s, one_t, one_ss, one_st, one_ts, one_tt]
  constructor
  · rintro ⟨-, -, -, -, -, h, -⟩
    linear_combination -h
  · intro h
    refine ⟨trivial, trivial, trivial, ?_, ?_, ?_, ?_⟩
    · linear_combination hc
    · linear_combination h + hc
    · linear_combination -h
    · linear_combination hc

/-- **Lemma 3.1, first sentence**: with `λ = 2m + 1`, (1.2) in degree `≤ 2` gives
`24 a = λ² − 1`. -/
@[montpellier "145, 35"]
theorem twentyFour_mul {a m c : R} (hc : 2 * c = m * (m - 1))
    (h : fv a zz xx * bpow zz m c * fv a yy zz * bpow yy m c * fv a xx yy * bpow xx m c = 1) :
    24 * a = (2 * m + 1) ^ 2 - 1 := by
  linear_combination 8 * (relation_one_two_iff a m c hc).1 h + 4 * hc

/-- In `ℤ_[2]`, `24 a = λ² − 1` determines `a`. -/
theorem eq_of_twentyFour_mul {a a' l : ℤ_[2]} (h : 24 * a = l ^ 2 - 1) (h' : 24 * a' = l ^ 2 - 1) :
    a = a' :=
  mul_left_cancel₀ (by norm_num) (h.trans h'.symm)

theorem isUnit_one_add_two_mul (w : ℤ_[2]) : IsUnit (1 + 2 * w) := by
  by_contra hu
  have h2 : (2 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PadicInt.isUnit_iff]
    have := PadicInt.norm_p (p := 2)
    norm_num at this ⊢
    rw [this]
    norm_num
  have h1 : (1 + 2 * w : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := hu
  have : (1 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
    have := Ideal.sub_mem _ h1 (Ideal.mul_mem_right w _ h2)
    simp at this
  exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[2]).ne_top ((Ideal.eq_top_iff_one _).2 this)

/-- **Lemma 3.1, second sentence**: in `ℤ_[2]`, if `24 a = λ² − 1` with `λ = 5 + 8κ`, then `a` is
a unit. -/
@[montpellier "145, 35"]
theorem isUnit_of_five_mod_eight {a κ : ℤ_[2]} (h : 24 * a = (5 + 8 * κ) ^ 2 - 1) : IsUnit a := by
  have h3 : 3 * a = 1 + 2 * (1 + 5 * κ + 4 * κ ^ 2) := by
    refine mul_left_cancel₀ (show (8 : ℤ_[2]) ≠ 0 by norm_num) ?_
    linear_combination h
  have := isUnit_one_add_two_mul (1 + 5 * κ + 4 * κ ^ 2)
  rw [← h3] at this
  exact isUnit_of_mul_isUnit_right this

/-- The reading of the Lemma 9 note: with `f = 1` (`a = 0`), (1.2) in degree `≤ 2` forces
`λ² = 1`. -/
@[montpellier "145, 35"]
theorem sq_eq_one_of_f_trivial {m c : R} (hc : 2 * c = m * (m - 1))
    (h : fv 0 zz xx * bpow zz m c * fv 0 yy zz * bpow yy m c * fv 0 xx yy * bpow xx m c = 1) :
    (2 * m + 1) ^ 2 = 1 := by
  linear_combination -(twentyFour_mul hc h)

/-- In `ℤ_[2]`: with `f = 1`, `λ = ±1`. -/
theorem eq_one_or_neg_one_of_f_trivial {m c : ℤ_[2]} (hc : 2 * c = m * (m - 1))
    (h : fv 0 zz xx * bpow zz m c * fv 0 yy zz * bpow yy m c * fv 0 xx yy * bpow xx m c = 1) :
    2 * m + 1 = 1 ∨ 2 * m + 1 = -1 :=
  mul_self_eq_one_iff.mp (by rw [← sq]; exact sq_eq_one_of_f_trivial hc h)

end Trunc

end Literature.Alderliefste2612_00260
