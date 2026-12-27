/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 77, pp. 117–125: biregular affine quadrics

« Quadriques affines birégulières » (folder 77, pp. 117–125): over a scheme `S`, a projective
bundle `P = ℙ(T)`, a smooth quadric `Q` defined by a form `q` up to a unit, and a hyperplane
`H = ℙ(V)`, `V = ker π`, not tangent to `Q`. The bundles and the equivalences of categories are
not formalised; what is here is the linear algebra over a ring (and, for pp. 122–123, over a
field) that the pages carry out, with `φ` the polar form of `q`.

## Main results

* Page 119, Proposition: unique `(λ, a)` with `λq(a) = 1`, `π = φ_{λq}(a, ·)`
  (`page119_prop`); `a` is a basis of `𝔻 = V^⊥` (`page119_basis`).
* Page 120, N.B. a), `2` invertible: `T = V ⊕ 𝔻` orthogonally (`page120_split`), (12)
  `q(v + ta) = q₀(v) + t²` (`quad_add_smul`), and on `E`, `q = q₀ + 1/4` (`page120_E`).
* Page 121, odd rank, any characteristic: (14)–(18) (`page121`).
* Pages 122–123, over a field: rank `≥ 3` and `q` regular force `λ = 1` (`page123_lambda`,
  `page123_sigma`).
* Page 125: (22) `σ(x) = x - 2π(x)a` is an involutive isometry, the symmetry about the origin of
  `E` (`page125`).

## References

* A. Grothendieck, folder 77 of the Montpellier archive; register `docs/registers/
  quadriques-affines/` of the edition.
-/

@[expose] public section

namespace Grothendieck.Folder77Biregular

open QuadraticMap

section Ring

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}

/-- If `q(a) = 1` and `φ(a, v) = 0`, then `q(v + ta) = q(v) + t²`. -/
theorem quad_add_smul {a v : M} (ha : Q a = 1) (hv : polar Q a v = 0) (t : R) :
    Q (v + t • a) = Q v + t ^ 2 := by
  have e : polar Q v (t • a) = 0 := by rw [polar_smul_right, polar_comm, hv, smul_zero]
  rw [polar, sub_sub, sub_eq_zero] at e
  rw [e, QuadraticMap.map_smul, ha, smul_eq_mul, mul_one, pow_two]

/-- **Page 119, Proposition.** Let `φ` be non-degenerate, `π = φ(a′, ·)` the linear form of the
hyperplane `H`, and `q(a′)` a unit (`H` not tangent to `Q`, (6)). There is exactly one pair of a
unit `λ` (the representative `λq` of `Q`) and a section `a` with (8) `λq(a) = 1` and
(9) `π = φ_{λq}(a, ·)`. -/
@[montpellier "77, 119"]
theorem page119_prop {π : M →ₗ[R] R} {a' : M}
    (hnd : ∀ y, (∀ x, polar Q y x = 0) → y = 0) (ha' : ∀ x, polar Q a' x = π x)
    (hu : IsUnit (Q a')) :
    ∃! p : Rˣ × M, (p.1 : R) * Q p.2 = 1 ∧ ∀ x, (p.1 : R) * polar Q p.2 x = π x := by
  obtain ⟨u, hu⟩ := hu
  refine ⟨(u, ((u⁻¹ : Rˣ) : R) • a'), ⟨?_, fun x => ?_⟩, ?_⟩
  · rw [QuadraticMap.map_smul, ← hu]
    simp only [smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, Units.inv_mul]
  · rw [polar_smul_left, smul_eq_mul, ← mul_assoc, Units.mul_inv, one_mul, ha']
  · rintro ⟨l, a⟩ ⟨h1, h2⟩
    have hla : (l : R) • a = a' := by
      rw [← sub_eq_zero]
      apply hnd
      intro x
      rw [polar_sub_left, polar_smul_left, smul_eq_mul, h2, ha', sub_self]
    have hl : l = u := by
      ext
      rw [hu, ← hla, QuadraticMap.map_smul, smul_eq_mul, mul_assoc, h1, mul_one]
    subst hl
    ext
    · rfl
    · simp only
      rw [← hla, smul_smul, Units.inv_mul, one_smul]

/-- **Page 119.** With `π = φ(a, ·)` onto (`π(s) = 1`) and `φ` non-degenerate, `a` is a basis
of `𝔻 = V^⊥`, `V = ker π`: the vectors orthogonal to `V` are the multiples of `a`, and `ra = 0`
forces `r = 0`. -/
@[montpellier "77, 119"]
theorem page119_basis {π : M →ₗ[R] R} {a s : M}
    (hnd : ∀ y, (∀ x, polar Q y x = 0) → y = 0) (hπ : ∀ x, polar Q a x = π x) (hs : π s = 1) :
    (∀ y, (∀ v, π v = 0 → polar Q y v = 0) ↔ ∃ r : R, y = r • a) ∧
      ∀ r : R, r • a = 0 → r = 0 := by
  refine ⟨fun y => ⟨fun hy => ⟨polar Q y s, ?_⟩, ?_⟩, fun r hr => ?_⟩
  · rw [← sub_eq_zero]
    apply hnd
    intro x
    have hx := hy (x - π x • s) (by rw [map_sub, map_smul, hs, smul_eq_mul, mul_one, sub_self])
    rw [polar_sub_right, polar_smul_right, smul_eq_mul, sub_eq_zero] at hx
    rw [polar_sub_left, polar_smul_left, hπ, smul_eq_mul, hx, mul_comm, sub_self]
  · rintro ⟨r, rfl⟩ v hv
    rw [polar_smul_left, hπ, hv, smul_zero]
  · have := congrArg (fun z => polar Q z s) hr
    simp only [polar_smul_left, hπ, hs, smul_eq_mul, mul_one, polar_zero_left] at this
    exact this

/-- **Page 120, N.B. a)**, residue characteristics `≠ 2` (`2` invertible). With `q(a) = 1`,
every `y` is uniquely `v + ta` with `φ(a, v) = 0`: `T = V ⊕ 𝔻`, orthogonally; and (12)
`q(v + ta) = q₀(v) + t²` is `quad_add_smul`. -/
@[montpellier "77, 120"]
theorem page120_split [Invertible (2 : R)] {a : M} (ha : Q a = 1) (y : M) :
    ∃! p : M × R, polar Q a p.1 = 0 ∧ y = p.1 + p.2 • a := by
  have h2 : polar Q a a = 2 := by rw [polar_self, ha, two_smul, one_add_one_eq_two]
  refine ⟨(y - (⅟2 * polar Q a y) • a, ⅟2 * polar Q a y), ⟨?_, by simp⟩, ?_⟩
  · rw [polar_sub_right, polar_smul_right, h2, smul_eq_mul]
    linear_combination (-(polar Q a y)) * invOf_mul_self (2 : R)
  · rintro ⟨v, t⟩ ⟨hv, rfl⟩
    have ht : t = ⅟2 * polar Q a (v + t • a) := by
      rw [polar_add_right, polar_smul_right, hv, h2, smul_eq_mul, zero_add]
      linear_combination (-t) * invOf_mul_self (2 : R)
    ext
    · simp only
      rw [← ht, add_sub_cancel_right]
    · exact ht

/-- **Page 120.** With the normalisation (10) `π(a) = 2`, a point `y` of `E` (`π(y) = 1`) is
`v + a/2` and `q(y) = q₀(v) + 1/4`: the page's `q₀(x) + 1 = 0` uses the normalisation
`π(a) = 1` of p. 121. -/
@[montpellier "77, 120"]
theorem page120_E [Invertible (2 : R)] {a y : M} (ha : Q a = 1) (hy : polar Q a y = 1) :
    Q y = Q (y - (⅟2 : R) • a) + ⅟2 * ⅟2 := by
  have h2 : polar Q a a = 2 := by rw [polar_self, ha, two_smul, one_add_one_eq_two]
  have hv : polar Q a (y - (⅟2 : R) • a) = 0 := by
    rw [polar_sub_right, polar_smul_right, hy, h2, smul_eq_mul]
    linear_combination -invOf_mul_self (2 : R)
  have := quad_add_smul ha hv (⅟2 : R)
  rw [sub_add_cancel] at this
  rw [this, pow_two]

/-- **Page 121**, odd rank, any characteristic. Let `π(a) = 1` (15), `q(a) = 1` (16), `a`
orthogonal to `V = ker π` ((14), `T = V ⊕ 𝔻`). Then every `y` is uniquely `v + ta`, `v ∈ V`;
(17) `q(v + ta) = q₀(v) + t²`; and (18) on `E = π⁻¹(1)`, `q(v + a) = 0` iff `q₀(v) = -1`. -/
@[montpellier "77, 121"]
theorem page121 {π : M →ₗ[R] R} {a : M} (hπa : π a = 1) (ha : Q a = 1)
    (horth : ∀ v, π v = 0 → polar Q a v = 0) :
    (∀ y, ∃! p : M × R, π p.1 = 0 ∧ y = p.1 + p.2 • a) ∧
      (∀ v t, π v = 0 → Q (v + t • a) = Q v + t ^ 2) ∧
      ∀ v, π v = 0 → (Q (v + a) = 0 ↔ Q v = -1) := by
  refine ⟨fun y => ⟨(y - π y • a, π y), ⟨?_, by simp⟩, ?_⟩, fun v t hv => quad_add_smul ha
    (horth v hv) t, fun v hv => ?_⟩
  · rw [map_sub, map_smul, hπa, smul_eq_mul, mul_one, sub_self]
  · rintro ⟨v, t⟩ ⟨hv, rfl⟩
    have ht : π (v + t • a) = t := by rw [map_add, map_smul, hv, hπa, smul_eq_mul, mul_one,
      zero_add]
    ext
    · simp only
      rw [ht, add_sub_cancel_right]
    · exact ht.symm
  · have := quad_add_smul ha (horth v hv) 1
    rw [one_smul, one_pow] at this
    rw [this]
    constructor <;> intro h <;> linear_combination h

/-- The symmetry `σ(x) = x - 2π(x) a` of page 125, (22). -/
def oddSym (π : M →ₗ[R] R) (a : M) : M →ₗ[R] M := LinearMap.id - (2 • π).smulRight a

theorem oddSym_apply (π : M →ₗ[R] R) (a x : M) : oddSym π a x = x - (2 * π x) • a := by
  simp [oddSym, two_smul, add_smul, two_mul]

/-- **Page 125, (22) and (21).** In the setting of page 121, `σ(x) = x - 2π(x)a` is an
involutive isometry, and on `E` it is the symmetry about the origin: `σ(v + a) = -(-v + a)`, the
point `-v` of `E` up to the sign of the homogeneous coordinates. -/
@[montpellier "77, 125"]
theorem page125 {π : M →ₗ[R] R} {a : M} (hπa : π a = 1) (ha : Q a = 1)
    (horth : ∀ v, π v = 0 → polar Q a v = 0) :
    (∀ x, oddSym π a (oddSym π a x) = x) ∧ (∀ x, Q (oddSym π a x) = Q x) ∧
      ∀ v, π v = 0 → oddSym π a (v + a) = -((-v) + a) := by
  have hπ : ∀ x, π (oddSym π a x) = -π x := fun x => by
    rw [oddSym_apply, map_sub, map_smul, hπa, smul_eq_mul, mul_one]; ring
  refine ⟨fun x => ?_, fun x => ?_, fun v hv => ?_⟩
  · rw [oddSym_apply (x := oddSym π a x), hπ, oddSym_apply, sub_sub, ← add_smul]
    have : 2 * π x + 2 * -π x = 0 := by ring
    rw [this, zero_smul, sub_zero]
  · set v := x - π x • a
    have hv : π v = 0 := by
      rw [map_sub, map_smul, hπa, smul_eq_mul, mul_one, sub_self]
    have e1 : x = v + π x • a := by rw [sub_add_cancel]
    have e2 : oddSym π a x = v + (-π x) • a := by
      rw [oddSym_apply, neg_smul, ← sub_eq_add_neg, sub_sub, ← add_smul]
      congr 2
      ring
    calc Q (oddSym π a x) = Q (v + (-π x) • a) := by rw [e2]
      _ = Q v + (-π x) ^ 2 := quad_add_smul ha (horth v hv) _
      _ = Q v + π x ^ 2 := by rw [neg_sq]
      _ = Q (v + π x • a) := (quad_add_smul ha (horth v hv) _).symm
      _ = Q x := by rw [← e1]
  · rw [oddSym_apply, map_add, hv, hπa, zero_add, mul_one, two_smul]
    abel

end Ring

section Field

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {Q : QuadraticForm K V}

/-- **Page 123**, over a field. If `(λ - 1)q = π ℓ` for linear forms `π`, `ℓ`, the rank is
`≥ 3` and `q` is regular (smooth: no nonzero singular vector of the radical), then `λ = 1`. -/
@[montpellier "77, 123"]
theorem page123_lambda (h3 : 3 ≤ Module.finrank K V)
    (hreg : ∀ x, (∀ y, polar Q x y = 0) → Q x = 0 → x = 0)
    {π ℓ : V →ₗ[K] K} {l : K} (h : ∀ x, (l - 1) * Q x = π x * ℓ x) : l = 1 := by
  by_contra hl
  have hl' : l - 1 ≠ 0 := sub_ne_zero.mpr hl
  set f := π.prod ℓ
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  have hr : Module.finrank K (LinearMap.range f) ≤ 2 :=
    (Submodule.finrank_le _).trans (by simp)
  have hk : 0 < Module.finrank K (LinearMap.ker f) := by omega
  obtain ⟨⟨x, hx⟩, hx0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hk
  have hπx : π x = 0 := congrArg Prod.fst hx
  have hℓx : ℓ x = 0 := congrArg Prod.snd hx
  apply hx0
  ext1
  apply hreg x
  · intro y
    have e := h (x + y); have ex := h x; have ey := h y
    rw [π.map_add, ℓ.map_add, hπx, hℓx] at e
    rw [hπx, zero_mul] at ex
    rw [polar]
    apply (mul_right_injective₀ hl')
    linear_combination e - ex - ey
  · have ex := h x
    rw [hπx, zero_mul] at ex
    exact (mul_eq_zero.mp ex).resolve_left hl'

/-- **Pages 122–123**, over a field. If `σ = id + π ⊗ c` multiplies `q` by `λ`, the rank is
`≥ 3` and `q` is regular, then `λ = 1`: from
`(λ - 1)q = π(q(c)π + ψ(c))`, `ψ(c) = φ(c, ·)`. -/
@[montpellier "77, 122–123"]
theorem page123_sigma (h3 : 3 ≤ Module.finrank K V)
    (hreg : ∀ x, (∀ y, polar Q x y = 0) → Q x = 0 → x = 0)
    {π : V →ₗ[K] K} {c : V} {l : K} (h : ∀ x, Q (x + π x • c) = l * Q x) : l = 1 := by
  refine page123_lambda h3 hreg (π := π) (ℓ := Q c • π + polarBilin Q c) fun x => ?_
  have e : Q (x + π x • c) = Q x + Q (π x • c) + polar Q x (π x • c) := by
    rw [polar]; ring
  rw [h x, QuadraticMap.map_smul, polar_smul_right, polar_comm, smul_eq_mul, smul_eq_mul] at e
  simp only [LinearMap.add_apply, LinearMap.smul_apply, polarBilin_apply_apply, smul_eq_mul]
  linear_combination e

end Field

end Grothendieck.Folder77Biregular
