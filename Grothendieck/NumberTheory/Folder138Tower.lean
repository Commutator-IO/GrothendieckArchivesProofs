/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.NumberTheory.Folder138Fermat
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Grothendieck.Attr

/-!
# Folder 138, pages 24 to 40: the tower of the Fermat curves, on points

The page considers the curves `C_n : xⁿ + yⁿ + zⁿ = 0`, the group `Π_n = μ_n³/μ_n`, their limits
`C_∞`, `Π_∞`, and the fibres of `C_∞` over the points of the line fixed by elements of `𝔖₃`.
We prove what the page says of points and of finite level, in homogeneous coordinates.

* P. 24: `C_n/Π_n` is the line `X + Y + Z = 0`, freely outside `XYZ = 0` (`pow_eq_smul_iff`,
  `exists_pow_eq`, `eq_of_mul_eq_smul`), with the coordinate `t = -X/Z` (`line_coordinate`).
* P. 28 (15): `ratio_mem_fibre_iff`.
* P. 29 (17): `piTwo_existsUnique`. Formula (20) is wrong as written: `p29_quotient_fails`;
  `p29_ratio_same` and `p29_ratio_other` say what holds.
* P. 30 (23): `over_alpha_iff`; p. 31 (24), (25): `card_injections`, `card_injections_quotient`,
  `cyclic_fixed_iff`; pp. 31, 32 (26), (27): `exists_smul_mem_cone`, `smul_mem_cone_iff`.
* P. 33: the invariant line of `Π₃` (`invariant_line`, `invariant_line_two`).
* P. 34 (32), (34), (36): `transposition_fixed`, `over_half_iff`, `fibre_neg_half`.
* P. 35 asks whether `Γ → A` is onto: it is not, already at level 8 (`p35_not_surjective`, ours).
* P. 38 (49): `rho_sum`; p. 39 (52), (54): `affine_action`.
* P. 40: with `ξ_n` as in (43) of p. 37, the second expression of `α'_n(∞)` is not equal to the
  first and is not over `1/2`: `p40_fails`; the first is over `1/2`: `p40_first`.

Not treated: the schemes `C_n`, `C_∞` and the ramification, the isomorphism (14) of p. 28 with the
abelianised fundamental group, the automorphism groups (13) of p. 27.

## References

* A. Grothendieck, folder 138, transcription `transcripts/138/batch-02.fr.tex`. The facsimile was
  read for pp. 24 to 40.
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder138

/-! ### Page 24: the quotient of the Fermat curve -/

section Quotient

variable {K : Type*} [Field K] {n : ℕ}

/-- P. 24, `C_n/Π_n ≃ C₁`: over an algebraically closed field, two points have proportional images
under `(x, y, z) ↦ (xⁿ, yⁿ, zⁿ)` if and only if they differ, up to a scalar, by a triple of `n`-th
roots of unity. The equation of the curve is not used. -/
@[montpellier "138, 24"]
theorem pow_eq_smul_iff [IsAlgClosed K] (hn : n ≠ 0) (p q : Fin 3 → K) :
    (∃ c : K, c ≠ 0 ∧ ∀ i, q i ^ n = c * p i ^ n) ↔
      ∃ (d : K) (ζ : Fin 3 → K), d ≠ 0 ∧ (∀ i, ζ i ^ n = 1) ∧ ∀ i, q i = d * (ζ i * p i) := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨d, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c (Nat.pos_of_ne_zero hn)
    have hd : d ≠ 0 := fun h0 => hc (by rw [h0, zero_pow hn])
    have key : ∀ i, ∃ ζ : K, ζ ^ n = 1 ∧ q i = d * (ζ * p i) := fun i => by
      by_cases hp : p i = 0
      · have := h i
        rw [hp, zero_pow hn, mul_zero] at this
        exact ⟨1, one_pow n, by simp [hp, (pow_eq_zero_iff hn).mp this]⟩
      · refine ⟨q i / (d * p i), ?_, by field_simp⟩
        rw [div_pow, h i, ← mul_pow, div_self (pow_ne_zero _ (mul_ne_zero hd hp))]
    choose ζ h1 h2 using key
    exact ⟨d, ζ, hd, h1, h2⟩
  · rintro ⟨d, ζ, hd, hζ, h⟩
    refine ⟨d ^ n, pow_ne_zero _ hd, fun i => ?_⟩
    rw [h i, mul_pow, mul_pow, hζ i, one_mul]

/-- P. 24: every point of the line `X + Y + Z = 0` is the image of a point of `C_n`. -/
@[montpellier "138, 24"]
theorem exists_pow_eq [IsAlgClosed K] (hn : n ≠ 0) (P : Fin 3 → K) (hP : P 0 + P 1 + P 2 = 0) :
    ∃ p : Fin 3 → K, p 0 ^ n + p 1 ^ n + p 2 ^ n = 0 ∧ ∀ i, p i ^ n = P i := by
  choose p hp using fun i => IsAlgClosed.exists_pow_nat_eq (P i) (Nat.pos_of_ne_zero hn)
  exact ⟨p, by rw [hp, hp, hp, hP], hp⟩

/-- P. 24: outside `XYZ = 0` the group `Π_n = μ_n³/μ_n` acts freely: a triple which multiplies a
point with non-zero coordinates by a scalar is diagonal. -/
@[montpellier "138, 24"]
theorem eq_of_mul_eq_smul {p ζ : Fin 3 → K} {d : K} (hp : ∀ i, p i ≠ 0)
    (h : ∀ i, ζ i * p i = d * p i) : ∀ i, ζ i = d :=
  fun i => mul_right_cancel₀ (hp i) (h i)

/-- P. 24 (3″): on the line `X + Y + Z = 0`, with `Z ≠ 0` and `t = -X/Z`, one has
`(X, Y, Z) = Z·(-t, t - 1, 1)`, and `X = 0`, `Y = 0` correspond to `t = 0`, `t = 1`; the points with
`Z = 0` are the multiples of `(1, -1, 0)`, which is `t = ∞`. -/
@[montpellier "138, 24"]
theorem line_coordinate {X Y Z : K} (h : X + Y + Z = 0) :
    (Z ≠ 0 → X = Z * -(-X / Z) ∧ Y = Z * (-X / Z - 1) ∧ (X = 0 ↔ -X / Z = 0) ∧
      (Y = 0 ↔ -X / Z = 1)) ∧ (Z = 0 → Y = -X) := by
  refine ⟨fun hZ => ⟨by field_simp, ?_, by simp [hZ], ?_⟩, fun hZ => ?_⟩
  · field_simp
    linear_combination h
  · rw [div_eq_iff hZ, one_mul]
    exact ⟨fun hY => by linear_combination hY - h, fun hX => by linear_combination h + hX⟩
  · rw [hZ] at h
    linear_combination h

end Quotient

/-! ### Pages 28 and 29: the fibres over `0, 1, ∞` -/

section Cusps

variable {K : Type*} [Field K] {n : ℕ}

/-- P. 28 (15): the points of `C_n` with `x = 0` are parametrised by `λ = y/z`, which runs through
the `λ` with `λⁿ = -1`. -/
@[montpellier "138, 28"]
theorem ratio_mem_fibre_iff {y z : K} (hz : z ≠ 0) :
    y / z ∈ fibre n (-1) ↔ y ^ n + z ^ n = 0 := by
  change (y / z) ^ n = -1 ↔ _
  rw [div_pow, div_eq_iff (pow_ne_zero _ hz), eq_comm, ← sub_eq_zero]
  constructor <;> intro h <;> linear_combination -h

/-- P. 28 (15): the same `λ` form the inverse image of `-1` under `λ ↦ λⁿ`, `μ_{2n} → μ₂`. -/
@[montpellier "138, 28"]
theorem fibre_neg_one (n : ℕ) : fibre n (-1 : K) = {z | z ^ (2 * n) = 1 ∧ z ^ n = -1} := by
  ext z
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  have h' : z ^ n = -1 := h
  rw [mul_comm, pow_mul, h']
  ring

/-- P. 29 (17): in `Π₂ = 𝔽₂³/𝔽₂`, every non-zero element is the class of exactly one vector of the
basis, so `Π₂ ∖ {1} ≃ {0, 1, ∞}`; the description is visibly compatible with `𝔖₃`. -/
@[montpellier "138, 29"]
theorem piTwo_existsUnique (v : Fin 3 → ZMod 2) (hv : ¬ ∃ c, ∀ k, v k = c) :
    ∃! i : Fin 3, ∃ c, ∀ k, v k = (if k = i then 1 else 0) + c := by
  revert v
  unfold ExistsUnique
  decide

/-- P. 29, about (20): if the class of `(aⁿ, bⁿ, cⁿ)` in `Π₂` is the one attached to the first index
by (17), the coordinate `λ = b/c` on `Π/Z₀` satisfies `λⁿ = 1`, and not `λⁿ = -1` as (15) wants. -/
@[montpellier "138, 29"]
theorem p29_ratio_same {a b c : K} (hc : c ≠ 0) (_ha : a ^ n = -b ^ n) (hb : b ^ n = c ^ n) :
    b / c ∈ fibre n (1 : K) := by
  change (b / c) ^ n = 1
  rw [div_pow, hb, div_self (pow_ne_zero _ hc)]

/-- P. 29, about (20), corrected: `λ = b/c` satisfies `λⁿ = -1` when the class of `(aⁿ, bⁿ, cⁿ)`
in `Π₂` is the one attached to one of the two other indices. -/
@[montpellier "138, 29"]
theorem p29_ratio_other {a b c : K} (hc : c ≠ 0)
    (h : (b ^ n = -a ^ n ∧ a ^ n = c ^ n) ∨ (c ^ n = -a ^ n ∧ a ^ n = b ^ n)) :
    b / c ∈ fibre n (-1 : K) := by
  rw [ratio_mem_fibre_iff hc]
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · linear_combination h + (-1 : K) * h'
  · linear_combination h - h'

/-- The part of `μ_{2n}³` over the class attached to the first index by (17) of p. 29. -/
@[montpellier "138, 29"]
def overFirst (n : ℕ) : Type :=
  {p : ℂ × ℂ × ℂ // p.1 ^ n = -p.2.1 ^ n ∧ p.2.1 ^ n = p.2.2 ^ n ∧ p.2.2 ^ (2 * n) = 1}

/-- Equality modulo the diagonal and modulo `Z₀`, the first factor. -/
@[montpellier "138, 29"]
def overFirstRel (n : ℕ) (p q : overFirst n) : Prop :=
  ∃ s : ℂ, q.val.2.1 = s * p.val.2.1 ∧ q.val.2.2 = s * p.val.2.2

/-- P. 29 (20) fails as written, with the identification (17) of `I` with `Π₂ ∖ {1}`, already for
complex conjugation in place of `Γ`: for even `n`, some element of `p⁻¹({0})` has a class modulo
`Z₀` stable under conjugation, but no element of `E₀(n)` is. So there is no bijection compatible
with conjugation. -/
@[montpellier "138, 29"]
theorem p29_quotient_fails {n : ℕ} (hn : Even n) (h0 : n ≠ 0) :
    ¬ ∃ f : overFirst n → fibre n (-1 : ℂ),
      (∀ p q, overFirstRel n p q → f p = f q) ∧
      ∀ p q : overFirst n, (q.val = (star p.val.1, star p.val.2.1, star p.val.2.2)) →
        (f q).val = star (f p).val := by
  rintro ⟨f, hrel, hf⟩
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (Nat.pos_of_ne_zero h0)
  have ha' : (star a) ^ n = -1 := by rw [← star_pow, ha]; simp
  let p : overFirst n := ⟨(a, 1, 1), by simp [ha]⟩
  let q : overFirst n := ⟨(star a, 1, 1), by
    refine ⟨?_, rfl, ?_⟩
    · rw [ha']; simp
    · simp⟩
  have h1 := hf p q (by simp [p, q])
  have h2 : f p = f q := hrel p q ⟨1, by simp [p, q], by simp [p, q]⟩
  rw [← h2] at h1
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.mp h1.symm
  have h3 : (f p).val ^ n = -1 := (f p).property
  rw [hr] at h3
  have h4 : r ^ n = -1 := by exact_mod_cast h3
  have := hn.pow_nonneg r
  linarith

end Cusps

/-! ### Pages 30 to 33: the fibres over `-j` and `-j̄` -/

section Alpha

variable {K : Type*} [Field K] {n : ℕ}

/-- P. 30 (23), where `α = -j̄ = -j²`: a point `(ξ, η, 1)` of `C_n` is over `t = -j²` if and only if
`ξⁿ = j²` and `ηⁿ = j`. Exchanging `j` and `j²` gives the second line. -/
@[montpellier "138, 30"]
theorem over_alpha_iff {j ξ η : K} (hj : j ^ 2 + j + 1 = 0) :
    (ξ ^ n + η ^ n + 1 = 0 ∧ -ξ ^ n = -j ^ 2) ↔ ξ ^ n = j ^ 2 ∧ η ^ n = j := by
  constructor
  · rintro ⟨h, h'⟩
    have h1 : ξ ^ n = j ^ 2 := neg_injective h'
    exact ⟨h1, by linear_combination h - h1 - hj⟩
  · rintro ⟨h, h'⟩
    exact ⟨by rw [h, h']; exact hj, by rw [h]⟩

/-- P. 31 (24): `C̃₁`, the set of triples of distinct cube roots of unity, has 6 elements. -/
@[montpellier "138, 31"]
theorem card_injections {j : K} (hj : IsPrimitiveRoot j 3) :
    Nat.card (Fin 3 ↪ rootsOfUnity 3 K) = 6 := by
  classical
  let _ := Fintype.ofFinite (rootsOfUnity 3 K)
  have : Nat.card (rootsOfUnity 3 K) = 3 := hj.card_rootsOfUnity
  rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, ← Nat.card_eq_fintype_card, this]
  rfl

/-- P. 31: `μ₃` acts on `C̃₁` by multiplication. -/
@[montpellier "138, 31"]
instance : MulAction (rootsOfUnity 3 K) (Fin 3 ↪ rootsOfUnity 3 K) where
  smul ζ f := ⟨fun i => ζ * f i, fun _ _ h => f.injective (mul_left_cancel h)⟩
  one_smul f := by ext i; exact congrArg _ (congrArg _ (one_mul (f i)))
  mul_smul a b f := by ext i; exact congrArg _ (congrArg _ (mul_assoc a b (f i)))

/-- P. 31: the action of `μ₃` on `C̃₁` is free. -/
@[montpellier "138, 31"]
theorem smul_injections_free (ζ : rootsOfUnity 3 K) (f : Fin 3 ↪ rootsOfUnity 3 K)
    (h : ζ • f = f) : ζ = 1 :=
  mul_eq_right.mp (DFunLike.congr_fun h 0)

/-- P. 31: the quotient `C̃₁/μ₃` has two elements. -/
@[montpellier "138, 31"]
theorem card_injections_quotient {j : K} (hj : IsPrimitiveRoot j 3) :
    Nat.card (MulAction.orbitRel.Quotient (rootsOfUnity 3 K) (Fin 3 ↪ rootsOfUnity 3 K)) = 2 := by
  classical
  let _ := Fintype.ofFinite (rootsOfUnity 3 K)
  have h3 : Fintype.card (rootsOfUnity 3 K) = 3 := by
    rw [← Nat.card_eq_fintype_card, hj.card_rootsOfUnity]
  have h6 := card_injections hj
  rw [Nat.card_eq_fintype_card] at h6
  have key := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (rootsOfUnity 3 K) (Fin 3 ↪ rootsOfUnity 3 K)
  rw [Finset.sum_eq_single 1, h3] at key
  · have : Fintype.card (MulAction.fixedBy (Fin 3 ↪ rootsOfUnity 3 K) (1 : rootsOfUnity 3 K))
        = 6 := by
      rw [← h6]
      exact Fintype.card_congr (Equiv.subtypeUnivEquiv fun f => one_smul _ f)
    rw [this] at key
    rw [Nat.card_eq_fintype_card]
    exact Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 3) (by convert key.symm)
  · intro ζ _ hζ
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun f => hζ (smul_injections_free ζ f.val f.property)⟩
  · simp

/-- P. 31 (25): the points of the line `X + Y + Z = 0` fixed by the cyclic permutation of the
coordinates are the two points `(1 : j : j²)` and `(1 : j² : j)`, which are the images of the
elements of `C̃₁`. -/
@[montpellier "138, 31"]
theorem cyclic_fixed_iff {j : K} (hj : j ^ 2 + j + 1 = 0) {x y z : K}
    (hne : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) (h : x + y + z = 0) :
    (∃ c, y = c * x ∧ z = c * y ∧ x = c * z) ↔
      x ≠ 0 ∧ ((y = j * x ∧ z = j ^ 2 * x) ∨ (y = j ^ 2 * x ∧ z = j * x)) := by
  have hj3 : j ^ 3 = 1 := by linear_combination (j - 1) * hj
  constructor
  · rintro ⟨c, h1, h2, h4⟩
    have hx : x ≠ 0 := fun h0 => hne ⟨h0, by rw [h1, h0, mul_zero], by rw [h2, h1, h0]; ring⟩
    have hc : c ^ 2 + c + 1 = 0 := by
      apply mul_right_cancel₀ hx
      rw [zero_mul]
      rw [h2, h1] at h
      linear_combination h
    have : (c - j) * (c - j ^ 2) = 0 := by linear_combination hc - c * hj + hj3
    rcases mul_eq_zero.mp this with h' | h'
    · have : c = j := sub_eq_zero.mp h'
      subst this
      exact ⟨hx, Or.inl ⟨h1, by rw [h2, h1]; ring⟩⟩
    · have : c = j ^ 2 := sub_eq_zero.mp h'
      subst this
      exact ⟨hx, Or.inr ⟨h1, by rw [h2, h1]; linear_combination j * x * hj3⟩⟩
  · rintro ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨j, h1, by rw [h2, h1]; ring, by rw [h2]; linear_combination -x * hj3⟩
    · exact ⟨j ^ 2, h1, by rw [h2, h1]; linear_combination -j * x * hj3,
        by rw [h2]; linear_combination -x * hj3⟩

/-- P. 31 (26): `C̃_n`, the triples whose `n`-th powers are distinct cube roots of unity. -/
@[montpellier "138, 31"]
def cone (K : Type*) [Field K] (n : ℕ) : Set (Fin 3 → K) :=
  {p | (∀ i, p i ^ (3 * n) = 1) ∧ Function.Injective fun i => p i ^ n}

/-- P. 32 (27), existence: a point `p` of `C_n` whose image `(p₀ⁿ : p₁ⁿ : p₂ⁿ)` is the class of a
triple of distinct cube roots of unity has a multiple in `C̃_n`. -/
@[montpellier "138, 32"]
theorem exists_smul_mem_cone [IsAlgClosed K] (hn : n ≠ 0) {p ζ : Fin 3 → K} {c : K} (hc : c ≠ 0)
    (hζ : ∀ i, ζ i ^ 3 = 1) (hi : Function.Injective ζ) (h : ∀ i, p i ^ n = c * ζ i) :
    ∃ d : K, d ≠ 0 ∧ (fun i => d * p i) ∈ cone K n := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (Nat.pos_of_ne_zero hn)
  have key : ∀ i, (d * p i) ^ n = ζ i := fun i => by
    rw [mul_pow, hd, h i, inv_mul_cancel_left₀ hc]
  refine ⟨d, fun h0 => inv_ne_zero hc (by rw [← hd, h0, zero_pow hn]), fun i => ?_, ?_⟩
  · change (d * p i) ^ (3 * n) = 1
    rw [mul_comm 3 n, pow_mul, key, hζ]
  · intro i k hik
    exact hi (by simpa only [key] using hik)

/-- P. 32 (27), uniqueness: two elements of `C̃_n` are proportional if and only if they differ by an
element of `μ_{3n}`. -/
@[montpellier "138, 32"]
theorem smul_mem_cone_iff {p : Fin 3 → K} (hp : p ∈ cone K n) (d : K) :
    (fun i => d * p i) ∈ cone K n ↔ d ^ (3 * n) = 1 := by
  constructor
  · rintro ⟨h, -⟩
    have := h 0
    simpa [mul_pow, hp.1 0] using this
  · intro h
    have hd : d ^ n ≠ 0 := fun h0 => by
      rw [mul_comm, pow_mul, h0] at h
      simp at h
    refine ⟨fun i => ?_, fun i k hik => hp.2 ?_⟩
    · change (d * p i) ^ (3 * n) = 1
      rw [mul_pow, h, hp.1 i, one_mul]
    · simp only [mul_pow] at hik
      exact mul_left_cancel₀ hd hik

/-- P. 33: in `Π₃ = 𝔽₃³/𝔽₃`, a non-zero element spans a line stable under the cyclic permutation
if and only if its three coordinates are distinct, that is, if and only if it is in `ω`. -/
@[montpellier "138, 33"]
theorem invariant_line (v : Fin 3 → ZMod 3) (hv : ¬ ∃ c, ∀ k, v k = c) :
    (∃ a c : ZMod 3, ∀ k, v (k + 1) = a * v k + c) ↔ Function.Injective v := by
  revert v
  decide

/-- P. 33: the invariant line of `Π₃` is unique and `ω` is the set of its two non-zero elements:
two elements of `ω` are equal or opposite, and opposite elements are distinct. -/
@[montpellier "138, 33"]
theorem invariant_line_two (v w : Fin 3 → ZMod 3) (hv : Function.Injective v)
    (hw : Function.Injective w) :
    ((∃ c, ∀ k, w k = v k + c) ∨ ∃ c, ∀ k, w k = -v k + c) ∧
      ¬ ∃ c, ∀ k, -v k = v k + c := by
  have key : ∀ v : Fin 3 → ZMod 3, Function.Injective v →
      (∀ w : Fin 3 → ZMod 3, Function.Injective w →
        ((∃ c, ∀ k, w k = v k + c) ∨ ∃ c, ∀ k, w k = -v k + c)) ∧
      ¬ ∃ c, ∀ k, -v k = v k + c := by decide
  exact ⟨(key v hv).1 w hw, (key v hv).2⟩

end Alpha

/-! ### Pages 34 to 40: the fibres over `2`, `-1`, `1/2` -/

section Half

variable {K : Type*} [Field K] {n : ℕ}

/-- P. 34 (32): the transpositions of `0, 1, ∞` are `t ↦ t/(t-1)`, `1/t`, `1 - t`. Their fixed
points other than `0`, `1`, `∞` are `2`, `-1`, `1/2`. -/
@[montpellier "138, 34"]
theorem transposition_fixed (h2 : (2 : K) ≠ 0) (t : K) :
    (t ≠ 1 → (t / (t - 1) = t ↔ t = 0 ∨ t = 2)) ∧ (t ≠ 0 → (1 / t = t ↔ t = 1 ∨ t = -1)) ∧
      (1 - t = t ↔ t = 1 / 2) := by
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · rw [div_eq_iff (sub_ne_zero.mpr h), ← sub_eq_zero, ← sub_eq_zero (a := t) (b := 2),
      ← mul_eq_zero]
    constructor <;> intro h <;> linear_combination -h
  · rw [div_eq_iff h, ← sub_eq_zero, ← sub_eq_zero (a := t) (b := 1), eq_neg_iff_add_eq_zero,
      ← mul_eq_zero]
    constructor <;> intro h <;> linear_combination -h
  · rw [eq_div_iff h2]
    constructor <;> intro h <;> linear_combination -h

/-- P. 34 (34): on `C_n`, with the coordinate of index `i` equal to `1`, the other two have equal
`n`-th powers if and only if these are `-1/2`. The points with two equal `n`-th powers are those
over the fixed points `2`, `-1`, `1/2`. -/
@[montpellier "138, 34"]
theorem over_half_iff (h2 : (2 : K) ≠ 0) (y z : K) :
    (1 + y ^ n + z ^ n = 0 ∧ y ^ n = z ^ n) ↔
      y ∈ fibre n (-(1 / 2) : K) ∧ z ∈ fibre n (-(1 / 2) : K) := by
  change _ ↔ y ^ n = _ ∧ z ^ n = _
  have h : (1 / 2 : K) * 2 = 1 := by field_simp
  constructor
  · rintro ⟨h1, h3⟩
    have hz : z ^ n = -(1 / 2) := mul_right_cancel₀ h2 (by linear_combination h1 - h3 + h)
    exact ⟨h3.trans hz, hz⟩
  · rintro ⟨h1, h3⟩
    exact ⟨by linear_combination h1 + h3 - h, h1.trans h3.symm⟩

/-- P. 34 (36): `K_n(-1/2) = K_n(-1) ∧ K_n(1/2) = K_n(-1) ∧ K_n(2)⁻¹`, as sets of products. -/
@[montpellier "138, 34"]
theorem fibre_neg_half [IsAlgClosed K] (hn : n ≠ 0) :
    fibre n (-(1 / 2) : K) = {w | ∃ a ∈ fibre n (-1 : K), ∃ b ∈ fibre n (1 / 2 : K), w = a * b} ∧
    fibre n (-(1 / 2) : K) = {w | ∃ a ∈ fibre n (-1 : K), ∃ b ∈ fibre n (2 : K), w = a * b⁻¹} := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (Nat.pos_of_ne_zero hn)
  have hs0 : s ≠ 0 := fun h => by
    rw [h, zero_pow hn] at hs
    exact neg_ne_zero.mpr one_ne_zero hs.symm
  have e1 : fibre n (-(1 / 2) : K) =
      {w | ∃ a ∈ fibre n (-1 : K), ∃ b ∈ fibre n (1 / 2 : K), w = a * b} := by
    ext w
    constructor
    · intro hw
      have hw' : w ^ n = -(1 / 2) := hw
      refine ⟨s, hs, s⁻¹ * w, ?_, by rw [mul_inv_cancel_left₀ hs0]⟩
      change (s⁻¹ * w) ^ n = _
      rw [mul_pow, inv_pow, hs, hw', inv_neg_one]
      ring
    · rintro ⟨a, ha, b, hb, rfl⟩
      change (a * b) ^ n = _
      rw [mul_pow, show a ^ n = -1 from ha, show b ^ n = 1 / 2 from hb]
      ring
  refine ⟨e1, e1.trans ?_⟩
  ext w
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨a, ha, b⁻¹, ?_, by rw [inv_inv]⟩
    change b⁻¹ ^ n = 2
    rw [inv_pow, show b ^ n = 1 / 2 from hb, one_div, inv_inv]
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨a, ha, b⁻¹, ?_, rfl⟩
    change b⁻¹ ^ n = 1 / 2
    rw [inv_pow, show b ^ n = 2 from hb, one_div]

/-- P. 35 (39), (40), the question of the margin, answered: the map `Γ → A` is not onto, already at
level `8`. With `ζ` a primitive eighth root of unity and `θ⁸ = 2`, no homomorphism fixes `ζ` and
sends `θ` to `ζθ`, because `θ⁴ = ±(ζ + ζ⁻¹)`. The page only asks; the answer is ours. The page takes
`K(1/2)`, whose elements are the inverses of those of `K(2)`. -/
@[montpellier "138, 35"]
theorem p35_not_surjective {ζ θ : K} (hζ : IsPrimitiveRoot ζ 8) (hθ : θ ^ 8 = 2) (h2 : (2 : K) ≠ 0)
    (σ : K →+* K) (h1 : σ ζ = ζ) : σ θ ≠ ζ * θ := by
  intro h
  have hζ4 : ζ ^ 4 = -1 := by
    have h8 : (ζ ^ 4 - 1) * (ζ ^ 4 + 1) = 0 := by linear_combination hζ.pow_eq_one
    rcases mul_eq_zero.mp h8 with h' | h'
    · exact absurd (sub_eq_zero.mp h') (hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num))
    · exact eq_neg_of_add_eq_zero_left h'
  have hθ0 : θ ≠ 0 := fun h0 => h2 (by rw [← hθ, h0]; simp)
  have hsq : (θ ^ 4 - (ζ - ζ ^ 3)) * (θ ^ 4 + (ζ - ζ ^ 3)) = 0 := by
    linear_combination hθ + (2 - ζ ^ 2) * hζ4
  have hfix : σ (θ ^ 4) = θ ^ 4 := by
    rcases mul_eq_zero.mp hsq with h' | h'
    · rw [sub_eq_zero.mp h', map_sub, map_pow, h1]
    · rw [eq_neg_of_add_eq_zero_left h', map_neg, map_sub, map_pow, h1]
  rw [map_pow, h, mul_pow, hζ4] at hfix
  have : (2 : K) * θ ^ 4 = 0 := by linear_combination -hfix
  exact mul_ne_zero h2 (pow_ne_zero 4 hθ0) this

/-- P. 38 (48), (49): the classes of the basis vectors in `Π = A³/A` have sum zero: their sum is
diagonal. -/
@[montpellier "138, 38"]
theorem rho_sum {A : Type*} [AddCommMonoid A] (a : A) :
    ∀ k : Fin 3, (∑ i : Fin 3, Pi.single i a : Fin 3 → A) k = a := by
  intro k
  rw [Finset.sum_apply]
  simp [Pi.single_apply]

/-- P. 39 (52), (54): if `σζ = ζᵃ` and `σθ = ζᵇθ`, then `σ` acts on the elements `ζˣθ` of `K(2)` by
`x ↦ ax + b` and on the elements `ζˣθ⁻¹` of `K(1/2)` by `x ↦ ax - b`. -/
@[montpellier "138, 39"]
theorem affine_action {ζ θ : K} (hζ : ζ ≠ 0) (σ : K →+* K) {a b : ℤ} (h1 : σ ζ = ζ ^ a)
    (h2 : σ θ = ζ ^ b * θ) (x : ℤ) :
    σ (ζ ^ x * θ) = ζ ^ (a * x + b) * θ ∧ σ (ζ ^ x * θ⁻¹) = ζ ^ (a * x - b) * θ⁻¹ := by
  constructor
  · rw [map_mul, map_zpow₀, h1, h2, ← zpow_mul, zpow_add₀ hζ, mul_assoc]
  · rw [map_mul, map_zpow₀, map_inv₀, h1, h2, ← zpow_mul, zpow_sub₀ hζ, mul_inv]
    field_simp

end Half

section Marked

open Complex

/-- P. 40, first line: `α'_n(∞) = (2^{-1/n} e^{-πi/n}, 2^{-1/n} e^{πi/n}, 1)` is over `1/2`: the
first two coordinates have `n`-th power `-1/2`. Here `r` is the real `n`-th root of `1/2`. -/
@[montpellier "138, 40"]
theorem p40_first {n : ℕ} (hn : n ≠ 0) {r : ℂ} (hr : r ^ n = 1 / 2) :
    r * exp (-(Real.pi * I) / n) ∈ fibre n (-(1 / 2) : ℂ) ∧
      r * exp (Real.pi * I / n) ∈ fibre n (-(1 / 2) : ℂ) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  constructor
  · change (r * _) ^ n = _
    rw [mul_pow, hr, ← exp_natCast_mul, mul_div_cancel₀ _ hn', exp_neg, exp_pi_mul_I]
    norm_num
  · change (r * _) ^ n = _
    rw [mul_pow, hr, ← exp_natCast_mul, mul_div_cancel₀ _ hn', exp_pi_mul_I]
    norm_num

/-- P. 40, second line, with `ξ_n = exp(2πi/3n)` from (43) of p. 37: the point
`(θ_n⁻¹ξ̄_n, θ_n⁻¹ξ_n, 1)` is not over `1/2`, so it is not the point of the first line: the `n`-th
power of `θ_n⁻¹ξ_n` is `j/2` and not `-1/2`. -/
@[montpellier "138, 40"]
theorem p40_fails {n : ℕ} (hn : n ≠ 0) {r : ℂ} (hr : r ^ n = 1 / 2) :
    r * exp (2 * Real.pi * I / (3 * n)) ∉ fibre n (-(1 / 2) : ℂ) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  change ¬ (r * _) ^ n = _
  rw [mul_pow, hr, ← exp_natCast_mul]
  intro h
  have e : (n : ℂ) * (2 * Real.pi * I / (3 * n)) = 2 * Real.pi * I / (3 : ℕ) := by
    push_cast
    field_simp
  rw [e] at h
  have h' : exp (2 * Real.pi * I / (3 : ℕ)) = -1 := by linear_combination 2 * h
  have := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).pow_eq_one
  rw [h'] at this
  norm_num at this

end Marked

end Grothendieck.Folder138
