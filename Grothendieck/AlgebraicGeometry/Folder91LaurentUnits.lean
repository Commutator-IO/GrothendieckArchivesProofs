/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 91, pages 133–134, 137 and 141: the units of `A((t))` as an ind-scheme

Pages 133–134 of folder 91 (« Greenberg – Néron ») consider the functor
`Γ : A ↦ A((t))^* = (A[[t]]_t)^*` and its subfunctors `Γ_n`: the units `Σ aᵢ tⁱ` whose inverse
`Σ bⱼ tʲ` is such that `aᵢ = bᵢ = 0` for `i < -n`. `Γ_n` is represented by an affine scheme
`𝒢_n`, a closed subscheme of `Spec ℤ[(aᵢ, bᵢ)_{i ≥ -n}]`, and `Γ_0 : A ↦ A[[t]]^*` by
`𝒢_0 = 𝔾_m × Spec ℤ[(aᵢ)_{i ≥ 1}]`. For `ν ∈ [-n, n]` the morphism `φ_n^ν : 𝒢_0 → 𝒢_n` is
`Σ aᵢ tⁱ ↦ t^ν Σ aᵢ tⁱ`, and the Theorem of page 134 says:

* (i) `φ_n : 𝒢'_n = [-n, n] × 𝒢_0 → 𝒢_n` is a surjective closed immersion;
* (ii) it is an open immersion on `𝒢_0 × {ν}` for `ν = ± n`, and *not* for `-n < ν < n`, even
  after any base change `S → Spec ℤ`, `S ≠ ∅`;
* (iii) for `n' ≥ n ≥ |i|` the morphism `𝒢_n^i → 𝒢_{n'}^i` between the open and closed pieces
  over the image of `𝒢_0 × {i}` is not an isomorphism, after any base change `S ≠ ∅`.

## The model

Everything is proved on points. Writing `f = t^{-n} F`, `g = t^{-n} G`, a point of `Γ_n` with
values in `A` is a pair `(F, G)` of power series with `F G = X^{2n}` (`gammaN`): the condition
`aᵢ = bᵢ = 0` for `i < -n` says exactly that `F, G ∈ A[[X]]`, and `f g = 1` that
`F G = X^{2n}`. The index `ν ∈ [-n, n]` is written `ν = k - n` with `k ∈ [0, 2n]`, and
`φ_n^ν(u) = (X^k u, X^{2n-k} u⁻¹)` (`phi`). A point of `[-n, n] × 𝒢_0` with values in a ring
whose spectrum is connected (a local ring, a field) is a pair `(k, u)`.

## Main results

* `isUnit_iff_isUnit_coeff_zero` (page 133): `Γ_0(A) = A[[t]]^*` is the set of power series with
  invertible constant term, i.e. `𝒢_0 = 𝔾_m × Spec ℤ[(aᵢ)_{i ≥ 1}]`.
* `phi_mem`, `phi_injective` (page 134, (i)): `φ_n^ν` lands in `Γ_n`, and `φ_n` is injective on
  the points with values in every non-zero ring.
* `page134_surjective_field` (page 134, (i), surjectivity): every point of `Γ_n` with values in
  a field is a `φ_n^ν(u)`; with `phi_injective`, `φ_n` is bijective on field-valued points.
* `page134_open_end_right`, `page134_open_end_left` (page 134, (ii) for `ν = ± n`): the image of
  `φ_n^{n}` is exactly the set of points with `G` invertible — the basic open set
  `D(b_{-n})` — and `φ_n^{n}` is a bijection onto it on the points with values in every ring;
  likewise for `ν = -n` with `F`. This is the open immersion, on functors.
* `page134_not_open` (page 134, (ii) for `-n < ν < n`): over every ring with an element
  `ε ≠ 0`, `ε² = 0` (e.g. `R[ε]` for any `R ≠ 0`: « après changement de base `S ≠ ∅` »), the
  point `t^ν (1 + ε t⁻¹)` lies in `Γ_n`, reduces to `t^ν` modulo `ε`, and is not in the image of
  `φ_n`. So `𝒢_0 × {ν} → 𝒢_n^ν` is not surjective on points over a local Artin ring whose closed
  point maps into `𝒢_n^ν`; an open immersion onto `𝒢_n^ν` would be.
* `page134_transition_not_iso` (page 134, (iii)): for `n' > n` and every `ν` with `|ν| ≤ n`,
  a point of `Γ_{n'}` over the same rings, reducing to `t^ν`, is not in `Γ_n`.
* `page137`, `page137_powerSeries`, `page137_boxed` (page 137): if `𝔪 ^ (N + 1) = 0`, the value
  of `f` at a point of `𝔪ⁿ` depends only on `f mod (t₁, …, tₙ)^{N+1}`, and is given by the boxed
  formula (the terms of total degree `≤ N`).
* `page141_composition` (page 141): his expansion of the composition of two jets of degree 2.

## Not formalised

The representability of `Γ_n` by an affine scheme, the ind-representability of `Γ`, and the
scheme-theoretic words « immersion fermée », « immersion ouverte »: Mathlib has the functor of
points of a scheme but not these ind-schemes. The passage from the points statements to the
scheme statements is the standard one recalled in each docstring; it is not formalised.

## References

* A. Grothendieck, folder 91, pages 133–134, 137, 141 (« Greenberg – Néron »)
* Mathlib: `PowerSeries.isUnit_iff_constantCoeff`, `PowerSeries.X_pow_order_mul_divXPowOrder`
-/

@[expose] public section

open PowerSeries

namespace Grothendieck.Folder91LaurentUnits

variable {A : Type*} [CommRing A]

/-- The points of `Γ_n` with values in `A`: pairs `(F, G) = (tⁿ f, tⁿ g)` with `f g = 1`, i.e.
`F G = X^{2n}`. -/
def gammaN (A : Type*) [CommRing A] (n : ℕ) : Set (A⟦X⟧ × A⟦X⟧) :=
  {p | p.1 * p.2 = (X : A⟦X⟧) ^ (2 * n)}

/-- `φ_n^ν(u) = t^ν u` with `ν = k - n`, in the coordinates `(F, G)`:
`(X^k u, X^{2n-k} u⁻¹)`. -/
noncomputable def phi (n k : ℕ) (u : A⟦X⟧ˣ) : A⟦X⟧ × A⟦X⟧ :=
  ((X : A⟦X⟧) ^ k * u, (X : A⟦X⟧) ^ (2 * n - k) * ↑u⁻¹)

/-- **Page 133.** `Γ_0(A) = A[[t]]^*`: a power series is a unit iff its constant term is, so
`𝒢_0 = 𝔾_m × Spec ℤ[(aᵢ)_{i ≥ 1}]`. -/
@[montpellier "91, 133"]
theorem isUnit_iff_isUnit_coeff_zero (f : A⟦X⟧) : IsUnit f ↔ IsUnit (coeff 0 f) := by
  rw [coeff_zero_eq_constantCoeff_apply]
  exact isUnit_iff_constantCoeff

/-- **Page 133.** `Γ_0 = 𝔾_m × Spec ℤ[(aᵢ)_{i ≥ 1}]` on points: the points of `Γ_0` are the
pairs `(F, F⁻¹)` with `F` a unit. -/
@[montpellier "91, 133"]
theorem gammaN_zero (p : A⟦X⟧ × A⟦X⟧) : p ∈ gammaN A 0 ↔ p.1 * p.2 = 1 := by
  simp [gammaN]

/-- The coefficient of `X^k u` in degree `j`: zero below `k`, the constant term of `u` in
degree `k`. -/
theorem coeff_X_pow_mul_lt {k j : ℕ} (u : A⟦X⟧) (h : j < k) : coeff j (X ^ k * u) = 0 := by
  rw [coeff_X_pow_mul', ite_eq_right_iff]
  intro h'
  omega

theorem coeff_X_pow_mul_self (k : ℕ) (u : A⟦X⟧) : coeff k (X ^ k * u) = coeff 0 u := by
  simpa using coeff_X_pow_mul u k 0

/-- **Page 134, (i).** `φ_n^ν` lands in `Γ_n`. -/
@[montpellier "91, 134"]
theorem phi_mem {n k : ℕ} (hk : k ≤ 2 * n) (u : A⟦X⟧ˣ) : phi n k u ∈ gammaN A n := by
  simp only [gammaN, phi, Set.mem_ofPred_eq]
  have : (X : A⟦X⟧) ^ k * (u : A⟦X⟧) * (X ^ (2 * n - k) * ((u⁻¹ : A⟦X⟧ˣ) : A⟦X⟧)) =
      X ^ (k + (2 * n - k)) * ((u : A⟦X⟧) * ((u⁻¹ : A⟦X⟧ˣ) : A⟦X⟧)) := by
    ring
  rw [this, Units.mul_inv, mul_one, Nat.add_sub_cancel' hk]

/-- **Page 134, (i).** `φ_n` is injective on the points with values in a non-zero ring: the
index `ν` and the unit `u` are recovered from `t^ν u`. -/
@[montpellier "91, 134"]
theorem phi_injective [Nontrivial A] {n k k' : ℕ} {u u' : A⟦X⟧ˣ}
    (h : phi n k u = phi n k' u') : k = k' ∧ u = u' := by
  have h1 : (X : A⟦X⟧) ^ k * (u : A⟦X⟧) = (X : A⟦X⟧) ^ k' * (u' : A⟦X⟧) := by
    have h' := congrArg Prod.fst h
    exact h'
  have hu : ∀ v : A⟦X⟧ˣ, coeff 0 (v : A⟦X⟧) ≠ 0 := fun v hv => by
    have := (isUnit_iff_isUnit_coeff_zero (v : A⟦X⟧)).1 v.isUnit
    rw [hv] at this
    exact not_isUnit_zero this
  have hkk : k = k' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := congrArg (coeff k) h1
      rw [coeff_X_pow_mul_self, coeff_X_pow_mul_lt _ hlt] at this
      exact hu u this
    · have := congrArg (coeff k') h1
      rw [coeff_X_pow_mul_self, coeff_X_pow_mul_lt _ hlt] at this
      exact hu u' this.symm
  subst hkk
  exact ⟨rfl, Units.ext (X_pow_mul_cancel h1)⟩

/-- **Page 134, (i), surjectivity.** Every point of `Γ_n` with values in a field `K` is
`φ_n^ν(u)` for some `ν ∈ [-n, n]` (`ν = k - n`) and some unit `u` of `K[[t]]`. With
`phi_injective`, `φ_n` is bijective on field-valued points, the content of « surjective » for
the underlying sets. -/
@[montpellier "91, 134"]
theorem page134_surjective_field {K : Type*} [Field K] {n : ℕ} {p : K⟦X⟧ × K⟦X⟧}
    (hp : p ∈ gammaN K n) : ∃ k, k ≤ 2 * n ∧ ∃ u : K⟦X⟧ˣ, phi n k u = p := by
  obtain ⟨F, G⟩ := p
  simp only [gammaN, Set.mem_ofPred_eq] at hp
  have hF : F ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hp
    exact (pow_ne_zero _ X_ne_zero) hp.symm
  set a := F.order.toNat
  set u := Unit_of_divided_by_X_pow_order F
  have hFu : F = X ^ a * (u : K⟦X⟧) := by
    rw [Unit_of_divided_by_X_pow_order_nonzero hF, X_pow_order_mul_divXPowOrder]
  have hprod : X ^ a * ((u : K⟦X⟧) * G) = X ^ (2 * n) := by
    rw [← mul_assoc, ← hFu, hp]
  have ha : a ≤ 2 * n := by
    by_contra hlt
    have := congrArg (coeff (2 * n)) hprod
    rw [coeff_X_pow_mul_lt _ (by omega), coeff_X_pow] at this
    simp at this
  have hG : (u : K⟦X⟧) * G = X ^ (2 * n - a) := by
    apply X_pow_mul_cancel (k := a)
    rw [hprod, ← pow_add, Nat.add_sub_cancel' ha]
  refine ⟨a, ha, u, ?_⟩
  simp only [phi, Prod.mk.injEq]
  refine ⟨hFu.symm, ?_⟩
  rw [← hG, mul_comm (u : K⟦X⟧), mul_assoc, Units.mul_inv, mul_one]

/-- **Page 134, (ii), `ν = n`.** On the points with values in any ring, the image of `φ_n^{n}`
is exactly the set of points `(F, G)` of `Γ_n` with `G` invertible (the basic open set
`D(b_{-n})`, `b_{-n}` the constant term of `G`), and `φ_n^{n}` is a bijection onto it: the open
immersion of `𝒢_0 × {n}`, on functors. -/
@[montpellier "91, 134"]
theorem page134_open_end_right {n : ℕ} {p : A⟦X⟧ × A⟦X⟧} (hp : p ∈ gammaN A n) :
    IsUnit p.2 ↔ ∃! u : A⟦X⟧ˣ, phi n (2 * n) u = p := by
  obtain ⟨F, G⟩ := p
  simp only [gammaN, Set.mem_ofPred_eq] at hp
  constructor
  · rintro ⟨g, rfl⟩
    refine ⟨g⁻¹, ?_, fun v hv => ?_⟩
    · simp only [phi, Nat.sub_self, pow_zero, one_mul, inv_inv, Prod.mk.injEq, and_true]
      rw [← hp, mul_assoc, Units.mul_inv, mul_one]
    · simp only [phi, Nat.sub_self, pow_zero, one_mul, Prod.mk.injEq] at hv
      have hv' : v⁻¹ = g := Units.ext hv.2
      rw [← hv', inv_inv]
  · rintro ⟨u, hu, -⟩
    simp only [phi, Nat.sub_self, pow_zero, one_mul, Prod.mk.injEq] at hu
    rw [← hu.2]
    exact (u⁻¹).isUnit

/-- **Page 134, (ii), `ν = -n`.** The same for `φ_n^{-n}` (`k = 0`) and the basic open set
where `F` is invertible. -/
@[montpellier "91, 134"]
theorem page134_open_end_left {n : ℕ} {p : A⟦X⟧ × A⟦X⟧} (hp : p ∈ gammaN A n) :
    IsUnit p.1 ↔ ∃! u : A⟦X⟧ˣ, phi n 0 u = p := by
  obtain ⟨F, G⟩ := p
  simp only [gammaN, Set.mem_ofPred_eq] at hp
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨f, ?_, fun v hv => ?_⟩
    · simp only [phi, pow_zero, one_mul, Nat.sub_zero, Prod.mk.injEq, true_and]
      rw [← hp, mul_comm (f : A⟦X⟧) G, mul_assoc, Units.mul_inv, mul_one]
    · simp only [phi, pow_zero, one_mul, Prod.mk.injEq] at hv
      exact Units.ext hv.1
  · rintro ⟨u, hu, -⟩
    simp only [phi, pow_zero, one_mul, Prod.mk.injEq] at hu
    rw [← hu.1]
    exact u.isUnit

/-- A nilpotent element `ε ≠ 0` with `ε² = 0` is not a unit. -/
theorem not_isUnit_of_sq_eq_zero {ε : A} (hε : ε ≠ 0) (hε2 : ε * ε = 0) : ¬ IsUnit ε := by
  rintro ⟨e, rfl⟩
  exact hε ((Units.mul_right_eq_zero e).1 hε2)

/-- The point `t^ν (1 + ε t⁻¹)` of `Γ_n`, `ν = k - n`, in the coordinates `(F, G)`. -/
noncomputable def thick (n k : ℕ) (ε : A) : A⟦X⟧ × A⟦X⟧ :=
  (X ^ (k - 1) * (X + C ε), X ^ (2 * n - k - 1) * (X - C ε))

/-- **Page 134, (ii), `-n < ν < n`.** Over a ring with `ε ≠ 0`, `ε² = 0` (such as `R[ε]`,
`R ≠ 0`), the point `t^ν (1 + ε t⁻¹)` with inverse `t^{-ν} (1 - ε t⁻¹)` lies in `Γ_n`, differs
from `φ_n^ν(1) = t^ν` by multiples of `ε`, and is not in the image of `φ_n`. It needs
`ν - 1 ≥ -n` and `-ν - 1 ≥ -n`, that is `-n < ν < n`: the page's dichotomy. Hence
`𝒢_0 × {ν} → 𝒢_n` is not an open immersion: an open immersion with image the open and closed
`𝒢_n^ν` would carry every point of `𝒢_n` over the local ring `A`, whose closed point maps into
`𝒢_n^ν`, on a point of `𝒢_0` (this last step is the standard one, not formalised). -/
@[montpellier "91, 134"]
theorem page134_not_open {n k : ℕ} (hk0 : 0 < k) (hk : k < 2 * n) {ε : A} (hε : ε ≠ 0)
    (hε2 : ε * ε = 0) :
    thick n k ε ∈ gammaN A n ∧
      (thick n k ε).1 = (phi n k (1 : A⟦X⟧ˣ)).1 + C ε * X ^ (k - 1) ∧
      (thick n k ε).2 = (phi n k (1 : A⟦X⟧ˣ)).2 - C ε * X ^ (2 * n - k - 1) ∧
      ∀ k' (u : A⟦X⟧ˣ), phi n k' u ≠ thick n k ε := by
  have hnt : Nontrivial A := ⟨⟨ε, 0, hε⟩⟩
  have e1 : X ^ (k - 1) * X = (X : A⟦X⟧) ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk0]
  have e2 : X ^ (2 * n - k - 1) * X = (X : A⟦X⟧) ^ (2 * n - k) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [gammaN, thick, Set.mem_ofPred_eq]
    have hsq : (X + C ε) * (X - C ε) = (X : A⟦X⟧) * X := by
      rw [← sub_eq_zero]
      have : (C ε : A⟦X⟧) * C ε = 0 := by rw [← map_mul, hε2, map_zero]
      linear_combination (-1 : A⟦X⟧) * this
    calc X ^ (k - 1) * (X + C ε) * (X ^ (2 * n - k - 1) * (X - C ε))
        = X ^ (k - 1) * X ^ (2 * n - k - 1) * ((X + C ε) * (X - C ε)) := by ring
      _ = X ^ (k - 1) * X * (X ^ (2 * n - k - 1) * X) := by rw [hsq]; ring
      _ = X ^ (2 * n) := by rw [e1, e2, ← pow_add, Nat.add_sub_cancel' hk.le]
  · simp only [thick, phi, Units.val_one, mul_one]
    rw [← e1]
    ring
  · simp only [thick, phi, inv_one, Units.val_one, mul_one]
    rw [← e2]
    ring
  · intro k' u h
    have h1 : X ^ k' * (u : A⟦X⟧) = X ^ (k - 1) * (X + C ε) := congrArg Prod.fst h
    have hc : coeff (k - 1) (X ^ (k - 1) * (X + C ε) : A⟦X⟧) = ε := by
      rw [coeff_X_pow_mul_self]
      simp
    have hlow : ∀ j < k - 1, coeff j (X ^ (k - 1) * (X + C ε) : A⟦X⟧) = 0 :=
      fun j hj => coeff_X_pow_mul_lt _ hj
    have hu0 : IsUnit (coeff 0 (u : A⟦X⟧)) :=
      (isUnit_iff_isUnit_coeff_zero (u : A⟦X⟧)).1 u.isUnit
    rcases lt_trichotomy k' (k - 1) with hlt | heq | hgt
    · have := congrArg (coeff k') h1
      rw [coeff_X_pow_mul_self, hlow _ hlt] at this
      rw [this] at hu0
      exact not_isUnit_zero hu0
    · subst heq
      have := congrArg (coeff (k - 1)) h1
      rw [coeff_X_pow_mul_self, hc] at this
      rw [this] at hu0
      exact not_isUnit_of_sq_eq_zero hε hε2 hu0
    · have := congrArg (coeff (k - 1)) h1
      rw [coeff_X_pow_mul_lt _ hgt, hc] at this
      exact hε this.symm

/-- The inclusion `Γ_n ⊂ Γ_{n+d}`: `(F, G) ↦ (X^d F, X^d G)`. -/
noncomputable def incl (d : ℕ) (p : A⟦X⟧ × A⟦X⟧) : A⟦X⟧ × A⟦X⟧ := (X ^ d * p.1, X ^ d * p.2)

theorem incl_mem {n d : ℕ} {p : A⟦X⟧ × A⟦X⟧} (hp : p ∈ gammaN A n) :
    incl d p ∈ gammaN A (n + d) := by
  simp only [gammaN, incl, Set.mem_ofPred_eq] at hp ⊢
  rw [show X ^ d * p.1 * (X ^ d * p.2) = X ^ (2 * d) * (p.1 * p.2) by ring, hp, ← pow_add]
  ring_nf

/-- **Page 134, (iii).** For `n' = n + d > n` and every `ν = k - n` with `|ν| ≤ n`, over a ring
with `ε ≠ 0`, `ε² = 0`, the point `t^ν (1 + ε t^{-(n' - |ν|)})` of `Γ_{n'}` differs from
`t^ν` by multiples of `ε` and does not come from `Γ_n`: `𝒢_n^ν → 𝒢_{n'}^ν` is not surjective on
these points, hence not an isomorphism, after any base change `S ≠ ∅` (take `R[ε]`,
`R ≠ 0`). -/
@[montpellier "91, 134"]
theorem page134_transition_not_iso {n d k : ℕ} (hd : 0 < d) (hk : k ≤ 2 * n) {ε : A}
    (hε : ε ≠ 0) (hε2 : ε * ε = 0) :
    ∃ p ∈ gammaN A (n + d), p.1 - (phi (n + d) (k + d) (1 : A⟦X⟧ˣ)).1 ∈ Ideal.span {C ε} ∧
      p.2 - (phi (n + d) (k + d) (1 : A⟦X⟧ˣ)).2 ∈ Ideal.span {C ε} ∧
      ∀ q ∈ gammaN A n, incl d q ≠ p := by
  have hCε : (C ε : A⟦X⟧) * C ε = 0 := by rw [← map_mul, hε2, map_zero]
  -- `F = X^{k+d} + ε X^a`, `G = X^{2n+d-k} - ε X^b` with `a + (2n + d - k) = (k + d) + b`.
  obtain ⟨a, b, hab, hmin⟩ : ∃ a b : ℕ, a + (2 * n + d - k) = k + d + b ∧ (a = 0 ∨ b = 0) := by
    rcases le_total k n with h | h
    · exact ⟨0, 2 * n - 2 * k, by omega, Or.inl rfl⟩
    · exact ⟨2 * k - 2 * n, 0, by omega, Or.inr rfl⟩
  have h2 : 2 * (n + d) - (k + d) = 2 * n + d - k := by omega
  refine ⟨(X ^ (k + d) + C ε * X ^ a, X ^ (2 * n + d - k) - C ε * X ^ b), ?_, ?_, ?_, ?_⟩
  · simp only [gammaN, Set.mem_ofPred_eq]
    have hpow : (X : A⟦X⟧) ^ (k + d) * X ^ (2 * n + d - k) = X ^ (2 * (n + d)) := by
      rw [← pow_add]; congr 1; omega
    have hcross : (X : A⟦X⟧) ^ a * X ^ (2 * n + d - k) = X ^ (k + d) * X ^ b := by
      rw [← pow_add, ← pow_add, hab]
    linear_combination hpow + C ε * hcross - X ^ a * X ^ b * hCε
  · simp only [phi, Units.val_one, mul_one, add_sub_cancel_left]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  · simp only [phi, inv_one, Units.val_one, mul_one, h2, sub_sub_cancel_left]
    exact (Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  · rintro ⟨F, G⟩ - h
    simp only [incl, Prod.mk.injEq] at h
    rcases hmin with rfl | rfl
    · have := congrArg (coeff 0) h.1
      rw [coeff_X_pow_mul_lt _ hd, coeff_zero_eq_constantCoeff_apply, map_add, map_mul,
        map_pow, map_pow, constantCoeff_X, zero_pow (show k + d ≠ 0 by omega),
        pow_zero, mul_one,
        constantCoeff_C, zero_add] at this
      exact hε this.symm
    · have := congrArg (coeff 0) h.2
      rw [coeff_X_pow_mul_lt _ hd, coeff_zero_eq_constantCoeff_apply, map_sub, map_mul,
        map_pow, map_pow, constantCoeff_X, zero_pow (show 2 * n + d - k ≠ 0 by omega),
        pow_zero, mul_one,
        constantCoeff_C, zero_sub, zero_eq_neg] at this
      exact hε this

/-- **Page 141.** His expansion of the composition of the jets `a'₀ + a'₁ s + a'₂ s²` and
`s = a₀ + a₁ t + a₂ t²`, the terms up to `t²` being the composition in `k[t]/(t³)`. -/
@[montpellier "91, 141"]
theorem page141_composition {R : Type*} [CommRing R] (a₀ a₁ a₂ b₀ b₁ b₂ t : R) :
    b₀ + b₁ * (a₀ + a₁ * t + a₂ * t ^ 2) + b₂ * (a₀ + a₁ * t + a₂ * t ^ 2) ^ 2 =
      (b₀ + b₁ * a₀ + b₂ * a₀ ^ 2) + (b₁ * a₁ + 2 * b₂ * a₀ * a₁) * t +
        (b₁ * a₂ + b₂ * a₁ ^ 2 + 2 * b₂ * a₀ * a₂) * t ^ 2 + 2 * b₂ * a₁ * a₂ * t ^ 3 +
          b₂ * a₂ ^ 2 * t ^ 4 := by
  ring

section Page137

variable {σ : Type*} {𝔪 : Ideal A} {N : ℕ}

/-- A monomial in elements of `𝔪` of total degree `d` lies in `𝔪 ^ d`. -/
theorem prod_pow_mem_pow (l : σ → A) (hl : ∀ i, l i ∈ 𝔪) (p : σ →₀ ℕ) :
    ∏ i ∈ p.support, l i ^ p i ∈ 𝔪 ^ p.degree := by
  rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hl i) (p i)

/-- When `𝔪 ^ (N + 1) = 0`, a monomial of total degree `> N` vanishes on `𝔪ⁿ`. -/
theorem prod_pow_eq_zero (hN : 𝔪 ^ (N + 1) = ⊥) (l : σ → A) (hl : ∀ i, l i ∈ 𝔪)
    {p : σ →₀ ℕ} (hp : N < p.degree) : ∏ i ∈ p.support, l i ^ p i = 0 := by
  have h := Ideal.pow_le_pow_right (I := 𝔪) (Nat.succ_le_of_lt hp) (prod_pow_mem_pow l hl p)
  rwa [hN, Ideal.mem_bot] at h

/-- **Page 137**, the boxed formula: if `A` is of infinitesimal level `N` (`𝔪 ^ (N + 1) = 0`),
then for `λ ∈ 𝔪ⁿ` the value `f(λ)` is the sum of the terms of total degree `≤ N` of `f`. Stated
for a polynomial `f` (the page's `f` is a power series, and its value at a point of `𝔪ⁿ` is that
of any polynomial with the same terms of degree `≤ N`, `page137`). -/
@[montpellier "91, 137"]
theorem page137_boxed (hN : 𝔪 ^ (N + 1) = ⊥) (f : MvPolynomial σ A) (l : σ → A)
    (hl : ∀ i, l i ∈ 𝔪) :
    MvPolynomial.eval l f = ∑ p ∈ f.support with p.degree ≤ N,
      f.coeff p * ∏ i ∈ p.support, l i ^ p i := by
  rw [MvPolynomial.eval_eq, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs with hp
  · rfl
  · rw [prod_pow_eq_zero hN l hl (not_le.1 hp), mul_zero]

/-- **Page 137.** If `A` is of infinitesimal level `N` (`𝔪 ^ (N + 1) = 0`), the map
`λ_f : 𝔪ⁿ → 𝔪ⁿ` is known when `f mod (t₁, …, tₙ)^{N+1}` is: two polynomials with the same terms
of total degree `≤ N` take the same value at every point of `𝔪ⁿ`. -/
@[montpellier "91, 137"]
theorem page137 (hN : 𝔪 ^ (N + 1) = ⊥) {f g : MvPolynomial σ A}
    (hfg : ∀ p : σ →₀ ℕ, p.degree ≤ N → f.coeff p = g.coeff p)
    (l : σ → A) (hl : ∀ i, l i ∈ 𝔪) : MvPolynomial.eval l f = MvPolynomial.eval l g := by
  rw [← sub_eq_zero, ← map_sub, page137_boxed hN _ l hl]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hfg p (Finset.mem_filter.1 hp).2, sub_self,
    zero_mul]

/-- **Page 137**, for the page's power series: two polynomials with the same terms of total
degree `≤ N` as a power series `f` take the same value on `𝔪ⁿ`, which is the value `λ_f`. -/
@[montpellier "91, 137"]
theorem page137_powerSeries (hN : 𝔪 ^ (N + 1) = ⊥) (f : MvPowerSeries σ A)
    {g h : MvPolynomial σ A}
    (hg : ∀ p : σ →₀ ℕ, p.degree ≤ N → g.coeff p = MvPowerSeries.coeff p f)
    (hh : ∀ p : σ →₀ ℕ, p.degree ≤ N → h.coeff p = MvPowerSeries.coeff p f)
    (l : σ → A) (hl : ∀ i, l i ∈ 𝔪) : MvPolynomial.eval l g = MvPolynomial.eval l h :=
  page137 hN (fun p hp => (hg p hp).trans (hh p hp).symm) l hl

end Page137

end Grothendieck.Folder91LaurentUnits
