/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.NumberTheory.Padics.RingHoms
import Grothendieck.Attr

/-!
# Folder 15: finite fields, character lattices, CM structures, `ℓ`-adic squares

Statements of folder 15 of the Montpellier archive (« Théorie arithmétique »; transcription
`transcripts/15/batch-*.fr.tex`, second transcription Book II, scan = page + 1) whose algebraic
core needs no number field: a finite computation, a lattice, a group action, Hensel's lemma.

## Main results

* `not_isField_adjoinRoot_cyclotomic` (p. 45, refuted): he would define `𝔽_{p^n}` as
  `𝔽_p[T]/Φ_{p^n-1}(T)`, beginning with `𝔽_{p²}`; for `p = 3`, `n = 2`, `𝔽₃[T]/Φ₈` has zero
  divisors (`cyclotomic_eight_zmod_three`: `Φ₈ = (T² + T + 2)(T² + 2T + 2)` over `𝔽₃`).
* `isSquare_iff_toZMod` (p. 23): for `ℓ ≠ 2`, an `ℓ`-adic unit is a square iff its residue is.
* `quotTorsionFree_iff_primitive`, `not_primitive_iff`, `torsion_of_square` (Propositions 1 and 2
  of p. 116, (i) ⟺ (ii) on the character lattice: `X/ℤε` torsion-free iff `ε` primitive; with
  `⟨ε, j⟩ = 2`, `ε` not primitive iff `ε = 2χ`, and then the torsion of `X/ℤε` is `{0, χ̄}`);
  `primitive_of_eq_two_smul` (p. 116, even degrees: `j = 2j'` gives (ii)).
* `cocycle_coboundary_U1`, `bijective_of_equivariant` (p. 118: `H¹(ℝ, U(1)) = ℝ*/ℝ_{>0}`, and a
  map of torsors compatible with the action is bijective).
* `cm_condition_symmetric` (p. 147), `index_stabilizer_le_choose` (p. 148: index
  `≤ C(2d, d)`), `psi_ratCast` (p. 150: `Ψ_Σ(x) = x^{d'}` for `x ∈ ℚ`).
* `dvd_one_sub_pow_iff` (p. 172: `ℓ ∣ 1 - q^n` iff `w_ℓ(q) ∣ n`).
* `nonempty_limit` (p. 220: a sequential limit of non-empty sets along surjections is non-empty).
* `card_affine_points_zmod_two`, `card_affine_points_zmod_three`: not from the page, a check of
  the register's note on p. 55 (trace-`0` supersingular curves over `𝔽₂` and `𝔽₃`).

## Not formalised

The gerbes, torsors and fibre functors these statements serve (pp. 23, 116–118), the group
`ℤ_ℓ^*/ℤ_ℓ^{*2}` itself and the case `ℓ = 2` (p. 23), real fibre functors and the fundamental
alternating form ((iii) of p. 116), the cohomology `H^*(\hat{ℤ}, ℤ_ℓ(n))` (p. 172), the path
sets of p. 220.

## References

* A. Grothendieck, folder 15, pp. 23, 45, 116–118, 147–150, 172, 220 (transcription
  `transcripts/15/batch-02.fr.tex` to `batch-10.fr.tex`)
-/

@[expose] public section

open Polynomial

namespace Grothendieck.Folder15

/-! ### Page 45: `𝔽_p[T]/Φ_{p^n - 1}` is not a field -/

/-- `Φ₈ = T⁴ + 1` over any commutative ring. -/
theorem cyclotomic_eight (R : Type*) [CommRing R] : cyclotomic 8 R = X ^ 4 + 1 := by
  have := cyclotomic_prime_pow_eq_geom_sum (R := R) (n := 2) Nat.prime_two
  norm_num [Finset.sum_range_succ] at this
  rw [this, add_comm]

/-- Over `𝔽₃`, `Φ₈ = (T² + T + 2)(T² + 2T + 2)`. -/
theorem cyclotomic_eight_zmod_three :
    cyclotomic 8 (ZMod 3) = (X ^ 2 + X + 2) * (X ^ 2 + 2 * X + 2) := by
  have h3 : (3 : (ZMod 3)[X]) = 0 := by
    have := CharP.cast_eq_zero (ZMod 3)[X] 3
    exact_mod_cast this
  rw [cyclotomic_eight]
  linear_combination (-(X ^ 3 + 2 * X ^ 2 + 2 * X + 1) : (ZMod 3)[X]) * h3

/-- **Page 45**, refuted: he would define `𝔽_{p^n} = 𝔽_p[T]/Φ_{p^n-1}(T)`, starting with
`𝔽_{p²}`. For `p = 3`, `n = 2` the ring `𝔽₃[T]/Φ₈` has zero divisors, so it is not a field
(it is `𝔽₉ × 𝔽₉`): `Φ_{p^n-1}` splits over `𝔽_p` into `φ(p^n-1)/n` factors of degree `n`. -/
@[montpellier "15, 45"]
theorem not_isField_adjoinRoot_cyclotomic :
    ∃ a b : AdjoinRoot (cyclotomic 8 (ZMod 3)), a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 := by
  have hdeg : (cyclotomic 8 (ZMod 3)).natDegree = 4 := by
    rw [cyclotomic_eight]; compute_degree!
  have nd : ∀ f : (ZMod 3)[X], f.natDegree = 2 → ¬ cyclotomic 8 (ZMod 3) ∣ f := by
    intro f hf hdvd
    have hf0 : f ≠ 0 := by rintro rfl; simp at hf
    have := natDegree_le_of_dvd hdvd hf0
    omega
  refine ⟨AdjoinRoot.mk _ (X ^ 2 + X + 2), AdjoinRoot.mk _ (X ^ 2 + 2 * X + 2), ?_, ?_, ?_⟩
  · rw [Ne, AdjoinRoot.mk_eq_zero]
    exact nd _ (by compute_degree!)
  · rw [Ne, AdjoinRoot.mk_eq_zero]
    exact nd _ (by compute_degree!)
  · rw [← map_mul, AdjoinRoot.mk_eq_zero, ← cyclotomic_eight_zmod_three]

/-! ### Page 116: the lattice of characters, `ε` primitive or a square -/

section Lattice

variable {n : ℕ}

/-- `ε` is primitive in the character lattice `ℤⁿ`: it is not a non-trivial multiple. -/
def Primitive (ε : Fin n → ℤ) : Prop :=
  ∀ (c : ℤ) (y : Fin n → ℤ), ε = c • y → IsUnit c

/-- `X/ℤε` is torsion-free (on characters: `U = Ker ε` is connected, a torus). -/
def QuotTorsionFree (ε : Fin n → ℤ) : Prop :=
  ∀ (k : ℤ) (x : Fin n → ℤ), k ≠ 0 → (∃ m : ℤ, k • x = m • ε) → ∃ m : ℤ, x = m • ε

theorem smul_left_cancel {k : ℤ} (hk : k ≠ 0) {x y : Fin n → ℤ} (h : k • x = k • y) : x = y := by
  funext i
  have := congrFun h i
  simp only [Pi.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hk this

/-- **Proposition 1 of p. 116**, (i) ⟺ (ii) on the character lattice: `X/ℤε` is torsion-free
(`U` a torus) iff `ε` is primitive. -/
@[montpellier "15, 116"]
theorem quotTorsionFree_iff_primitive {ε : Fin n → ℤ} (hε : ε ≠ 0) :
    QuotTorsionFree ε ↔ Primitive ε := by
  constructor
  · intro h c y hy
    have hc : c ≠ 0 := by rintro rfl; exact hε (by simpa using hy)
    obtain ⟨m, hm⟩ := h c y hc ⟨1, by rw [one_smul, hy]⟩
    have : ε = (c * m) • ε := by rw [mul_smul, ← hm, hy]
    have hcm : c * m = 1 := by
      by_contra hne
      apply hε
      have h0 : (1 - c * m) • ε = 0 := by rw [sub_smul, one_smul, ← this, sub_self]
      funext i
      have := congrFun h0 i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
      exact this.resolve_left (sub_ne_zero.mpr (Ne.symm hne))
    exact isUnit_iff_exists_inv.mpr ⟨m, hcm⟩
  · rintro h k x hk ⟨m, hm⟩
    obtain ⟨g, k', m', hg0, hcop', hk', hm'⟩ :=
      Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left m hk)
    have hg : (g : ℤ) ≠ 0 := by exact_mod_cast hg0.ne'
    have hcop : IsCoprime k' m' := Int.isCoprime_iff_gcd_eq_one.mpr hcop'
    have hkm : k' • x = m' • ε := by
      apply smul_left_cancel hg
      rw [← mul_smul, ← mul_smul, mul_comm, ← hk', mul_comm, ← hm', hm]
    have hdvd : ∀ i, k' ∣ ε i := fun i ↦ by
      have := congrFun hkm i
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact hcop.dvd_of_dvd_mul_left ⟨x i, this.symm⟩
    have hεy : ε = k' • fun i ↦ ε i / k' := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul]
      exact (Int.mul_ediv_cancel' (hdvd i)).symm
    rcases Int.isUnit_iff.mp (h k' _ hεy) with h1 | h1
    · exact ⟨m', by rw [← hkm, h1, one_smul]⟩
    · exact ⟨-m', by rw [neg_smul, ← hkm, h1, neg_one_smul, neg_neg]⟩

/-- **Page 116**, `(1 ii) ⟺ non (2 ii)`: when `⟨ε, j⟩ = 2` (`εj(λ) = λ²`), `ε` is not primitive
iff it is a square `ε = 2χ` (written additively). -/
@[montpellier "15, 116"]
theorem not_primitive_iff (j : (Fin n → ℤ) →+ ℤ) {ε : Fin n → ℤ} (hj : j ε = 2) :
    ¬ Primitive ε ↔ ∃ χ, ε = (2 : ℤ) • χ := by
  constructor
  · intro h
    simp only [Primitive, not_forall] at h
    obtain ⟨c, y, hy, hc⟩ := h
    have hdvd : c ∣ 2 := ⟨j y, by rw [← hj, hy, map_zsmul, smul_eq_mul]⟩
    have hc2 : c.natAbs ∣ 2 := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa using this
    have hle : c.natAbs ≤ 2 := Nat.le_of_dvd two_pos hc2
    have hc0 : c ≠ 0 := by rintro rfl; simp at hdvd
    have hc1 : c.natAbs ≠ 1 := fun h1 ↦ hc (Int.isUnit_iff_natAbs_eq.mpr h1)
    have hc2' : c.natAbs = 2 := by
      have : c.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hc0
      omega
    rcases Int.natAbs_eq c with h | h <;> rw [hc2'] at h
    · exact ⟨y, by rw [hy, h]; rfl⟩
    · exact ⟨-y, by rw [hy, h, smul_neg, ← neg_smul]; rfl⟩
  · rintro ⟨χ, rfl⟩ h
    have := h 2 χ rfl
    rw [Int.isUnit_iff] at this
    omega

/-- **Page 116**, the last step: « si `j(μ₂) = 0` alors `j = 2j'` et `εj' = id`, donc on a
(ii) ». On characters: if the cocharacter `j` (with `⟨ε, j⟩ = 2`) is `2j'`, then `⟨ε, j'⟩ = 1`
and `ε` is primitive. -/
@[montpellier "15, 116"]
theorem primitive_of_eq_two_smul (j j' : (Fin n → ℤ) →+ ℤ) (hjj : j = (2 : ℤ) • j')
    {ε : Fin n → ℤ} (hj : j ε = 2) : Primitive ε := fun c y hy ↦ by
  have h1 : j' ε = 1 := by
    rw [hjj, AddMonoidHom.smul_apply, smul_eq_mul] at hj
    omega
  exact isUnit_iff_exists_inv.mpr ⟨j' y, by rw [← smul_eq_mul, ← map_zsmul, ← hy, h1]⟩

/-- **Proposition 2 of p. 116**, (i) ⟸ (ii) on characters: if `⟨ε, j⟩ = 2` and `ε = 2χ`, the
torsion of `X/ℤε` is exactly `{0, χ̄}`, of order 2 (`U ≃ U° × μ₂`; the splitting by
`⟨·, j⟩ mod 2` is `splitting_bijective` of `Folder15WeilNumbers`). -/
@[montpellier "15, 116"]
theorem torsion_of_square (j : (Fin n → ℤ) →+ ℤ) {χ : Fin n → ℤ} (hj : j ((2 : ℤ) • χ) = 2) :
    (∀ (k : ℤ) (x : Fin n → ℤ), k ≠ 0 → (∃ m : ℤ, k • x = m • ((2 : ℤ) • χ)) →
        ∃ m : ℤ, x = m • χ) ∧ ¬ ∃ m : ℤ, χ = m • ((2 : ℤ) • χ) := by
  have hjχ : j χ = 1 := by
    rw [map_zsmul, smul_eq_mul] at hj
    omega
  have hχ : χ ≠ 0 := by rintro rfl; simp at hjχ
  have hprim : Primitive χ := fun c y hy ↦ by
    have : c * j y = 1 := by rw [← smul_eq_mul, ← map_zsmul, ← hy, hjχ]
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  refine ⟨fun k x hk ⟨m, hm⟩ ↦ (quotTorsionFree_iff_primitive hχ).mpr hprim k x hk
    ⟨m * 2, by rw [hm, mul_smul]⟩, ?_⟩
  rintro ⟨m, hm⟩
  have := congrArg j hm
  rw [map_zsmul, map_zsmul, hjχ, smul_eq_mul, smul_eq_mul] at this
  omega

end Lattice

/-! ### Page 118: `H¹(ℝ, U)` and torsors -/

/-- **Page 118**, `H¹(ℝ, U) ≃ ₂U(ℝ)` for a compact torus, one factor at a time: on `ℂ*` with
complex conjugation acting by `z ↦ z̄⁻¹` (the compact form `U(1)`), the cocycle condition
`z · τz = 1` holds iff `z` is real, and `z` is a coboundary `τw · w⁻¹ = |w|⁻²` iff `z > 0`. So
`H¹ = ℝ*/ℝ_{>0} ≃ {±1} = ₂U(1)(ℝ)`. -/
@[montpellier "15, 118"]
theorem cocycle_coboundary_U1 {z : ℂ} (hz : z ≠ 0) :
    (z * (starRingEnd ℂ z)⁻¹ = 1 ↔ z.im = 0) ∧
      ((∃ w : ℂ, w ≠ 0 ∧ z = (starRingEnd ℂ w)⁻¹ * w⁻¹) ↔ z.im = 0 ∧ 0 < z.re) := by
  have hz' : starRingEnd ℂ z ≠ 0 := (_root_.map_ne_zero _).mpr hz
  constructor
  · rw [mul_inv_eq_one₀ hz', eq_comm, Complex.conj_eq_iff_im]
  · constructor
    · rintro ⟨w, hw, rfl⟩
      rw [← mul_inv, mul_comm, Complex.mul_conj, ← Complex.ofReal_inv]
      exact ⟨Complex.ofReal_im _, by
        rw [Complex.ofReal_re]; exact inv_pos.mpr (Complex.normSq_pos.mpr hw)⟩
    · rintro ⟨him, hre⟩
      refine ⟨((Real.sqrt z.re)⁻¹ : ℝ), by
        simp only [ne_eq, Complex.ofReal_eq_zero, inv_eq_zero, Real.sqrt_eq_zero', not_le]
        exact hre, ?_⟩
      simp only [map_inv₀, Complex.conj_ofReal, Complex.ofReal_inv, inv_inv]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hre.le]
      exact Complex.ext (by simp) (by simp [him])

/-- **Page 118**, « compatible avec les opérations de `₂U(ℝ)`, donc bijective »: a map between
two torsors under a group (the action on the target free), compatible with the actions, is
bijective. -/
@[montpellier "15, 118"]
theorem bijective_of_equivariant {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
    [MulAction.IsPretransitive G X] [Nonempty X] (hfree : ∀ (g : G) (y : Y), g • y = y → g = 1)
    (htr : ∀ y y' : Y, ∃ g : G, g • y = y') (f : X → Y)
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    Function.Bijective f := by
  constructor
  · intro x x' h
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x x'
    rw [hf] at h
    rw [hfree g _ h.symm, one_smul]
  · intro y
    obtain ⟨x₀⟩ := ‹Nonempty X›
    obtain ⟨g, hg⟩ := htr (f x₀) y
    exact ⟨g • x₀, by rw [hf, hg]⟩

/-! ### Pages 147–150: CM structures -/

open scoped Pointwise

/-- **Page 147**: if `(τ × τ)Σ = Σ`, then `(τ × 1)Σ = Σ'` iff `(1 × τ)Σ = Σ'` (`Σ'` the
complement): the CM condition is symmetric in `E` and `K`. -/
@[montpellier "15, 147"]
theorem cm_condition_symmetric {A B : Type*} (a : A → A) (b : B → B) (hb : ∀ y, b (b y) = y)
    (S : Set (A × B)) (hS : Prod.map a b '' S = S) :
    Prod.map a id '' S = Sᶜ ↔ Prod.map id b '' S = Sᶜ := by
  have : Prod.map id b '' S = Prod.map a id '' S := by
    conv_lhs => rw [← hS]
    rw [Set.image_image]
    congr 1
    funext q
    obtain ⟨x, y⟩ := q
    simp [hb]
  rw [this]

/-- **Page 148**: the subgroup of `G` stabilising a `d`-element subset of a `2d`-element set has
index at most `C(2d, d)` (orbit–stabiliser), whence `[K₀ : ℚ] ≤ C(2d, d)`. -/
@[montpellier "15, 148"]
theorem index_stabilizer_le_choose {G α : Type*} [Group G] [MulAction G α] [Fintype α]
    [DecidableEq α] (s : Finset α) :
    (MulAction.stabilizer G s).index ≤ (Fintype.card α).choose s.card := by
  rw [MulAction.index_stabilizer]
  calc (MulAction.orbit G s).ncard
      ≤ (((Finset.univ : Finset α).powersetCard s.card : Finset (Finset α)) :
          Set (Finset α)).ncard := by
        apply Set.ncard_le_ncard ?_ (Finset.finite_toSet _)
        rintro _ ⟨g, rfl⟩
        simp [Finset.mem_powersetCard, Finset.card_smul_finset]
    _ = _ := by rw [Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ]

/-- **Page 150**, the boxed `Ψ_Σ i_K = i_{E/ℚ}`, which he reduces to `Ψ_Σ(x) = x^{d'}` for
`x ∈ ℚ*`, « trivialement vérifiée »: `σ₁(x) ⋯ σ_{d'}(x) = x^{d'}` for `x` rational. -/
@[montpellier "15, 150"]
theorem psi_ratCast {K E : Type*} [Field K] [Field E] (T : Finset (K →+* E)) (x : ℚ) :
    ∏ σ ∈ T, σ (x : K) = (x : E) ^ T.card := by
  simp [Finset.prod_const]

/-! ### Page 172: `ℓ ∣ 1 - q^n` iff `w_ℓ(q) ∣ n` -/

/-- **Page 172**: for `ℓ` prime not dividing `q`, `ℓ ∣ 1 - q^n` iff `n ≡ 0 mod w_ℓ(q)`, the order
of `q` in `(ℤ/ℓ)*`; so `H¹(π, ℤ_ℓ(n)) ≃ ℤ_ℓ/(1 - q^n)` is zero exactly when `w_ℓ(q) ∤ n`. -/
@[montpellier "15, 172"]
theorem dvd_one_sub_pow_iff {ℓ q n : ℕ} :
    ((ℓ : ℤ) ∣ 1 - (q : ℤ) ^ n) ↔ orderOf (q : ZMod ℓ) ∣ n := by
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [sub_eq_zero, eq_comm]

/-! ### Page 220: an inverse limit of non-empty sets with surjective maps -/

/-- **Page 220**, « cqfd »: a sequential inverse system of non-empty sets with surjective
transition maps (for `k` countable, the path sets `π¹(x_i, y_i)`) has a non-empty limit. -/
@[montpellier "15, 220"]
theorem nonempty_limit {X : ℕ → Type*} (f : ∀ n, X (n + 1) → X n)
    (hf : ∀ n, Function.Surjective (f n)) (x₀ : X 0) :
    ∃ s : ∀ n, X n, s 0 = x₀ ∧ ∀ n, f n (s (n + 1)) = s n := by
  let s : ∀ n, X n := fun n ↦ Nat.rec x₀ (fun m xm ↦ (hf m xm).choose) n
  exact ⟨s, rfl, fun n ↦ (hf n (s n)).choose_spec⟩

/-! ### Page 55: two supersingular curves of trace `0` in characteristic 2 and 3

Not statements of the page: a check of the register's note on 15.51. A supersingular elliptic
curve over `𝔽_p` with trace `0` has Frobenius `F` with `F² + p = 0`. Over `𝔽₂`, `y² + y = x³` has
`2 + 1 = 3` points, over `𝔽₃`, `y² = x³ - x` has `3 + 1 = 4` points (the `+ 1` is the point at
infinity), so both have trace `q + 1 - N = 0`; trace `0` thus occurs for `p = 2, 3`, where (unlike
`p ≥ 5`) it is not forced by supersingularity. Smoothness (discriminants `-27` and `64`, units mod
2 and mod 3) is by hand. -/

/-- `y² + y = x³` has two affine points over `𝔽₂`. -/
theorem card_affine_points_zmod_two :
    (Finset.univ.filter fun P : ZMod 2 × ZMod 2 ↦ P.2 ^ 2 + P.2 = P.1 ^ 3).card = 2 := by
  decide +kernel

/-- `y² = x³ - x` has three affine points over `𝔽₃`. -/
theorem card_affine_points_zmod_three :
    (Finset.univ.filter fun P : ZMod 3 × ZMod 3 ↦ P.2 ^ 2 = P.1 ^ 3 - P.1).card = 3 := by
  decide +kernel

/-! ### Page 23: squares of `ℓ`-adic units -/

section Padic

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem norm_eq_one_iff_toZMod_ne_zero (x : ℤ_[ℓ]) : ‖x‖ = 1 ↔ PadicInt.toZMod x ≠ 0 := by
  rw [← PadicInt.isUnit_iff, Ne, ← RingHom.mem_ker, PadicInt.ker_toZMod,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]

/-- **Page 23**, the computation of `ℤ_ℓ^*/ℤ_ℓ^{*2}` for `ℓ ≠ 2` (and the criterion for `ρ`): an
`ℓ`-adic unit is a square iff its residue mod `ℓ` is a square (Hensel's lemma, Mathlib's
`hensels_lemma`). So `ℤ_ℓ^*/ℤ_ℓ^{*2} ≃ 𝔽_ℓ^*/𝔽_ℓ^{*2} ≃ ℤ/2`, and `p` is a square in `ℤ_ℓ^*` iff
it is a square mod `ℓ`. -/
@[montpellier "15, 23"]
theorem isSquare_iff_toZMod (hℓ : ℓ ≠ 2) {u : ℤ_[ℓ]} (hu : IsUnit u) :
    IsSquare u ↔ IsSquare (PadicInt.toZMod u) := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨_, map_mul _ a a⟩
  · rintro ⟨b, hb⟩
    set a : ℤ_[ℓ] := ((b.val : ℕ) : ℤ_[ℓ])
    have ha : PadicInt.toZMod a = b := by simp [a]
    have hu1 : ‖u‖ = 1 := PadicInt.isUnit_iff.mp hu
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact (norm_eq_one_iff_toZMod_ne_zero u).mp hu1 (by rw [hb, mul_zero])
    have hna : ‖a‖ = 1 := (norm_eq_one_iff_toZMod_ne_zero a).mpr (ha ▸ hb0)
    have h2 : ‖(2 : ℤ_[ℓ])‖ = 1 := by
      rw [norm_eq_one_iff_toZMod_ne_zero, map_ofNat]
      intro h
      have h' : ((2 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      exact hℓ ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
    have hF : ‖(X ^ 2 - C u : (ℤ_[ℓ])[X]).aeval a‖ < 1 := by
      rw [← PadicInt.mem_nonunits, ← IsLocalRing.mem_maximalIdeal, ← PadicInt.ker_toZMod,
        RingHom.mem_ker]
      simp [ha, hb, pow_two]
    have hF' : ‖(X ^ 2 - C u : (ℤ_[ℓ])[X]).derivative.aeval a‖ = 1 := by
      have : (X ^ 2 - C u : (ℤ_[ℓ])[X]).derivative.aeval a = 2 * a := by
        simp only [derivative_sub, derivative_X_pow, derivative_C, sub_zero, map_mul,
          Nat.cast_ofNat]
        rw [aeval_C, show 2 - 1 = 1 from rfl, pow_one, aeval_X, Algebra.algebraMap_self,
          RingHom.id_apply]
      rw [this, norm_mul, h2, hna, one_mul]
    obtain ⟨z, hz, -⟩ := hensels_lemma (F := (X ^ 2 - C u : (ℤ_[ℓ])[X])) (a := a)
      (by rw [hF', one_pow]; exact hF)
    refine ⟨z, ?_⟩
    simp only [map_sub, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
      sub_eq_zero] at hz
    rw [← hz, pow_two]

end Padic

end Grothendieck.Folder15
