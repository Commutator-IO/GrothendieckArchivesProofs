/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Geometry.Folder85Factorisation
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Grothendieck.Attr

/-!
# Folder 85, page 29, Proposition 2°): order exactly `n` at every point, read on `Ψ_n`

The **Proposition** of folder 85, page 29 (transcription `transcripts/85/batch-02.fr.tex`,
reading `transcripts/85/85.modern.tex`, « L'ordre d'un élément, lu sur son invariant »): let
`G` be a form of `PGL₂` or `SL₂` over `S`, `u` a section of `G`, `α = A(u)`, `n ≥ 3`, with
`(α + 2)(α − 2)` invertible. Part 1°) (`u^n = 1` iff `F_n(α) = 0`) is
`Folder85Factorisation.isScalar_pow_iff_F`. Part 2°) reads, on the page:

> Pour que l'on ait `u^n = id` et que `u_s` soit d'ordre `n` exactement pour tt `s ∈ S`, il
> f. et s. que `Ψ_n(α) = 0`.

As written this is false: the reading (footnote to the Proposition) observes that modulo `5`,
`Ψ_15 ≡ Ψ_3⁴`, so over `𝔽_5` the element with `α = −1` (of order `3`) has `Ψ_15(α) = 0` and
`α² − 4 = −3` invertible. The reading adds « and `n` invertible on `S` ». This file proves the
corrected statement on split `PGL₂`, over **any** commutative ring `R` (no reducedness is
needed), for a lift `g ∈ GL₂(R)` of `u`.

« Order exactly `n` at every point » is stated for every ring homomorphism `f : R → K` to a
field (in the universe of `R`): `ExactOrder (g.map f) n`, that is `(g.map f)ⁿ` scalar and
`(g.map f)ᵐ` not scalar for `0 < m < n`. The direction « ⇒ » uses only the residue fields
`R ⧸ 𝔪`, the direction « ⇐ » gives every field point; so the statement holds equally with
residue fields or with geometric points.

## Main results

* `eval_F_eq_zero_iff`: in a field, for `z ≠ 0, ±1`, `F_k(z + z⁻¹) = 0` iff `z^k = 1`, every
  `k` (from the closed forms `F_odd_closed`, `F_even_closed` of `Folder78`).
* `exactOrder_iff_of_field`: over a field `K`, for `g` with `det g ≠ 0` and
  `(A(g) + 2)(A(g) − 2) ≠ 0`, `n ≥ 3`, `g` has order exactly `n` in `PGL₂(K)` iff
  `Ψ_n(A(g)) = 0` and `n ≠ 0` in `K`. Proof: write `A(g) = z + z⁻¹` in `K̄`; by 1°) and
  `eval_F_eq_zero_iff`, order exactly `n` means `z` is a primitive `n`-th root of unity; a
  primitive `n`-th root forces `n ≠ 0` (`IsPrimitiveRoot.neZero'`), and when `n ≠ 0` the
  primitive `n`-th roots are the roots of `Φ_n` (`isRoot_cyclotomic_iff`), that is
  (`z^{deg Ψ_n} Ψ_n(z + z⁻¹) = Φ_n(z)`, Lehmer) the `z` with `Ψ_n(z + z⁻¹) = 0`.
* `exactOrder_everywhere_iff` (**Proposition 2°), page 29**, with the hypothesis « `n`
  invertible » of the reading): over any commutative ring `R`, for `g ∈ GL₂(R)` with
  `(A(g) + 2)(A(g) − 2)` a unit and `n ≥ 3`, `gⁿ` is scalar and `g` has order exactly `n` at
  every field point iff `Ψ_n(A(g)) = 0` and `n` is a unit in `R`. For « ⇒ », `F_n(α) = 0` by
  1°), and `F_n = Ψ_n · ∏_{d ∣ n, 3 ≤ d < n} Ψ_d`; the second factor is a unit, since at a
  residue field its vanishing would make some `Ψ_d(α)`, hence `F_d(α)`, vanish there, that is
  `g^d` scalar with `d < n`. So `Ψ_n(α) = 0` in `R` itself, with no reducedness hypothesis.

## Not formalised

* Forms of `PGL₂` other than the split one, and forms of `SL₂`: only split `PGL₂`, through a
  lift `g ∈ GL₂(R)`, is treated (as in `Folder85.lean` and `Folder85Factorisation.lean`).
* The counterexample `Ψ_15(−1) = 0` over `𝔽_5`, which shows that « `n` invertible » cannot be
  dropped, is not checked here (it needs `Ψ_15` explicitly).
* The marginal variant of the page (without `(α + 2)(α − 2)` invertible: order `n` prime to
  the residue characteristics iff `Ψ_n(α) = 0` and `α² − 4` invertible).

## References

* A. Grothendieck, folder 85, page 29 (reading `transcripts/85/85.modern.tex`,
  « L'ordre d'un élément, lu sur son invariant », and its footnote on « `n` inversible »)
* D. H. Lehmer, *A note on trigonometric algebraic numbers*, Amer. Math. Monthly 40 (1933),
  165–166
-/

@[expose] public section

namespace Grothendieck.Folder85Order

open Polynomial Matrix Grothendieck.Folder78 Grothendieck.Folder85
  Grothendieck.Folder85Factorisation

universe u

/-- `M` has order exactly `n` in `PGL₂`: `Mⁿ` is scalar and no `Mᵐ`, `0 < m < n`, is. -/
def ExactOrder {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) (n : ℕ) : Prop :=
  IsScalar (M ^ n) ∧ ∀ m, 0 < m → m < n → ¬ IsScalar (M ^ m)

/-! ## Over a field -/

section Field

/-- In a field, for `z ≠ 0, ±1`, `F_k(z + z⁻¹) = 0` iff `z^k = 1`. -/
theorem eval_F_eq_zero_iff {L : Type*} [Field L] {z : L} (hz : z ≠ 0) (h1 : z ≠ 1)
    (h2 : z ≠ -1) (k : ℕ) : (F L k).eval (z + z⁻¹) = 0 ↔ z ^ k = 1 := by
  have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
  · rcases m with _ | m
    · simp [F_zero]
    · have hc := F_even_closed z z⁻¹ hzz m
      have hne : (z ^ 2 - 1) * z ^ m ≠ 0 := by
        refine mul_ne_zero ?_ (pow_ne_zero _ hz)
        rw [show z ^ 2 - 1 = (z - 1) * (z + 1) by ring]
        exact mul_ne_zero (sub_ne_zero.2 h1) (fun h => h2 (eq_neg_of_add_eq_zero_left h))
      have e : ((2 * (m + 1) : ℕ) : ℤ) = 2 * (m : ℤ) + 2 := by push_cast; ring
      rw [e, show 2 * (m + 1) = 2 * m + 2 by ring]
      constructor
      · intro h
        rw [h, zero_mul, zero_mul] at hc
        exact (sub_eq_zero.1 hc.symm)
      · intro h
        have h' : (F L (2 * m + 2)).eval (z + z⁻¹) * ((z ^ 2 - 1) * z ^ m) = 0 := by
          rw [← mul_assoc, hc, h, sub_self]
        exact (mul_eq_zero.1 h').resolve_right hne
  · have hc := F_odd_closed z z⁻¹ hzz m
    have hne : (z - 1) * z ^ m ≠ 0 := mul_ne_zero (sub_ne_zero.2 h1) (pow_ne_zero _ hz)
    have e : ((2 * m + 1 : ℕ) : ℤ) = 2 * (m : ℤ) + 1 := by push_cast; ring
    rw [e]
    constructor
    · intro h
      rw [h, zero_mul, zero_mul] at hc
      exact (sub_eq_zero.1 hc.symm)
    · intro h
      have h' : (F L (2 * m + 1)).eval (z + z⁻¹) * ((z - 1) * z ^ m) = 0 := by
        rw [← mul_assoc, hc, h, sub_self]
      exact (mul_eq_zero.1 h').resolve_right hne

variable {K : Type*} [Field K]

/-- Write `a = z + z⁻¹` in `K̄`, with `a² ≠ 4`: then `F_k(a) = 0` iff `z^k = 1`, and, for
`n ≥ 3`, `Ψ_n(a) = 0` iff `Φ_n(z) = 0`. -/
theorem exists_root_data {a : K} (ha : (a + 2) * (a - 2) ≠ 0) :
    ∃ z : AlgebraicClosure K, (∀ k : ℕ, aeval a (F ℤ k) = 0 ↔ z ^ k = 1) ∧
      ∀ n : ℕ, 3 ≤ n → (aeval a (Psi n) = 0 ↔ (cyclotomic n (AlgebraicClosure K)).IsRoot z) := by
  set L := AlgebraicClosure K
  have hinj := (algebraMap K L).injective
  obtain ⟨z, hz, hza⟩ := IsAlgClosed.exists_eq_add_inv (algebraMap K L a)
  have h1 : z ≠ 1 := by
    rintro rfl
    apply ha
    apply hinj
    rw [map_mul, map_add, map_sub, hza, map_zero, map_ofNat]
    norm_num
  have h2 : z ≠ -1 := by
    rintro rfl
    apply ha
    apply hinj
    rw [map_mul, map_add, map_sub, hza, map_zero, map_ofNat]
    norm_num
  refine ⟨z, fun k => ?_, fun n hn => ?_⟩
  · rw [← eval_F_eq_zero_iff hz h1 h2, ← hza, ← aeval_F, aeval_algebraMap_apply,
      map_eq_zero_iff _ hinj]
  · have hc := aeval_compAddInv (Psi n) hz
    rw [compAddInv_Psi hn, aeval_def, eval₂_eq_eval_map, map_cyclotomic, ← hza,
      aeval_algebraMap_apply] at hc
    rw [IsRoot, hc, mul_eq_zero, map_eq_zero_iff _ hinj]
    simp [hz]

/-- Over a field, `A(g)` of the image under `f` is the image of `A(g)`. -/
theorem invA_map {R : Type*} [CommRing R] {g : Matrix (Fin 2) (Fin 2) R} (hd : IsUnit g.det)
    {S : Type*} [CommRing S] (f : R →+* S) : invA (g.map f) = f (invA g) := by
  obtain ⟨v, hv⟩ := hd
  have hdet : (g.map f).det = f g.det := by
    rw [RingHom.map_det]; rfl
  have htr : (g.map f).trace = f g.trace := by
    simp only [trace_fin_two, map_apply, map_add]
  have hinv : Ring.inverse (f g.det) = f (Ring.inverse g.det) := by
    rw [← hv, Ring.inverse_unit, show f ↑v = ↑(Units.map f.toMonoidHom v) from rfl,
      Ring.inverse_unit]
    rfl
  rw [invA, invA, hdet, htr, hinv, map_sub, map_mul, map_pow, map_ofNat]

/-- **Order exactly `n` over a field.** For `det g ≠ 0`, `(A(g) + 2)(A(g) − 2) ≠ 0` and
`n ≥ 3`, `g` has order exactly `n` in `PGL₂(K)` iff `Ψ_n(A(g)) = 0` and `n ≠ 0` in `K`. -/
theorem exactOrder_iff_of_field {g : Matrix (Fin 2) (Fin 2) K} (hd : g.det ≠ 0)
    (hα : (invA g + 2) * (invA g - 2) ≠ 0) {n : ℕ} (hn : 3 ≤ n) :
    ExactOrder g n ↔ aeval (invA g) (Psi n) = 0 ∧ (n : K) ≠ 0 := by
  set L := AlgebraicClosure K
  obtain ⟨z, hF, hΨ⟩ := exists_root_data hα
  have hsc : ∀ k : ℕ, IsScalar (g ^ k) ↔ z ^ k = 1 := fun k => by
    rw [isScalar_pow_iff_F (Ne.isUnit hd) (Ne.isUnit hα), hF]
  have : NeZero n := ⟨by omega⟩
  have hnL : (n : K) ≠ 0 ↔ (n : L) ≠ 0 := by
    rw [← map_natCast (algebraMap K L), Ne, Ne, map_eq_zero_iff _ (algebraMap K L).injective]
  rw [ExactOrder, hsc, hΨ n hn, hnL]
  simp only [hsc]
  constructor
  · rintro ⟨h1, h2⟩
    have hP : IsPrimitiveRoot z n := IsPrimitiveRoot.mk_of_lt z (by omega) h1 h2
    have := hP.neZero'
    exact ⟨(isRoot_cyclotomic_iff).2 hP, NeZero.ne _⟩
  · rintro ⟨h1, h2⟩
    have : NeZero (n : L) := ⟨h2⟩
    have hP : IsPrimitiveRoot z n := (isRoot_cyclotomic_iff).1 h1
    exact ⟨hP.pow_eq_one, fun m hm hmn => hP.pow_ne_one_of_pos_of_lt (by omega) hmn⟩

end Field

/-! ## Over a ring: Proposition 2°) of page 29 -/

section Ring

variable {R : Type u} [CommRing R]

attribute [local instance] Ideal.Quotient.field

/-- The hypotheses of the Proposition pass to every field point. -/
theorem point_hyps {g : Matrix (Fin 2) (Fin 2) R} (hd : IsUnit g.det)
    (hα : IsUnit ((invA g + 2) * (invA g - 2))) {K : Type*} [Field K] (f : R →+* K) :
    (g.map f).det ≠ 0 ∧ (invA (g.map f) + 2) * (invA (g.map f) - 2) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (hd.map f).ne_zero
  · have h := (hα.map f).ne_zero
    rwa [map_mul, map_add, map_sub, map_ofNat, ← invA_map hd] at h

theorem aeval_invA_map {g : Matrix (Fin 2) (Fin 2) R} (hd : IsUnit g.det) {K : Type*}
    [CommRing K] (f : R →+* K) (p : ℤ[X]) :
    aeval (invA (g.map f)) p = f (aeval (invA g) p) := by
  rw [invA_map hd]
  exact aeval_algHom_apply f.toIntAlgHom _ _

/-- **Proposition 2°) (page 29)**, on split `PGL₂`, with the hypothesis « `n` invertible »
that the reading adds (without it the statement is false). For `g ∈ GL₂(R)`, `R` any
commutative ring, with `(A(g) + 2)(A(g) − 2)` a unit and `n ≥ 3`: `gⁿ` is scalar and the image
of `g` in `PGL₂(K)` has order exactly `n` for every ring homomorphism `R → K` to a field, if
and only if `Ψ_n(A(g)) = 0` and `n` is invertible in `R`. -/
@[montpellier "85, 29"]
theorem exactOrder_everywhere_iff {g : Matrix (Fin 2) (Fin 2) R} (hd : IsUnit g.det)
    (hα : IsUnit ((invA g + 2) * (invA g - 2))) {n : ℕ} (hn : 3 ≤ n) :
    (IsScalar (g ^ n) ∧ ∀ (K : Type u) [Field K] (f : R →+* K), ExactOrder (g.map f) n) ↔
      aeval (invA g) (Psi n) = 0 ∧ IsUnit (n : R) := by
  have hmem : n ∈ n.divisors.filter (3 ≤ ·) :=
    Finset.mem_filter.2 ⟨Nat.mem_divisors_self n (by omega), hn⟩
  have hFprod : F ℤ n = Psi n * ∏ d ∈ (n.divisors.filter (3 ≤ ·)).erase n, Psi d := by
    rw [F_eq_prod_Psi (by omega), Finset.mul_prod_erase _ _ hmem]
  constructor
  · rintro ⟨hs, hK⟩
    have hpt : ∀ (m : Ideal R) [m.IsMaximal], ExactOrder (g.map (Ideal.Quotient.mk m)) n :=
      fun m _ => by exact hK (R ⧸ m) (Ideal.Quotient.mk m)
    have hF := (isScalar_pow_iff_F hd hα n).1 hs
    rw [hFprod, map_mul] at hF
    have hQ : IsUnit (aeval (invA g) (∏ d ∈ (n.divisors.filter (3 ≤ ·)).erase n, Psi d)) := by
      rw [isUnit_iff_maximal]
      intro m hm hQm
      have hP := hpt m
      obtain ⟨hdK, hαK⟩ := point_hyps hd hα (Ideal.Quotient.mk m)
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← aeval_invA_map hd, map_prod,
        Finset.prod_eq_zero_iff] at hQm
      obtain ⟨d, hd', hΨd⟩ := hQm
      obtain ⟨hdn, hdmem⟩ := Finset.mem_erase.1 hd'
      obtain ⟨hdiv, hd3⟩ := Finset.mem_filter.1 hdmem
      have hdle : d ≤ n := Nat.divisor_le hdiv
      apply hP.2 d (by omega) (by omega)
      rw [isScalar_pow_iff_F (Ne.isUnit hdK) (Ne.isUnit hαK), F_eq_prod_Psi (by omega),
        map_prod]
      exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Nat.mem_divisors_self d (by omega), hd3⟩)
        hΨd
    refine ⟨hQ.mul_left_eq_zero.1 hF, ?_⟩
    rw [isUnit_iff_maximal]
    intro m hm hnm
    obtain ⟨hdK, hαK⟩ := point_hyps hd hα (Ideal.Quotient.mk m)
    have h := ((exactOrder_iff_of_field hdK hαK hn).1 (hpt m)).2
    apply h
    rw [← map_natCast (Ideal.Quotient.mk m), Ideal.Quotient.eq_zero_iff_mem]
    exact hnm
  · rintro ⟨hΨ, hu⟩
    refine ⟨?_, fun K _ f => ?_⟩
    · rw [isScalar_pow_iff_F hd hα, hFprod, map_mul, hΨ, zero_mul]
    · obtain ⟨hdK, hαK⟩ := point_hyps hd hα f
      refine (exactOrder_iff_of_field hdK hαK hn).2 ⟨?_, ?_⟩
      · rw [aeval_invA_map hd, hΨ, map_zero]
      · rw [← map_natCast f]
        exact (hu.map f).ne_zero

end Ring

end Grothendieck.Folder85Order
