/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.LinearCombination
import Grothendieck.Attr

/-!
# Folder 140-4, pages 31, 209–214: the one-parameter subgroup of a quasi-unipotent element

A homomorphism `T₀ → Π(ℚ)`, `T₀ ≃ ℤ`, that is quasi-unipotent defines by page 209 a homomorphism of
group schemes (43) `𝔾_a ⊗ T₀ → Π_ℚ` which gives it on a subgroup of finite index of `T₀`; if it is
not trivial, it is a monomorphism (44), page 210. We prove this for `GL_n`, in which an affine group
scheme of finite type over `ℚ` can be embedded.

A homomorphism `𝔾_a → GL_n` over `ℚ` is a matrix of polynomials `P` with `P(s + t) = P(s)P(t)` and
`P(0) = 1` for `s`, `t` in every commutative `ℚ`-algebra: `OneParam`.

Page 31 states for a discrete metabelian group `𝒢`, a group scheme `G` over `S` and the schematic
envelope `Env_S(𝒢)`, a projective system of group schemes, that `Hom(Env_S(𝒢), G) → Hom(𝒢, G(S))` is
injective with image the quasi-unipotent homomorphisms. For `𝒢 = ℤ` the system consists of the
group schemes `Z_m`, `m ≥ 1`, sums of `ℤ` and `𝔾_a` amalgamated along `mℤ`, and a homomorphism
from `Z_m` to `G` is a pair of a `g` of `G(S)` and a homomorphism `𝔾_a → G`, commuting with `g`,
with value `g^m` at `1`. The case `𝒢 = ℤ`, `S = Spec ℚ`, `G = GL_n` is `quasiUnipotent_iff` and
`oneParam_unique`; the envelopes themselves are not constructed.

## Main results

* `existsUnique_oneParam`: (43); `injective_of_nontrivial`: (44);
* `quasiUnipotent_iff`, `oneParam_unique`: the theorem of page 31 in the case above;
* `eq_of_mono`: over `ℤ`, page 213: there is at most one `n ≥ 1` for which `t ↦ k(nt)` is defined
  over `ℤ` and is a monomorphism (« cet `n` est alors unique »).

## References

* A. Grothendieck, cote 140-4 (*La Longue Marche à travers la théorie de Galois*), pp. 30, 31,
  209–214, facsimile; `docs/review/folder-140-inventory.md`
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_4OneParameter

open Polynomial

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The value of a matrix of polynomials over `k` at an element of a `k`-algebra. -/
def ev {k : Type*} [CommRing k] (R : Type*) [CommRing R] [Algebra k R] (P : Matrix n n k[X])
    (t : R) : Matrix n n R := P.map (aeval t)

omit [Fintype n] [DecidableEq n] in
lemma ev_apply {k R : Type*} [CommRing k] [CommRing R] [Algebra k R] (P : Matrix n n k[X])
    (t : R) (i j : n) : ev R P t i j = aeval t (P i j) := rfl

variable (n) in
/-- A homomorphism `𝔾_a → GL_n` over `ℚ`: a matrix `P` of polynomials with `P(0) = 1` and
`P(s + t) = P(s)P(t)` in every commutative `ℚ`-algebra. -/
structure OneParam where
  /-- The matrix of polynomials. -/
  P : Matrix n n ℚ[X]
  zero : ev ℚ P 0 = 1
  add : ∀ (R : Type) [CommRing R] [Algebra ℚ R] (s t : R),
    ev R P (s + t) = ev R P s * ev R P t

/-! ## Powers of a unipotent matrix -/

section Unipotent

variable {R : Type*} [CommRing R] {N : Matrix n n R} {d : ℕ}

variable (N d) in
/-- The value of a power series at a matrix `N`, truncated in degree `d`; it is used when
`N ^ d = 0`. -/
def evSeries (f : PowerSeries R) : Matrix n n R := aeval N (PowerSeries.trunc d f)

lemma aeval_trunc (hN : N ^ d = 0) (p : R[X]) :
    aeval N (PowerSeries.trunc d (p : PowerSeries R)) = aeval N p := by
  have h : (X : R[X]) ^ d ∣ p - PowerSeries.trunc d (p : PowerSeries R) := by
    rw [X_pow_dvd_iff]
    intro i hi
    rw [coeff_sub, PowerSeries.coeff_trunc, ite_eq_left hi, Polynomial.coeff_coe, sub_self]
  obtain ⟨q, hq⟩ := h
  have h2 := congrArg (aeval N) hq
  rw [map_sub, map_mul, map_pow, aeval_X, hN, zero_mul, sub_eq_zero] at h2
  exact h2.symm

lemma evSeries_mul (hN : N ^ d = 0) (f g : PowerSeries R) :
    evSeries N d (f * g) = evSeries N d f * evSeries N d g := by
  rw [evSeries, ← PowerSeries.trunc_trunc_mul_trunc, ← Polynomial.coe_mul, aeval_trunc hN, map_mul]
  rfl

variable [BinomialRing R]

variable (N d) in
/-- The matrix `(1 + N)^t`, for `N` nilpotent and `t` in a ring with binomial coefficients. -/
def upow (t : R) : Matrix n n R := evSeries N d (PowerSeries.binomialSeries R t)

lemma upow_add (hN : N ^ d = 0) (s t : R) : upow N d (s + t) = upow N d s * upow N d t := by
  rw [upow, PowerSeries.binomialSeries_add, evSeries_mul hN]
  rfl

lemma upow_eq_sum (t : R) : upow N d t = ∑ i ∈ Finset.range d, Ring.choose t i • N ^ i := by
  have h : PowerSeries.trunc d (PowerSeries.binomialSeries R t) =
      ∑ i ∈ Finset.range d, monomial i (Ring.choose t i) := by
    ext j
    rw [PowerSeries.coeff_trunc, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one,
      finsetSum_coeff]
    simp only [coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range]
  rw [upow, evSeries, h, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [aeval_monomial, Algebra.smul_def]

lemma upow_natCast (hN : N ^ d = 0) (k : ℕ) : upow N d (k : R) = (1 + N) ^ k := by
  have h : (1 + PowerSeries.X : PowerSeries R) ^ k = (((1 + X) ^ k : R[X]) : PowerSeries R) := by
    rw [Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]
  rw [upow, PowerSeries.binomialSeries_nat, h, evSeries, aeval_trunc hN, map_pow, map_add, map_one,
    aeval_X]

lemma upow_zero (hN : N ^ d = 0) : upow N d (0 : R) = 1 := by
  rw [← Nat.cast_zero, upow_natCast hN, pow_zero]

end Unipotent

/-- The binomial coefficients in a `ℚ`-algebra. -/
abbrev binomialRing (R : Type*) [CommRing R] [Algebra ℚ R] : BinomialRing R :=
  let _ : Module ℚ≥0 R := Module.compHom R (algebraMap ℚ≥0 ℚ)
  inferInstance

attribute [local instance] binomialRing

section OfUnipotent

variable (N : Matrix n n ℚ) (d : ℕ)

lemma ev_upow (R : Type*) [CommRing R] [Algebra ℚ R] (t : R) :
    ev R (upow (N.map (algebraMap ℚ ℚ[X])) d X) t = upow (N.map (algebraMap ℚ R)) d t := by
  let φ : ℚ[X] →+* R := (aeval t : ℚ[X] →ₐ[ℚ] R)
  have hφ : φ.mapMatrix (N.map (algebraMap ℚ ℚ[X])) = N.map (algebraMap ℚ R) := by
    ext a b
    exact (aeval t : ℚ[X] →ₐ[ℚ] R).commutes (N a b)
  have hX : φ X = t := aeval_X t
  change φ.mapMatrix _ = _
  rw [upow_eq_sum, upow_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : φ.mapMatrix (Ring.choose (X : ℚ[X]) i • N.map (algebraMap ℚ ℚ[X]) ^ i) =
      φ (Ring.choose X i) • φ.mapMatrix (N.map (algebraMap ℚ ℚ[X]) ^ i) := by
    ext a b
    exact map_mul φ _ _
  rw [h1, map_pow, hφ, Ring.map_choose, hX]

variable {N d}

lemma map_pow_eq_zero (hN : N ^ d = 0) (R : Type*) [CommRing R] [Algebra ℚ R] :
    N.map (algebraMap ℚ R) ^ d = 0 := by
  have h := map_pow (algebraMap ℚ R).mapMatrix N d
  rw [hN, map_zero] at h
  exact h.symm

/-- The homomorphism `t ↦ g^t` from `𝔾_a` to `GL_n` over `ℚ`, for `g = 1 + N` unipotent. -/
def ofUnipotent (hN : N ^ d = 0) : OneParam n where
  P := upow (N.map (algebraMap ℚ ℚ[X])) d X
  zero := by rw [ev_upow, upow_zero (map_pow_eq_zero hN ℚ)]
  add R _ _ s t := by rw [ev_upow, ev_upow, ev_upow, upow_add (map_pow_eq_zero hN R)]

lemma ofUnipotent_one (hN : N ^ d = 0) : ev ℚ (ofUnipotent hN).P 1 = 1 + N := by
  have h := upow_natCast (map_pow_eq_zero hN ℚ) 1
  rw [Nat.cast_one, pow_one] at h
  exact (ev_upow N d ℚ 1).trans h

lemma ofUnipotent_commute (hN : N ^ d = 0) {g : Matrix n n ℚ} (hg : Commute g N) (R : Type*)
    [CommRing R] [Algebra ℚ R] (t : R) :
    Commute (g.map (algebraMap ℚ R)) (ev R (ofUnipotent hN).P t) := by
  have h : ev R (ofUnipotent hN).P t = _ := ev_upow N d R t
  rw [h, upow_eq_sum]
  refine Commute.sum_right _ _ _ fun i _ => Commute.smul_right (Commute.pow_right ?_ _) _
  exact hg.map (algebraMap ℚ R).mapMatrix

end OfUnipotent

/-! ## The coefficients of a homomorphism from `𝔾_a` -/

namespace OneParam

lemma ext' {k k' : OneParam n} (h : k.P = k'.P) : k = k' := by
  cases k
  cases k'
  cases h
  rfl

variable (k : OneParam n)

/-- The matrix of the coefficients of degree `i`. -/
def co (i : ℕ) : Matrix n n ℚ := k.P.map fun p => p.coeff i

lemma exists_bound : ∃ D : ℕ, ∀ a b, (k.P a b).natDegree < D := by
  refine ⟨(Finset.univ.sup fun a => Finset.univ.sup fun b => (k.P a b).natDegree) + 1,
    fun a b => Nat.lt_succ_of_le ?_⟩
  exact (Finset.le_sup (f := fun b => (k.P a b).natDegree) (Finset.mem_univ b)).trans
    (Finset.le_sup (f := fun a => Finset.univ.sup fun b => (k.P a b).natDegree)
      (Finset.mem_univ a))

variable {k} {D : ℕ}

lemma co_eq_zero (hD : ∀ a b, (k.P a b).natDegree < D) {i : ℕ} (hi : D ≤ i) : k.co i = 0 := by
  ext a b
  exact coeff_eq_zero_of_natDegree_lt ((hD a b).trans_le hi)

/-- The coefficients of `P(X + t) = P(X)P(t)`. -/
lemma co_mul (hD : ∀ a b, (k.P a b).natDegree < D) (R : Type) [CommRing R] [Algebra ℚ R] (t : R)
    (i : ℕ) (a b : n) : ((k.co i).map (algebraMap ℚ R) * ev R k.P t) a b =
      ∑ e ∈ Finset.range D, algebraMap ℚ R (k.co e a b) * (t ^ (e - i) * (e.choose i : R)) := by
  have h := congrArg (fun q => q.coeff i) (congrFun (congrFun (k.add R[X] X (C t)) a) b)
  have h1 : ∀ c, ev R[X] k.P (C t) c b = C (ev R k.P t c b) := fun c => by
    rw [ev_apply, ev_apply]
    exact (hom_eval₂ (k.P c b) (algebraMap ℚ R) (C : R →+* R[X]) t).symm
  have h2 : ∀ c, ev R[X] k.P X a c = (k.P a c).map (algebraMap ℚ R) := fun c => rfl
  simp only [Matrix.mul_apply, h1, h2, finsetSum_coeff, coeff_mul_C, coeff_map] at h
  rw [Matrix.mul_apply]
  refine Eq.trans h.symm ?_
  rw [ev_apply, aeval_eq_sum_range' (hD a b), finsetSum_coeff]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [AddMonoidAlgebra.coeff_smul_apply, coeff_X_add_C_pow, Algebra.smul_def]
  rfl

lemma co_zero : k.co 0 = 1 := by
  rw [← k.zero]
  ext a b
  exact coeff_zero_eq_aeval_zero _

/-- The value at `1` of a homomorphism from `𝔾_a` is unipotent. -/
lemma isNilpotent_one (k : OneParam n) : IsNilpotent (ev ℚ k.P 1 - 1) := by
  obtain ⟨D, hD⟩ := k.exists_bound
  set h := ev ℚ k.P 1 with hh
  have step : ∀ i, k.co i * h = ∑ e ∈ Finset.range D, (e.choose i : ℚ) • k.co e := fun i => by
    ext a b
    have h1 := co_mul hD ℚ 1 i a b
    rw [Matrix.sum_apply]
    refine Eq.trans h1 (Finset.sum_congr rfl fun e _ => ?_)
    rw [one_pow, one_mul, mul_comm]
    rfl
  have key : ∀ m i, D ≤ i + m → k.co i * (h - 1) ^ m = 0 := by
    intro m
    induction m with
    | zero => exact fun i hi => by rw [co_eq_zero hD (by omega), zero_mul]
    | succ m ih =>
      intro i hi
      by_cases hiD : i < D
      · have h1 : k.co i * h * (h - 1) ^ m = k.co i * (h - 1) ^ m := by
          rw [step, Finset.sum_mul, Finset.sum_eq_single_of_mem i (Finset.mem_range.2 hiD)]
          · rw [Nat.choose_self, Nat.cast_one, one_smul]
          · intro e _ hei
            rcases lt_or_gt_of_ne hei with hlt | hlt
            · rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_smul, zero_mul]
            · rw [smul_mul_assoc, ih e (by omega), smul_zero]
        rw [pow_succ', ← mul_assoc, mul_sub, mul_one, sub_mul, h1, sub_self]
      · rw [co_eq_zero hD (not_lt.1 hiD), zero_mul]
  have h0 := key D 0 (by omega)
  rw [co_zero, one_mul] at h0
  exact ⟨D, h0⟩

/-- Page 210, (44): a homomorphism `𝔾_a → GL_n` over `ℚ` that is not trivial is a monomorphism:
for every commutative `ℚ`-algebra `R`, the homomorphism `R → GL_n(R)` is injective. -/
@[montpellier "140-4, 210"]
theorem injective_of_nontrivial (k : OneParam n) (hk : ∃ t : ℚ, ev ℚ k.P t ≠ 1) (R : Type)
    [CommRing R] [Algebra ℚ R] : Function.Injective (ev R k.P) := by
  obtain ⟨D, hD⟩ := k.exists_bound
  -- the last coefficient which is not zero has degree at least 1
  have h1 : ∃ e, 1 ≤ e ∧ k.co e ≠ 0 := by
    by_contra! h
    obtain ⟨t, ht⟩ := hk
    refine ht (Matrix.ext fun a b => ?_)
    have h2 := co_mul hD ℚ t 0 a b
    rw [co_zero, Matrix.map_one _ (map_zero _) (map_one _), one_mul] at h2
    rw [h2, ← k.co_zero]
    have hD0 : 0 < D := (Nat.zero_le _).trans_lt (hD a b)
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hD0)]
    · rw [Nat.sub_zero, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_one]
      rfl
    · intro e _ he
      rw [h e (Nat.one_le_iff_ne_zero.2 he), Matrix.zero_apply, map_zero, zero_mul]
  obtain ⟨r, hr1, hr, hmax⟩ : ∃ r, 1 ≤ r ∧ k.co r ≠ 0 ∧ ∀ e, r < e → k.co e = 0 := by
    classical
    obtain ⟨e, he1, he⟩ := h1
    have heD : e ≤ D := by
      by_contra h
      exact he (co_eq_zero hD (by omega))
    refine ⟨Nat.findGreatest (fun e => k.co e ≠ 0) D,
      he1.trans (Nat.le_findGreatest heD he),
      Nat.findGreatest_spec (P := fun e => k.co e ≠ 0) heD he,
      fun e' h => ?_⟩
    by_cases h' : e' ≤ D
    · exact not_not.1 (Nat.findGreatest_is_greatest h h')
    · exact co_eq_zero hD (by omega)
  have hrD : r < D := by
    by_contra h
    exact hr (co_eq_zero hD (not_lt.1 h))
  obtain ⟨a, b, hab⟩ : ∃ a b, k.co r a b ≠ 0 := by
    by_contra! h
    exact hr (Matrix.ext h)
  have ker : ∀ t : R, ev R k.P t = 1 → t = 0 := by
    intro t ht
    have h2 := co_mul hD R t (r - 1) a b
    rw [ht, mul_one, Finset.sum_eq_add (r - 1) r (by omega)] at h2
    · rw [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_one,
        show r - (r - 1) = 1 by omega, pow_one, Matrix.map_apply] at h2
      have h3 : algebraMap ℚ R (k.co r a b * (r.choose (r - 1) : ℚ)) * t = 0 := by
        rw [map_mul, map_natCast]
        linear_combination -h2
      have hc : k.co r a b * (r.choose (r - 1) : ℚ) ≠ 0 :=
        mul_ne_zero hab (Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne')
      exact ((IsUnit.mk0 _ hc).map (algebraMap ℚ R)).mul_right_eq_zero.1 h3
    · intro e _ he
      rcases lt_or_gt_of_ne he.2 with h | h
      · rw [Nat.choose_eq_zero_of_lt (show e < r - 1 by omega), Nat.cast_zero, mul_zero, mul_zero]
      · rw [hmax e h, Matrix.zero_apply, map_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_range.2 (by omega)) h
    · exact fun h => absurd (Finset.mem_range.2 hrD) h
  have hzero : ev R k.P 0 = 1 := by
    have h2 := congrArg (algebraMap ℚ R).mapMatrix k.zero
    rw [map_one] at h2
    refine Eq.trans (Matrix.ext fun i j => ?_) h2
    have h3 := hom_eval₂ (k.P i j) (algebraMap ℚ ℚ) (algebraMap ℚ R) 0
    rw [map_zero] at h3
    exact h3.symm
  intro s t hst
  have h4 : ev R k.P (s + -t) = 1 := by
    rw [k.add, hst, ← k.add, add_neg_cancel, hzero]
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact ker _ h4)

/-- The homomorphism `ℚ → GL_n(ℚ)` defined by a homomorphism `𝔾_a → GL_n`. -/
def points (k : OneParam n) : Multiplicative ℚ →* GL n ℚ := MonoidHom.toHomUnits
  { toFun := fun t => ev ℚ k.P t.toAdd
    map_one' := k.zero
    map_mul' := fun s t => k.add ℚ s.toAdd t.toAdd }

lemma points_val (k : OneParam n) (t : ℚ) : (k.points (.ofAdd t)).val = ev ℚ k.P t := rfl

lemma points_int (k : OneParam n) (t : ℚ) (j : ℤ) :
    k.points (.ofAdd (t * j)) = k.points (.ofAdd t) ^ j := by
  rw [← map_zpow, ← ofAdd_zsmul, zsmul_eq_mul, mul_comm]

/-- Two homomorphisms `𝔾_a → GL_n` that agree at a rational number `c ≠ 0` are equal. -/
lemma eq_of_points {k k' : OneParam n} {c : ℚ} (hc : c ≠ 0)
    (h : k.points (.ofAdd c) = k'.points (.ofAdd c)) : k = k' := by
  refine ext' (Matrix.ext fun a b => ?_)
  refine eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
    (f := fun j : ℤ => c * (j : ℚ)) (fun i j hij => ?_) fun j => ?_)
  · exact Int.cast_injective (mul_left_cancel₀ hc hij)
  · have h1 : k.points (.ofAdd (c * j)) = k'.points (.ofAdd (c * j)) := by
      rw [points_int, points_int, h]
    have h2 := congrArg (fun u : GL n ℚ => u.val a b) h1
    simp only [points_val, ev_apply, coe_aeval_eq_eval] at h2
    exact h2

/-- The homomorphism `t ↦ k(ct)`. -/
def rescale (k : OneParam n) (c : ℚ) : OneParam n :=
  have key : ∀ (R : Type) [CommRing R] [Algebra ℚ R] (t : R),
      ev R (k.P.map fun p => p.comp (C c * X)) t = ev R k.P (algebraMap ℚ R c * t) := by
    intro R _ _ t
    ext a b
    rw [ev_apply, Matrix.map_apply, aeval_comp, map_mul, aeval_C, aeval_X]
    rfl
  { P := k.P.map fun p => p.comp (C c * X)
    zero := by rw [key, mul_zero, k.zero]
    add := fun R _ _ s t => by rw [key, key, key, mul_add, k.add] }

lemma points_rescale (k : OneParam n) (c t : ℚ) :
    (k.rescale c).points (.ofAdd t) = k.points (.ofAdd (c * t)) := by
  ext a b
  change aeval t ((k.P a b).comp (C c * X)) = aeval (c * t) (k.P a b)
  rw [aeval_comp, map_mul, aeval_C, aeval_X]
  rfl

end OneParam

/-! ## The theorems -/

/-- The powers of a matrix `g` of `GL_n(ℚ)` such that `g^m` is unipotent. -/
lemma exists_oneParam {g : GL n ℚ} (hg : IsNilpotent (g.val - 1)) :
    ∃ k : OneParam n, k.points (.ofAdd 1) = g ∧ ∀ (h : Matrix n n ℚ), Commute h g.val →
      ∀ (R : Type) [CommRing R] [Algebra ℚ R] (t : R),
        Commute (h.map (algebraMap ℚ R)) (ev R k.P t) := by
  obtain ⟨d, hd⟩ := hg
  refine ⟨ofUnipotent hd, Units.ext ?_, fun h hh R _ _ t => ofUnipotent_commute hd ?_ R t⟩
  · rw [OneParam.points_val, ofUnipotent_one, add_sub_cancel]
  · exact hh.sub_right (Commute.one_right _)

/-- Page 209, (42) and (43): a quasi-unipotent homomorphism `ℤ → GL_n(ℚ)`, `j ↦ g^j`, defines a
homomorphism of group schemes `k : 𝔾_a → GL_n` over `ℚ`, which gives it on a subgroup of finite
index `mℤ`, `m ≥ 1`; it is unique. -/
@[montpellier "140-4, 209"]
theorem existsUnique_oneParam (g : GL n ℚ) (hg : ∃ m : ℕ, 0 < m ∧ IsNilpotent ((g ^ m).val - 1)) :
    ∃! k : OneParam n, ∃ m : ℕ, 0 < m ∧ ∀ j : ℤ, k.points (.ofAdd (m * j)) = g ^ (m * j) := by
  obtain ⟨m, hm, h⟩ := hg
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  obtain ⟨k, hk, -⟩ := exists_oneParam h
  refine ⟨k.rescale (m : ℚ)⁻¹, ⟨m, hm, fun j => ?_⟩, ?_⟩
  · rw [OneParam.points_rescale, inv_mul_cancel_left₀ hm', ← one_mul (j : ℚ),
      OneParam.points_int, hk, zpow_mul, zpow_natCast]
  · rintro k' ⟨m', hm0, h'⟩
    have hm0' : (m' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
    refine OneParam.eq_of_points (mul_ne_zero hm' hm0') ?_
    have h1 := h' m
    rw [Int.cast_natCast, mul_comm (m' : ℚ)] at h1
    have h2 := k.points_int 1 m'
    rw [one_mul, Int.cast_natCast, hk, zpow_natCast, ← pow_mul] at h2
    rw [h1, OneParam.points_rescale, inv_mul_cancel_left₀ hm', h2, ← zpow_natCast g (m * m')]
    congr 1
    push_cast
    ring

/-- Page 31, Théorème, in the case `𝒢 = ℤ`, `S = Spec ℚ`, `G = GL_n`: the homomorphism `j ↦ g^j` is
quasi-unipotent if and only if it comes from a homomorphism of one of the group schemes `Z_m` of the
envelope of `ℤ`, that is from a homomorphism `k : 𝔾_a → GL_n` which commutes with `g` and has the
value `g^m` at `1`. -/
@[montpellier "140-4, 31"]
theorem quasiUnipotent_iff (g : GL n ℚ) : (∃ m : ℕ, 0 < m ∧ IsNilpotent ((g ^ m).val - 1)) ↔
    ∃ m : ℕ, 0 < m ∧ ∃ k : OneParam n, k.points (.ofAdd 1) = g ^ m ∧
      ∀ (R : Type) [CommRing R] [Algebra ℚ R] (t : R),
        Commute (g.val.map (algebraMap ℚ R)) (ev R k.P t) := by
  constructor
  · rintro ⟨m, hm, h⟩
    obtain ⟨k, hk, hc⟩ := exists_oneParam h
    refine ⟨m, hm, k, hk, hc _ ?_⟩
    rw [Units.val_pow_eq_pow_val]
    exact (Commute.refl _).pow_right m
  · rintro ⟨m, hm, k, hk, -⟩
    refine ⟨m, hm, ?_⟩
    rw [← hk, OneParam.points_val]
    exact k.isNilpotent_one

/-- Page 31, Théorème, the injectivity in the same case: the homomorphism from `Z_m` is determined
by `g`. -/
@[montpellier "140-4, 31"]
theorem oneParam_unique {k k' : OneParam n} (h : k.points (.ofAdd 1) = k'.points (.ofAdd 1)) :
    k = k' := OneParam.eq_of_points one_ne_zero h

/-! ## Over `ℤ` -/

omit [Fintype n] [DecidableEq n] in
lemma eq_one_of_mono {Q Q' : Matrix n n ℤ[X]} {a b : ℕ} (hab : a.Coprime b)
    (h : ∀ i j, (Q i j).comp (C (b : ℤ) * X) = (Q' i j).comp (C (a : ℤ) * X))
    (hQ : ∀ (R : Type) [CommRing R], Function.Injective (ev (k := ℤ) R Q)) : a = 1 := by
  by_contra ha
  obtain ⟨p, hp, hpa⟩ := Nat.exists_prime_and_dvd ha
  have : Fact p.Prime := ⟨hp⟩
  have h1 : ∀ t : ZMod p, ev (ZMod p) Q (b * t) = ev (ZMod p) Q' (a * t) := fun t => by
    ext i j
    have h2 := congrArg (aeval t) (h i j)
    rw [aeval_comp, aeval_comp, map_mul, map_mul, aeval_X, aeval_C, aeval_C, map_natCast,
      map_natCast] at h2
    exact h2
  have h0 : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hpa
  have h3 := hQ (ZMod p) ((h1 1).trans ((by rw [h0, zero_mul, zero_mul] :
    ev (ZMod p) Q' (a * 1) = ev (ZMod p) Q' (a * 0)).trans (h1 0).symm))
  rw [mul_one, mul_zero, ZMod.natCast_eq_zero_iff] at h3
  exact hp.one_lt.ne' (Nat.dvd_one.1 (hab ▸ Nat.dvd_gcd hpa h3))

omit [Fintype n] [DecidableEq n] in
lemma comp_eq (p : ℚ[X]) {q q' : ℤ[X]} {a b a' b' : ℕ} (hab : a * b' = b * a')
    (hq : q.map (Int.castRingHom ℚ) = p.comp (C (a : ℚ) * X))
    (hq' : q'.map (Int.castRingHom ℚ) = p.comp (C (b : ℚ) * X)) :
    q.comp (C (b' : ℤ) * X) = q'.comp (C (a' : ℤ) * X) := by
  apply map_injective (Int.castRingHom ℚ) Int.cast_injective
  have h : ((a : ℚ) * b' : ℚ) = b * a' := by exact_mod_cast hab
  rw [Polynomial.map_comp, Polynomial.map_comp, hq, hq', comp_assoc, comp_assoc]
  congr 1
  have hC : ∀ c : ℕ, (C (c : ℤ)).map (Int.castRingHom ℚ) = C (c : ℚ) := fun c => by
    rw [map_C, eq_intCast, Int.cast_natCast]
  simp only [Polynomial.map_mul, hC, Polynomial.map_X, mul_comp, C_comp, X_comp]
  rw [← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, h]

/-- Page 213, margin to (53): for a homomorphism `k : 𝔾_a → GL_n` over `ℚ`, there is at most one
integer `a ≥ 1` such that `t ↦ k(at)` is defined over `ℤ`, by a matrix `Q` of polynomials with
integral coefficients, and is a monomorphism over `ℤ`: `t ↦ Q(t)` is injective on `R` for every
commutative ring `R`. In particular, as the page says, if this holds for `a`, it does not for the
other multiples of `a`. -/
@[montpellier "140-4, 213"]
theorem eq_of_mono (k : OneParam n) {a b : ℕ} (ha : 0 < a) {Q Q' : Matrix n n ℤ[X]}
    (hQ : ∀ i j, (Q i j).map (Int.castRingHom ℚ) = (k.P i j).comp (C (a : ℚ) * X))
    (hQ' : ∀ i j, (Q' i j).map (Int.castRingHom ℚ) = (k.P i j).comp (C (b : ℚ) * X))
    (hm : ∀ (R : Type) [CommRing R], Function.Injective (ev (k := ℤ) R Q))
    (hm' : ∀ (R : Type) [CommRing R], Function.Injective (ev (k := ℤ) R Q')) : a = b := by
  obtain ⟨d, a', b', hd, hc, rfl, rfl⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b ha)
  have e1 : a' * d * b' = b' * d * a' := by ring
  rw [eq_one_of_mono hc (fun i j => comp_eq _ e1 (hQ i j) (hQ' i j)) hm,
    eq_one_of_mono hc.symm (fun i j => (comp_eq _ e1 (hQ i j) (hQ' i j)).symm) hm']

end Grothendieck.Folder140_4OneParameter
