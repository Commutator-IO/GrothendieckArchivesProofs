/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Mathlib
public import Grothendieck.RepresentationTheory.Folder123Kostant
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.01513: coprime factorizations and symplectic apposition

Alderliefste (AI-produced research programme; not checked by a human), hexagon:2612.01513,
version 1 (posted 13 December 2026; the date line of the source reads 10 December 2026),
*Coprime factorizations classify symplectic torus pairs in projective apposition*
(https://hexagonmath.org/2612.01513v1): the numbers of Theorems 1.1, 2.3 and 4.1 and of § 4,
and Proposition 2.2 (the simultaneous normalizer) with the formulas of § 2 that use it, read in
the source posted on Hexagon.

Montpellier folder 123, pp. 21–22: Grothendieck's letter to Kostant of 22 October 1969, which
states that the conjugacy classes of quadruples `(T, B, T', B')` (`T`, `T'` maximal tori in
apposition, `B ⊇ T`, `B' ⊇ T'` Borel subgroups) number `|W|² / (h z φ(h))`; the paper cites
it as « letter of 22 October, scans 22–23 ». The arithmetic of that number is
`Grothendieck.Folder123Kostant` (`number`, with the data `dataA`, …, `dataG2`), reused here.

## The model of Proposition 2.2

`I = ℤ/n`, `U = I^×`, `ζ` a primitive `n`-th root of unity in a field `F` (for `F = ℂ`,
`ζ = exp(2πi/n)` as in the paper). `ex ζ x = ζ^x` for `x ∈ ℤ/n`. The diagonal torus `T₀` is
the torus of the matrices `diagonal t`; the Fourier torus `T₁ = 𝓕 T₀ 𝓕⁻¹`, with
`𝓕 = (ζ^{jr})_{j,r}` (`fmat`), whose columns are the vectors `v_r = Σ_j ζ^{jr} e_j` (`fvec`).
`Q = diagonal (ζ^j)` is `qmat`. The matrix `k_{a,b,d} e_j = ζ^{adj} e_{aj+b}` is
`kmat ζ a b d`, for `a ∈ U`, `b, d ∈ I`. Matrices are in `GL_n`, not `PGL_n`: statements
« modulo scalars » carry the scalar explicitly.

## Main results

Numbers (all `n = 2m`):
* `count m = (2^m m!)² / (2nφ(n))`, the count of Theorem 1.1 and (4) of Theorem 2.3;
  `count_eq_number_dataC`: it is `Folder123Kostant.number (dataC m)`, Grothendieck's
  `|W|²/(hzφ(h))` for type `C_m` (`h = 2m = n`, `z = 2`), for every `m`; `dvd_count`: the
  division is exact for every `m ≥ 1` (`Folder123Kostant.integral_C` checks `3 ≤ m ≤ 8`).
* `per_multiplier`: `m · (2^m m!)² / (n²φ(n)) = count m` (each multiplier `a` has `m` admissible
  pairs `(b, d)`, the action of `K` being free of order `n²φ(n)`); `count_mul_totient`: the marked
  count `(2^m m!)²/(2n)` is `count m · φ(n)`; `normalizer_order`: `n²φ(n)/m = 2nφ(n)`.
* `count_small`, `totals`: `count 2 = 4`, `count 3 = 96`; the totals `8` and `192` of the text
  after Theorem 2.3 (`n = 4`, `6`, two multipliers each).
* `typeA_count`, `typeA_small`: `(n!)²/(n²φ(n))` is `number (dataA (n − 1))`; it is `1` for
  `n = 2` and `2` for `n = 3`.
* `admissible_check_small`, `admissible_check_large` (Theorem 2.3, proof, and Theorem 1.1,
  proof, end of § 3), for `n ∈ {4, 6, 8, 10, 12, 14, 16, 18, 20, 24, 30, 36}`, by an exhaustive
  search checked by the kernel: the triples `(a, b, d)`, `a` a unit, for which `j ↦ aj + b` and
  `j ↦ −a⁻¹j − d` are both fixed-point-free involutions of `ℤ/n`, have exactly the multipliers
  `a ∈ U_±(n)` (listed), `m` pairs `(b, d)` for each, and `bd = m` for all; and
  `ν ↦ (gcd(n, ν−1)/2, gcd(n, ν+1)/2)`, `ν = −a`, is a bijection onto the ordered coprime
  factorizations `uv = m`. `rank_six`: for `m = 6` the multipliers `a = 1, 5, 7, 11` give
  `(u, v) = (1, 6), (3, 2), (2, 3), (6, 1)`.
* `fork_check` (Theorem 4.1, fork involution of `D_r`, `4 ≤ r ≤ 8`): `r² ∣ 2|X(D_r)|` and
  `2|X(D_r)|/r² = |X(B_{r−1})| = 2|W(B_{r−1})|²/(4hφ(h))`; `D5_check`: `2304` for `D₅`.
* `D4_check` (Theorem 4.1 for `D₄`): `|X(D₄)| = 768`, `96` per transposition, `|K| = 48`,
  `4·12²/48 = 12 = |X(G₂)|`, the census `12 + 3·84 + 504 = 768` and the `180` classes modulo all
  automorphisms (by Burnside's lemma and by orbit sizes).
* `E6_check` (Theorem 4.1 for `E₆`): `|K| = 144`, `3·1152²/144 = 27 648 = |X(F₄)|`,
  `|X(E₆)| − 27 648 = 18 634 752`, `|W(E₆)|/|W(F₄)| = 45` coboundaries.

Proposition 2.2 and § 2 (`ζ` primitive in any field):
* `kmat_mulVec_single`, `kmat_mulVec_fvec`: `k e_j = ζ^{adj} e_{aj+b}` and
  `k v_r = ζ^{−b(a⁻¹r+d)} v_{a⁻¹r+d}` (the formula in the proof of Proposition 2.2).
* `kmat_mul`: `k_{a,b,d} k_{a',b',d'} = ζ^{adb'} k_{aa', ab'+b, a⁻¹d'+d}` (the group law
  `K = I² ⋊ U` modulo scalars, `a` acting by `(a, a⁻¹)`); `kmat_one`, `kmat_mul_kmat_inv`,
  `isUnit_det_kmat`.
* `kmat_conj_diagonal`, `kmat_conj_fourier`: `k` normalises both tori,
  `k (diagonal t) k⁻¹ = diagonal (t ∘ (j ↦ a⁻¹(j − b)))` and
  `k (𝓕 diagonal t 𝓕⁻¹) k⁻¹ = 𝓕 diagonal (t ∘ (r ↦ a(r − d))) 𝓕⁻¹`; `isUnit_det_fmat`,
  `fmat_mul_fbar` (`𝓕 𝓕̄ = n`).
* `kmat_conj_qmat`: `k Q k⁻¹ = ζ^{−a⁻¹b} Q^{a⁻¹}`, i.e. `[k][Q][k]⁻¹ = [Q]^{a⁻¹}` (§ 2).
* `kmat_inj`, `kmat_injective`, `card_range_kmat`: `k_{a,b,d} = c · k_{a',b',d'}` forces
  `(a, b, d) = (a', b', d')`, so the `k_{a,b,d}` are `n²φ(n)` pairwise non-proportional matrices.
* `kmat_transpose` (Theorem 2.3, proof, last paragraph): if `a² = 1`, `(a+1)b = 0`,
  `(a−1)d = 0` and `bd = m`, then `k_{a,b,d}` is alternating, `kᵀ = −k`.

## Discrepancies

None found. Every number checked is as the paper states: `count 2 = 4`, `count 3 = 96`, the
totals `8`, `192`, `|K| = 48` and `144`, `12`, `96`, `2304`, `27 648`, `18 634 752`, `768`,
`180`, the census, and `45` coboundaries. The local analysis of Theorem 2.3 (multipliers
`U_±(n)`, `m` pairs per multiplier, `bd = m`) and the distribution of the cyclic orders over the
coprime factorizations hold for every even `n ≤ 36` in the list above. The date line of the
source (10 December 2026) differs from the posting date (13 December 2026).

## Not formalised

The classification itself: Theorem 1.1 (the bijection with coprime factorizations, the
apposition criterion `u = m`), Proposition 2.1 (Fourier normal form), the converse half of
Proposition 2.2 (every element of `N(T₀) ∩ N(T₁)` is a `k_{a,b,d}` up to scalar), the freeness of
the action on flags, Lemma 3.1, Theorem 2.3 for all `n` (only the algebraic consequence
`kmat_transpose` and the cases `n ≤ 36` of its counting are checked), Theorem 4.1 (the maps
`X(H) → X(L)^Γ` and the Weyl-group computations: the numbers are checked, not that they count
these classes), and the `E₆` intersections `|A_t ∩ Δ₀|`, `|B_t ∩ Δ₁|` of the Python certificate.
The general formula `F_n = count m · 2^{ω(u) + [s ≥ 2]}` is checked only through the listed
multipliers.

## References

* Alderliefste, hexagon:2612.01513v1, https://hexagonmath.org/2612.01513v1
* M. Hua, *Kostant's tori in apposition: the Borel subgroups are opposite*, hexagon:2611.01016v2,
  Theorem 10.1 and the table after Proposition 10.2
* A. Grothendieck, letter to Kostant of 22 October 1969, folder 123, pp. 21–22
* `Grothendieck/RepresentationTheory/Folder123Kostant.lean`
-/

@[expose] public section

namespace Grothendieck.Alderliefste2612_01513

open Matrix Grothendieck.Folder123Kostant

/-! ### The class count of Theorem 1.1 and Grothendieck's number for type `C` -/

/-- The paper's count `(2^m m!)² / (2nφ(n))`, `n = 2m` (Theorem 1.1 and (2.4)). -/
def count (m : ℕ) : ℕ := (2 ^ m * m.factorial) ^ 2 / (2 * (2 * m) * Nat.totient (2 * m))

/-- The count of Theorem 1.1 is Grothendieck's `|W|²/(hzφ(h))` for type `C_m`, for every `m`. -/
@[montpellier "123, 21–22"]
theorem count_eq_number_dataC (m : ℕ) : count m = number (dataC m) := by
  simp only [count, number, dataC]
  congr 1
  ring

/-- The denominator `2nφ(n)` divides `(2^m m!)²` for every `m ≥ 1`. -/
theorem dvd_count (m : ℕ) (hm : 1 ≤ m) :
    2 * (2 * m) * Nat.totient (2 * m) ∣ (2 ^ m * m.factorial) ^ 2 := by
  have hsq : (2 ^ m * m.factorial) ^ 2 = 2 ^ (2 * m) * (m.factorial * m.factorial) := by ring
  have hm! : m ∣ m.factorial := Nat.dvd_factorial hm le_rfl
  have hφ : Nat.totient m ∣ m.factorial :=
    Nat.dvd_factorial (Nat.totient_pos.2 hm) (Nat.totient_le m)
  rw [hsq]
  rcases Nat.even_or_odd m with he | ho
  · rw [Nat.totient_two_mul_of_even he]
    have h2 : 2 ≤ m := by obtain ⟨k, rfl⟩ := he; omega
    have h8 : 2 ^ 3 ∣ 2 ^ (2 * m) := pow_dvd_pow 2 (by omega)
    rw [show 2 * (2 * m) * (2 * Nat.totient m) = 2 ^ 3 * (m * Nat.totient m) by ring]
    exact mul_dvd_mul h8 (mul_dvd_mul hm! hφ)
  · rw [Nat.totient_two_mul_of_odd ho]
    have h4 : 2 ^ 2 ∣ 2 ^ (2 * m) := pow_dvd_pow 2 (by omega)
    rw [show 2 * (2 * m) * Nat.totient m = 2 ^ 2 * (m * Nat.totient m) by ring]
    exact mul_dvd_mul h4 (mul_dvd_mul hm! hφ)

/-- The marked count of Theorem 2.3: `(2^m m!)²/(2n) = count m · φ(n)`. -/
@[montpellier "123, 21–22"]
theorem count_mul_totient (m : ℕ) (hm : 1 ≤ m) :
    count m * Nat.totient (2 * m) = (2 ^ m * m.factorial) ^ 2 / (2 * (2 * m)) := by
  obtain ⟨q, hq⟩ := dvd_count m hm
  have hφ : 0 < Nat.totient (2 * m) := Nat.totient_pos.2 (by omega)
  rw [count, hq, Nat.mul_div_cancel_left _ (by positivity), Nat.mul_assoc,
    Nat.mul_div_cancel_left _ (by omega), mul_comm]

/-- Theorem 2.3, proof: `m` admissible pairs `(b, d)` for one multiplier, each giving
`(2^m m!)²` pairs of orderings, divided by the free orbit size `n²φ(n)`, give `count m`. -/
theorem per_multiplier (m : ℕ) (hm : 1 ≤ m) :
    m * (2 ^ m * m.factorial) ^ 2 / ((2 * m) ^ 2 * Nat.totient (2 * m)) = count m := by
  rw [count, show (2 * m) ^ 2 * Nat.totient (2 * m) =
    m * (2 * (2 * m) * Nat.totient (2 * m)) by ring, Nat.mul_div_mul_left _ _ (by omega)]

/-- Theorem 1.1, proof: the stabiliser of a duality in `K` has order `n²φ(n)/m = 2nφ(n)`. -/
theorem normalizer_order (m : ℕ) (hm : 1 ≤ m) :
    (2 * m) ^ 2 * Nat.totient (2 * m) / m = 2 * (2 * m) * Nat.totient (2 * m) := by
  rw [show (2 * m) ^ 2 * Nat.totient (2 * m) = m * (2 * (2 * m) * Nat.totient (2 * m)) by ring,
    Nat.mul_div_cancel_left _ (by omega)]

/-- The counts for `n = 4, 6, 8, 12`. -/
theorem count_small :
    count 2 = 4 ∧ count 3 = 96 ∧ count 4 = 2304 ∧ count 6 = 22118400 := by
  decide

/-- After Theorem 2.3: four classes for each of the two multipliers when `n = 4`, `96` when
`n = 6`, hence the totals `8` and `192` (Hua's table). -/
@[montpellier "123, 21–22"]
theorem totals : count 2 = 4 ∧ 2 * count 2 = 8 ∧ count 3 = 96 ∧ 2 * count 3 = 192 := by
  decide

/-- § 2: the type `A` count `(n!)²/(n²φ(n))` is Grothendieck's number for `A_{n−1}`. -/
@[montpellier "123, 21–22"]
theorem typeA_count (k : ℕ) :
    ((k + 1).factorial) ^ 2 / ((k + 1) ^ 2 * Nat.totient (k + 1)) = number (dataA k) := by
  simp only [number, dataA]
  congr 1
  ring

/-- § 2: one inner class for `n = 2`, two for `n = 3`; with a marked generator, `(n!)²/n²`. -/
theorem typeA_small : number (dataA 1) = 1 ∧ number (dataA 2) = 2 ∧
    (Nat.factorial 3) ^ 2 / 3 ^ 2 = 4 := by
  decide

/-! ### The local analysis of Theorem 2.3 and the cyclic orders of Theorem 1.1, small `n` -/

/-- `f` is a fixed-point-free involution of `{0, …, n − 1}`. -/
def fpfInv (n : ℕ) (f : ℕ → ℕ) : Bool :=
  (List.range n).all fun j => f (f j) == j && f j != j

/-- The triples `(a, b, d)`, `a` a unit mod `n`, with `j ↦ aj + b` and `j ↦ −a⁻¹j − d` both
fixed-point-free involutions (the second through its inverse `j ↦ −a(j + d)`). -/
def admissible (n : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range n).flatMap fun a => (List.range n).flatMap fun b => (List.range n).filterMap
    fun d => if Nat.gcd a n == 1 && fpfInv n (fun j => (a * j + b) % n) &&
      fpfInv n (fun j => a * (2 * n - j - d) % n) then some (a, b, d) else none

/-- The admissible values of `a`. -/
def multipliers (n : ℕ) : List ℕ := ((admissible n).map (·.1)).dedup

/-- The ordered factorizations `uv = m` with `u`, `v` coprime. -/
def coprimeFactorizations (m : ℕ) : List (ℕ × ℕ) :=
  ((List.range (m + 1)).flatMap fun u => (List.range (m + 1)).map fun v => (u, v)).filter
    fun p => p.1 * p.2 == m && Nat.gcd p.1 p.2 == 1

/-- `(D/2, E/2)` for the multiplier `ν = −a`: `D = gcd(n, ν − 1)`, `E = gcd(n, ν + 1)`. -/
def orders (n : ℕ) : List (ℕ × ℕ) :=
  (multipliers n).map fun a =>
    let ν := (n - a) % n
    (Nat.gcd n (ν + n - 1) / 2, Nat.gcd n (ν + 1) / 2)

/-- The multipliers are `us` (the paper's `U_±(n)`), each has `m = n/2` pairs `(b, d)`, all with
`bd = m`, and the orders `(D/2, E/2)` run bijectively through the ordered coprime
factorizations of `m`. -/
def check (n : ℕ) (us : List ℕ) : Bool :=
  multipliers n == us &&
  (admissible n).length == n / 2 * us.length &&
  (admissible n).all (fun x => x.2.1 * x.2.2 % n == n / 2) &&
  us.all (fun a => ((admissible n).filter (·.1 == a)).length == n / 2) &&
  (orders n).Nodup && (orders n).all (fun p => p ∈ coprimeFactorizations (n / 2)) &&
  (orders n).length == (coprimeFactorizations (n / 2)).length

set_option maxRecDepth 100000 in
/-- Theorem 2.3, proof, and the end of the proof of Theorem 1.1, for `4 ≤ n ≤ 20` even:
the admissible multipliers are `U_±(n)` (`±1` at each full prime-power factor), with `m`
pairs `(b, d)` each, `bd = m`, and the cyclic orders distribute over the coprime
factorizations of `m`. -/
@[montpellier "123, 21–22"]
theorem admissible_check_small : check 4 [1, 3] ∧ check 6 [1, 5] ∧ check 8 [1, 7] ∧
    check 10 [1, 9] ∧ check 12 [1, 5, 7, 11] ∧ check 14 [1, 13] ∧ check 16 [1, 15] ∧
    check 18 [1, 17] ∧ check 20 [1, 9, 11, 19] := by
  decide

set_option maxRecDepth 100000 in
/-- The same for `n = 24, 30, 36`, where `U_±(n)` has four elements. -/
@[montpellier "123, 21–22"]
theorem admissible_check_large :
    check 24 [1, 7, 17, 23] ∧ check 30 [1, 11, 19, 29] ∧ check 36 [1, 17, 19, 35] := by
  decide

/-- Rank six (§ 1 and Figure 1): four ordered coprime factorizations of `6`, reached by the
multipliers `a = 1, 5, 7, 11` (`ν = −a`); the cyclic orders `(2u, 2v)` are `(2, 12)`, `(6, 4)`,
`(4, 6)`, `(12, 2)`. -/
@[montpellier "123, 21–22"]
theorem rank_six : coprimeFactorizations 6 = [(1, 6), (2, 3), (3, 2), (6, 1)] ∧
    orders 12 = [(1, 6), (3, 2), (2, 3), (6, 1)] := by
  decide

/-! ### The numbers of Theorem 4.1 -/

/-- The fork involution of `D_r`, `4 ≤ r ≤ 8`: `2|X(D_r)|/r²` is an integer, equal to
`|X(B_{r−1})|` and to `2|W(B_{r−1})|²/|K|`, `|K| = 4hφ(h)`, `h = 2r − 2`. -/
@[montpellier "123, 21–22"]
theorem fork_check : ∀ r ∈ Finset.Icc 4 8, r ^ 2 ∣ 2 * number (dataD r) ∧
    2 * number (dataD r) / r ^ 2 = number (dataB (r - 1)) ∧
    2 * (dataB (r - 1)).1 ^ 2 / ((2 * r - 2) * 4 * Nat.totient (2 * r - 2)) =
      number (dataB (r - 1)) := by
  decide

/-- `D₄`: `768` inner classes, `96` fixed by each transposition, `|K| = 48`, `12 = |X(G₂)|`
fixed by a three-cycle (`4 · 12²/48`), the census `12 + 3 · 84 + 504` and `180` classes modulo
all automorphisms. -/
@[montpellier "123, 21–22"]
theorem D4_check : number (dataD 4) = 768 ∧ 2 * number (dataD 4) / 4 ^ 2 = 96 ∧
    (2 * 4 - 2) * 4 * Nat.totient (2 * 4 - 2) = 48 ∧ 4 * dataG2.1 ^ 2 / 48 = 12 ∧
    number dataG2 = 12 ∧ 12 + 3 * 84 + 504 = 768 ∧ 12 + 84 = 96 ∧
    (768 + 3 * 96 + 2 * 12) / 6 = 180 ∧ 12 + 84 + 504 / 6 = 180 := by
  decide

/-- `D₅`: `2304` fixed classes, `= |X(B₄)|`. -/
@[montpellier "123, 21–22"]
theorem D5_check : 2 * number (dataD 5) / 5 ^ 2 = 2304 ∧ number (dataB 4) = 2304 := by
  decide

/-- `E₆`: `|K| = hzφ(h) = 144`, `3 · 1152²/144 = 27 648 = |X(F₄)|`, the other
`18 634 752` classes, and `|W(E₆)|/|W(F₄)| = 45` coboundaries. -/
@[montpellier "123, 21–22"]
theorem E6_check : dataE6.2.1 * dataE6.2.2 * Nat.totient dataE6.2.1 = 144 ∧
    3 * dataF4.1 ^ 2 / 144 = 27648 ∧ number dataF4 = 27648 ∧
    number dataE6 - 27648 = 18634752 ∧ dataE6.1 / dataF4.1 = 45 ∧
    dataE6.1 % dataF4.1 = 0 := by
  decide

/-! ### Characters of `ℤ/n` -/

section Matrices

variable {F : Type*} [Field F] {n : ℕ} {ζ : F}

/-- `ζ^x` for `x ∈ ℤ/n`. -/
def ex (ζ : F) (x : ZMod n) : F := ζ ^ x.val

theorem pow_mod_of (hζ : IsPrimitiveRoot ζ n) (k : ℕ) : ζ ^ (k % n) = ζ ^ k := by
  conv_rhs => rw [← Nat.mod_add_div k n, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

@[simp] theorem ex_zero : ex ζ (0 : ZMod n) = 1 := by simp [ex]

variable [NeZero n]

theorem ex_add (hζ : IsPrimitiveRoot ζ n) (x y : ZMod n) : ex ζ (x + y) = ex ζ x * ex ζ y := by
  rw [ex, ex, ex, ZMod.val_add, pow_mod_of hζ, pow_add]

theorem ex_ne_zero (hζ : IsPrimitiveRoot ζ n) (x : ZMod n) : ex ζ x ≠ 0 :=
  pow_ne_zero _ (hζ.ne_zero (NeZero.ne n))

theorem ex_inj (hζ : IsPrimitiveRoot ζ n) {x y : ZMod n} (h : ex ζ x = ex ζ y) : x = y :=
  ZMod.val_injective n (hζ.pow_inj (ZMod.val_lt x) (ZMod.val_lt y) h)

omit [NeZero n] in
theorem ex_mul (hζ : IsPrimitiveRoot ζ n) (x y : ZMod n) : ex ζ (x * y) = ex ζ x ^ y.val := by
  rw [ex, ex, ZMod.val_mul, pow_mod_of hζ, pow_mul]

/-- `ζ^m = −1` for `n = 2m`. -/
theorem ex_half (hζ : IsPrimitiveRoot ζ n) {m : ℕ} (hn : n = 2 * m) :
    ex ζ (m : ZMod n) = -1 := by
  have hm : m < n := by have := NeZero.ne n; omega
  rw [ex, ZMod.val_cast_of_lt hm]
  have h1 : ζ ^ m * ζ ^ m = 1 := by rw [← pow_add, ← two_mul, ← hn, hζ.pow_eq_one]
  have h2 : ζ ^ m ≠ 1 := fun h => by
    have := (hζ.pow_eq_one_iff_dvd m).1 h
    have hm0 : 0 < m := by have := NeZero.ne n; omega
    exact absurd (Nat.le_of_dvd hm0 this) (by omega)
  rcases mul_self_eq_one_iff.1 h1 with h | h
  · exact absurd h h2
  · exact h

/-- `Σ_r ζ^{xr}` is `n` if `x = 0` and `0` otherwise. -/
theorem sum_ex_mul (hζ : IsPrimitiveRoot ζ n) (x : ZMod n) :
    ∑ r : ZMod n, ex ζ (x * r) = if x = 0 then (n : F) else 0 := by
  have hsum : ∑ r : ZMod n, ex ζ (x * r) = ∑ i ∈ Finset.range n, ex ζ x ^ i := by
    simp_rw [ex_mul hζ]
    refine Finset.sum_nbij (fun r => r.val) (fun r _ => Finset.mem_range.2 (ZMod.val_lt r))
      (fun r _ s _ h => ZMod.val_injective n h) (fun i hi => ?_) (fun _ _ => rfl)
    exact ⟨(i : ZMod n), Finset.mem_coe.2 (Finset.mem_univ _),
      ZMod.val_cast_of_lt (Finset.mem_range.1 hi)⟩
  rw [hsum]
  split_ifs with hx
  · simp [hx]
  · have h1 : ex ζ x ≠ 1 := fun h => hx (ex_inj hζ (h.trans ex_zero.symm))
    have hn : ex ζ x ^ n = 1 := by
      rw [ex, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [geom_sum_eq h1, hn, sub_self, zero_div]

omit [NeZero n] in
theorem eq_iff_unit (a : (ZMod n)ˣ) (b i j : ZMod n) :
    i = (a : ZMod n) * j + b ↔ j = (↑(a⁻¹) : ZMod n) * (i - b) := by
  constructor
  · rintro rfl; rw [add_sub_cancel_right, ← mul_assoc, Units.inv_mul, one_mul]
  · rintro rfl; rw [← mul_assoc, Units.mul_inv, one_mul, sub_add_cancel]

/-! ### The matrices `k_{a,b,d}` (Proposition 2.2) -/

/-- `k_{a,b,d} e_j = ζ^{adj} e_{aj+b}`, the paper's (3). -/
def kmat (ζ : F) (a : (ZMod n)ˣ) (b d : ZMod n) : Matrix (ZMod n) (ZMod n) F :=
  of fun i j => if i = (a : ZMod n) * j + b then ex ζ ((a : ZMod n) * d * j) else 0

omit [NeZero n] in
@[simp] theorem kmat_apply (a : (ZMod n)ˣ) (b d i j : ZMod n) :
    kmat ζ a b d i j = if i = (a : ZMod n) * j + b then ex ζ ((a : ZMod n) * d * j) else 0 :=
  rfl

/-- The Fourier vector `v_r = Σ_j ζ^{jr} e_j`. -/
def fvec (ζ : F) (r : ZMod n) : ZMod n → F := fun j => ex ζ (j * r)

/-- `k_{a,b,d} e_j = ζ^{adj} e_{aj+b}`. -/
@[montpellier "123, 21–22"]
theorem kmat_mulVec_single (a : (ZMod n)ˣ) (b d j : ZMod n) :
    kmat ζ a b d *ᵥ Pi.single j 1 =
      ex ζ ((a : ZMod n) * d * j) • Pi.single ((a : ZMod n) * j + b) 1 := by
  ext i
  simp [Pi.single_apply]

/-- `k_{a,b,d} v_r = ζ^{−b(a⁻¹r+d)} v_{a⁻¹r+d}` (proof of Proposition 2.2). -/
@[montpellier "123, 21–22"]
theorem kmat_mulVec_fvec (hζ : IsPrimitiveRoot ζ n) (a : (ZMod n)ˣ) (b d r : ZMod n) :
    kmat ζ a b d *ᵥ fvec ζ r =
      ex ζ (-(b * ((↑(a⁻¹) : ZMod n) * r + d))) • fvec ζ ((↑(a⁻¹) : ZMod n) * r + d) := by
  ext i
  simp only [mulVec, dotProduct, kmat_apply, fvec, ite_mul, zero_mul, eq_iff_unit a b i,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.smul_apply, smul_eq_mul]
  rw [← ex_add hζ, ← ex_add hζ]
  congr 1
  linear_combination (d * (i - b)) * (Units.mul_inv a)

/-- The group law: `k_{a,b,d} k_{a',b',d'} = ζ^{adb'} k_{aa', ab'+b, a⁻¹d'+d}`, so that modulo
scalars `K = I² ⋊ U`, with `a` acting by `(a, a⁻¹)` on the two translations. -/
@[montpellier "123, 21–22"]
theorem kmat_mul (hζ : IsPrimitiveRoot ζ n) (a a' : (ZMod n)ˣ) (b d b' d' : ZMod n) :
    kmat ζ a b d * kmat ζ a' b' d' =
      ex ζ ((a : ZMod n) * d * b') •
        kmat ζ (a * a') ((a : ZMod n) * b' + b) ((↑(a⁻¹) : ZMod n) * d' + d) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply, kmat_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.smul_apply, smul_eq_mul, Units.val_mul]
  by_cases h : i = (a : ZMod n) * (a' * j + b') + b
  · rw [ite_eq_left h, ite_eq_left (by rw [h]; ring), ← ex_add hζ, ← ex_add hζ]
    congr 1
    linear_combination (-(a' * d' * j)) * (Units.mul_inv a)
  · have h' : ¬i = (a : ZMod n) * a' * j + (a * b' + b) := by
      rw [show (a : ZMod n) * a' * j + (a * b' + b) = a * (a' * j + b') + b by ring]
      exact h
    rw [ite_eq_right h, ite_eq_right h', zero_mul]

omit [NeZero n] in
theorem kmat_one : kmat ζ (1 : (ZMod n)ˣ) 0 0 = 1 := by
  refine Matrix.ext fun i j => ?_
  simp [Matrix.one_apply]

theorem kmat_mul_kmat_inv (hζ : IsPrimitiveRoot ζ n) (a : (ZMod n)ˣ) (b d : ZMod n) :
    kmat ζ a b d * kmat ζ a⁻¹ (-((↑(a⁻¹) : ZMod n) * b)) (-((a : ZMod n) * d)) =
      ex ζ (-(d * b)) • (1 : Matrix (ZMod n) (ZMod n) F) := by
  rw [kmat_mul hζ, mul_inv_cancel, ← kmat_one (ζ := ζ)]
  congr 2
  · linear_combination (-(d * b)) * (Units.mul_inv a)
  · linear_combination (-b) * (Units.mul_inv a)
  · linear_combination (-d) * (Units.inv_mul a)

theorem isUnit_det_kmat (hζ : IsPrimitiveRoot ζ n) (a : (ZMod n)ˣ) (b d : ZMod n) :
    IsUnit (kmat ζ a b d).det := by
  refine isUnit_det_of_right_inverse (B := (ex ζ (-(d * b)))⁻¹ •
    kmat ζ a⁻¹ (-((↑(a⁻¹) : ZMod n) * b)) (-((a : ZMod n) * d))) ?_
  rw [Matrix.mul_smul, kmat_mul_kmat_inv hζ, smul_smul, inv_mul_cancel₀ (ex_ne_zero hζ _),
    one_smul]

/-! ### `k_{a,b,d}` normalises the diagonal torus and the Fourier torus -/

theorem kmat_mul_diagonal (a : (ZMod n)ˣ) (b d : ZMod n) (t : ZMod n → F) :
    kmat ζ a b d * diagonal t =
      diagonal (fun i => t ((↑(a⁻¹) : ZMod n) * (i - b))) * kmat ζ a b d := by
  refine Matrix.ext fun i j => ?_
  simp only [mul_diagonal, diagonal_mul, kmat_apply, eq_iff_unit a b i]
  split_ifs with h
  · rw [h, mul_comm]
  · simp

/-- `k_{a,b,d}` normalises the diagonal torus `T₀`, acting on its eigenlines by
`j ↦ aj + b`. -/
@[montpellier "123, 21–22"]
theorem kmat_conj_diagonal (hζ : IsPrimitiveRoot ζ n) (a : (ZMod n)ˣ) (b d : ZMod n)
    (t : ZMod n → F) :
    kmat ζ a b d * diagonal t * (kmat ζ a b d)⁻¹ =
      diagonal (fun i => t ((↑(a⁻¹) : ZMod n) * (i - b))) := by
  rw [kmat_mul_diagonal, Matrix.mul_assoc, mul_nonsing_inv _ (isUnit_det_kmat hζ a b d),
    Matrix.mul_one]

/-- `Q e_j = ζ^j e_j`. -/
def qmat (ζ : F) : Matrix (ZMod n) (ZMod n) F := diagonal (ex ζ)

/-- § 2: `k_{a,b,d} Q k_{a,b,d}⁻¹ = ζ^{−a⁻¹b} Q^{a⁻¹}`, i.e. `[k][Q][k]⁻¹ = [Q]^{a⁻¹}`. -/
@[montpellier "123, 21–22"]
theorem kmat_conj_qmat (hζ : IsPrimitiveRoot ζ n) (a : (ZMod n)ˣ) (b d : ZMod n) :
    kmat ζ a b d * qmat ζ * (kmat ζ a b d)⁻¹ =
      ex ζ (-((↑(a⁻¹) : ZMod n) * b)) • qmat ζ ^ (↑(a⁻¹) : ZMod n).val := by
  rw [qmat, kmat_conj_diagonal hζ, diagonal_pow, ← diagonal_smul]
  congr 1
  funext i
  rw [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, ← ex_mul hζ, ← ex_add hζ]
  congr 1
  ring

/-- The Fourier matrix `𝓕 = (ζ^{jr})_{j,r}`, whose columns are the `v_r`. -/
def fmat (ζ : F) : Matrix (ZMod n) (ZMod n) F := of fun j r => ex ζ (j * r)

/-- The conjugate Fourier matrix `(ζ^{−rl})_{r,l}`. -/
def fbar (ζ : F) : Matrix (ZMod n) (ZMod n) F := of fun r l => ex ζ (-(r * l))

/-- The monomial matrix of `k_{a,b,d}` in the basis `v_r`. -/
def pmat (ζ : F) (a : (ZMod n)ˣ) (b d : ZMod n) : Matrix (ZMod n) (ZMod n) F :=
  of fun s r => if s = (↑(a⁻¹) : ZMod n) * r + d then ex ζ (-(b * s)) else 0

theorem kmat_mul_fmat (hζ : IsPrimitiveRoot ζ n) (a : (ZMod n)ˣ) (b d : ZMod n) :
    kmat ζ a b d * fmat ζ = fmat ζ * pmat ζ a b d := by
  refine Matrix.ext fun i r => ?_
  simp only [Matrix.mul_apply, kmat_apply, fmat, pmat, of_apply, ite_mul, zero_mul, mul_ite,
    mul_zero, eq_iff_unit a b i, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← ex_add hζ, ← ex_add hζ]
  congr 1
  linear_combination (d * (i - b)) * (Units.mul_inv a)

theorem pmat_mul_diagonal (a : (ZMod n)ˣ) (b d : ZMod n) (t : ZMod n → F) :
    pmat ζ a b d * diagonal t =
      diagonal (fun s => t ((a : ZMod n) * (s - d))) * pmat ζ a b d := by
  refine Matrix.ext fun s r => ?_
  simp only [mul_diagonal, diagonal_mul, pmat, of_apply]
  split_ifs with h
  · rw [h, mul_comm]
    congr 2
    rw [add_sub_cancel_right, ← mul_assoc, Units.mul_inv, one_mul]
  · simp

theorem fmat_mul_fbar (hζ : IsPrimitiveRoot ζ n) :
    fmat ζ * fbar ζ = (n : F) • (1 : Matrix (ZMod n) (ZMod n) F) := by
  refine Matrix.ext fun j l => ?_
  simp only [Matrix.mul_apply, fmat, fbar, of_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp_rw [← ex_add hζ, show ∀ r : ZMod n, j * r + -(r * l) = (j - l) * r from
    fun r => by ring, sum_ex_mul hζ, sub_eq_zero]

theorem isUnit_det_fmat (hζ : IsPrimitiveRoot ζ n) : IsUnit (fmat (n := n) ζ).det := by
  have := hζ.neZero'
  refine isUnit_det_of_right_inverse (B := (n : F)⁻¹ • fbar (n := n) ζ) ?_
  rw [Matrix.mul_smul, fmat_mul_fbar hζ, smul_smul, inv_mul_cancel₀ (NeZero.ne _), one_smul]

/-- `k_{a,b,d}` normalises the Fourier torus `T₁ = 𝓕 T₀ 𝓕⁻¹`, acting on its eigenlines by
`r ↦ a⁻¹r + d`. -/
@[montpellier "123, 21–22"]
theorem kmat_conj_fourier (hζ : IsPrimitiveRoot ζ n) (a : (ZMod n)ˣ) (b d : ZMod n)
    (t : ZMod n → F) :
    kmat ζ a b d * (fmat ζ * diagonal t * (fmat ζ)⁻¹) * (kmat ζ a b d)⁻¹ =
      fmat ζ * diagonal (fun s => t ((a : ZMod n) * (s - d))) * (fmat ζ)⁻¹ := by
  have hF := isUnit_det_fmat hζ
  have hk : kmat ζ a b d = fmat ζ * pmat ζ a b d * (fmat ζ)⁻¹ := by
    rw [← kmat_mul_fmat hζ, Matrix.mul_assoc, mul_nonsing_inv _ hF, Matrix.mul_one]
  have hk' : kmat ζ a b d * fmat ζ * diagonal t =
      fmat ζ * diagonal (fun s => t ((a : ZMod n) * (s - d))) * pmat ζ a b d := by
    rw [kmat_mul_fmat hζ, Matrix.mul_assoc, pmat_mul_diagonal, ← Matrix.mul_assoc]
  have hP : pmat ζ a b d * (fmat ζ)⁻¹ = (fmat ζ)⁻¹ * kmat ζ a b d := by
    rw [hk, ← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hF, Matrix.one_mul]
  calc kmat ζ a b d * (fmat ζ * diagonal t * (fmat ζ)⁻¹) * (kmat ζ a b d)⁻¹
      = kmat ζ a b d * fmat ζ * diagonal t * (fmat ζ)⁻¹ * (kmat ζ a b d)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = fmat ζ * diagonal (fun s => t ((a : ZMod n) * (s - d))) *
          (pmat ζ a b d * (fmat ζ)⁻¹) * (kmat ζ a b d)⁻¹ := by
        rw [hk']; simp only [Matrix.mul_assoc]
    _ = fmat ζ * diagonal (fun s => t ((a : ZMod n) * (s - d))) * (fmat ζ)⁻¹ *
          (kmat ζ a b d * (kmat ζ a b d)⁻¹) := by
        rw [hP]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [mul_nonsing_inv _ (isUnit_det_kmat hζ a b d), Matrix.mul_one]

/-! ### `n²φ(n)` distinct elements modulo scalars -/

/-- Proposition 2.2, uniqueness of the representative: `k_{a,b,d} = c · k_{a',b',d'}` forces
`(a, b, d) = (a', b', d')`. -/
@[montpellier "123, 21–22"]
theorem kmat_inj (hζ : IsPrimitiveRoot ζ n) {a a' : (ZMod n)ˣ} {b d b' d' : ZMod n} {c : F}
    (h : kmat ζ a b d = c • kmat ζ a' b' d') : a = a' ∧ b = b' ∧ d = d' := by
  have h0 : kmat ζ a b d b 0 = (c • kmat ζ a' b' d') b 0 := by rw [h]
  simp only [kmat_apply, Matrix.smul_apply, smul_eq_mul, mul_zero, zero_add, ite_true,
    ex_zero] at h0
  obtain rfl : b = b' := by
    by_contra hb
    simp [hb] at h0
  obtain rfl : c = 1 := by simpa using h0.symm
  rw [one_smul] at h
  have h1 : kmat ζ a b d ((a : ZMod n) + b) 1 = kmat ζ a' b d' ((a : ZMod n) + b) 1 := by
    rw [h]
  simp only [kmat_apply, mul_one, ite_true] at h1
  have ha : (a : ZMod n) = a' := by
    by_contra ha
    rw [ite_eq_right (fun h' => ha (add_right_cancel h'))] at h1
    exact ex_ne_zero hζ _ h1
  rw [ite_eq_left (by rw [ha])] at h1
  have := ex_inj hζ h1
  rw [ha] at this
  refine ⟨Units.ext ha, rfl, ?_⟩
  simpa using congrArg (fun x => (↑(a'⁻¹) : ZMod n) * x) this

theorem kmat_injective (hζ : IsPrimitiveRoot ζ n) :
    Function.Injective fun x : (ZMod n)ˣ × ZMod n × ZMod n => kmat ζ x.1 x.2.1 x.2.2 := by
  rintro ⟨a, b, d⟩ ⟨a', b', d'⟩ h
  obtain ⟨rfl, rfl, rfl⟩ := kmat_inj hζ (c := 1) (by simpa using h)
  rfl

/-- There are `n²φ(n)` matrices `k_{a,b,d}` (pairwise non-proportional by `kmat_inj`). -/
@[montpellier "123, 21–22"]
theorem card_range_kmat (hζ : IsPrimitiveRoot ζ n) :
    Nat.card (Set.range fun x : (ZMod n)ˣ × ZMod n × ZMod n => kmat ζ x.1 x.2.1 x.2.2) =
      n ^ 2 * n.totient := by
  rw [Nat.card_range_of_injective (kmat_injective hζ), Nat.card_eq_fintype_card,
    Fintype.card_prod, Fintype.card_prod, ZMod.card_units_eq_totient, ZMod.card]
  ring

/-! ### The stabilising matrix is alternating (Theorem 2.3, proof) -/

/-- If `a² = 1`, `(a + 1)b = 0`, `(a − 1)d = 0` and `bd = m`, `n = 2m`, then `k_{a,b,d}` is
alternating: the ratio of the entries of `k` and `kᵀ` at `(f(j), j)` is `ζ^{bd} = ζ^m = −1`. -/
@[montpellier "123, 21–22"]
theorem kmat_transpose (hζ : IsPrimitiveRoot ζ n) {m : ℕ} (hn : n = 2 * m) (a : (ZMod n)ˣ)
    (b d : ZMod n) (ha : (a : ZMod n) * a = 1) (hb : ((a : ZMod n) + 1) * b = 0)
    (hd : ((a : ZMod n) - 1) * d = 0) (hbd : b * d = m) :
    (kmat ζ a b d)ᵀ = -kmat ζ a b d := by
  have hinv : ∀ i j : ZMod n, i = (a : ZMod n) * j + b → j = (a : ZMod n) * i + b := by
    rintro i j rfl
    linear_combination (-j) * ha - hb
  refine Matrix.ext fun i j => ?_
  rw [transpose_apply, Matrix.neg_apply, kmat_apply, kmat_apply]
  by_cases h : i = (a : ZMod n) * j + b
  · rw [ite_eq_left (hinv i j h), ite_eq_left h, h, neg_eq_neg_one_mul, ← ex_half hζ hn, ← hbd,
      ← ex_add hζ]
    congr 1
    linear_combination ((a : ZMod n) * j + b) * hd
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hinv j i h')), neg_zero]

end Matrices

end Grothendieck.Alderliefste2612_01513
