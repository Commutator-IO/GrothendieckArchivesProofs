/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.00023: the elementary divisors of the two Lubin–Tate lattices

Alderliefste (AI-produced research programme; not checked by a human), hexagon:2612.00023,
version 1 (posted 1 December 2026; the date line of the source reads 30 November 2026,
https://hexagonmath.org/abs/2612.00023v1), *Grothendieck's two Lubin–Tate lattices and their
elementary divisors*: the arithmetic part of Theorems A–C, Corollaries 1.1–1.2 (the paper's
`cor-lt-counterexample`, `cor-lt-sharp-containments`), Lemmas 7.1, 7.2, 8.3, 10.1, 10.2,
Propositions 8.2, 8.4 and Examples 8.5, 9.1, 9.2, read in the TeX source posted on Hexagon.

Montpellier folder 8 (« Notes de cohomologie cristalline »), pages 33–49 of the edition
(`transcripts/8/batch-02.fr.tex`, `batch-03.fr.tex`, « Détermination du module de Dieudonné
filtré du groupe de Barsotti-Tate »). On page 47 Grothendieck identifies the tangent module
`t_G` of the Lubin–Tate lift with `Ω^∨` (under divided powers on `πA`), and over `K` without
them; on page 49 he writes `t_G = π^{-α} Ω^∨` and asks whether the two lattices `D*(G)` and
`M = Ω ⊗ W` of the same `K`-vector space coincide, which would force `α = 0`. The paper answers:
`α = 0` always (Theorem A), and the lattices coincide iff `e ≤ p` (Theorem B), with explicit
elementary divisors (Theorem C).

## Setting and the formula

Let `p` be a prime, `K/ℚ_p` of ramification `e` and residue degree `f`, `π` a uniformizer. For
`i ∈ {1, …, f}` and `j ≥ 1` the paper puts `b_{i,j} = p^{i+(j-1)f}`, `S_{i,j} = Σ_{h ≤ j} b_{i,h}`
and `d_{i,j} = max{0, e − S_{i,j−1} − j b_{i,j}}`; Theorem C says that on the `i`-th unramified
factor the relative elementary exponents of the de Rham and constant lattices are the pairs
`±d_{i,j}` (`d_{i,j} > 0`) completed by zeros to `e` exponents. Here everything is indexed from
`0` in `j`: `bLT p f i k = p ^ (i + k f) = b_{i,k+1}`, `lamLT p f i k = S_{i,k} + (k+1) b_{i,k+1}`,
`dLT p f e i k = e - lamLT p f i k` (truncated subtraction, i.e. `max{0, ·}`), and
`factorExps p f e i`, `fullExps p f e` are the multisets of Theorem C.

## Main results

* `card_factorExps`, `card_fullExps`: the pairs fit, each factor has exactly `e` exponents
  (`2 · #pairs ≤ e`, from `lamLT ≥ 2(k+1)`), the whole comparison `e f`.
* `map_neg_factorExps`, `map_neg_fullExps`: the exponents occur in opposite pairs.
* `natAbs_le_of_mem_fullExps`, `sub_mem_fullExps`, `neg_sub_mem_fullExps`: the largest
  magnitude in either direction is `δ = max{0, e − p}`, attained on the factor `i = 1`.
* `fullExps_eq_zero_iff` (Theorem B, arithmetic form): all exponents vanish iff `e ≤ p`;
  `fullExps_ne_zero_of_eq_succ` (Corollary 1.1): `e = p + 1` is the first failure.
* `isLeast_containment`, `isLeast_containment'`, `delta_le` (Corollary 1.2): the least `a` with
  `π^a M_dR ⊆ M_const`, resp. `π^a M_const ⊆ M_dR`, read off the exponents, is `δ`, and `δ ≤ e`.
* `fullExps_two_one_eleven`, `fullExps_two_one_thirtyone`, `dLT_two_one_one_two_pos_iff`
  (Example 8.5): `p = 2`, `f = 1`, `e = 11` gives `−9, −1, 0⁷, 1, 9`; at `e = 31` a third pair
  `±1` appears (with `±29, ±21`), and not before.
* The combinatorics of the matrix proofs, for all parameters: `psum_le_sum_psum`,
  `psum_lt_sum_psum` (strict convexity of partial sums of a strictly increasing sequence: a
  family of `j` indices with sum `≥ j²` has `Σ S_{m_s} ≥ j S_j`, strictly unless all are `j`),
  `sq_le_sum_toeplitz_index` (Lemma 8.3: the indices of a `j`-minor of the Toeplitz matrices
  `P`, `H` sum to at least `j²`), `toeplitz_minor_bound`, `toeplitz_corner_lt` (every term of
  a `j`-minor has valuation `≥ j S_j`, the corner diagonal alone attains it),
  `sq_le_sum_bezout_index`, `bezout_minor_bound` (the same for the Bézout matrix of Lemma 10.2),
  `sum_orderEmb_le`/`sum_eq_iff` (the unique least term `c_1 ⋯ c_j` of `s_j`, `v(s_j) = S_j`),
  `lam_eq_det_diff` (`j S_j − (j−1) S_{j−1} = S_{j−1} + j b_j`), `lam_strictMono`.
* Valuation bookkeeping of the convergence and threshold proofs: `multiplicity_factorial_pow_mul`
  (Legendre for `(p^n m)!`, all `n, m`), `tendsto_multiplicity_factorial_pow_mul_sub` (the
  exponent `v_p((p^n m)!) − m` of Lemma 5.1 tends to `∞` for `n ≥ 1`, including `p = 2`),
  `coeff_bound` (the noncancelling-coefficient estimates (6.10) and (7.4): `β − e < s − e⌈r/e⌉`
  when `r ≥ 2`, `s ≥ β r`, `β ≥ 2`), `lead_term_unique` (Lemma 7.2: among the subsets `I` of
  `{n ≥ 1}` only `I = {1}` reaches valuation `p − e`), `eq_one_of_pow_eq` (Lemma 7.1: `p^n = e ≤ p`
  forces `n = 1`), `pair_exponent` (Lemma 10.1 with `t = e`: `e − min{e, λ} = max{0, e − λ}`).
* Theorem A, arithmetic part: `one_le_tangent_exponent` (every factor `1 − π^{q^m − 1}` of
  `μ(N)` has positive exponent, also for `p = 2`, `f = 1`), `one_le_delta_exponent`,
  `isUnit_prod_one_sub` (a finite product of such factors in a local ring is a unit).
* § 9 (pure equations `b^e = p`): `pure_quotient` (`b^N / a = b^{N−e} a^{e−1}` when `a^e = b^e`),
  `pure_exponents_two_two`, `pure_exponents_two_three` (Examples 9.1, 9.2), `pure_tail_exponent`
  (for `e = p + 1` only the first factor is nonintegral), `tangent_example_three`.

## Not formalised

Everything crystalline is an input and is not formalised: Breuil windows, Lau's all-prime
classification of `p`-divisible groups by windows and the evaluation of their crystals
(Remark 6.3, Corollary 6.7, Propositions 7.1 and 7.5 of Lau 2014), Dieudonné theory over a
perfect field and its dualities, the Lubin–Tate recognition criterion, the divided-power envelope
`S`, the convergent comparison product `C(u)` and its uniqueness (Lemma 5.1, Proposition 5.2).
Nor is the passage from minors to elementary divisors over a discrete valuation ring (Smith
normal form, determinantal divisors, truncation modulo `p`), Macdonald's skew Jacobi–Trudi
identity, the direct-summand normal form of Lemma 10.1, or the identity `𝓑(P,Q) = Q(C) 𝓑(P,1)`.
What is proved is the arithmetic these arguments reduce to: the explicit multiset of Theorem C
and its consequences for all `p, f, e`, the valuation inequalities (strict convexity of the
partial sums, the index sums of minors, the coefficient bounds, Legendre's formula) for all
parameters, and the worked examples. That the multiset of Theorem C *is* the multiset of
relative exponents of `M_dR` and `M_const` is the paper's theorem and is not checked here.

## Discrepancies

No mathematical error was found in the parts checked; the arithmetic of Theorem C, of
Corollary 1.2 and of Example 8.5 (`e = 11`: `±9, ±1`; `e = 31`: `±29, ±21, ±1`) is confirmed for
all parameters. Bibliographic: the source's date line (30 November 2026) precedes the posting
date (1 December 2026); the paper cites « printed archive sheets 47 and 49 (PDF images 48 and
50) », which are pages 47 and 49 of the edition, and « scans 36, 44 », which are pages 35 and
43 (the edition numbers pages by the archivists' pencil numbers, one less than the scan
numbers). On page 49 Grothendieck notes that the lattices coincide when `πA` has divided powers
(`e ≤ p − 1`); the paper's threshold `e ≤ p` goes one step further.
-/

public section

namespace Grothendieck.Alderliefste2612_00023

open Finset
open scoped Nat

/-! ### Partial sums of a strictly increasing sequence -/

/-- `psum b n = b 0 + ⋯ + b (n − 1)`; with `b k = b_{k+1}` this is the paper's `S_n`. -/
def psum (b : ℕ → ℤ) (n : ℕ) : ℤ := ∑ h ∈ range n, b h

/-- The elementary exponent `λ_{k+1} = S_k + (k+1) b_{k+1}` (0-indexed). -/
def lam (b : ℕ → ℤ) (k : ℕ) : ℤ := psum b k + (k + 1) * b k

theorem psum_succ (b : ℕ → ℤ) (n : ℕ) : psum b (n + 1) = psum b n + b n := by
  simp [psum, sum_range_succ]

/-- Successive determinantal divisors `j S_j` give the exponents:
`(k+1) S_{k+1} − k S_k = S_k + (k+1) b_{k+1}` (end of the proofs of Lemma 8.3 and Lemma 10.2). -/
@[montpellier "8, 49"]
theorem lam_eq_det_diff (b : ℕ → ℤ) (k : ℕ) :
    lam b k = (k + 1) * psum b (k + 1) - k * psum b k := by
  rw [lam, psum_succ]; ring

/-- Above `j`, the partial sums grow at least with slope `b j`. -/
theorem psum_add_le (b : ℕ → ℤ) (hb : Monotone b) (j k : ℕ) :
    psum b j + k * b j ≤ psum b (j + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, psum_succ]
    have := hb (Nat.le_add_right j k)
    push_cast; linarith

/-- Below `m + k`, the partial sums grow at most with slope `b (m + k − 1)`. -/
theorem psum_le_add (b : ℕ → ℤ) (hb : Monotone b) (m k : ℕ) :
    psum b (m + k + 1) ≤ psum b m + (k + 1) * b (m + k) := by
  induction k with
  | zero => simp [psum_succ]
  | succ k ih =>
    rw [psum_succ, ← add_assoc]
    have := hb (Nat.le_succ (m + k))
    push_cast at ih ⊢; nlinarith

/-- The supporting line of slope `b j` at `j` (the paper's `b_{j+1}`): it lies below every
partial sum, strictly at every `m < j`. -/
theorem psum_line_le (b : ℕ → ℤ) (hb : StrictMono b) (j m : ℕ) :
    psum b j + ((m : ℤ) - j) * b j ≤ psum b m ∧ (m < j → psum b j + ((m : ℤ) - j) * b j < psum b m)
    := by
  rcases le_or_gt j m with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    refine ⟨?_, fun h' => by omega⟩
    have := psum_add_le b hb.monotone j k
    push_cast; linarith
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
    have h1 := psum_le_add b hb.monotone m k
    have h2 : b (m + k) < b (m + k + 1) := hb (Nat.lt_succ_self _)
    have hlt : psum b (m + k + 1) + ((m : ℤ) - (m + k + 1 : ℕ)) * b (m + k + 1) < psum b m := by
      push_cast; nlinarith
    exact ⟨hlt.le, fun _ => hlt⟩

theorem sum_line {ι : Type*} (b : ℕ → ℤ) (j : ℕ) (s : Finset ι) (m : ι → ℕ) (hs : s.card = j) :
    ∑ i ∈ s, (psum b j + ((m i : ℤ) - j) * b j)
      = j * psum b j + (((∑ i ∈ s, m i : ℕ) : ℤ) - j ^ 2) * b j := by
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, sum_const, sum_const, hs]
  push_cast; simp only [nsmul_eq_mul]; ring

/-- **Strict convexity of the partial sums** (Lemma 8.3 and Lemma 10.2): if `b` is strictly
increasing with `b j ≥ 0` (`b j` is the paper's `b_{j+1}`) and `j` indices `m_s` have sum at least
`j²`, then `Σ_s S_{m_s} ≥ j S_j`. -/
@[montpellier "8, 49"]
theorem psum_le_sum_psum {ι : Type*} (b : ℕ → ℤ) (hb : StrictMono b) (j : ℕ) (hj : 0 ≤ b j)
    (s : Finset ι) (m : ι → ℕ) (hs : s.card = j) (hm : j ^ 2 ≤ ∑ i ∈ s, m i) :
    j * psum b j ≤ ∑ i ∈ s, psum b (m i) := by
  have key : ∑ i ∈ s, (psum b j + ((m i : ℤ) - j) * b j) ≤ ∑ i ∈ s, psum b (m i) :=
    sum_le_sum fun i _ => (psum_line_le b hb j (m i)).1
  have hsum := sum_line b j s m hs
  have hm' : ((j : ℤ) ^ 2) ≤ ((∑ i ∈ s, m i : ℕ) : ℤ) := by exact_mod_cast hm
  nlinarith

/-- **Strictness** (the diagonal term cannot cancel): if moreover `b j > 0` and some `m_s ≠ j`,
the inequality of `psum_le_sum_psum` is strict. -/
@[montpellier "8, 49"]
theorem psum_lt_sum_psum {ι : Type*} (b : ℕ → ℤ) (hb : StrictMono b) (j : ℕ) (hj : 0 < b j)
    (s : Finset ι) (m : ι → ℕ) (hs : s.card = j) (hm : j ^ 2 ≤ ∑ i ∈ s, m i)
    (hne : ∃ i ∈ s, m i ≠ j) : j * psum b j < ∑ i ∈ s, psum b (m i) := by
  have hsum := sum_line b j s m hs
  by_cases hlow : ∃ i ∈ s, m i < j
  · obtain ⟨i, hi, hlt⟩ := hlow
    have key : ∑ i ∈ s, (psum b j + ((m i : ℤ) - j) * b j) < ∑ i ∈ s, psum b (m i) :=
      sum_lt_sum (fun i _ => (psum_line_le b hb j (m i)).1)
        ⟨i, hi, (psum_line_le b hb j (m i)).2 hlt⟩
    have hm' : ((j : ℤ) ^ 2) ≤ ((∑ i ∈ s, m i : ℕ) : ℤ) := by exact_mod_cast hm
    nlinarith
  · simp only [not_exists, not_and, not_lt] at hlow
    obtain ⟨i, hi, hne⟩ := hne
    have hgt : j < m i := lt_of_le_of_ne (hlow i hi) (Ne.symm hne)
    have hbig : j * j < ∑ i ∈ s, m i := by
      calc j * j = ∑ _i ∈ s, j := by simp [hs]
        _ < ∑ i ∈ s, m i := sum_lt_sum (fun i hi => hlow i hi) ⟨i, hi, hgt⟩
    have key : ∑ i ∈ s, (psum b j + ((m i : ℤ) - j) * b j) ≤ ∑ i ∈ s, psum b (m i) :=
      sum_le_sum fun i _ => (psum_line_le b hb j (m i)).1
    have hm' : ((j : ℤ) ^ 2) < ((∑ i ∈ s, m i : ℕ) : ℤ) := by
      rw [sq]; exact_mod_cast hbig
    nlinarith

/-! ### Index sums of minors -/

theorem add_le_of_strictMono {j : ℕ} (u : Fin j → ℕ) (hu : StrictMono u) (k l : Fin j)
    (hkl : k ≤ l) : u k + ((l : ℕ) - k) ≤ u l := by
  obtain ⟨k, hk⟩ := k
  obtain ⟨l, hl⟩ := l
  simp only [Fin.mk_le_mk] at hkl
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega) (by simp)
    have h2 : u ⟨k + d, by omega⟩ < u ⟨k + (d + 1), hl⟩ := hu (by simp [Fin.lt_def])
    simp only at h1 ⊢; omega

theorem le_of_strictMono {j : ℕ} (v : Fin j → ℕ) (hv : StrictMono v) (k : Fin j) :
    (k : ℕ) ≤ v k := by
  have hj : 0 < j := k.pos
  have h := add_le_of_strictMono v hv ⟨0, hj⟩ k (by simp [Fin.le_def])
  have h0 : ((⟨0, hj⟩ : Fin j) : ℕ) = 0 := rfl
  omega

/-- **Lemma 8.3, index count**: for rows `u_0 < ⋯ < u_{j−1} < e` and columns
`v_0 < ⋯ < v_{j−1}` of the Toeplitz matrices `P_{uv} = a_{e−u+v}`, `H_{uv} = h_{e−u+v}`, and any
permutation `σ`, the indices `e − u_s + v_{σ s}` of a term of the minor sum to at least `j²`. -/
@[montpellier "8, 49"]
theorem sq_le_sum_toeplitz_index (e j : ℕ) (u v : Fin j → ℕ) (hu : StrictMono u)
    (hv : StrictMono v) (hue : ∀ k, u k < e) (σ : Equiv.Perm (Fin j)) :
    j ^ 2 ≤ ∑ k, (e - u k + v (σ k)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  have hrow : ∀ k : Fin j, j - (k : ℕ) ≤ e - u k := by
    intro k
    have := add_le_of_strictMono u hu k ⟨j - 1, by omega⟩ (by simp [Fin.le_def]; omega)
    have := hue ⟨j - 1, by omega⟩
    simp only at *; omega
  have hcol : ∑ k : Fin j, (k : ℕ) ≤ ∑ k, v (σ k) := by
    rw [Equiv.sum_comp σ v]
    exact sum_le_sum fun k _ => le_of_strictMono v hv k
  have hrows : ∑ k : Fin j, (j - (k : ℕ)) ≤ ∑ k, (e - u k) := sum_le_sum fun k _ => hrow k
  have htot : ∑ k : Fin j, (j - (k : ℕ)) + ∑ k : Fin j, (k : ℕ) = j ^ 2 := by
    rw [← sum_add_distrib]
    have : ∀ k : Fin j, j - (k : ℕ) + k = j := fun k => by omega
    simp [this, sq]
  rw [sum_add_distrib]; omega

/-- **Lemma 8.3, lower bound**: every term of every `j`-rowed minor of `P` or `H` has valuation
at least `j S_j` (valuations `S_m` of the coefficients indexed `m`). -/
@[montpellier "8, 49"]
theorem toeplitz_minor_bound (b : ℕ → ℤ) (hb : StrictMono b) (e j : ℕ) (hj : 0 ≤ b j)
    (u v : Fin j → ℕ) (hu : StrictMono u) (hv : StrictMono v) (hue : ∀ k, u k < e)
    (σ : Equiv.Perm (Fin j)) :
    j * psum b j ≤ ∑ k, psum b (e - u k + v (σ k)) :=
  psum_le_sum_psum b hb j hj univ _ (by simp) (sq_le_sum_toeplitz_index e j u v hu hv hue σ)

/-- **Lemma 8.3, the corner minor**: on the last `j` rows and first `j` columns the index of the
`(s, σ s)` entry is `j − s + σ s`; the identity term has valuation exactly `j S_j` and every
other permutation strictly more, so the diagonal term cannot cancel. -/
@[montpellier "8, 49"]
theorem toeplitz_corner_lt (b : ℕ → ℤ) (hb : StrictMono b) (j : ℕ) (hj : 0 < b j)
    (σ : Equiv.Perm (Fin j)) (hσ : σ ≠ 1) :
    j * psum b j < ∑ k : Fin j, psum b (j - k + σ k) := by
  have hsum : ∑ k : Fin j, (j - (k : ℕ) + σ k) = j ^ 2 := by
    rw [sum_add_distrib, Equiv.sum_comp σ (fun k : Fin j => (k : ℕ))]
    rw [← sum_add_distrib]
    have : ∀ k : Fin j, j - (k : ℕ) + k = j := fun k => by omega
    simp [this, sq]
  refine psum_lt_sum_psum b hb j hj univ _ (by simp) hsum.ge ?_
  obtain ⟨k, hk⟩ : ∃ k, σ k ≠ k := by
    by_contra h; simp only [not_exists, not_not] at h; exact hσ (Equiv.ext h)
  refine ⟨k, mem_univ _, fun h => hk (Fin.ext ?_)⟩
  omega

theorem toeplitz_corner_one (b : ℕ → ℤ) (j : ℕ) :
    ∑ k : Fin j, psum b (j - k + (1 : Equiv.Perm (Fin j)) k) = j * psum b j := by
  have : ∀ k : Fin j, j - (k : ℕ) + k = j := fun k => by omega
  simp [this]

theorem sum_range_odd (n : ℕ) : ∑ k ∈ range n, (2 * k + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

/-- **Lemma 10.2, index count**: for the Bézout matrix `H_{ab} = ± s_{a+b−1}` (`1 ≤ a, b`), the
subscripts of a term of an `h`-rowed minor sum to at least `h²`. -/
@[montpellier "8, 49"]
theorem sq_le_sum_bezout_index (h : ℕ) (a d : Fin h → ℕ) (ha : StrictMono a) (hd : StrictMono d)
    (ha1 : ∀ k, 1 ≤ a k) (hd1 : ∀ k, 1 ≤ d k) (ρ : Equiv.Perm (Fin h)) :
    h ^ 2 ≤ ∑ k, (a k + d (ρ k) - 1) := by
  have hak : ∀ k : Fin h, (k : ℕ) + 1 ≤ a k := by
    intro k
    rcases Nat.eq_zero_or_pos (k : ℕ) with hk | hk
    · rw [hk]; exact ha1 k
    · have := add_le_of_strictMono a ha ⟨0, by omega⟩ k (by simp [Fin.le_def])
      have := ha1 ⟨0, by omega⟩
      simp only at *; omega
  have hdk : ∀ k : Fin h, (k : ℕ) + 1 ≤ d k := by
    intro k
    rcases Nat.eq_zero_or_pos (k : ℕ) with hk | hk
    · rw [hk]; exact hd1 k
    · have := add_le_of_strictMono d hd ⟨0, by omega⟩ k (by simp [Fin.le_def])
      have := hd1 ⟨0, by omega⟩
      simp only at *; omega
  have h1 : ∑ k : Fin h, (2 * (k : ℕ) + 1) ≤ ∑ k, (a k + d (ρ k) - 1) := by
    have hk1 : ∀ k, a k + d (ρ k) - 1 + 1 = a k + d (ρ k) := fun k => by
      have := ha1 k; omega
    have e1 : ∑ k, (a k + d (ρ k) - 1) + h = ∑ k, a k + ∑ k, d k := by
      calc ∑ k, (a k + d (ρ k) - 1) + h = ∑ k, (a k + d (ρ k) - 1 + 1) := by
            simp [sum_add_distrib]
        _ = ∑ k, (a k + d (ρ k)) := sum_congr rfl fun k _ => hk1 k
        _ = ∑ k, a k + ∑ k, d k := by rw [sum_add_distrib, Equiv.sum_comp ρ d]
    have e2 : ∑ k : Fin h, (2 * (k : ℕ) + 1) + h = ∑ k : Fin h, ((k : ℕ) + 1)
        + ∑ k : Fin h, ((k : ℕ) + 1) := by
      rw [← sum_add_distrib]
      calc ∑ k : Fin h, (2 * (k : ℕ) + 1) + h = ∑ k : Fin h, (2 * (k : ℕ) + 1 + 1) := by
            simp [sum_add_distrib]
        _ = _ := sum_congr rfl fun k _ => by ring
    have e3 : ∑ k : Fin h, ((k : ℕ) + 1) ≤ ∑ k, a k := sum_le_sum fun k _ => hak k
    have e4 : ∑ k : Fin h, ((k : ℕ) + 1) ≤ ∑ k, d k := sum_le_sum fun k _ => hdk k
    omega
  have h2 : ∑ k : Fin h, (2 * (k : ℕ) + 1) = h ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => 2 * k + 1) h]
    exact sum_range_odd h
  omega

/-- **Lemma 10.2, lower bound**: every term of every `h`-rowed minor of the Bézout matrix has
valuation at least `h S_h` (`v(s_m) = S_m`). -/
@[montpellier "8, 49"]
theorem bezout_minor_bound (b : ℕ → ℤ) (hb : StrictMono b) (h : ℕ) (hh : 0 ≤ b h)
    (a d : Fin h → ℕ) (ha : StrictMono a) (hd : StrictMono d) (ha1 : ∀ k, 1 ≤ a k)
    (hd1 : ∀ k, 1 ≤ d k) (ρ : Equiv.Perm (Fin h)) :
    h * psum b h ≤ ∑ k, psum b (a k + d (ρ k) - 1) :=
  psum_le_sum_psum b hb h hh univ _ (by simp) (sq_le_sum_bezout_index h a d ha hd ha1 hd1 ρ)

/-! ### The least term of an elementary symmetric function -/

theorem sum_eq_sum_orderEmb (b : ℕ → ℤ) (I : Finset ℕ) :
    ∑ i ∈ I, b i = ∑ k : Fin I.card, b (I.orderEmbOfFin rfl k) := by
  conv_lhs => rw [← I.image_orderEmbOfFin_univ rfl]
  rw [sum_image fun x _ y _ h => (I.orderEmbOfFin rfl).injective h]

/-- **`v(s_j) = S_j`** (Lemma 8.3 and Lemma 10.2): for a strictly increasing `b`, among the
`j`-element sets `I` of indices the sum `Σ_{i ∈ I} b i` is least for `I = {0, …, j−1}`, i.e.
the least valuation term of `s_j` is `c_1 ⋯ c_j`. -/
@[montpellier "8, 49"]
theorem sum_orderEmb_le (b : ℕ → ℤ) (hb : StrictMono b) (I : Finset ℕ) :
    psum b I.card ≤ ∑ i ∈ I, b i := by
  rw [sum_eq_sum_orderEmb, psum, ← Fin.sum_univ_eq_sum_range]
  refine sum_le_sum fun k _ => hb.monotone ?_
  exact le_of_strictMono (fun k => I.orderEmbOfFin rfl k) (I.orderEmbOfFin rfl).strictMono k

/-- Uniqueness of the least term: equality holds only for `I = {0, …, j−1}`. -/
@[montpellier "8, 49"]
theorem sum_eq_iff (b : ℕ → ℤ) (hb : StrictMono b) (I : Finset ℕ) :
    ∑ i ∈ I, b i = psum b I.card ↔ I = range I.card := by
  constructor
  · intro h
    rw [sum_eq_sum_orderEmb, psum, ← Fin.sum_univ_eq_sum_range] at h
    have hle : ∀ k ∈ (univ : Finset (Fin I.card)), b k ≤ b (I.orderEmbOfFin rfl k) :=
      fun k _ => hb.monotone (le_of_strictMono (fun k => I.orderEmbOfFin rfl k)
        (I.orderEmbOfFin rfl).strictMono k)
    have heq := (sum_eq_sum_iff_of_le hle).1 h.symm
    have hk : ∀ k : Fin I.card, I.orderEmbOfFin rfl k = k := fun k =>
      (hb.injective (heq k (mem_univ _))).symm
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨k, rfl⟩ : ∃ k, I.orderEmbOfFin rfl k = x := by
        have hx' : x ∈ Set.range (I.orderEmbOfFin rfl) := by
          rw [I.range_orderEmbOfFin rfl]; exact hx
        exact hx'
      rw [hk]; simp
    · simp
  · intro h
    rw [h, psum]; simp

/-! ### The sequence of the Lubin–Tate factor `i` -/

/-- `bLT p f i k = b_{i,k+1} = p ^ (i + k f)`, the valuation of `b^{p^n}` for the `(k+1)`-th
index `n ≡ i (mod f)`. -/
def bLT (p f i k : ℕ) : ℕ := p ^ (i + k * f)

/-- `SLT p f i k = S_{i,k} = b_{i,1} + ⋯ + b_{i,k}`. -/
def SLT (p f i k : ℕ) : ℕ := ∑ h ∈ range k, bLT p f i h

/-- `lamLT p f i k = S_{i,k} + (k+1) b_{i,k+1}`, the `(k+1)`-th elementary exponent of `p g`. -/
def lamLT (p f i k : ℕ) : ℕ := SLT p f i k + (k + 1) * bLT p f i k

/-- `dLT p f e i k = d_{i,k+1} = max{0, e − S_{i,k} − (k+1) b_{i,k+1}}`. -/
def dLT (p f e i k : ℕ) : ℕ := e - lamLT p f i k

/-- The indices of the nonzero pairs on factor `i`. -/
def pairIdx (p f e i : ℕ) : Finset ℕ := (range e).filter fun k => 0 < dLT p f e i k

/-- The multiset of relative elementary exponents of Theorem C on the factor `i`: the pairs
`−d, d` for `d = d_{i,k+1} > 0`, completed by zeros. -/
def factorExps (p f e i : ℕ) : Multiset ℤ :=
  (pairIdx p f e i).val.bind (fun k => {-(dLT p f e i k : ℤ), (dLT p f e i k : ℤ)}) +
    Multiset.replicate (e - 2 * (pairIdx p f e i).card) 0

/-- The multiset of Theorem C for the whole comparison: the union over `i = 1, …, f`. -/
def fullExps (p f e : ℕ) : Multiset ℤ := ∑ i ∈ Icc 1 f, factorExps p f e i

theorem lamLT_eq (p f i k : ℕ) :
    (lamLT p f i k : ℤ) = lam (fun k => (bLT p f i k : ℤ)) k := by
  simp [lamLT, lam, SLT, psum]

theorem dLT_cast (p f e i k : ℕ) : (dLT p f e i k : ℤ) = max 0 ((e : ℤ) - lamLT p f i k) := by
  rw [dLT]; omega

theorem bLT_strictMono {p f : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f) (i : ℕ) :
    StrictMono (fun k => (bLT p f i k : ℤ)) := by
  intro k l hkl
  simp only [bLT, Nat.cast_lt]
  exact Nat.pow_lt_pow_right hp (by nlinarith)

theorem p_le_bLT {p f i : ℕ} (hp : 1 ≤ p) (hi : 1 ≤ i) (k : ℕ) : p ≤ bLT p f i k := by
  unfold bLT
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ (i + k * f) := Nat.pow_le_pow_right hp (by omega)

theorem lamLT_ge {p f i : ℕ} (hp : 1 ≤ p) (hi : 1 ≤ i) (k : ℕ) : (k + 1) * p ≤ lamLT p f i k := by
  unfold lamLT
  have := p_le_bLT (f := f) hp hi k
  nlinarith

theorem lamLT_one_zero (p f : ℕ) : lamLT p f 1 0 = p := by
  simp [lamLT, SLT, bLT]

/-- The exponents `λ_{i,j}` are strictly increasing in `j`. -/
@[montpellier "8, 49"]
theorem lam_strictMono (b : ℕ → ℤ) (hb : StrictMono b) (h0 : 0 ≤ b 0) : StrictMono (lam b) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have h1 := hb (Nat.lt_succ_self k)
  have h2 : 0 ≤ b k := h0.trans (hb.monotone (Nat.zero_le k))
  simp only [lam, psum_succ]
  push_cast; nlinarith

/-- The pairs fit: `2 · #{pairs on factor i} ≤ e`, since `λ_{i,j} ≥ j b_{i,j} ≥ 2j`. -/
theorem two_mul_card_pairIdx_le {p f e i : ℕ} (hp : 2 ≤ p) (hi : 1 ≤ i) :
    2 * (pairIdx p f e i).card ≤ e := by
  have hsub : pairIdx p f e i ⊆ range ((e - 1) / 2) := by
    intro k hk
    rw [pairIdx, mem_filter] at hk
    obtain ⟨_, hk⟩ := hk
    rw [mem_range]
    unfold dLT at hk
    have := lamLT_ge (f := f) (by omega : 1 ≤ p) hi k
    have : 2 * (k + 1) ≤ lamLT p f i k := by nlinarith
    omega
  have := card_le_card hsub
  simp at this; omega

/-- **Theorem C, count**: each factor carries exactly `e` exponents. -/
@[montpellier "8, 49"]
theorem card_factorExps {p f e i : ℕ} (hp : 2 ≤ p) (hi : 1 ≤ i) :
    Multiset.card (factorExps p f e i) = e := by
  have := two_mul_card_pairIdx_le (f := f) (e := e) hp hi
  simp only [factorExps, Multiset.card_add, Multiset.card_bind, Multiset.card_replicate,
    Function.comp_def, Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton,
    Multiset.map_const', Multiset.sum_replicate, card_val, smul_eq_mul]
  omega

/-- **Theorem C, count**: the whole comparison carries `e f` exponents. -/
@[montpellier "8, 49"]
theorem card_fullExps {p f e : ℕ} (hp : 2 ≤ p) : Multiset.card (fullExps p f e) = e * f := by
  rw [fullExps, Multiset.card_sum,
    sum_congr rfl fun i hi => card_factorExps (f := f) (e := e) hp (mem_Icc.1 hi).1]
  simp [mul_comm]

/-- **Theorem C, opposite pairs**: the exponents on each factor are symmetric under negation
(so the contravariant comparison has the same multiset). -/
@[montpellier "8, 49"]
theorem map_neg_factorExps (p f e i : ℕ) :
    (factorExps p f e i).map Neg.neg = factorExps p f e i := by
  simp only [factorExps, Multiset.map_add, Multiset.map_bind, Multiset.map_replicate, neg_zero]
  congr 1
  refine Multiset.bind_congr fun k _ => ?_
  simp only [neg_neg, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
  rw [← Multiset.singleton_add, ← Multiset.singleton_add, add_comm]

@[montpellier "8, 49"]
theorem map_neg_fullExps (p f e : ℕ) : (fullExps p f e).map Neg.neg = fullExps p f e := by
  have := map_sum (Multiset.mapAddMonoidHom (Neg.neg : ℤ → ℤ)) (factorExps p f e) (Icc 1 f)
  simp only [Multiset.mapAddMonoidHom_apply] at this
  rw [fullExps, this]
  exact sum_congr rfl fun i _ => map_neg_factorExps p f e i

theorem mem_factorExps {p f e i : ℕ} {x : ℤ} (hx : x ∈ factorExps p f e i) :
    x = 0 ∨ ∃ k ∈ pairIdx p f e i, x.natAbs = dLT p f e i k := by
  simp only [factorExps, Multiset.mem_add, Multiset.mem_bind, Multiset.mem_replicate] at hx
  rcases hx with ⟨k, hk, hx⟩ | ⟨_, rfl⟩
  · right; refine ⟨k, hk, ?_⟩
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp
  · left; rfl

theorem mem_fullExps {p f e : ℕ} {x : ℤ} :
    x ∈ fullExps p f e ↔ ∃ i ∈ Icc 1 f, x ∈ factorExps p f e i := by
  rw [fullExps, Multiset.mem_sum]

/-- **Corollary 1.2, bound**: every exponent has magnitude at most `δ = max{0, e − p}`. -/
@[montpellier "8, 49"]
theorem natAbs_le_of_mem_fullExps {p f e : ℕ} (hp : 1 ≤ p) {x : ℤ} (hx : x ∈ fullExps p f e) :
    x.natAbs ≤ e - p := by
  obtain ⟨i, hi, hx⟩ := mem_fullExps.1 hx
  rcases mem_factorExps hx with rfl | ⟨k, _, hk⟩
  · simp
  · rw [hk, dLT]
    have := lamLT_ge (f := f) hp (mem_Icc.1 hi).1 k
    have : p ≤ lamLT p f i k := le_trans (by nlinarith) this
    omega

/-- **Corollary 1.2, attained**: if `e > p`, the factor `i = 1` carries the exponent `e − p`. -/
@[montpellier "8, 49"]
theorem sub_mem_fullExps {p f e : ℕ} (hf : 1 ≤ f) (hpe : p < e) :
    ((e : ℤ) - p) ∈ fullExps p f e := by
  refine mem_fullExps.2 ⟨1, mem_Icc.2 ⟨le_refl _, hf⟩, ?_⟩
  have h0 : 0 ∈ pairIdx p f e 1 := by
    simp [pairIdx, dLT, lamLT_one_zero]; omega
  simp only [factorExps, Multiset.mem_add, Multiset.mem_bind]
  left
  refine ⟨0, h0, ?_⟩
  simp [dLT, lamLT_one_zero]; omega

@[montpellier "8, 49"]
theorem neg_sub_mem_fullExps {p f e : ℕ} (hf : 1 ≤ f) (hpe : p < e) :
    -((e : ℤ) - p) ∈ fullExps p f e := by
  rw [← map_neg_fullExps]
  exact Multiset.mem_map_of_mem _ (sub_mem_fullExps hf hpe)

/-- **Theorem B (arithmetic form)**: the relative exponents all vanish, i.e. `M_dR = M_const`,
iff `e ≤ p`, for every residue degree `f ≥ 1`. -/
@[montpellier "8, 49"]
theorem fullExps_eq_zero_iff {p f e : ℕ} (hp : 1 ≤ p) (hf : 1 ≤ f) :
    (∀ x ∈ fullExps p f e, x = 0) ↔ e ≤ p := by
  constructor
  · intro h
    by_contra hpe; rw [not_le] at hpe
    have := h _ (sub_mem_fullExps hf hpe)
    omega
  · intro hep x hx
    have := natAbs_le_of_mem_fullExps hp hx
    omega

/-- **Corollary 1.1**: `e = p + 1` (e.g. `π^{p+1} = p`) already gives unequal lattices, and it
is the least such ramification index. -/
@[montpellier "8, 49"]
theorem fullExps_ne_zero_of_eq_succ {p f : ℕ} (hp : 1 ≤ p) (hf : 1 ≤ f) :
    (∃ x ∈ fullExps p f (p + 1), x ≠ 0) ∧ ∀ e ≤ p, ∀ x ∈ fullExps p f e, x = 0 := by
  refine ⟨?_, fun e he => (fullExps_eq_zero_iff hp hf).2 he⟩
  by_contra h; simp only [not_exists, not_and, not_not] at h
  have := (fullExps_eq_zero_iff hp hf).1 h
  omega

/-- **Corollary 1.2**: `min{a ≥ 0 : π^a M_dR ⊆ M_const} = δ = max{0, e − p}`, reading
`π^a M ⊆ M'` as `a + x ≥ 0` for every relative exponent `x`. -/
@[montpellier "8, 49"]
theorem isLeast_containment {p f e : ℕ} (hp : 1 ≤ p) (hf : 1 ≤ f) :
    IsLeast {a : ℕ | ∀ x ∈ fullExps p f e, 0 ≤ (a : ℤ) + x} (e - p) := by
  refine ⟨fun x hx => ?_, fun a ha => ?_⟩
  · have := natAbs_le_of_mem_fullExps hp hx
    omega
  · rcases le_or_gt e p with h | h
    · omega
    · have := ha _ (neg_sub_mem_fullExps hf h)
      omega

/-- **Corollary 1.2**, other direction: `min{a ≥ 0 : π^a M_const ⊆ M_dR} = δ`. -/
@[montpellier "8, 49"]
theorem isLeast_containment' {p f e : ℕ} (hp : 1 ≤ p) (hf : 1 ≤ f) :
    IsLeast {a : ℕ | ∀ x ∈ fullExps p f e, 0 ≤ (a : ℤ) - x} (e - p) := by
  refine ⟨fun x hx => ?_, fun a ha => ?_⟩
  · have := natAbs_le_of_mem_fullExps hp hx
    omega
  · rcases le_or_gt e p with h | h
    · omega
    · have := ha _ (sub_mem_fullExps hf h)
      omega

/-- **Corollary 1.2**: `δ ≤ e = v(p)`, so each lattice contains `p` times the other. -/
@[montpellier "8, 49"]
theorem delta_le (p e : ℕ) : e - p ≤ e := Nat.sub_le e p

/-! ### Example 8.5: `p = 2`, `f = 1` -/

/-- **Example 8.5**: for `p = 2`, `f = 1`, `e = 11` the exponents are `−9, −1, 0⁷, 1, 9`. -/
@[montpellier "8, 49"]
theorem fullExps_two_one_eleven :
    fullExps 2 1 11 = {-9, -1, 0, 0, 0, 0, 0, 0, 0, 1, 9} := by
  decide

/-- **Example 8.5**: at `e = 31` a third pair appears: `±29, ±21, ±1` and `25` zeros. -/
@[montpellier "8, 49"]
theorem fullExps_two_one_thirtyone :
    fullExps 2 1 31 = {-29, -21, -1, 1, 21, 29} + Multiset.replicate 25 0 := by
  decide

/-- **Example 8.5**: the first values `S_{j−1} + j b_j` are `2, 10, 30`, so for `p = 2`, `f = 1`
the third pair is nonzero exactly from `e = 31` on. -/
@[montpellier "8, 49"]
theorem dLT_two_one_one_two_pos_iff (e : ℕ) : 0 < dLT 2 1 e 1 2 ↔ 31 ≤ e := by
  have : lamLT 2 1 1 2 = 30 := by decide
  simp [dLT, this]; omega

theorem lamLT_two_one : (lamLT 2 1 1 0, lamLT 2 1 1 1, lamLT 2 1 1 2) = (2, 10, 30) := by
  decide

/-! ### Valuation bookkeeping -/

/-- **Legendre for `(p^n m)!`** (Lemma 5.1): `v_p((p^n m)!) = m (1 + p + ⋯ + p^{n−1}) + v_p(m!)`,
for all `n, m`. -/
@[montpellier "8, 49"]
theorem multiplicity_factorial_pow_mul (p : ℕ) [Fact p.Prime] (n m : ℕ) :
    multiplicity p (p ^ n * m)! = m * ∑ k ∈ range n, p ^ k + multiplicity p m ! := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_comm (p ^ n) p, mul_assoc, multiplicity_factorial_mul, ih,
      sum_range_succ]
    ring

theorem multiplicity_factorial_mono (p : ℕ) [hp : Fact p.Prime] {m M : ℕ} (h : m ≤ M) :
    multiplicity p m ! ≤ multiplicity p M ! := by
  rw [← Nat.pow_dvd_iff_le_multiplicity hp.out.ne_one (Nat.factorial_ne_zero M)]
  exact (pow_multiplicity_dvd p m !).trans (Nat.factorial_dvd_factorial h)

theorem div_le_multiplicity_factorial (p : ℕ) [hp : Fact p.Prime] (m : ℕ) :
    m / p ≤ multiplicity p m ! := by
  have h1 := multiplicity_factorial_mul (p := p) (m / p)
  have h2 := multiplicity_factorial_mono p (Nat.mul_div_le m p)
  omega

/-- **Lemma 5.1**: the exponent `v_p((p^n m)!) − m` of `T_n^{em}` and of the `m`-th power of the
last denominator term tends to infinity for `n ≥ 1`, for every prime `p` (including `2`). -/
@[montpellier "8, 49"]
theorem tendsto_multiplicity_factorial_pow_mul_sub (p : ℕ) [hp : Fact p.Prime] {n : ℕ}
    (hn : 1 ≤ n) :
    Filter.Tendsto (fun m : ℕ => (multiplicity p (p ^ n * m)! : ℤ) - m) Filter.atTop
      Filter.atTop := by
  have hb : ∀ m : ℕ, ((m / p : ℕ) : ℤ) ≤ (multiplicity p (p ^ n * m)! : ℤ) - m := by
    intro m
    have h1 := div_le_multiplicity_factorial p m
    have h2 : 1 ≤ ∑ k ∈ range n, p ^ k := by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [add_comm, sum_range_succ']; simp
    have h3 : m ≤ m * ∑ k ∈ range n, p ^ k := Nat.le_mul_of_pos_right m h2
    have key : m / p + m ≤ multiplicity p (p ^ n * m)! := by
      rw [multiplicity_factorial_pow_mul]; omega
    omega
  refine Filter.tendsto_atTop_mono hb ?_
  exact tendsto_natCast_atTop_atTop.comp (Nat.tendsto_div_const_atTop hp.out.ne_zero)

/-- **The coefficient bound** of Lemma 7.2 and of Proposition 8.2: a monomial
`b^s t^{−r}` with `r ≥ 2` and `s ≥ β r` has all power-basis coefficients of valuation
`≥ s − e⌈r/e⌉ > β − e` (here `⌈r/e⌉ = (r + e − 1)/e`), for every `β ≥ 2`. -/
@[montpellier "8, 49"]
theorem coeff_bound {β e r s : ℕ} (hβ : 2 ≤ β) (he : 1 ≤ e) (hr : 2 ≤ r) (hs : β * r ≤ s) :
    (β : ℤ) - e < s - e * ((r + e - 1) / e : ℕ) := by
  have h1 : e * ((r + e - 1) / e) ≤ r + e - 1 := Nat.mul_div_le _ _
  have h2 : (e : ℤ) * ((r + e - 1) / e : ℕ) ≤ r + e - 1 := by
    have : ((r + e - 1 : ℕ) : ℤ) = r + e - 1 := by omega
    rw [← this]; exact_mod_cast h1
  have h3 : ((β * r : ℕ) : ℤ) ≤ s := by exact_mod_cast hs
  push_cast at h3
  nlinarith

/-- The sharper form `s − e⌈r/e⌉ − (β − e) ≥ (β − 1)(r − 1)` of the bound in Lemma 7.2. -/
theorem coeff_bound' {β e r s : ℕ} (he : 1 ≤ e) (hr : 1 ≤ r) (hs : β * r ≤ s) :
    ((β : ℤ) - 1) * (r - 1) ≤ s - e * ((r + e - 1) / e : ℕ) - (β - e) := by
  have h1 : e * ((r + e - 1) / e) ≤ r + e - 1 := Nat.mul_div_le _ _
  have h2 : (e : ℤ) * ((r + e - 1) / e : ℕ) ≤ r + e - 1 := by
    have : ((r + e - 1 : ℕ) : ℤ) = r + e - 1 := by omega
    rw [← this]; exact_mod_cast h1
  have h3 : ((β * r : ℕ) : ℤ) ≤ s := by exact_mod_cast hs
  push_cast at h3
  nlinarith

/-- **Lemma 7.2, uniqueness of the leading term**: for a prime `p` (any `p ≥ 2`) and `e ≥ 1`,
every nonempty finite set `I` of indices `n ≥ 1` other than `{1}` contributes to the selected
coefficient a valuation `s(I) − e⌈|I|/e⌉ > p − e`, `s(I) = Σ_{n ∈ I} p^n`; only `I = {1}`
reaches `p − e`. -/
@[montpellier "8, 49"]
theorem lead_term_unique {p e : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e) (I : Finset ℕ) (hI : I.Nonempty)
    (h1 : ∀ n ∈ I, 1 ≤ n) (hne : I ≠ {1}) :
    (p : ℤ) - e < (∑ n ∈ I, p ^ n : ℕ) - e * ((I.card + e - 1) / e : ℕ) := by
  have hs : p * I.card ≤ ∑ n ∈ I, p ^ n := by
    rw [mul_comm, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun n hn => by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n := Nat.pow_le_pow_right (by omega) (h1 n hn)
  rcases Nat.lt_or_ge I.card 2 with hc | hc
  · obtain ⟨n, rfl⟩ : ∃ n, I = {n} := card_eq_one.1 (by have := hI.card_pos; omega)
    have hn1 : n ≠ 1 := fun h => hne (by rw [h])
    have hn2 : 2 ≤ n := by have := h1 n (mem_singleton_self n); omega
    have hdiv : (1 + e - 1) / e = 1 := by rw [show 1 + e - 1 = e by omega]; exact Nat.div_self he
    simp only [card_singleton, sum_singleton, hdiv]
    have h4 : p ^ 2 ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn2
    have h5 : p < p ^ 2 := by nlinarith
    have h6 : ((p : ℕ) : ℤ) < ((p ^ n : ℕ) : ℤ) := by exact_mod_cast h5.trans_le h4
    push_cast at h6 ⊢; linarith
  · exact coeff_bound hp he hc hs

/-- **Lemma 7.1**: if `e ≤ p` and `p^n = e` with `n ≥ 1`, then `n = 1` and `e = p`; otherwise
`p^n > e`. -/
@[montpellier "8, 49"]
theorem eq_one_of_pow_eq {p e n : ℕ} (hp : 2 ≤ p) (hn : 1 ≤ n) (hep : e ≤ p) (h : p ^ n = e) :
    n = 1 ∧ e = p := by
  have : n < 2 := by
    by_contra h2; rw [not_lt] at h2
    have : p ^ 2 ≤ p ^ n := Nat.pow_le_pow_right (by omega) h2
    nlinarith
  have hn1 : n = 1 := by omega
  subst hn1; simp at h; omega

/-- **Lemma 10.1 with `t = e`**: a Smith exponent `min{e, λ}` of the reduction modulo `p = b^e`
gives the pair `±(e − min{e, λ}) = ±max{0, e − λ}`. -/
@[montpellier "8, 49"]
theorem pair_exponent (e l : ℤ) : e - min e l = max 0 (e - l) := by
  omega

/-- **Proposition 8.4 and its second proof**: `2m ≤ 2^m`, so the number `m` of retained factors
(`2^m ≤ b_m < e`) satisfies `2m < e`, and the `m` pairs fit in rank `e`. -/
theorem two_mul_le_two_pow (m : ℕ) : 2 * m ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ]; omega

/-! ### Theorem A: the tangent exponent, arithmetic part -/

/-- **Theorem A, exponents**: the factors `1 − π^{q^m − 1}` of `μ(N)` (§ 6) have positive
exponents `q^m − 1 = p^{fm} − 1` for every `p ≥ 2`, `f ≥ 1`, `m ≥ 1` (including `p = 2`,
`f = 1`), strictly increasing in `m`. -/
@[montpellier "8, 47"]
theorem one_le_tangent_exponent {p f m : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f) (hm : 1 ≤ m) :
    1 ≤ p ^ (f * m) - 1 := by
  have : p ^ 1 ≤ p ^ (f * m) := Nat.pow_le_pow_right (by omega) (by nlinarith)
  simp at this; omega

theorem tangent_exponent_strictMono {p f : ℕ} (hp : 2 ≤ p) (hf : 1 ≤ f) :
    StrictMono fun m => p ^ (f * m) - 1 := by
  intro m m' h
  have : p ^ (f * m) < p ^ (f * m') := Nat.pow_lt_pow_right hp (by nlinarith)
  have : 1 ≤ p ^ (f * m) := Nat.one_le_pow _ _ (by omega)
  simp only; omega

/-- **Theorem A, the scalar `Δ`** (6.2): the last term of the `n`-th factor has valuation
`e(p^n − 1) ≥ 1`. -/
@[montpellier "8, 47"]
theorem one_le_delta_exponent {p e n : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e) (hn : 1 ≤ n) :
    1 ≤ e * (p ^ n - 1) := by
  have : p ^ 1 ≤ p ^ n := Nat.pow_le_pow_right (by omega) hn
  simp at this
  have : 1 ≤ p ^ n - 1 := by omega
  nlinarith

/-- **Theorem A, units**: in a local ring, a finite product of factors `1 − x` with `x` in the
maximal ideal (such as `1 − π^{q^m−1}`) is a unit. -/
@[montpellier "8, 47"]
theorem isUnit_prod_one_sub {R ι : Type*} [CommRing R] [IsLocalRing R] (s : Finset ι)
    (x : ι → R) (hx : ∀ i ∈ s, x i ∈ IsLocalRing.maximalIdeal R) :
    IsUnit (∏ i ∈ s, (1 - x i)) := by
  rw [IsUnit.prod_iff]
  intro i hi
  exact IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (hx i hi)

/-! ### § 9: pure Eisenstein equations -/

/-- **§ 9**: if `a^e = b^e` (both equal to `p`) and `b` is a unit after inverting `p`, then
`b^N / a = b^{N − e} a^{e − 1}`; the coefficient of `a^{e−1}` has `b`-exponent `N − e`. -/
@[montpellier "8, 49"]
theorem pure_quotient {R : Type*} [CommRing R] (a : R) (b : Rˣ) {e : ℕ} (he : 1 ≤ e)
    (hab : a ^ e = (b : R) ^ e) (N : ℕ) :
    a * ((↑(b ^ ((N : ℤ) - e)) : R) * a ^ (e - 1)) = (b : R) ^ N := by
  have h1 : a * a ^ (e - 1) = (b : R) ^ e := by
    rw [← pow_succ', Nat.sub_add_cancel he, hab]
  have h2 : (↑(b ^ ((N : ℤ) - e)) : R) * (b : R) ^ e = (b : R) ^ N := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_add,
      sub_add_cancel, zpow_natCast, Units.val_pow_eq_pow_val]
  calc a * ((↑(b ^ ((N : ℤ) - e)) : R) * a ^ (e - 1))
      = (↑(b ^ ((N : ℤ) - e)) : R) * (a * a ^ (e - 1)) := by ring
    _ = (b : R) ^ N := by rw [h1, h2]

/-- **Example 9.1** (`p = e = 2`): `N = (1 − a)(1 − b²a)(1 − b⁶a)⋯`, `Δ = (1 − b²)(1 − b⁶)⋯`,
`μ(N) = (1 − b)(1 − b³)(1 − b⁷)⋯`: the exponents `2^n − 2`, `2(2^n − 1)`, `2^n − 1`. -/
@[montpellier "8, 49"]
theorem pure_exponents_two_two :
    (List.range' 1 3).map (fun n => (2 : ℤ) ^ n - 2) = [0, 2, 6] ∧
    (List.range' 1 3).map (fun n => 2 * ((2 : ℤ) ^ n - 1)) = [2, 6, 14] ∧
    (List.range' 1 3).map (fun n => (2 : ℤ) ^ n - 1) = [1, 3, 7] := by
  decide

/-- **Example 9.2** (`p = 2`, `e = 3`): `N = (1 − b⁻¹a²)(1 − ba²)(1 − b⁵a²)⋯`,
`Δ = (1 − b³)(1 − b⁹)(1 − b²¹)⋯`: the exponents `2^n − 3` (the first negative) and `3(2^n − 1)`. -/
@[montpellier "8, 49"]
theorem pure_exponents_two_three :
    (List.range' 1 3).map (fun n => (2 : ℤ) ^ n - 3) = [-1, 1, 5] ∧
    (List.range' 1 3).map (fun n => 3 * ((2 : ℤ) ^ n - 1)) = [3, 9, 21] := by
  decide

/-- **§ 9, `e = p + 1`**: the first factor `1 − b^{−1} a^p` is nonintegral, every later one is in
`1 + bR`, since `p^n − (p + 1) ≥ p² − p − 1 ≥ 1` for `n ≥ 2`. -/
@[montpellier "8, 49"]
theorem pure_tail_exponent {p n : ℕ} (hp : 2 ≤ p) (hn : 2 ≤ n) : 1 ≤ (p : ℤ) ^ n - (p + 1) := by
  have : (p : ℤ) ^ 2 ≤ (p : ℤ) ^ n := pow_le_pow_right₀ (by norm_cast; omega) hn
  have hp' : (2 : ℤ) ≤ p := by exact_mod_cast hp
  nlinarith

/-- **Example 9.2, tangent quotient**: under `μ` (`a ↦ b`), `1 − b^{−1} a² ↦ 1 − b`. -/
@[montpellier "8, 47"]
theorem tangent_example_three {K : Type*} [Field K] (b : K) :
    1 - b⁻¹ * b ^ 2 = 1 - b := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · rw [sq, ← mul_assoc, inv_mul_cancel₀ hb, one_mul]

end Grothendieck.Alderliefste2612_00023
