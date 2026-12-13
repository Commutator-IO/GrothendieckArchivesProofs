/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Mathlib
public import Grothendieck.RepresentationTheory.Folder123KostantOuter
public import Literature.RepresentationTheory.Alderliefste2612_01513CoprimeFactorizations
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.01514: inner classes of Kostant quadruples and cyclotomic covers

Alderliefste (AI-produced research programme; not checked by a human), hexagon:2612.01514,
version 1 (posted 13 December 2026; the date line of the source reads 10 December 2026),
*The inner classes of Grothendieck's quadruples for split groups form a union of cyclotomic
covers* (https://hexagonmath.org/2612.01514v1): the arithmetic and combinatorial parts of
Theorems 3, 4 and 5 and of Corollaries 6 and 7, read in the source posted on Hexagon.

Montpellier folder 123: Grothendieck's letter to Kostant of 22 October 1969 (pp. 21–22), which
gives `m = |W|²/(hzφ(h))` classes of quadruples `(T, B, T', B')` (`T`, `T'` maximal tori in
apposition, `B ⊇ T`, `B' ⊇ T'` Borel subgroups) and asks about a class invariant under the
exterior automorphisms; and the notes, p. 34, where the scheme of classes over `ℤ[1/h]` is
finite étale of rank `m` and Grothendieck asks whether it is « splitté » (the paper's « sheet 34
…, scan 35 »). Theorem 3 of the paper answers: it is `m/φ(h)` copies of `Spec ℤ[1/h][ζ_h]`.

## Setting

`n ≥ 3`, `I = ℤ/n`, `U = I^×`. A pair of complete flags through the diagonal torus and the
Fourier torus of `PGL_n` is a pair `(π, σ)` of orderings of `I` (coordinate lines, Fourier
lines `v_s = Σ_j ζ^{js} e_j`); two pairs are in the same inner class when they differ by
`(a, b, d) · (π, σ) = (aπ + b, a⁻¹σ + d)`, `(a, b, d) ∈ U × I²` (the paper's (4); the
matrices realising this action are the `kmat ζ a b d` of
`Alderliefste2612_01513`, `kmat_conj_diagonal`, `kmat_conj_fourier`). The Galois automorphism of
cyclotomic multiplier `u` acts by `(π, σ) ↦ (π, uσ)` (`cyc`), transpose-inverse by
`D(π, σ) = (π ∘ r, −σ ∘ r)`, `r(i) = n − 1 − i` (`dual`). In the quasi-split outer form
with multiplier `u`, a rational class is a class fixed by `Du`, i.e. a pair `(π, σ)` with
`aπ + b = π ∘ r` and `a⁻¹σ + d = −uσ ∘ r`: the affine maps (5) `x ↦ ax + b` and
`y ↦ −u⁻¹a⁻¹y + e` are both conjugate to `r` (`ConjRev`: `f ∘ p = p ∘ r` for a bijection
`p : Fin n → ℤ/n`).

## Main results

Theorem 5 (existence in the outer form of `PGL_n`):
* `odd_twisted_affine_pair_iff`: for every odd `n > 1` and every unit `u`, the two maps (5) can
  both be conjugate to `r` iff `u = −1`. It rests on `slope_eq_neg_one` (an affine map conjugate
  to `r` has slope `−1`; this reuses `Folder123KostantOuter.isUnit_sub_one` and
  `existsUnique_fixed_of_conj`, the lemmas of Hua's Theorem 10.1) and `conjRev_neg` (every
  `x ↦ −x + b` is conjugate to `r`); `conjRev_affine_iff` combines them.
* `odd_untwisted_no_pair`: `u = 1` (Hua's Theorem 10.1, `Folder123KostantOuter.no_affine_pair`)
  is the special case: `1 ≠ −1` modulo an odd `n > 1`.
* `check6_le_12`, `check6_le_24`, `check6_le_36`, `check6_le_42`, `check6_le_48`: for every
  `3 ≤ n ≤ 48` (odd and even) and every unit `u`, by exhaustive search over the triples
  `(a, b, e)`, checked by the kernel: some triple exists iff `u = −1` (`n` odd) or `u ≡ ±1`
  modulo every full prime-power factor of `n` (`n` even); for even `n` the slopes `a` admitting a
  fixed-point-free involution `x ↦ ax + b` are exactly these units.

Corollary 6 (the count `Z_n²/φ(n)`, resp. `Z_n²/(n²φ(n)) · Π_{q ∥ n} P_q(u)`):
* the same five theorems: `Z_n² · #triples` is divisible by `n²φ(n)` and the quotient is the
  formula of the paper (`formula`, with the table `Pq`), for `3 ≤ n ≤ 48` and every unit `u`;
  for `u ≢ 1` the count is even (the classes pair as `{P, DP}`, Corollary 7).
* `table`: `0, 2` (`n = 3`), `8, 10` (`n = 4`), `0, 16` (`n = 5`), `4608, 0, 0, 9792`
  (`n = 8`, `u = 1, 3, 5, 7`), and the multiplier `u = 5` of `ℚ(ζ₈)/ℚ(i)`.
* `fixedPairs_small`: against brute force over all `(n!)²` pairs of orderings for `n = 3, 4`, the
  pairs `(π, σ)` whose class is fixed by `Du` number `n²φ(n)` times the formula.

Theorem 3 over `𝔽_q`:
* `card_primitiveRoots_finiteField`: `𝔽_q` has `φ(h)` primitive `h`-th roots of unity if
  `h ∣ q − 1`, none otherwise.
* `totient_dvd_number`: `φ(h) ∣ m` in every type of rank at most `8` and in the exceptional types,
  so `m/φ(h)` components make sense (`m` is `Folder123Kostant.number`).
* `fq_count`, `fq_count_marked`: `m/φ(h)` components with `#μ_h^×(𝔽_q)` points each give `m`
  rational classes if `q ≡ 1 mod h` and `0` otherwise; with a marking, `mφ(h)` and `0`.
* `F2_PGL3`: over `𝔽_2`, two classes for the unitary form of `PGL_3`, none for the split form.

Corollary 7 (combinatorial core):
* `cyc_free`: `U` acts freely on inner classes.
* `unique_multiplier`, `multiplier_sq`: at most one `u` has `uP` in the class of `DP`, and it
  satisfies `u² = 1` (`rel_symm`, `rel_trans`, `rel_cyc`, `rel_dual`, `cyc_dual`, `dual_dual`).
* `fvec_pow`: `ζ ↦ ζ^u` sends `v_s` to `v_{us}` (the action `σ ↦ uσ`); `fvec_dotProduct`:
  `v_sᵀ v_t = n · [s + t = 0]` (the action `σ ↦ −σ` of transpose-inverse).

Theorem 4, `E₆`:
* the reproducible root calculation of the proof, as a certificate checked by the kernel:
  `coxPows_spec` (`C = s₀s₄s₁s₃s₂s₅` has order `12`, with its powers listed);
  `defects_closure` (the closure of `{1}` under `d ↦ s_{δi} d s_i`, `δ = (0 4)(1 3)`, is the
  listed set of `45` matrices, each with its inverse; `mulRefl_id`: the row and column
  operations used are the multiplications by `s_i`); `e6_certificate` (for `a = 1, 5, 7, 11`
  the height test passes `3, 0, 0, 0` of them and `dC = C^a d` holds for `1, 0, 0, 0`).

## Not formalised

The group schemes and their arithmetic: the scheme of inner classes, fields of moduli, Galois
descent and Hilbert 90 (Theorems 1 and 2, the integral identification of Theorem 3 with
`m/φ(h)` copies of `Spec ℤ[1/h][ζ_h]`: only its `𝔽_q`-count is derived, from that
identification taken as given), Springer's and Reeder–Levy–Yu–Gross's theorems, the general part
of Theorem 4 (the reduction to the two multiplier tests, the type `D_r` argument; that the 45
matrices are the `δ(w)w⁻¹` is the paper's induction, here only reproduced as a closure), the
reduction of Theorem 5 to the label model (the description (4) of inner classes, Tadej's
stabiliser, the Galois action by pinned automorphisms), and the field-theoretic statements of
Corollary 7. Theorem 5 for even `n` and Corollary 6 are checked for `n ≤ 48` only; the
computations identify « conjugate to `r` » with « involution with `n mod 2` fixed points »
(`revLike`, permutations of equal cycle type are conjugate), which is not formalised; the factor
`Z_n²` (the centraliser of `r`) is checked against brute force only for `n = 3, 4`.

## Discrepancies

None found in what is checked: Theorem 5 (both parities), the table `P_q`, every entry of the
table after Corollary 6, the `𝔽_2` example, the `n = 8` example (`u = 5` gives `0`), and the
`E₆` numbers `45`, `3, 0, 0, 0`, `1, 0, 0, 0` are as the paper states. Bibliographic: the paper
cites the letter by sheets (« sheets 21–22 », the folder's pp. 21–22) but the « splitté »
question by scan (« sheet 34 … [scan 35] »; the question is on p. 34, scan numbers run one
ahead of the pages). The paper's attribution of the case `u = 1` to Hua's Theorem 10.1
agrees with `Folder123KostantOuter`, whose `no_affine_pair` uses one exponent `k` on both sides;
in the paper's normalisation the slopes are `a` and `−a⁻¹`, and the twist multiplies their
product by `u⁻¹`. The companion paper cited in the proof of Theorem 3 (« posted with this one »)
is not identified by its number. The date line of the source (10 December 2026) differs from
the posting date (13 December 2026).

## References

* Alderliefste, hexagon:2612.01514v1, https://hexagonmath.org/2612.01514v1
* Alderliefste, hexagon:2612.01513v1 (`Alderliefste2612_01513`, the matrices `k_{a,b,d}`)
* M. Hua, *Kostant's tori in apposition: the Borel subgroups are opposite*, hexagon:2611.01016v2,
  Theorem 10.1
* A. Grothendieck, letter to Kostant of 22 October 1969, folder 123, pp. 21–22, and p. 34
* `Grothendieck/RepresentationTheory/Folder123Kostant.lean`,
  `Grothendieck/RepresentationTheory/Folder123KostantOuter.lean`
-/

@[expose] public section

namespace Grothendieck.Alderliefste2612_01514

open Grothendieck.Folder123Kostant

/-! ### Theorem 5, odd `n`: an affine map conjugate to the reversal has slope `−1` -/

section Odd

variable {n : ℕ}

/-- `f` is conjugate to the reversal `r(i) = n − 1 − i`: `f (p i) = p (r i)` for a bijection
`p : Fin n → ℤ/n` (an ordering of `ℤ/n`). -/
def ConjRev (f : ZMod n → ZMod n) : Prop :=
  ∃ p : Fin n → ZMod n, Function.Bijective p ∧ ∀ i, f (p i) = p i.rev

/-- For `n > 1` odd, an affine map `x ↦ sx + b` conjugate to the reversal has slope `s = −1`:
it has one fixed point, so `s − 1` is a unit (`Folder123KostantOuter.isUnit_sub_one`), and it
is an involution, so `(s − 1)(s + 1) = 0`. -/
theorem slope_eq_neg_one (hn : Odd n) (hn1 : 1 < n) {s b : ZMod n}
    (h : ConjRev fun x => s * x + b) : s = -1 := by
  obtain ⟨p, hp, hf⟩ := h
  have : NeZero n := ⟨by omega⟩
  have hu : IsUnit (s - 1) := Folder123KostantOuter.isUnit_sub_one
    (Folder123KostantOuter.existsUnique_fixed_of_conj hn hp hf)
  have hinv : ∀ x, s * (s * x + b) + b = x := fun x => by
    obtain ⟨i, rfl⟩ := hp.2 x
    have h1 : s * p i + b = p i.rev := hf i
    have h2 : s * p i.rev + b = p i := by simpa using hf i.rev
    rw [h1, h2]
  have hk : (s - 1) * (s + 1) = 0 := by linear_combination hinv 1 - hinv 0
  linear_combination hu.mul_right_eq_zero.1 hk

/-- Conversely, for `n` odd every `x ↦ −x + b` is conjugate to the reversal, through
`p i = i + c` with `2c = b + 1`. -/
theorem conjRev_neg (hn : Odd n) (b : ZMod n) : ConjRev fun x : ZMod n => -x + b := by
  obtain ⟨l, rfl⟩ := hn
  set c : ZMod (2 * l + 1) := ((l + 1 : ℕ) : ZMod (2 * l + 1)) * (b + 1)
  have h0 : ((2 * l + 1 : ℕ) : ZMod (2 * l + 1)) = 0 := ZMod.natCast_self _
  have hc : 2 * c = b + 1 := by
    simp only [c]; push_cast at h0 ⊢; linear_combination (b + 1) * h0
  refine ⟨fun i => ((i : ℕ) : ZMod (2 * l + 1)) + c, ?_, fun i => ?_⟩
  · refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j hij => ?_, by simp⟩
    have := congrArg ZMod.val (add_right_cancel hij)
    rwa [ZMod.val_cast_of_lt i.isLt, ZMod.val_cast_of_lt j.isLt, Fin.val_inj] at this
  · have hr : ((i.rev : ℕ) : ZMod (2 * l + 1)) = ((2 * l + 1 : ℕ) : ZMod (2 * l + 1)) - 1 -
        ((i : ℕ) : ZMod (2 * l + 1)) := by
      rw [Fin.val_rev, Nat.cast_sub (by omega)]; push_cast; ring
    simp only
    rw [hr, h0]
    linear_combination -hc

/-- For `n > 1` odd: `x ↦ sx + b` is conjugate to the reversal iff `s = −1`. -/
theorem conjRev_affine_iff (hn : Odd n) (hn1 : 1 < n) (s b : ZMod n) :
    (ConjRev fun x => s * x + b) ↔ s = -1 :=
  ⟨slope_eq_neg_one hn hn1, by rintro rfl; simpa using conjRev_neg hn b⟩

/-- **Theorem 5, odd `n`** (the outer form of `PGL_n` with multiplier `u`): the two affine maps
(5) `x ↦ ax + b` and `y ↦ −u⁻¹a⁻¹y + e` can both be conjugate to the reversal exactly when
`u = −1`. This generalises `Folder123KostantOuter.no_affine_pair` (Hua's Theorem 10.1, `u = 1`)
to every cyclotomic multiplier. -/
@[montpellier "123, 21–22"]
theorem odd_twisted_affine_pair_iff (hn : Odd n) (hn1 : 1 < n) (u : (ZMod n)ˣ) :
    (∃ (a : (ZMod n)ˣ) (b e : ZMod n), (ConjRev fun x => (a : ZMod n) * x + b) ∧
      ConjRev fun y => -(((u⁻¹ : (ZMod n)ˣ) : ZMod n) * ((a⁻¹ : (ZMod n)ˣ) : ZMod n)) * y + e) ↔
    u = -1 := by
  constructor
  · rintro ⟨a, b, e, h1, h2⟩
    have ha := slope_eq_neg_one hn hn1 h1
    have hs : ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * ((a⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
      linear_combination -(slope_eq_neg_one hn hn1 h2)
    have key : (u : ZMod n) * a = 1 := by
      linear_combination (-((u : ZMod n) * a)) * hs +
        ((a : ZMod n) * ((a⁻¹ : (ZMod n)ˣ) : ZMod n)) * Units.mul_inv u + Units.mul_inv a
    have hm : ((-1 : (ZMod n)ˣ) : ZMod n) = -1 := by simp
    exact Units.ext (by rw [hm]; linear_combination -key + (u : ZMod n) * ha)
  · rintro rfl
    refine ⟨-1, 0, 0, ?_, ?_⟩ <;>
      refine (congrArg ConjRev (funext fun x => ?_)).mpr (conjRev_neg hn 0) <;> simp

/-- The case `u = 1` (the split form, Hua's Theorem 10.1): no pair for `n > 1` odd. -/
@[montpellier "123, 21–22"]
theorem odd_untwisted_no_pair (hn : Odd n) (hn1 : 1 < n) :
    ¬ ∃ (a : (ZMod n)ˣ) (b e : ZMod n), (ConjRev fun x => (a : ZMod n) * x + b) ∧
      ConjRev fun y => -((a⁻¹ : (ZMod n)ˣ) : ZMod n) * y + e := by
  rintro ⟨a, b, e, h1, h2⟩
  have h := (odd_twisted_affine_pair_iff hn hn1 1).1 ⟨a, b, e, h1, by simpa using h2⟩
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    have := congrArg Units.val h
    simp only [Units.val_one, Units.val_neg] at this
    push_cast; linear_combination this
  rw [ZMod.natCast_eq_zero_iff] at h2
  obtain ⟨l, rfl⟩ := hn
  have := Nat.le_of_dvd (by norm_num) h2
  omega

end Odd

/-! ### Theorem 5 and Corollary 6 for `3 ≤ n ≤ 48`, by computation -/

section Counts

/-- `f` is an involution of `{0, …, n − 1}` with `n % 2` fixed points, i.e. has the cycle type of
the reversal `r(i) = n − 1 − i`. -/
def revLike (n : ℕ) (f : ℕ → ℕ) : Bool :=
  (List.range n).all (fun j => f (f j) == j) &&
    ((List.range n).filter fun j => f j == j).length == n % 2

/-- The inverse of `a` modulo `n` (`0` if there is none). -/
def invMod (n a : ℕ) : ℕ := ((List.range n).find? fun x => a * x % n == 1).getD 0

/-- The units modulo `n`, as natural numbers below `n`. -/
def unitsMod (n : ℕ) : List ℕ := (List.range n).filter fun a => Nat.gcd a n == 1

/-- The number of translations `b` for which `x ↦ ax + b` is conjugate to the reversal. -/
def slopeCount (n a : ℕ) : ℕ :=
  ((List.range n).filter fun b => revLike n fun j => (a * j + b) % n).length

/-- The second slope `−u⁻¹a⁻¹` of (5), modulo `n`. -/
def twistSlope (n u a : ℕ) : ℕ := (n - invMod n u * invMod n a % n) % n

/-- The number of triples `(a, b, e)`, `a` a unit, for which both maps of (5),
`x ↦ ax + b` and `y ↦ −u⁻¹a⁻¹y + e`, are conjugate to the reversal. -/
def triples (n u : ℕ) : ℕ :=
  let cs := (List.range n).map (slopeCount n)
  ((unitsMod n).map fun a => cs.getD a 0 * cs.getD (twistSlope n u a) 0).sum

/-- `Z_n = 2^⌊n/2⌋ ⌊n/2⌋!`, the order of the centraliser of the reversal in `S_n`. -/
def Zn (n : ℕ) : ℕ := 2 ^ (n / 2) * (n / 2).factorial

/-- The number of rational classes read off the triples: `Z_n² · #triples / (n² φ(n))` (proof of
Corollary 6: each admissible pair of affine maps has `Z_n²` pairs of conjugating orderings, and
the action (4) is free of order `n²φ(n)`). -/
def classes (n u : ℕ) : ℕ := Zn n ^ 2 * triples n u / (n ^ 2 * Nat.totient n)

/-- A naive primality test. -/
def isPrime (p : ℕ) : Bool := 2 ≤ p && (List.range p).all fun d => d < 2 || p % d != 0

/-- The full power of `p` dividing `n` (for `n ≥ 1`), by repeated division. -/
def ppart (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, n => if n % p == 0 then p * ppart p k (n / p) else 1

/-- The full prime-power factors `q ∥ n`. -/
def ppFactors (n : ℕ) : List ℕ :=
  ((List.range (n + 1)).filter fun p => isPrime p && n % p == 0).map fun p => ppart p n n

/-- The table before Corollary 6: `P_q(u)` (and `0` when `u ≢ ±1 mod q`). -/
def Pq (q u : ℕ) : ℕ :=
  if q % 2 == 1 then
    (if u % q == 1 then 2 * q else if u % q == q - 1 then 1 + q ^ 2 else 0)
  else if q == 2 then 1
  else if u % q == 1 then q else if u % q == q - 1 then 1 + (q / 2) ^ 2 else 0

/-- The existence condition of Theorem 5: `u = −1 mod n` for `n` odd, `u = ±1` modulo each full
prime-power factor for `n` even. -/
def exists5 (n u : ℕ) : Bool :=
  if n % 2 == 1 then u % n == n - 1
  else (ppFactors n).all fun q => u % q == 1 % q || u % q == q - 1

/-- The count of Corollary 6. -/
def formula (n u : ℕ) : ℕ :=
  if n % 2 == 1 then (if u % n == n - 1 then Zn n ^ 2 / Nat.totient n else 0)
  else Zn n ^ 2 * ((ppFactors n).map (Pq · u)).prod / (n ^ 2 * Nat.totient n)

/-- For one `n`: for every unit `u`, some triple exists exactly under the condition of
Theorem 5; for even `n` the slopes `a` admitting a translation are exactly the units that are
`±1` at each prime-power factor; the division by `n²φ(n)` is exact; and the count equals the
formula of Corollary 6. -/
def check6 (n : ℕ) : Bool :=
  let cs := (List.range n).map (slopeCount n)
  (unitsMod n).all fun u =>
    ((0 < triples n u) == exists5 n u) &&
    (n % 2 == 1 || ((0 < cs.getD u 0) == exists5 n u)) &&
    (Zn n ^ 2 * triples n u % (n ^ 2 * Nat.totient n) == 0) &&
    (classes n u == formula n u) &&
    (u % n == 1 % n || formula n u % 2 == 0)

set_option maxRecDepth 100000 in
/-- **Theorem 5 and Corollary 6**, `3 ≤ n ≤ 12` (see `check6`). -/
@[montpellier "123, 21–22"]
theorem check6_le_12 : ∀ n ∈ List.range' 3 10, check6 n = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- **Theorem 5 and Corollary 6**, `13 ≤ n ≤ 24`. -/
@[montpellier "123, 21–22"]
theorem check6_le_24 : ∀ n ∈ List.range' 13 12, check6 n = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- **Theorem 5 and Corollary 6**, `25 ≤ n ≤ 36`. -/
@[montpellier "123, 21–22"]
theorem check6_le_36 : ∀ n ∈ List.range' 25 12, check6 n = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- **Theorem 5 and Corollary 6**, `37 ≤ n ≤ 42`. -/
@[montpellier "123, 21–22"]
theorem check6_le_42 : ∀ n ∈ List.range' 37 6, check6 n = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- **Theorem 5 and Corollary 6**, `43 ≤ n ≤ 48`. -/
@[montpellier "123, 21–22"]
theorem check6_le_48 : ∀ n ∈ List.range' 43 6, check6 n = true := by decide +kernel


/-- The table after Corollary 6, and its example: for `E = ℚ(ζ₈)` over `k = ℚ(i)` the
multiplier is `u = 5` (`ζ ↦ ζ⁵` fixes `i = ζ²`), which gives no rational quadruple. -/
@[montpellier "123, 21–22"]
theorem table : formula 3 1 = 0 ∧ formula 3 2 = 2 ∧ formula 4 1 = 8 ∧ formula 4 3 = 10 ∧
    formula 5 1 = 0 ∧ formula 5 4 = 16 ∧ formula 8 1 = 4608 ∧ formula 8 3 = 0 ∧
    formula 8 5 = 0 ∧ formula 8 7 = 9792 ∧ 5 * 2 % 8 = 2 := by
  decide

/-- The permutations of `{0, …, k − 1}`, as lists (`π i` is the `i`-th entry). -/
def perms : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (perms k).flatMap fun l => (List.range (k + 1)).map fun i => l.take i ++ k :: l.drop i

/-- The pairs of orderings `(π, σ)` whose inner class is fixed by `D ∘ u`: some `(a, b, d)` in
`U × I²` has `aπ + b = π ∘ r` and `a⁻¹σ + d = −u σ ∘ r`. -/
def fixedPairs (n u : ℕ) : ℕ :=
  ((perms n).flatMap fun π => (perms n).map fun σ => (π, σ)).countP fun P =>
    (unitsMod n).any fun a => (List.range n).any fun b => (List.range n).any fun d =>
      P.1.map (fun x => (a * x + b) % n) == P.1.reverse &&
        P.2.map (fun x => (invMod n a * x + d) % n) ==
          P.2.reverse.map fun x => (n - u * x % n) % n

set_option maxRecDepth 100000 in
/-- Corollary 6 against brute force over all `(n!)²` pairs of orderings, `n = 3, 4`: the fixed
pairs number `n²φ(n)` times the count of the paper. -/
@[montpellier "123, 21–22"]
theorem fixedPairs_small : (unitsMod 3).all (fun u => fixedPairs 3 u == 9 * 2 * formula 3 u) ∧
    (unitsMod 4).all (fun u => fixedPairs 4 u == 16 * 2 * formula 4 u) := by
  decide +kernel

end Counts

/-! ### Theorem 3 over `𝔽_q`: the count of rational inner classes -/

section FiniteField

variable (F : Type*) [Field F] [Fintype F]

/-- A finite field with `q` elements has `φ(h)` primitive `h`-th roots of unity if `h ∣ q − 1`,
and none otherwise. -/
theorem card_primitiveRoots_finiteField {h : ℕ} (hh : 0 < h) :
    (primitiveRoots h F).card = if h ∣ Fintype.card F - 1 then h.totient else 0 := by
  classical
  split_ifs with hd
  · rw [← Fintype.card_units] at hd
    have hpos : 0 < (Finset.univ.filter fun g : Fˣ => orderOf g = h).card := by
      rw [IsCyclic.card_orderOf_eq_totient hd]; exact Nat.totient_pos.2 hh
    obtain ⟨g, hg⟩ := Finset.card_pos.1 hpos
    have hg' : IsPrimitiveRoot (g : F) h :=
      IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.iff_orderOf.2 (Finset.mem_filter.1 hg).2)
    exact hg'.card_primitiveRoots
  · refine Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem fun ζ hζ => hd ?_)
    have hζ' := (mem_primitiveRoots hh).1 hζ
    rw [← Fintype.card_units, ← IsPrimitiveRoot.iff_orderOf.1 (hζ'.isUnit_unit hh.ne')]
    exact orderOf_dvd_card

/-- The scheme of inner classes is `m/φ(h)` copies of `Spec ℤ[1/h][ζ_h]`: the division is exact
in every type of rank at most `8` and in the exceptional types (`m = |W|²/(hzφ(h))`). -/
@[montpellier "123, 34"]
theorem totient_dvd_number :
    (∀ k ∈ Finset.Icc 1 8, (dataA k).2.1.totient ∣ number (dataA k)) ∧
    (∀ k ∈ Finset.Icc 2 8, (dataB k).2.1.totient ∣ number (dataB k)) ∧
    (∀ k ∈ Finset.Icc 3 8, (dataC k).2.1.totient ∣ number (dataC k)) ∧
    (∀ k ∈ Finset.Icc 4 8, (dataD k).2.1.totient ∣ number (dataD k)) ∧
    dataE6.2.1.totient ∣ number dataE6 ∧ dataE7.2.1.totient ∣ number dataE7 ∧
    dataE8.2.1.totient ∣ number dataE8 ∧ dataF4.2.1.totient ∣ number dataF4 ∧
    dataG2.2.1.totient ∣ number dataG2 := by
  decide

/-- **Theorem 3 over `𝔽_q`** (arithmetic part): `m/φ(h)` components, each a copy of
`Spec ℤ[1/h][ζ_h]`, whose `𝔽_q`-points are the primitive `h`-th roots of unity of `𝔽_q`, give
`m` rational inner classes when `q ≡ 1 mod h` and none otherwise. Here `d = (|W|, h, z)` and
`m = number d`. -/
@[montpellier "123, 34"]
theorem fq_count (d : ℕ × ℕ × ℕ) (hh : 0 < d.2.1) (hd : d.2.1.totient ∣ number d) :
    number d / d.2.1.totient * (primitiveRoots d.2.1 F).card =
      if d.2.1 ∣ Fintype.card F - 1 then number d else 0 := by
  rw [card_primitiveRoots_finiteField F hh]
  split_ifs
  · exact Nat.div_mul_cancel hd
  · rfl

/-- The same with a marked principal generator: `m` components, `mφ(h)` rational classes when
`q ≡ 1 mod h`, none otherwise. -/
@[montpellier "123, 34"]
theorem fq_count_marked (d : ℕ × ℕ × ℕ) (hh : 0 < d.2.1) :
    number d * (primitiveRoots d.2.1 F).card =
      if d.2.1 ∣ Fintype.card F - 1 then number d * d.2.1.totient else 0 := by
  rw [card_primitiveRoots_finiteField F hh]
  split_ifs <;> simp

/-- After Corollary 6: over `𝔽_2`, two classes for the quasi-split unitary form of `PGL_3`
(`u = 2 ≡ −1 mod 3`, `3 ∣ 2² − 1`) and none for the split form (`3 ∤ 2 − 1`). -/
theorem F2_PGL3 : formula 3 (2 % 3) = 2 ∧ 3 ∣ 2 ^ 2 - 1 ∧ ¬ (3 ∣ 2 - 1) ∧
    number (dataA 2) = 2 := by
  decide

end FiniteField

/-! ### Corollary 7: the cyclotomic action on inner classes of orderings -/

section Labels

variable {n : ℕ}

/-- A pair of orderings: `π` of the coordinate lines, `σ` of the Fourier lines. -/
abbrev Ord2 (n : ℕ) := (Fin n → ZMod n) × (Fin n → ZMod n)

/-- `Q` lies in the inner class of `P`: `Q = (aπ + b, a⁻¹σ + d)` for some `(a, b, d)` (4). -/
def Rel (P Q : Ord2 n) : Prop :=
  ∃ (a : (ZMod n)ˣ) (b d : ZMod n), (∀ i, Q.1 i = a * P.1 i + b) ∧
    ∀ i, Q.2 i = ((a⁻¹ : (ZMod n)ˣ) : ZMod n) * P.2 i + d

/-- The Galois automorphism of cyclotomic multiplier `u`: `(π, σ) ↦ (π, uσ)`. -/
def cyc (u : (ZMod n)ˣ) (P : Ord2 n) : Ord2 n := (P.1, fun i => u * P.2 i)

/-- Transpose-inverse: `D(π, σ) = (π ∘ r, −σ ∘ r)`. -/
def dual (P : Ord2 n) : Ord2 n := (fun i => P.1 i.rev, fun i => -P.2 i.rev)

theorem rel_symm {P Q : Ord2 n} (h : Rel P Q) : Rel Q P := by
  obtain ⟨a, b, d, h1, h2⟩ := h
  refine ⟨a⁻¹, -((a⁻¹ : (ZMod n)ˣ) : ZMod n) * b, -(a : ZMod n) * d, fun i => ?_, fun i => ?_⟩
  · rw [h1]; linear_combination (-P.1 i) * Units.inv_mul a
  · rw [h2, inv_inv]; linear_combination (-P.2 i) * Units.mul_inv a

theorem rel_trans {P Q R : Ord2 n} (h : Rel P Q) (h' : Rel Q R) : Rel P R := by
  obtain ⟨a, b, d, h1, h2⟩ := h
  obtain ⟨a', b', d', h1', h2'⟩ := h'
  refine ⟨a' * a, a' * b + b', ((a'⁻¹ : (ZMod n)ˣ) : ZMod n) * d + d', fun i => ?_, fun i => ?_⟩
  · rw [h1', h1, Units.val_mul]; ring
  · rw [h2', h2, mul_inv_rev, Units.val_mul]; ring

theorem rel_cyc {P Q : Ord2 n} (u : (ZMod n)ˣ) (h : Rel P Q) : Rel (cyc u P) (cyc u Q) := by
  obtain ⟨a, b, d, h1, h2⟩ := h
  exact ⟨a, b, u * d, h1, fun i => by simp only [cyc]; rw [h2]; ring⟩

theorem rel_dual {P Q : Ord2 n} (h : Rel P Q) : Rel (dual P) (dual Q) := by
  obtain ⟨a, b, d, h1, h2⟩ := h
  exact ⟨a, b, -d, fun i => h1 i.rev, fun i => by simp only [dual]; rw [h2]; ring⟩

theorem cyc_cyc (u v : (ZMod n)ˣ) (P : Ord2 n) : cyc u (cyc v P) = cyc (u * v) P := by
  simp only [cyc, Units.val_mul, mul_assoc]

theorem cyc_dual (u : (ZMod n)ˣ) (P : Ord2 n) : cyc u (dual P) = dual (cyc u P) := by
  simp only [cyc, dual, mul_neg]

theorem dual_dual (P : Ord2 n) : dual (dual P) = P := by
  simp [dual]

/-- The action of `U` on inner classes is free: if `(π, uσ)` is in the class of `(π, σ)`, with
`π`, `σ` onto, then `u = 1`. -/
@[montpellier "123, 21–22"]
theorem cyc_free {P : Ord2 n} (h1 : Function.Surjective P.1) (h2 : Function.Surjective P.2)
    {u : (ZMod n)ˣ} (h : Rel P (cyc u P)) : u = 1 := by
  obtain ⟨a, b, d, ha, hd⟩ := h
  obtain ⟨i₀, hi₀⟩ := h1 0
  obtain ⟨i₁, hi₁⟩ := h1 1
  obtain ⟨j₀, hj₀⟩ := h2 0
  obtain ⟨j₁, hj₁⟩ := h2 1
  have hb : b = 0 := by
    have := ha i₀; simp only [cyc] at this; rw [hi₀] at this; simpa using this.symm
  have ha1 : (a : ZMod n) = 1 := by
    have := ha i₁; simp only [cyc] at this; rw [hi₁, hb] at this; simpa using this.symm
  have hai : ((a⁻¹ : (ZMod n)ˣ) : ZMod n) = 1 := by
    rw [show a = 1 from Units.ext (by simpa using ha1)]; simp
  have hd0 : d = 0 := by
    have := hd j₀; simp only [cyc] at this; rw [hj₀] at this; simpa using this.symm
  have := hd j₁
  simp only [cyc] at this
  rw [hj₁, hai, hd0] at this
  exact Units.ext (by simpa using this)

/-- **Corollary 7, combinatorial core.** If `uP` and `u'P` are both in the class of `DP`, then
`u = u'`: at most one multiplier exchanges `P` and `DP`. -/
@[montpellier "123, 21–22"]
theorem unique_multiplier {P : Ord2 n} (h1 : Function.Surjective P.1)
    (h2 : Function.Surjective P.2) {u u' : (ZMod n)ˣ} (hu : Rel (cyc u P) (dual P))
    (hu' : Rel (cyc u' P) (dual P)) : u = u' := by
  have h := rel_cyc u'⁻¹ (rel_trans hu (rel_symm hu'))
  rw [cyc_cyc, cyc_cyc, inv_mul_cancel, show cyc 1 P = P by simp [cyc]] at h
  have := cyc_free h1 h2 (rel_symm h)
  rw [inv_mul_eq_one] at this
  exact this.symm

/-- **Corollary 7, combinatorial core.** A multiplier `u` with `uP` in the class of `DP` has
order dividing two. -/
@[montpellier "123, 21–22"]
theorem multiplier_sq {P : Ord2 n} (h1 : Function.Surjective P.1)
    (h2 : Function.Surjective P.2) {u : (ZMod n)ˣ} (hu : Rel (cyc u P) (dual P)) : u * u = 1 := by
  have h := rel_trans (rel_cyc u hu) (by rw [cyc_dual]; exact rel_dual hu)
  rw [cyc_cyc, dual_dual] at h
  exact cyc_free h1 h2 (rel_symm h)

end Labels

/-! ### The Fourier vectors under the cyclotomic action and under transposition -/

section Fourier

open Alderliefste2612_01513

variable {F : Type*} [Field F] {n : ℕ} [NeZero n] {ζ : F}

omit [NeZero n] in
/-- The automorphism `ζ ↦ ζ^u` sends `v_s = Σ_j ζ^{js} e_j` to `v_{us}`: on Fourier labels the
cyclotomic multiplier acts by `σ ↦ uσ`. -/
@[montpellier "123, 21–22"]
theorem fvec_pow (hζ : IsPrimitiveRoot ζ n) (u s : ZMod n) :
    fvec (ζ ^ u.val) s = fvec ζ (u * s) := by
  funext j
  simp only [fvec, ex]
  rw [← pow_mul, show j * (u * s) = u * (j * s) by ring, ZMod.val_mul u (j * s), pow_mod_of hζ]

/-- `v_sᵀ v_t = n · [s + t = 0]`: transposition pairs the Fourier line `s` with `−s`. -/
@[montpellier "123, 21–22"]
theorem fvec_dotProduct (hζ : IsPrimitiveRoot ζ n) (s t : ZMod n) :
    fvec ζ s ⬝ᵥ fvec ζ t = if s + t = 0 then (n : F) else 0 := by
  simp only [dotProduct, fvec]
  simp_rw [← ex_add hζ, show ∀ j : ZMod n, j * s + j * t = (s + t) * j from fun j => by ring]
  exact sum_ex_mul hζ (s + t)

end Fourier

/-! ### The `E₆` certificate in the proof of Theorem 4 -/

section E6

/-- Integer `6 × 6` matrices, as lists of rows. -/
abbrev IMat := List (List ℤ)

/-- The neighbours in the `E₆` diagram: the chain `0, 1, 2, 3, 4` and `5` joined to `2`. -/
def e6adj : ℕ → List ℕ
  | 0 => [1] | 1 => [0, 2] | 2 => [1, 3, 5] | 3 => [2, 4] | 4 => [3] | 5 => [2] | _ => []

/-- The diagram involution `δ = (0 4)(1 3)`. -/
def e6delta : ℕ → ℕ
  | 0 => 4 | 1 => 3 | 3 => 1 | 4 => 0 | i => i

/-- The simple reflection `s_i` in the simple-root basis: `v_i ↦ −v_i + Σ_{j∼i} v_j`. -/
def simpleRefl (i : ℕ) : IMat :=
  (List.range 6).map fun r => (List.range 6).map fun c =>
    if r == i then (if c == i then -1 else if (e6adj i).contains c then 1 else 0)
    else if r == c then 1 else 0

/-- The identity matrix. -/
def idM : IMat := (List.range 6).map fun r => (List.range 6).map fun c => if r == c then 1 else 0

/-- The matrix product. -/
def mmul (A B : IMat) : IMat :=
  let Bt := (List.range 6).map fun j => B.map (·.getD j 0)
  A.map fun row => Bt.map fun col => (List.zipWith (· * ·) row col).sum

/-- The Coxeter element `C = s₀ s₄ s₁ s₃ s₂ s₅` (bracketed to keep the kernel's evaluation
shallow). -/
def coxC : IMat :=
  mmul (mmul (mmul (simpleRefl 0) (simpleRefl 4)) (mmul (simpleRefl 1) (simpleRefl 3)))
    (mmul (simpleRefl 2) (simpleRefl 5))

/-- `s_i M`: the row `i` of `M` becomes `−M_i + Σ_{j∼i} M_j` (the paper's description of `s_i`,
applied to the columns of `M`). -/
def lmulRefl (i : ℕ) (M : IMat) : IMat :=
  (List.range 6).map fun r => if r == i then
    (List.range 6).map fun c =>
      -(M.getD i []).getD c 0 + ((e6adj i).map fun j => (M.getD j []).getD c 0).sum
    else M.getD r []

/-- `M s_i`: the column `i` of `M` changes sign and is added to the columns `c ∼ i`. -/
def rmulRefl (M : IMat) (i : ℕ) : IMat :=
  M.map fun row => (List.range 6).map fun c =>
    if c == i then -row.getD i 0
    else if (e6adj i).contains c then row.getD c 0 + row.getD i 0 else row.getD c 0

/-- One step of the closure: `(d, d⁻¹) ↦ (s_{δi} d s_i, s_i d⁻¹ s_{δi})`. -/
def stepE6 (i : ℕ) (x : IMat × IMat) : IMat × IMat :=
  (rmulRefl (lmulRefl (e6delta i) x.1) i, rmulRefl (lmulRefl i x.2) (e6delta i))

/-- Entries 0 to 8 of `defects`. -/
def defects0 : List (IMat × IMat) := [
  ([[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0],
    [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]],
   [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0],
    [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]),
  ([[-1, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0],
    [0, 0, 0, 1, 0, 0], [0, 0, 0, 1, -1, 0], [0, 0, 0, 0, 0, 1]],
   [[-1, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0],
    [0, 0, 0, 1, 0, 0], [0, 0, 0, 1, -1, 0], [0, 0, 0, 0, 0, 1]]),
  ([[1, 0, 0, 0, 0, 0], [1, -1, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0],
    [0, 0, 1, -1, 1, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]],
   [[1, 0, 0, 0, 0, 0], [1, -1, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0],
    [0, 0, 1, -1, 1, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]),
  ([[0, -1, 1, 0, 0, 0], [1, -1, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0],
    [0, 0, 1, 0, -1, 0], [0, 0, 0, 1, -1, 0], [0, 0, 0, 0, 0, 1]],
   [[-1, 1, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0],
    [0, 0, 1, -1, 1, 0], [0, 0, 1, -1, 0, 0], [0, 0, 0, 0, 0, 1]]),
  ([[-1, 1, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0],
    [0, 0, 1, -1, 1, 0], [0, 0, 1, -1, 0, 0], [0, 0, 0, 0, 0, 1]],
   [[0, -1, 1, 0, 0, 0], [1, -1, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0],
    [0, 0, 1, 0, -1, 0], [0, 0, 0, 1, -1, 0], [0, 0, 0, 0, 0, 1]]),
  ([[1, 0, 0, 0, 0, 0], [1, 0, -1, 1, 0, 1], [1, 0, -1, 0, 1, 2],
    [0, 1, -1, 0, 1, 1], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]],
   [[1, 0, 0, 0, 0, 0], [1, 0, -1, 1, 0, 1], [1, 0, -1, 0, 1, 2],
    [0, 1, -1, 0, 1, 1], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]),
  ([[0, -1, 1, 0, 0, 0], [-1, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0],
    [0, 0, 1, 0, -1, 0], [0, 0, 1, -1, 0, 0], [0, 0, 0, 0, 0, 1]],
   [[0, -1, 1, 0, 0, 0], [-1, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0],
    [0, 0, 1, 0, -1, 0], [0, 0, 1, -1, 0, 0], [0, 0, 0, 0, 0, 1]]),
  ([[0, 0, -1, 1, 0, 1], [1, 0, -1, 1, 0, 1], [1, 0, -1, 1, -1, 2],
    [0, 1, -1, 1, -1, 1], [0, 0, 0, 1, -1, 0], [0, 0, 0, 0, 0, 1]],
   [[-1, 1, 0, 0, 0, 0], [-1, 1, -1, 1, 0, 1], [-1, 1, -1, 0, 1, 2],
    [0, 1, -1, 0, 1, 1], [0, 1, -1, 0, 0, 1], [0, 0, 0, 0, 0, 1]]),
  ([[-1, 1, 0, 0, 0, 0], [-1, 1, -1, 1, 0, 1], [-1, 1, -1, 0, 1, 2],
    [0, 1, -1, 0, 1, 1], [0, 1, -1, 0, 0, 1], [0, 0, 0, 0, 0, 1]],
   [[0, 0, -1, 1, 0, 1], [1, 0, -1, 1, 0, 1], [1, 0, -1, 1, -1, 2],
    [0, 1, -1, 1, -1, 1], [0, 0, 0, 1, -1, 0], [0, 0, 0, 0, 0, 1]])]

/-- Entries 9 to 17 of `defects`. -/
def defects1 : List (IMat × IMat) := [
  ([[1, 0, 0, 0, 0, 0], [1, 0, 0, 1, 0, -1], [1, 0, 1, 0, 1, -2],
    [0, 1, 0, 0, 1, -1], [0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 1, -1]],
   [[1, 0, 0, 0, 0, 0], [1, 0, 0, 1, 0, -1], [1, 0, 1, 0, 1, -2],
    [0, 1, 0, 0, 1, -1], [0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 1, -1]]),
  ([[0, 0, -1, 1, 0, 1], [-1, 1, -1, 1, 0, 1], [-1, 1, -1, 1, -1, 2],
    [0, 1, -1, 1, -1, 1], [0, 1, -1, 0, 0, 1], [0, 0, 0, 0, 0, 1]],
   [[0, 0, -1, 1, 0, 1], [-1, 1, -1, 1, 0, 1], [-1, 1, -1, 1, -1, 2],
    [0, 1, -1, 1, -1, 1], [0, 1, -1, 0, 0, 1], [0, 0, 0, 0, 0, 1]]),
  ([[0, 0, 0, -1, 1, 1], [0, 0, 0, -1, 0, 2], [1, 0, 0, -1, 0, 2],
    [0, 1, 0, -1, 0, 1], [0, 0, 1, -1, 0, 0], [0, 0, 0, 0, 0, 1]],
   [[0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 1], [0, -1, 0, 0, 1, 2],
    [0, -1, 0, 0, 0, 2], [1, -1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1]]),
  ([[0, 0, 0, 1, 0, -1], [1, 0, 0, 1, 0, -1], [1, 0, 1, 1, -1, -2],
    [0, 1, 0, 1, -1, -1], [0, 0, 0, 1, -1, 0], [1, 0, 0, 1, -1, -1]],
   [[-1, 1, 0, 0, 0, 0], [-1, 1, 0, 1, 0, -1], [-1, 1, 1, 0, 1, -2],
    [0, 1, 0, 0, 1, -1], [0, 1, 0, 0, 0, -1], [-1, 1, 0, 0, 1, -1]]),
  ([[0, -1, 1, 0, 0, 0], [0, -1, 0, 1, 0, 1], [0, -1, 0, 0, 1, 2],
    [0, -1, 0, 0, 0, 2], [1, -1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1]],
   [[0, 0, 0, -1, 1, 1], [0, 0, 0, -1, 0, 2], [1, 0, 0, -1, 0, 2],
    [0, 1, 0, -1, 0, 1], [0, 0, 1, -1, 0, 0], [0, 0, 0, 0, 0, 1]]),
  ([[-1, 1, 0, 0, 0, 0], [-1, 1, 0, 1, 0, -1], [-1, 1, 1, 0, 1, -2],
    [0, 1, 0, 0, 1, -1], [0, 1, 0, 0, 0, -1], [-1, 1, 0, 0, 1, -1]],
   [[0, 0, 0, 1, 0, -1], [1, 0, 0, 1, 0, -1], [1, 0, 1, 1, -1, -2],
    [0, 1, 0, 1, -1, -1], [0, 0, 0, 1, -1, 0], [1, 0, 0, 1, -1, -1]]),
  ([[0, 0, -1, 1, 0, 1], [0, -1, 0, 1, 0, 1], [0, -1, 0, 1, -1, 2],
    [0, -1, 0, 0, 0, 2], [1, -1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1]],
   [[0, 0, 0, -1, 1, 1], [0, 0, 0, -1, 0, 2], [-1, 1, 0, -1, 0, 2],
    [0, 1, 0, -1, 0, 1], [0, 1, -1, 0, 0, 1], [0, 0, 0, 0, 0, 1]]),
  ([[0, 0, 0, -1, 1, 1], [0, 0, 0, -1, 0, 2], [-1, 1, 0, -1, 0, 2],
    [0, 1, 0, -1, 0, 1], [0, 1, -1, 0, 0, 1], [0, 0, 0, 0, 0, 1]],
   [[0, 0, -1, 1, 0, 1], [0, -1, 0, 1, 0, 1], [0, -1, 0, 1, -1, 2],
    [0, -1, 0, 0, 0, 2], [1, -1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1]]),
  ([[0, 0, 0, 1, 0, -1], [-1, 1, 0, 1, 0, -1], [-1, 1, 1, 1, -1, -2],
    [0, 1, 0, 1, -1, -1], [0, 1, 0, 0, 0, -1], [-1, 1, 0, 1, -1, -1]],
   [[0, 0, 0, 1, 0, -1], [-1, 1, 0, 1, 0, -1], [-1, 1, 1, 1, -1, -2],
    [0, 1, 0, 1, -1, -1], [0, 1, 0, 0, 0, -1], [-1, 1, 0, 1, -1, -1]])]

/-- Entries 18 to 26 of `defects`. -/
def defects2 : List (IMat × IMat) := [
  ([[0, 0, 1, -1, 1, -1], [0, 0, 2, -1, 0, -2], [1, 0, 2, -1, 0, -2],
    [0, 1, 1, -1, 0, -1], [0, 0, 1, -1, 0, 0], [1, 0, 1, -1, 0, -1]],
   [[0, -1, 1, 0, 0, 0], [0, -1, 1, 1, 0, -1], [0, -1, 2, 0, 1, -2],
    [0, -1, 2, 0, 0, -2], [1, -1, 1, 0, 0, -1], [0, -1, 1, 0, 1, -1]]),
  ([[0, -1, 1, 0, 0, 0], [0, -1, 1, 1, 0, -1], [0, -1, 2, 0, 1, -2],
    [0, -1, 2, 0, 0, -2], [1, -1, 1, 0, 0, -1], [0, -1, 1, 0, 1, -1]],
   [[0, 0, 1, -1, 1, -1], [0, 0, 2, -1, 0, -2], [1, 0, 2, -1, 0, -2],
    [0, 1, 1, -1, 0, -1], [0, 0, 1, -1, 0, 0], [1, 0, 1, -1, 0, -1]]),
  ([[0, 0, 0, -1, 1, 1], [0, 0, 0, -1, 0, 2], [0, -1, 1, -1, 0, 2],
    [0, -1, 0, 0, 0, 2], [1, -1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1]],
   [[0, 0, 0, -1, 1, 1], [0, 0, 0, -1, 0, 2], [0, -1, 1, -1, 0, 2],
    [0, -1, 0, 0, 0, 2], [1, -1, 0, 0, 0, 1], [0, 0, 0, 0, 0, 1]]),
  ([[0, 0, 0, 1, 0, -1], [0, -1, 1, 1, 0, -1], [0, -1, 2, 1, -1, -2],
    [0, -1, 2, 0, 0, -2], [1, -1, 1, 0, 0, -1], [0, -1, 1, 1, -1, -1]],
   [[0, 0, 1, -1, 1, -1], [0, 0, 2, -1, 0, -2], [-1, 1, 2, -1, 0, -2],
    [0, 1, 1, -1, 0, -1], [0, 1, 0, 0, 0, -1], [-1, 1, 1, -1, 0, -1]]),
  ([[0, 0, 1, -1, 1, -1], [0, 0, 2, -1, 0, -2], [-1, 1, 2, -1, 0, -2],
    [0, 1, 1, -1, 0, -1], [0, 1, 0, 0, 0, -1], [-1, 1, 1, -1, 0, -1]],
   [[0, 0, 0, 1, 0, -1], [0, -1, 1, 1, 0, -1], [0, -1, 2, 1, -1, -2],
    [0, -1, 2, 0, 0, -2], [1, -1, 1, 0, 0, -1], [0, -1, 1, 1, -1, -1]]),
  ([[0, 1, -1, 0, 1, 0], [0, 2, -2, 1, 0, 0], [0, 3, -2, 0, 0, 0],
    [0, 2, -1, 0, 0, 0], [0, 1, -1, 0, 0, 1], [1, 1, -1, 0, 0, 0]],
   [[0, 0, -1, 1, 0, 1], [0, 0, -1, 2, 0, 0], [0, 0, -2, 3, 0, 0],
    [0, 1, -2, 2, 0, 0], [1, 0, -1, 1, 0, 0], [0, 0, -1, 1, 1, 0]]),
  ([[0, 0, -1, 1, 0, 1], [0, 0, -1, 2, 0, 0], [0, 0, -2, 3, 0, 0],
    [0, 1, -2, 2, 0, 0], [1, 0, -1, 1, 0, 0], [0, 0, -1, 1, 1, 0]],
   [[0, 1, -1, 0, 1, 0], [0, 2, -2, 1, 0, 0], [0, 3, -2, 0, 0, 0],
    [0, 2, -1, 0, 0, 0], [0, 1, -1, 0, 0, 1], [1, 1, -1, 0, 0, 0]]),
  ([[0, 0, 1, -1, 1, -1], [0, 0, 2, -1, 0, -2], [0, -1, 3, -1, 0, -2],
    [0, -1, 2, 0, 0, -2], [1, -1, 1, 0, 0, -1], [0, -1, 2, -1, 0, -1]],
   [[0, 0, 1, -1, 1, -1], [0, 0, 2, -1, 0, -2], [0, -1, 3, -1, 0, -2],
    [0, -1, 2, 0, 0, -2], [1, -1, 1, 0, 0, -1], [0, -1, 2, -1, 0, -1]]),
  ([[0, 0, 0, 1, 0, -1], [0, 0, -1, 2, 0, 0], [0, 0, -2, 3, 0, 0],
    [0, 1, -2, 2, 0, 0], [1, 0, -1, 1, 0, 0], [0, 0, -1, 2, -1, 0]],
   [[0, 1, -1, 0, 1, 0], [0, 2, -2, 1, 0, 0], [0, 3, -2, 0, 0, 0],
    [0, 2, -1, 0, 0, 0], [0, 1, 0, 0, 0, -1], [-1, 2, -1, 0, 0, 0]])]

/-- Entries 27 to 35 of `defects`. -/
def defects3 : List (IMat × IMat) := [
  ([[0, 1, -1, 0, 1, 0], [0, 2, -2, 1, 0, 0], [0, 3, -2, 0, 0, 0],
    [0, 2, -1, 0, 0, 0], [0, 1, 0, 0, 0, -1], [-1, 2, -1, 0, 0, 0]],
   [[0, 0, 0, 1, 0, -1], [0, 0, -1, 2, 0, 0], [0, 0, -2, 3, 0, 0],
    [0, 1, -2, 2, 0, 0], [1, 0, -1, 1, 0, 0], [0, 0, -1, 2, -1, 0]]),
  ([[1, -1, 0, 0, 1, 0], [2, -2, 0, 1, 0, 0], [3, -3, 1, 0, 0, 0],
    [2, -2, 0, 0, 0, 1], [1, -1, 0, 0, 0, 1], [2, -1, 0, 0, 0, 0]],
   [[0, 0, 0, -1, 1, 1], [0, 0, 0, -2, 2, 1], [0, 0, 1, -3, 3, 0],
    [0, 1, 0, -2, 2, 0], [1, 0, 0, -1, 1, 0], [0, 0, 0, -1, 2, 0]]),
  ([[0, 0, 0, -1, 1, 1], [0, 0, 0, -2, 2, 1], [0, 0, 1, -3, 3, 0],
    [0, 1, 0, -2, 2, 0], [1, 0, 0, -1, 1, 0], [0, 0, 0, -1, 2, 0]],
   [[1, -1, 0, 0, 1, 0], [2, -2, 0, 1, 0, 0], [3, -3, 1, 0, 0, 0],
    [2, -2, 0, 0, 0, 1], [1, -1, 0, 0, 0, 1], [2, -1, 0, 0, 0, 0]]),
  ([[0, 1, -1, 0, 1, 0], [0, 2, -2, 1, 0, 0], [0, 2, -3, 2, 0, 0],
    [0, 1, -2, 2, 0, 0], [1, 0, -1, 1, 0, 0], [0, 1, -2, 1, 0, 1]],
   [[0, 1, -1, 0, 1, 0], [0, 2, -2, 1, 0, 0], [0, 2, -3, 2, 0, 0],
    [0, 1, -2, 2, 0, 0], [1, 0, -1, 1, 0, 0], [0, 1, -2, 1, 0, 1]]),
  ([[0, 0, 1, -1, 1, -1], [0, 0, 1, -2, 2, -1], [0, 0, 1, -3, 3, 0],
    [0, 1, 0, -2, 2, 0], [1, 0, 0, -1, 1, 0], [0, 0, 1, -2, 1, 0]],
   [[1, -1, 0, 0, 1, 0], [2, -2, 0, 1, 0, 0], [3, -3, 1, 0, 0, 0],
    [2, -2, 1, 0, 0, -1], [1, -1, 1, 0, 0, -1], [1, -2, 1, 0, 0, 0]]),
  ([[1, -1, 0, 0, 1, 0], [2, -2, 0, 1, 0, 0], [3, -3, 1, 0, 0, 0],
    [2, -2, 1, 0, 0, -1], [1, -1, 1, 0, 0, -1], [1, -2, 1, 0, 0, 0]],
   [[0, 0, 1, -1, 1, -1], [0, 0, 1, -2, 2, -1], [0, 0, 1, -3, 3, 0],
    [0, 1, 0, -2, 2, 0], [1, 0, 0, -1, 1, 0], [0, 0, 1, -2, 1, 0]]),
  ([[-1, 0, 0, 0, 1, 0], [-2, 0, 0, 1, 0, 0], [-3, 0, 1, 0, 0, 0],
    [-2, 0, 0, 0, 0, 1], [-1, 0, 0, 0, 0, 0], [-2, 1, 0, 0, 0, 0]],
   [[0, 0, 0, 0, -1, 0], [0, 0, 0, 0, -2, 1], [0, 0, 1, 0, -3, 0],
    [0, 1, 0, 0, -2, 0], [1, 0, 0, 0, -1, 0], [0, 0, 0, 1, -2, 0]]),
  ([[0, 0, 0, 0, -1, 0], [0, 0, 0, 0, -2, 1], [0, 0, 1, 0, -3, 0],
    [0, 1, 0, 0, -2, 0], [1, 0, 0, 0, -1, 0], [0, 0, 0, 1, -2, 0]],
   [[-1, 0, 0, 0, 1, 0], [-2, 0, 0, 1, 0, 0], [-3, 0, 1, 0, 0, 0],
    [-2, 0, 0, 0, 0, 1], [-1, 0, 0, 0, 0, 0], [-2, 1, 0, 0, 0, 0]]),
  ([[1, -1, 0, 0, 1, 0], [2, -2, 0, 1, 0, 0], [2, -2, -1, 2, 0, 0],
    [2, -1, -1, 1, 0, 0], [1, 0, -1, 1, 0, 0], [1, -1, -1, 1, 0, 1]],
   [[0, 1, -1, 0, 1, 0], [0, 1, -1, -1, 2, 0], [0, 2, -1, -2, 2, 0],
    [0, 1, 0, -2, 2, 0], [1, 0, 0, -1, 1, 0], [0, 1, -1, -1, 1, 1]])]

/-- Entries 36 to 44 of `defects`. -/
def defects4 : List (IMat × IMat) := [
  ([[0, 1, -1, 0, 1, 0], [0, 1, -1, -1, 2, 0], [0, 2, -1, -2, 2, 0],
    [0, 1, 0, -2, 2, 0], [1, 0, 0, -1, 1, 0], [0, 1, -1, -1, 1, 1]],
   [[1, -1, 0, 0, 1, 0], [2, -2, 0, 1, 0, 0], [2, -2, -1, 2, 0, 0],
    [2, -1, -1, 1, 0, 0], [1, 0, -1, 1, 0, 0], [1, -1, -1, 1, 0, 1]]),
  ([[0, 0, 0, 0, -1, 0], [0, 0, 1, 0, -2, -1], [0, 0, 1, 0, -3, 0],
    [0, 1, 0, 0, -2, 0], [1, 0, 0, 0, -1, 0], [0, 0, 1, -1, -1, 0]],
   [[-1, 0, 0, 0, 1, 0], [-2, 0, 0, 1, 0, 0], [-3, 0, 1, 0, 0, 0],
    [-2, 0, 1, 0, 0, -1], [-1, 0, 0, 0, 0, 0], [-1, -1, 1, 0, 0, 0]]),
  ([[-1, 0, 0, 0, 1, 0], [-2, 0, 0, 1, 0, 0], [-3, 0, 1, 0, 0, 0],
    [-2, 0, 1, 0, 0, -1], [-1, 0, 0, 0, 0, 0], [-1, -1, 1, 0, 0, 0]],
   [[0, 0, 0, 0, -1, 0], [0, 0, 1, 0, -2, -1], [0, 0, 1, 0, -3, 0],
    [0, 1, 0, 0, -2, 0], [1, 0, 0, 0, -1, 0], [0, 0, 1, -1, -1, 0]]),
  ([[-1, 0, 0, 0, 1, 0], [-2, 0, 0, 1, 0, 0], [-2, 0, -1, 2, 0, 0],
    [-2, 1, -1, 1, 0, 0], [-1, 0, 0, 0, 0, 0], [-1, 0, -1, 1, 0, 1]],
   [[0, 0, 0, 0, -1, 0], [0, 1, -1, 1, -2, 0], [0, 2, -1, 0, -2, 0],
    [0, 1, 0, 0, -2, 0], [1, 0, 0, 0, -1, 0], [0, 1, -1, 0, -1, 1]]),
  ([[1, -1, 0, 0, 1, 0], [1, -1, 0, -1, 2, 0], [2, -2, 1, -2, 2, 0],
    [2, -1, 0, -1, 1, 0], [1, 0, 0, -1, 1, 0], [1, -1, 0, -1, 1, 1]],
   [[1, -1, 0, 0, 1, 0], [1, -1, 0, -1, 2, 0], [2, -2, 1, -2, 2, 0],
    [2, -1, 0, -1, 1, 0], [1, 0, 0, -1, 1, 0], [1, -1, 0, -1, 1, 1]]),
  ([[0, 0, 0, 0, -1, 0], [0, 1, -1, 1, -2, 0], [0, 2, -1, 0, -2, 0],
    [0, 1, 0, 0, -2, 0], [1, 0, 0, 0, -1, 0], [0, 1, -1, 0, -1, 1]],
   [[-1, 0, 0, 0, 1, 0], [-2, 0, 0, 1, 0, 0], [-2, 0, -1, 2, 0, 0],
    [-2, 1, -1, 1, 0, 0], [-1, 0, 0, 0, 0, 0], [-1, 0, -1, 1, 0, 1]]),
  ([[-1, 0, 0, 0, 1, 0], [-1, 0, 0, -1, 2, 0], [-2, 0, 1, -2, 2, 0],
    [-2, 1, 0, -1, 1, 0], [-1, 0, 0, 0, 0, 0], [-1, 0, 0, -1, 1, 1]],
   [[0, 0, 0, 0, -1, 0], [1, -1, 0, 1, -2, 0], [2, -2, 1, 0, -2, 0],
    [2, -1, 0, 0, -1, 0], [1, 0, 0, 0, -1, 0], [1, -1, 0, 0, -1, 1]]),
  ([[0, 0, 0, 0, -1, 0], [1, -1, 0, 1, -2, 0], [2, -2, 1, 0, -2, 0],
    [2, -1, 0, 0, -1, 0], [1, 0, 0, 0, -1, 0], [1, -1, 0, 0, -1, 1]],
   [[-1, 0, 0, 0, 1, 0], [-1, 0, 0, -1, 2, 0], [-2, 0, 1, -2, 2, 0],
    [-2, 1, 0, -1, 1, 0], [-1, 0, 0, 0, 0, 0], [-1, 0, 0, -1, 1, 1]]),
  ([[0, 0, 0, 0, -1, 0], [-1, 0, 0, 1, -2, 0], [-2, 0, 1, 0, -2, 0],
    [-2, 1, 0, 0, -1, 0], [-1, 0, 0, 0, 0, 0], [-1, 0, 0, 0, -1, 1]],
   [[0, 0, 0, 0, -1, 0], [-1, 0, 0, 1, -2, 0], [-2, 0, 1, 0, -2, 0],
    [-2, 1, 0, 0, -1, 0], [-1, 0, 0, 0, 0, 0], [-1, 0, 0, 0, -1, 1]])]

/-- The `45` pairs `(d, d⁻¹)`, in breadth-first order from `(1, 1)`. -/
def defects : List (IMat × IMat) := defects0 ++ defects1 ++ defects2 ++ defects3 ++ defects4

/-- For each element of `defects` after the first, its parent index and the generator `i`. -/
def defectTree : List (ℕ × ℕ) :=
  [(0, 0), (0, 1), (1, 1), (1, 3), (2, 2), (3, 0), (3, 2), (4, 2), (5, 5), (6, 2), (7, 3), (7, 5),
    (8, 1), (8, 5), (10, 1), (10, 3), (10, 5), (11, 5), (13, 5), (15, 3), (15, 5), (16, 5),
    (18, 2), (19, 2), (20, 5), (21, 2), (22, 2), (23, 1), (24, 3), (25, 2), (26, 3), (27, 1),
    (28, 0), (29, 4), (30, 1), (30, 3), (31, 4), (32, 0), (35, 0), (35, 3), (36, 4), (39, 3),
    (40, 4), (42, 4)]

/-- `succTable[k][i]` is the index of the `i`-th step of `defects[k]`. -/
def succTable : List (List ℕ) :=
  [[1, 2, 0, 2, 1, 0], [0, 3, 1, 4, 0, 1], [4, 0, 5, 0, 3, 2], [6, 1, 7, 6, 2, 3],
    [2, 6, 8, 1, 6, 4], [8, 5, 2, 5, 7, 9], [3, 4, 10, 3, 4, 6], [10, 7, 3, 11, 5, 12],
    [5, 13, 4, 8, 10, 14], [14, 9, 9, 9, 12, 5], [7, 15, 6, 16, 8, 17], [16, 11, 16, 7, 11, 18],
    [17, 12, 12, 18, 9, 7], [13, 8, 15, 13, 15, 19], [9, 19, 14, 14, 17, 8],
    [15, 10, 13, 20, 13, 21], [11, 20, 11, 10, 16, 22], [12, 21, 17, 22, 14, 10],
    [22, 18, 23, 12, 18, 11], [19, 14, 24, 19, 21, 13], [20, 16, 20, 15, 20, 25],
    [21, 17, 26, 25, 19, 15], [18, 25, 27, 17, 22, 16], [27, 28, 18, 23, 23, 27],
    [24, 24, 19, 29, 26, 26], [25, 22, 30, 21, 25, 20], [26, 26, 21, 31, 24, 24],
    [23, 32, 22, 27, 27, 23], [33, 23, 28, 28, 28, 32], [29, 29, 29, 24, 34, 31],
    [30, 35, 25, 36, 30, 30], [31, 31, 36, 26, 37, 29], [38, 27, 35, 32, 32, 28],
    [28, 38, 33, 33, 33, 38], [34, 34, 34, 37, 29, 37], [39, 30, 32, 40, 35, 35],
    [36, 40, 31, 30, 41, 36], [37, 37, 41, 34, 31, 34], [32, 33, 39, 38, 38, 33],
    [35, 39, 38, 42, 39, 39], [42, 36, 40, 35, 43, 40], [41, 43, 37, 41, 36, 41],
    [40, 42, 42, 39, 44, 42], [44, 41, 43, 43, 40, 43], [43, 44, 44, 44, 42, 44]]

/-- The powers `C^0, …, C^12`. -/
def coxPows : List IMat := [
  [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0],
   [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]],
  [[0, 0, 0, 1, 0, -1], [1, 0, 0, 1, 0, -1], [0, 1, 0, 1, 0, -1],
   [0, 1, 0, 0, 1, -1], [0, 1, 0, 0, 0, -1], [0, 0, 1, 0, 0, -1]],
  [[0, 1, -1, 0, 1, 0], [0, 1, -1, 1, 1, -1], [1, 1, -1, 1, 1, -1],
   [1, 1, -1, 1, 0, -1], [1, 0, -1, 1, 0, 0], [0, 1, -1, 1, 0, 0]],
  [[1, 0, 0, 0, 0, -1], [1, 1, -1, 0, 1, -1], [1, 1, -1, 1, 1, -2],
   [1, 0, -1, 1, 1, -1], [0, 0, 0, 0, 1, -1], [1, 0, 0, 0, 1, -1]],
  [[0, 0, -1, 1, 0, 0], [1, 0, -1, 1, 0, -1], [1, 1, -2, 1, 1, -1],
   [0, 1, -1, 0, 1, -1], [0, 1, -1, 0, 0, 0], [0, 1, -1, 1, 0, -1]],
  [[0, 0, 0, -1, 1, 0], [0, 0, -1, 0, 1, 0], [1, 0, -1, 0, 1, -1],
   [1, 0, -1, 0, 0, 0], [1, -1, 0, 0, 0, 0], [1, 0, -1, 0, 1, 0]],
  [[0, 0, 0, 0, -1, 0], [0, 0, 0, -1, 0, 0], [0, 0, -1, 0, 0, 0],
   [0, -1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1]],
  [[0, -1, 0, 0, 0, 1], [0, -1, 0, 0, -1, 1], [0, -1, 0, -1, 0, 1],
   [-1, 0, 0, -1, 0, 1], [0, 0, 0, -1, 0, 1], [0, 0, -1, 0, 0, 1]],
  [[-1, 0, 1, -1, 0, 0], [-1, -1, 1, -1, 0, 1], [-1, -1, 1, -1, -1, 1],
   [0, -1, 1, -1, -1, 1], [0, -1, 1, 0, -1, 0], [0, -1, 1, -1, 0, 0]],
  [[0, 0, 0, 0, -1, 1], [-1, 0, 1, -1, -1, 1], [-1, -1, 1, -1, -1, 2],
   [-1, -1, 1, 0, -1, 1], [-1, 0, 0, 0, 0, 1], [-1, 0, 0, 0, -1, 1]],
  [[0, -1, 1, 0, 0, 0], [0, -1, 1, 0, -1, 1], [-1, -1, 2, -1, -1, 1],
   [-1, 0, 1, -1, 0, 1], [0, 0, 1, -1, 0, 0], [0, -1, 1, -1, 0, 1]],
  [[-1, 1, 0, 0, 0, 0], [-1, 0, 1, 0, 0, 0], [-1, 0, 1, 0, -1, 1],
   [0, 0, 1, 0, -1, 0], [0, 0, 0, 1, -1, 0], [-1, 0, 1, 0, -1, 0]],
  [[1, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0],
   [0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]]

/-- The height test: `ht(d⁻¹ α_i) ≡ a mod 12` for every `i` (height: the coordinate sum). -/
def heightTest (a : ℤ) (x : IMat × IMat) : Bool :=
  (List.range 6).all fun i => (x.2.map (·.getD i 0)).sum % 12 == a

/-- The normaliser test `dC = C^a d`. -/
def normTest (a : ℕ) (x : IMat × IMat) : Bool :=
  mmul x.1 (coxPows.getD 1 []) == mmul (coxPows.getD a []) x.1

/-- `coxPows` lists the powers of `C`, and `C` has order `12`. -/
theorem coxPows_spec : coxPows.length = 13 ∧ coxPows.head? = some idM ∧
    coxPows.getD 1 [] = coxC ∧
    (List.range 12).all (fun k => coxPows.getD (k + 1) [] == mmul (coxPows.getD k []) coxC) ∧
    coxPows.getD 12 [] = idM ∧ (List.range' 1 11).all (fun k => coxPows.getD k [] != idM) := by
  decide +kernel

/-- `lmulRefl i` and `rmulRefl · i` are the multiplications by `s_i` on the identity. -/
theorem mulRefl_id : (List.range 6).all fun i =>
    lmulRefl i idM == simpleRefl i && rmulRefl idM i == simpleRefl i := by
  decide +kernel

/-- `defects` is the closure of `{(1, 1)}` under the six steps: it starts at `(1, 1)`, every
later element is a step of an earlier one (`defectTree`), the steps of every element are in it
(`succTable`), its first entries are pairwise distinct, and each pair is `(d, d⁻¹)`. -/
theorem defects_closure : defects.length = 45 ∧ defects.head? = some (idM, idM) ∧
    (List.range 44).all (fun k => match defectTree.getD k (0, 0) with
      | (p, i) => p ≤ k && defects.getD (k + 1) ([], []) == stepE6 i (defects.getD p ([], []))) ∧
    (List.range 45).all (fun k => (List.range 6).all fun i =>
      (defects.getD ((succTable.getD k []).getD i 0) ([], [])).1 ==
        (stepE6 i (defects.getD k ([], []))).1) ∧
    (defects.map (·.1)).Nodup ∧ defects.all (fun x => mmul x.1 x.2 == idM) := by
  decide +kernel

/-- **The `E₆` certificate of Theorem 4.** For the exponents `a = 1, 5, 7, 11`, the numbers of
the `45` matrices `d` passing the root-height test are `3, 0, 0, 0`, and those with `dC = C^a d`
are `1, 0, 0, 0`, as the paper states. -/
@[montpellier "123, 21–22"]
theorem e6_certificate :
    [1, 5, 7, 11].map (fun a => defects.countP (heightTest a)) = [3, 0, 0, 0] ∧
    [1, 5, 7, 11].map (fun a => defects.countP (normTest a)) = [1, 0, 0, 0] := by
  decide +kernel

end E6

end Grothendieck.Alderliefste2612_01514
