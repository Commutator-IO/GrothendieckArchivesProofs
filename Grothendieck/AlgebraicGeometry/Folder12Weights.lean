/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 12: weights, Tate twists and levels, the counts of the folder

Issue #235, step 9 (register `docs/registers/theorie-des-motifs/chapter-3-category-of-motives.md`
of the edition, rows 12.5, 12.21–12.23, 12.36–12.38, 12.49, 12.65, 12.75). Folder 12 assumes a
category of motives that did not exist; what is formalised here is the bookkeeping of weights,
twists and levels that the pages do with it, under the page's own convention: `ℚ(-1)` is
`h²(ℙ¹)` (p. 1) and has weight `2` (pp. 15, 31), `M(m) = M ⊗ ℚ(m)`. Everything geometric (the
category, its realisations, the cohomology groups and their weights) is a hypothesis or is
modelled by the numbers it produces.

## Main results

* `twistWeight_page_two`, `page_two_twist_ne`, `twistWeight_corrected` (p. 2, 12.5): in
  `M = ∐ M'_i((n − i)/2)`, the piece `M'_i((n − i)/2)` has weight `2i − n`, not `n`, as soon as
  `i ≠ n` (for `M = ℚ(-1)`: `n = 2`, `i = 0`); the twist `(i − n)/2` gives weight `n`.
* `i₁_mul_i₂`, `barOp_i₁`, `page_fifteen_conj_ne` (p. 15, 12.21): on `h¹` of an elliptic curve
  (`V^{1,0} ⊕ V^{0,1}`), `i₁(λ) i₂(λ) = y(λ)` holds, the conjugate of `i₁(λ)` is `i₂(λ̄)`, and
  `\overline{i₁(λ)} = i₂(λ)` fails at `λ = i`.
* `det_tate` (p. 15, box, 12.22): `ε(y(λ)) = λ²` on the line `F(ℚ(-1))` of weight `2`.
* `sub_one_pow_eq_zero` (p. 16, 12.23): an automorphism preserving a finite filtration and
  inducing the identity on the graded pieces is unipotent (« `H`, `H'` sont unipotents »).
* `mapDomain_injective_xi` (p. 36, 12.36): multiplication by `ξ` on `ℤ^{(Σ⁺)}`, induced by an
  injective map on the basis, is injective: `ξ` is not a zero divisor.
* `SimpleClasses` (pp. 36–39, 12.37–12.38): the classes of simple effective motives with their
  weight and the twist `ξ ·`; `xi_weight` (`ξ` has degree `2`, not `1` as p. 38 writes),
  `exists_prim_decomposition`, `prim_decomposition_unique`, `weight_iff` (the partition
  `Σ_i = σ_i ∪ ξσ_{i−2} ∪ ⋯` of p. 39 holds), `page_thirtynine_table_ne` (the table of
  `D_i(Σ⁺) ∩ Σ⁺_j`, written with `ξ` of degree `1`, fails at `i = 0`, `j = 1`),
  `mem_D_weight_iff` (the corrected table), `page_thirtynine_quotient_ne` and `level_eq_iff`
  (`D_i/D_{i−1}` has basis the `ξ^a σ_i`, not `σ_i + ξσ_{i−2} + ⋯`).
* `page_fifty_weight_le` (p. 50, 12.49): the upper bound `ρ + 2 inf(i, n)` on the weights of
  `Hⁱ(X, M)` is a count from the page's « mieux » lines.
* `window_iff`, `page_seventytwo_ne`, `page_seventytwo_weaker` (p. 72, 12.65): the union of the
  two windows is `−2i ≤ ρ ≤ 1 − i` for every `i ≥ 1`; for `i = 1` the page's `−2 ≤ ρ ≤ 1` is not
  equivalent to it (`ρ = 1`), although the vanishing it states, being weaker, still follows.
* `L_single_X`, `page_ninety_not_injective` (p. 90, 12.75): `L(V, f) = 1/det(1 − tf)` kills the
  class of `(k, 0)`, a basis element of `R(ℕ, k)`; « lorsque `k` est corps, l'hom. précédent est
  injectif » is false, and so is the injectivity of `Λ = L'/L` (`not_injective_comp`). The letter
  in `k[·]` and `R(·, k)` is overwritten on pp. 89–90, `ℕ` and `ℤ` superposed (the second
  transcription records both orders); `ℕ` is taken (« munis d'un endomorphisme », `k[t]`, all
  monic irreducible `P`, and a plain `R(ℕ, k)` on p. 91). With `ℤ` (`f` invertible) `L` is
  injective.

## Not formalised

The categories of motives, their weight and level filtrations, the realisations, `ℓ`-adic
cohomology and Frobenius weights. Where a count uses a geometric input (the weights of the
pieces of `Hⁱ`), the input is a hypothesis.

## References

* A. Grothendieck, folder 12, pp. 1–2, 14–16, 31, 36–39, 50, 72, 89–90 (our transcription
  `transcripts/12/batch-01` to `batch-05`; second transcription, Book II, scans = page + 1).
-/

@[expose] public section

namespace Grothendieck.Folder12

open Function Polynomial Matrix ComplexConjugate

/-! ## Page 2: the twist in the decomposition by levels -/

/-- The weight of `M(m) = M ⊗ ℚ(m)` for `M` pure of weight `w`, with `ℚ(-1) = h²(ℙ¹)` of weight
`2` (p. 1). -/
def twistWeight (w m : ℤ) : ℤ := w - 2 * m

/-- Page 2 writes `M = ∐ M'_i((n − i)/2)` for `M` of weight `n`, `M'_i` pure of weight and level
`i`: that piece has weight `2i − n`. -/
theorem twistWeight_page_two (n i : ℤ) (h : Even (n - i)) :
    twistWeight i ((n - i) / 2) = 2 * i - n := by
  obtain ⟨k, hk⟩ := h
  unfold twistWeight
  omega

/-- Page 2, refuted: for `M = ℚ(-1)` (`n = 2`, level `i = 0`) the page's twist gives weight `−2`,
not `2`. -/
@[montpellier "12, 2"]
theorem page_two_twist_ne : twistWeight 0 ((2 - 0) / 2) ≠ 2 := by
  norm_num [twistWeight]

/-- Page 2, corrected: `M'_i((i − n)/2)` has weight `n`. -/
theorem twistWeight_corrected (n i : ℤ) (h : Even (i - n)) :
    twistWeight i ((i - n) / 2) = n := by
  obtain ⟨k, hk⟩ := h
  unfold twistWeight
  omega

/-! ## Pages 14–15: the Hodge cocharacters -/

/-- The matrix exchanging the two coordinates of `ℂ²`. -/
def swapC : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The complex conjugate of an operator on `V_ℂ = V^{1,0} ⊕ V^{0,1} = ℂ²` (a weight-`1` Hodge
structure, `h¹` of an elliptic curve, in a basis `e, ē`), for the real structure
`(a, b) ↦ (b̄, ā)`: `Ā = c ∘ A ∘ c`. -/
def barOp (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  swapC * A.map (starRingEnd ℂ) * swapC

/-- The first Hodge cocharacter: `λ^p` on `V^{p,q}`. -/
def i₁ (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![t, 0; 0, 1]

/-- The second Hodge cocharacter: `λ^q` on `V^{p,q}`. -/
def i₂ (t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, t]

/-- Page 14: `i₁(λ) i₂(λ) = y(λ)`, the weight cocharacter (`λ` on weight `1`). -/
@[montpellier "12, 14"]
theorem i₁_mul_i₂ (t : ℂ) : i₁ t * i₂ t = t • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [i₁, i₂]

/-- The conjugate of `i₁(λ)` is `i₂(λ̄)`. -/
theorem barOp_i₁ (t : ℂ) : barOp (i₁ t) = i₂ (conj t) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [barOp, swapC, i₁, i₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

/-- Page 15, refuted: `\overline{i₁(λ)} = i₂(λ)` fails at `λ = i`; the right form is
`barOp_i₁`, which is what « les deux graduations sont conjuguées complexes l'une de l'autre »
means. -/
@[montpellier "12, 15"]
theorem page_fifteen_conj_ne : ¬ ∀ t : ℂ, barOp (i₁ t) = i₂ t := by
  intro h
  have h1 := congrFun (congrFun (h Complex.I) 1) 1
  rw [barOp_i₁] at h1
  have h2 : conj Complex.I = Complex.I := by simpa [i₂] using h1
  rw [Complex.conj_I] at h2
  have h3 := congrArg Complex.im h2
  simp at h3
  norm_num at h3

/-! ## Page 15, box: `ε(y(λ)) = λ²` -/

/-- Page 15, box: `y(λ)` acts on the line `F(ℚ(-1))`, of weight `2`, by `λ²`; the character
`ε : G → 𝔾_m` it defines (the determinant on that line) takes the value `λ²`. -/
@[montpellier "12, 15"]
theorem det_tate {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    (hL : Module.finrank K L = 1) (t : K) :
    LinearMap.det ((t ^ 2) • LinearMap.id : L →ₗ[K] L) = t ^ 2 := by
  rw [LinearMap.det_smul, LinearMap.det_id, hL]
  ring

/-! ## Page 16: the group `H` is unipotent -/

/-- Page 16: an endomorphism `g` preserving a finite decreasing filtration `F 0 = ⊤ ⊇ ⋯ ⊇ F n = ⊥`
and inducing the identity on the graded pieces (`g v − v ∈ F (k + 1)` for `v ∈ F k`) satisfies
`(g − 1)ⁿ = 0`: the group of such automorphisms is unipotent. -/
@[montpellier "12, 16"]
theorem sub_one_pow_eq_zero {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (F : ℕ → Submodule K V) (n : ℕ) (h0 : F 0 = ⊤) (hn : F n = ⊥) (g : V →ₗ[K] V)
    (hg : ∀ k v, v ∈ F k → g v - v ∈ F (k + 1)) : (g - 1) ^ n = 0 := by
  have key : ∀ k v, ((g - 1) ^ k) v ∈ F k := by
    intro k
    induction k with
    | zero => intro v; simp [h0]
    | succ k ih =>
      intro v
      rw [pow_succ', mul_apply_eq_comp]
      simpa using hg k _ (ih v)
  ext v
  have := key n v
  rw [hn, Submodule.mem_bot] at this
  simp [this]

/-! ## Page 36: `ξ` is not a zero divisor -/

/-- Page 36: on `M⁺(X) = ℤ^{(Σ⁺)}`, multiplication by `ξ = cl ℚ(-1)` is induced by the map
`t : Σ⁺ → Σ⁺`, `[M] ↦ [M(-1)]`; if `t` is injective, multiplication by `ξ` is injective. -/
@[montpellier "12, 36"]
theorem mapDomain_injective_xi {S : Type*} (t : S → S) (ht : Injective t) :
    Injective (Finsupp.mapDomain t : (S →₀ ℤ) → S →₀ ℤ) :=
  Finsupp.mapDomain_injective ht

/-! ## Pages 36–39: the rings `M⁺(X)` -/

/-- The classes `Σ⁺` of simple effective motives over `X` (p. 37), with their weight (p. 31),
the twist `x ↦ ξx`, `[M] ↦ [M(-1)]`, injective (p. 36) and raising the weight by `2` (`ℚ(-1)` of
weight `2`, p. 31), and the unit `ℚ(0)` of weight `0`. -/
structure SimpleClasses where
  /-- The classes of simple effective motives. -/
  S : Type*
  /-- The weight. -/
  wt : S → ℕ
  /-- The twist `[M] ↦ [M(-1)]`, multiplication by `ξ`. -/
  tw : S → S
  tw_injective : Injective tw
  wt_tw : ∀ s, wt (tw s) = wt s + 2
  /-- The class of `ℚ(0)`. -/
  unit : S
  wt_unit : wt unit = 0

namespace SimpleClasses

variable (C : SimpleClasses)

/-- The primitive classes of weight `i` (p. 39): of weight `i` and not of the form `ξ x`.

The page defines `σ_i(X) = Σ⁺_i(X) − ⋃_{α ≥ 0} ξ^α Σ⁺_{i−2α}(X)` (both transcriptions; the second
reads `α ≥ 0` written over a struck `0 < j < i`). With `α = 0` the union contains `Σ⁺_i` and
`σ_i` would be empty: the intended range is `α ≥ 1`, which is what « not of the form `ξ x` » takes
here (register row 12.38). -/
def prim (i : ℕ) : Set C.S := {s | C.wt s = i ∧ s ∉ Set.range C.tw}

/-- `D_i(Σ⁺) = ∐_{j ≥ 0} ξʲ Σ⁺_{(i)}` (p. 38): the classes of level `≤ i`, twists of classes of
weight `≤ i`. -/
def D (i : ℕ) : Set C.S := {s | ∃ j r, C.wt r ≤ i ∧ s = C.tw^[j] r}

lemma wt_iterate (a : ℕ) (s : C.S) : C.wt (C.tw^[a] s) = C.wt s + 2 * a := by
  induction a generalizing s with
  | zero => simp
  | succ a ih => rw [iterate_succ_apply, ih, C.wt_tw]; ring

/-- Page 38, refuted: `ξ = cl ℚ(-1)` has weight, hence degree, `2`, not `1`.

The weight `2` of `ℚ(-1)` is the field `wt_tw`, which encodes p. 31: this exhibits the
inconsistency between pp. 31 and 38, not a refutation from p. 38 alone. -/
@[montpellier "12, 38"]
theorem xi_weight : C.wt (C.tw C.unit) = 2 ∧ C.wt (C.tw C.unit) ≠ 1 := by
  rw [C.wt_tw, C.wt_unit]; simp

lemma unit_mem_prim : C.unit ∈ C.prim 0 := by
  refine ⟨C.wt_unit, ?_⟩
  rintro ⟨s, hs⟩
  have := C.wt_tw s
  rw [hs, C.wt_unit] at this
  omega

/-- Every class is `ξᵃ p` with `p` primitive. -/
theorem exists_prim_decomposition (s : C.S) :
    ∃ a p, p ∉ Set.range C.tw ∧ s = C.tw^[a] p := by
  induction h : C.wt s using Nat.strong_induction_on generalizing s with
  | _ w ih =>
    by_cases hs : s ∈ Set.range C.tw
    · obtain ⟨s', rfl⟩ := hs
      have : C.wt s' < w := by rw [← h, C.wt_tw]; omega
      obtain ⟨a, p, hp, rfl⟩ := ih _ this s' rfl
      exact ⟨a + 1, p, hp, by rw [iterate_succ_apply']⟩
    · exact ⟨0, s, hs, rfl⟩

/-- The decomposition `ξᵃ p`, `p` primitive, is unique. -/
theorem prim_decomposition_unique {a b : ℕ} {p q : C.S} (hp : p ∉ Set.range C.tw)
    (hq : q ∉ Set.range C.tw) (h : C.tw^[a] p = C.tw^[b] q) : a = b ∧ p = q := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact ⟨rfl, h⟩
    | succ b => exact absurd ⟨_, (iterate_succ_apply' C.tw b q ▸ h).symm⟩ hp
  | succ a ih =>
    cases b with
    | zero => exact absurd ⟨_, iterate_succ_apply' C.tw a p ▸ h⟩ hq
    | succ b =>
      rw [iterate_succ_apply', iterate_succ_apply'] at h
      obtain ⟨rfl, rfl⟩ := ih (C.tw_injective h)
      exact ⟨rfl, rfl⟩

/-- Page 39: the partition `Σ_i = σ_i ∪ ξσ_{i−2} ∪ ξ²σ_{i−4} ∪ ⋯` holds (with `ξ` of weight `2`,
as the page writes it here). -/
@[montpellier "12, 39"]
theorem weight_iff (i : ℕ) (s : C.S) :
    C.wt s = i ↔ ∃ a, 2 * a ≤ i ∧ ∃ p ∈ C.prim (i - 2 * a), s = C.tw^[a] p := by
  constructor
  · rintro rfl
    obtain ⟨a, p, hp, rfl⟩ := C.exists_prim_decomposition s
    refine ⟨a, by rw [wt_iterate]; omega, p, ⟨by rw [wt_iterate]; omega, hp⟩, rfl⟩
  · rintro ⟨a, ha, p, ⟨hpw, -⟩, rfl⟩
    rw [wt_iterate, hpw]; omega

/-- Page 39, refuted: the table `D_i(Σ⁺) ∩ Σ⁺_j = ξ^{j−i}σ_i ∪ ξ^{j−i+1}σ_{i−1} ∪ ⋯ ∪ ξʲσ_0`
(`j > i`), written with `ξ` of degree `1`, fails for `i = 0`, `j = 1`: `ξ σ_0 ∋ ξ` has weight
`2`. -/
@[montpellier "12, 39"]
theorem page_thirtynine_table_ne : ¬ ∀ i j : ℕ, i < j →
    C.D i ∩ {s | C.wt s = j} = {s | ∃ k ≤ i, ∃ p ∈ C.prim k, s = C.tw^[j - k] p} := by
  intro h
  have hmem : C.tw C.unit ∈ {s | ∃ k ≤ 0, ∃ p ∈ C.prim k, s = C.tw^[1 - k] p} :=
    ⟨0, le_rfl, C.unit, C.unit_mem_prim, rfl⟩
  rw [← h 0 1 Nat.zero_lt_one] at hmem
  have h2 : C.wt (C.tw C.unit) = 1 := hmem.2
  rw [C.wt_tw, C.wt_unit] at h2
  omega

/-- The corrected table: a class of weight `j` has level `≤ i` iff it is `ξᵃ p` with `p`
primitive of weight `k ≤ i` and `k + 2a = j`. -/
theorem mem_D_weight_iff (i j : ℕ) (s : C.S) :
    s ∈ C.D i ∧ C.wt s = j ↔ ∃ k ≤ i, ∃ a, k + 2 * a = j ∧ ∃ p ∈ C.prim k, s = C.tw^[a] p := by
  constructor
  · rintro ⟨⟨b, r, hr, rfl⟩, rfl⟩
    obtain ⟨a, p, hp, rfl⟩ := C.exists_prim_decomposition r
    rw [wt_iterate] at hr
    refine ⟨C.wt p, by omega, b + a, by rw [wt_iterate, wt_iterate]; ring, p, ⟨rfl, hp⟩,
      by rw [← iterate_add_apply]⟩
  · rintro ⟨k, hk, a, rfl, p, ⟨hpw, -⟩, rfl⟩
    exact ⟨⟨a, p, by omega, rfl⟩, by rw [wt_iterate, hpw]⟩

/-- The classes of level exactly `i + 1` are the `ξᵃ p`, `p ∈ σ_{i+1}`: `D_{i+1}/D_i` has basis
`σ_{i+1} ∪ ξσ_{i+1} ∪ ξ²σ_{i+1} ∪ ⋯`. -/
theorem level_eq_iff (i : ℕ) (s : C.S) :
    s ∈ C.D (i + 1) ∧ s ∉ C.D i ↔ ∃ a, ∃ p ∈ C.prim (i + 1), s = C.tw^[a] p := by
  constructor
  · rintro ⟨⟨b, r, hr, rfl⟩, hn⟩
    obtain ⟨a, p, hp, rfl⟩ := C.exists_prim_decomposition r
    rw [wt_iterate] at hr
    refine ⟨b + a, p, ⟨?_, hp⟩, by rw [← iterate_add_apply]⟩
    by_contra hne
    exact hn ⟨b + a, p, by omega, by rw [← iterate_add_apply]⟩
  · rintro ⟨a, p, ⟨hpw, hp⟩, rfl⟩
    refine ⟨⟨a, p, hpw.le, rfl⟩, ?_⟩
    rintro ⟨b, r, hr, hbr⟩
    obtain ⟨c, q, hq, rfl⟩ := C.exists_prim_decomposition r
    rw [← iterate_add_apply] at hbr
    obtain ⟨-, rfl⟩ := C.prim_decomposition_unique hp hq hbr
    rw [wt_iterate] at hr
    omega

/-- Page 39, refuted: `D_0(Σ⁺)` (all of whose classes have level `0`) contains `ξ`, which is not
in `σ_0`, the page's index set `σ_0 + ξσ_{−2} + ⋯` for `i = 0`; the right index set is
`σ_0 ∪ ξσ_0 ∪ ξ²σ_0 ∪ ⋯` (`level_eq_iff`). -/
@[montpellier "12, 39"]
theorem page_thirtynine_quotient_ne : C.tw C.unit ∈ C.D 0 ∧ C.tw C.unit ∉ C.prim 0 := by
  refine ⟨⟨1, C.unit, by rw [C.wt_unit], rfl⟩, fun h => ?_⟩
  have := h.1
  rw [C.wt_tw, C.wt_unit] at this
  omega

end SimpleClasses

/-! ## Page 50: the upper bound on the weights of `Hⁱ(X, M)` -/

/-- Page 50: for `X` smooth of dimension `n` and `M` pure of weight `ρ`, the « mieux » lines put
`Hⁱ` in `Σ_a ξᵃ M⁺_{i−a}` (`i ≤ n`) and in `ξ^{i−n} Σ_b ξᵇ M⁺_{2n−i−b}` (`i ≥ n`); a weight
`w` of a piece is then at most `ρ + 2 inf(i, n)`. The pieces' weights are the hypotheses;
`Hⁱ = 0` for `i > 2n`. -/
@[montpellier "12, 50"]
theorem page_fifty_weight_le (i n ρ w : ℕ)
    (hw : (i ≤ n ∧ ∃ a ≤ i, w ≤ ρ + (i - a) + 2 * a) ∨
      (n ≤ i ∧ i ≤ 2 * n ∧ ∃ b ≤ 2 * n - i, w ≤ ρ + 2 * (i - n) + 2 * b + (2 * n - i - b))) :
    w ≤ ρ + 2 * min i n := by
  rcases hw with ⟨hin, a, ha, hw⟩ | ⟨hni, hi2, b, hb, hw⟩
  · rw [min_eq_left hin]; omega
  · rw [min_eq_right hni]; omega

/-! ## Page 72: the two windows of weights -/

/-- Page 72: `Hⁱ(S, M_ℓ) ≠ 0` forces one of the two windows, from the weights of
`H^{i−1}(S̄, M̄_ℓ)_π` (between `ρ + i − 1` and `ρ + 2i − 2`) and of `Hⁱ(S̄, M̄_ℓ)^π` (between
`ρ + i` and `ρ + 2i`), as the page writes them. -/
def window (i ρ : ℤ) : Prop :=
  (ρ + i - 1 ≤ 0 ∧ 0 ≤ ρ + 2 * i - 2) ∨ (ρ + i ≤ 0 ∧ 0 ≤ ρ + 2 * i)

/-- The union of the two windows is `−2i ≤ ρ ≤ 1 − i`, for every `i ≥ 1` (the page's line for
`i ≥ 2` holds for `i = 1` too). For `i = 1` this is the corrected form, not the page's « i.e. »
(`page_seventytwo_ne`), so, like the other corrected forms of this file, it carries no page
attribute. -/
theorem window_iff {i : ℤ} (hi : 1 ≤ i) (ρ : ℤ) : window i ρ ↔ -2 * i ≤ ρ ∧ ρ ≤ 1 - i := by
  unfold window; omega

/-- Page 72, refuted: for `i = 1` the page's `−2 ≤ ρ ≤ 1` is not equivalent to the two windows
(`ρ = 1`); the union is `−2 ≤ ρ ≤ 0`. -/
@[montpellier "12, 72"]
theorem page_seventytwo_ne : ¬ ∀ ρ : ℤ, window 1 ρ ↔ (-2 ≤ ρ ∧ ρ ≤ 1) := by
  intro h
  have := (h 1).mpr (by norm_num)
  unfold window at this; omega

/-- Page 72: the vanishing the page states for `i = 1` (outside `[−2, 1]`) still follows, being
weaker than the sharp `[−2, 0]`. -/
theorem page_seventytwo_weaker (ρ : ℤ) (h : window 1 ρ) : -2 ≤ ρ ∧ ρ ≤ 1 := by
  unfold window at h; omega

/-! ## Pages 89–90: the `L`-function is not injective on `R(ℕ, k)` -/

section LFunction

variable (k : Type*) [Field k]

/-- The monic irreducible polynomials, a basis of `R(ℕ, k)` (p. 89): `P ↦ (k[t]/P, t)`. -/
abbrev MonicIrr : Type _ := {P : k[X] // P.Monic ∧ Irreducible P}

lemma reverse_ne_zero (P : MonicIrr k) :
    algebraMap k[X] (RatFunc k) P.val.reverse ≠ 0 := by
  simpa [Polynomial.reverse_eq_zero] using P.property.1.ne_zero

/-- `L` on a basis element: `1/Q`, `Q(t) = t^d P(1/t) = det(1 − tf)` (pp. 89–90), as a unit of
`k(t)`. -/
noncomputable def lGen (P : MonicIrr k) : (RatFunc k)ˣ :=
  (Units.mk0 _ (reverse_ne_zero k P))⁻¹

/-- `L : R(ℕ, k) → 1 + t k[[t]]` (p. 90), with values in the rational functions (his margin),
written additively. -/
noncomputable def lFun : (MonicIrr k →₀ ℤ) →+ Additive (RatFunc k)ˣ :=
  Finsupp.liftAddHom fun P => zmultiplesHom _ (Additive.ofMul (lGen k P))

/-- The basis element `t` of `R(ℕ, k)`: the module `(k, 0)`. -/
noncomputable def tGen : MonicIrr k := ⟨X, monic_X, irreducible_X⟩

lemma reverse_X' : (X : k[X]).reverse = 1 := by
  have h := Polynomial.reverse_X_mul (1 : k[X])
  rw [mul_one] at h
  rw [h, ← C_1, reverse_C]

/-- The class of `(k, 0)`: `det(1 − t · 0) = 1`. -/
theorem charpolyRev_zero : (0 : Matrix (Fin 1) (Fin 1) k).charpolyRev = 1 := by
  simp [Matrix.charpolyRev]

theorem L_single_X : lFun k (Finsupp.single (tGen k) 1) = 0 := by
  have h1 : lGen k (tGen k) = 1 := by
    rw [lGen, inv_eq_one, Units.ext_iff]
    simp [tGen, reverse_X']
  simp [lFun, h1]

/-- Page 90, refuted: « lorsque `k` est corps, l'hom. précédent est injectif »; the class of
`(k, 0)`, a basis element, has `L = 1`. -/
@[montpellier "12, 90"]
theorem page_ninety_not_injective : ¬ Injective (lFun k) := by
  intro h
  have := h ((L_single_X k).trans (map_zero (lFun k)).symm)
  simp at this

/-- Page 90, refuted with it: any map factoring through `L`, such as `Λ = L'/L`, is not
injective either. -/
@[montpellier "12, 90"]
theorem not_injective_comp {β : Type*} (g : Additive (RatFunc k)ˣ → β) :
    ¬ Injective (g ∘ lFun k) := fun h => page_ninety_not_injective k h.of_comp

end LFunction

end Grothendieck.Folder12
