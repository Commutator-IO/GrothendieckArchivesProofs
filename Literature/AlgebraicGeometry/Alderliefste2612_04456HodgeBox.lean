/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Int
import Grothendieck.Attr

/-!
# Alderliefste, hexagon:2612.04456: the Hodge box of a deleted neighbourhood, the arithmetic

Alderliefste (AI-produced research programme; not checked by a human), hexagon:2612.04456,
version 2 (19 December 2026, https://hexagonmath.org/2612.04456v2), *Deleted
neighbourhoods of smooth open `n`-folds realize Hua's Hodge box minus two half-open edges for
`n ≤ i ≤ 2n − 2`*. The file follows the machine note HUA-Q03 behind it, whose numbering it keeps:
its Theorem 3.1 is Proposition `interpolate` of version 2, its Corollaries 3.2 and 3.3 are
Corollary `elementary`. Version 2 sharpens the box (Theorem `main`: for `i ≥ n` and `p + q ≤ i`
both indices are `≥ i − n + 2`, Proposition `gain`) and shows that the region is attained;
neither is formalised.

Page 119 of folder 12 boxes, for an immersion `f : X → Y` with `X` regular and
`n = dim \overline{f(X)}`: « poids `≤ 2 Inf(i, n)`, niveau `≤ Inf(i, n − 1)` », for the
constituents of `Rⁱf_* ℚ_ℓ`. The same page asks, with a question mark, for a relative version
with `n = d_y(f)` and level `≤ Inf(i, n)`, and, in a bubble, whether `n` can be replaced by
`n − 1` when « `f` est … de dim `≤ n − 1` ». The count of pages 115–119 from the bounds of page 115
is `Folder12ImmersionLevel.lean`.

The Hodge-theoretic reading below is the edition's translation, not on the page: for
`H^i = H^i(X ∩ B_y) = (Rⁱj_* ℚ)_y` with its mixed Hodge structure, every Hodge type `(p, p')`
lies in the box `[max(0, i − n + 1), min(i, n)]²`, so the weight `p + p'` is `≤ 2 min(i, n)` and
the level `|p − p'|` is `≤ min(i, 2n − 1 − i) ≤ min(i, n − 1)`. Its proof, with a relative
version, is the machine note HUA-Q03 (published as hexagon:2612.04456; AI-produced, checked by
no person): Theorem 3.1, Corollaries 3.2 and 3.3. This file formalises the integer arithmetic on
which that proof rests, everything from the note being the edition's complement.

## The geometric inputs, as hypotheses

In the note: `f : Y → S` proper, `j : X → Y` dense open with `X` smooth, `s ∈ S`,
`n = d_s(f ∘ j)`, a log resolution `π : Ỹ → Y` with boundary `D = ⋃ D_α` (simple normal
crossings), `E = (f ∘ π)⁻¹(s)_red`, `δ = dim E`, `c` the largest `|I|` with `E ∩ D_I ≠ ∅`,
`U = min(δ + c, n)`, `a_i = max(0, i − δ)`, `b_i = min(i, U)`, `E_I = (E ∩ D_I)_red`.

* **The weight spectral sequence** (the note's Lemma, `E₁^{−q, k+q} = ⊕_{|I| = q}
  H^{k−q}(E_I)(−q) ⇒ H^k`) together with Hodge II (2.3.5) (types in a set are stable under
  subquotients and extensions): every Hodge type `(p, p')` of `Hⁱ` is `(r + q, r' + q)` for a type
  `(r, r')` of `H^{i−q}(E_I)` with `|I| = q ≤ c`. This is `FromStratum`.
* **The dimension of the strata**: `m = dim E_I` satisfies `m ≤ δ` (as `E_I ⊂ E`) and
  `m ≤ n − q` (as `E_I ⊂ D_I`, of codimension `q` in `Ỹ` of dimension `≤ n`); `m ≥ 0` as
  `E_I ≠ ∅`. These are fields of `FromStratum`.
* **Hodge III (8.2.4)** for the proper variety `E_I` of dimension `m` in degree `k`: (i) the types
  lie in `[0, k]²`; (ii) if `k ≥ m`, in `[k − m, m]²`; (iii) `E_I` proper: `r + r' ≤ k`. This is
  `Deligne824`.

## Main results

* `Deligne824.box`, `Deligne824.deg_le`: Hodge III (8.2.4) in the combined form
  `max(0, k − m) ≤ r ≤ min(k, m)`, and `k ≤ 2m` when a type exists.
* `lower_shift`, `upper_shift`, `sum_le` (proof of Theorem 3.1(ii)): after the shift by `q`,
  `p ≥ max(q, i − M_q) = max(q, i − δ, i − n + q) ≥ a_i`, `p ≤ min(i, M_q + q) = min(i, δ + q, n)
  ≤ b_i` with `M_q = min(δ, n − q)`, and `p + p' ≤ i + q ≤ i + c`.
* `q_interval`, `vanishing`, `U_add` (Theorem 3.1(i)): `max(0, i − 2δ) ≤ q ≤ min(i, c, 2n − i)`,
  so `i ≤ U + δ = min(2δ + c, n + δ)`.
* `width_eq` (end of the proof of Theorem 3.1): `b_i − a_i = min(i, δ, U + δ − i)` when `δ ≤ U`.
* `relative` (Theorem 3.1(ii), (iii), the relative version): the types are in `[a_i, b_i]²`, the
  weight in `[2a_i, min(i + c, 2i, 2b_i)]`, the level `≤ min(i, δ, U + δ − i) ≤ min(i, δ)`, and
  `≤ min(w − 2a_i, 2b_i − w)` in weight `w` (`graded_level_le`).
* `absolute` (Corollary 3.2(a), `δ ≤ n`): box `[max(0, i − n), min(i, n)]`, `i ≤ 2n`, level
  `≤ min(i, 2n − i)`.
* `box_gain` (Corollaries 3.2(b), 3.3, `δ ≤ n − 1`): box `[max(0, i − n + 1), min(i, n)]`,
  `i ≤ 2n − 1`, weight in `[2 max(0, i − n + 1), 2 min(i, n)]`, level `≤ min(i, 2n − 1 − i)`.
* `page119` (p. 119, in the Hodge reading): weight `≤ 2 min(i, n)` and level `≤ min(i, n − 1)`.
* `box_mono`, `blowup_absolute`, `blowup_gain` (the induction in the proof of Corollary 3.2 for
  singular `X`): the boxes and vanishing ranges of `X₀`, `Z` and `E_Z` (degree `i − 1`) in the
  long exact sequence of the blow-up triangle lie in the box of `X` in degree `i`.

## Not formalised

Mixed Hodge structures, mixed Hodge modules, the log resolution and Nagata's compactification,
the weight spectral sequence, Hodge II (2.3.5) and Hodge III (8.2.4), the reduction to a connected
`Ỹ` (monotonicity of the bounds in `(n, δ, c)`, here only `box_mono`), the bound `δ ≤ n − 1` from
`dim g⁻¹(s) ≤ n − 1` or `g⁻¹(s) = ∅`, the base case `n = 0` of the induction, and the
attainment results of the note (§ 4). Mathlib has neither mixed Hodge structures nor the
singular cohomology of complex varieties. The ℓ-adic form of page 119 (weights of Frobenius) is
not treated.

## References

* A. Grothendieck, folder 12, p. 119 (and pp. 115, 117 for the count, `Folder12ImmersionLevel`)
* P. Deligne, « Théorie de Hodge II », Publ. IHÉS 40 (1971), (2.3.5); « Théorie de Hodge III »,
  Publ. IHÉS 44 (1974), (8.2.4)
* Alderliefste, hexagon:2612.04456v2 (AI-produced, checked by no person), Proposition
  `interpolate`, Corollary `elementary`
* HUA-Q03, machine note on Problem 3 of the edition's open problems (AI-produced, checked by no
  person), Theorem 3.1, Corollaries 3.2, 3.3
-/

@[expose] public section

namespace Literature.Alderliefste2612_04456

/-- Hodge III (8.2.4) for a proper variety of dimension `m`, in degree `k`, at a Hodge type
`(r, r')` with `h^{r, r'}(H^k) ≠ 0`, as hypotheses. -/
structure Deligne824 (m k r r' : ℤ) : Prop where
  /-- (8.2.4)(i): the types lie in `[0, k]²` (lower ends). -/
  nonneg : 0 ≤ r ∧ 0 ≤ r'
  /-- (8.2.4)(i): the types lie in `[0, k]²` (upper ends). -/
  le_deg : r ≤ k ∧ r' ≤ k
  /-- (8.2.4)(ii): for `k ≥ m`, the types lie in `[k − m, m]²`. -/
  high : m ≤ k → (k - m ≤ r ∧ r ≤ m) ∧ (k - m ≤ r' ∧ r' ≤ m)
  /-- (8.2.4)(iii), the variety being proper: `r + r' ≤ k`. -/
  proper : r + r' ≤ k

namespace Deligne824

variable {m k r r' : ℤ}

/-- Hodge III (8.2.4)(i)–(ii) in the combined form used by the note:
`max(0, k − m) ≤ r, r' ≤ min(k, m)` (for `k < m` this is (i) alone). -/
theorem box (h : Deligne824 m k r r') :
    (max 0 (k - m) ≤ r ∧ r ≤ min k m) ∧ (max 0 (k - m) ≤ r' ∧ r' ≤ min k m) := by
  have := h.nonneg; have := h.le_deg; have := h.high
  by_cases hk : m ≤ k
  · have := h.high hk; omega
  · omega

/-- A proper variety of dimension `m ≥ 0` with a Hodge type in degree `k` has `0 ≤ k ≤ 2m`. -/
theorem deg_le (h : Deligne824 m k r r') (hm : 0 ≤ m) : 0 ≤ k ∧ k ≤ 2 * m := by
  have := h.box; omega

end Deligne824

/-- The geometric inputs of the note's proof of Theorem 3.1, as hypotheses: the Hodge type
`(p, p')` of `Hⁱ` comes, through the weight spectral sequence and Hodge II (2.3.5), from a type
`(r, r')` of `H^{i−q}(E_I)` shifted by `(q, q)`, with `|I| = q ≤ c`; the stratum `E_I`, non-empty,
has dimension `m ≤ δ` (`E_I ⊂ E`) and `m ≤ n − q` (`E_I ⊂ D_I`); Hodge III (8.2.4) holds for it. -/
def FromStratum (n δ c i p p' : ℤ) : Prop :=
  ∃ q m r r' : ℤ, 0 ≤ q ∧ q ≤ c ∧ 0 ≤ m ∧ m ≤ δ ∧ m ≤ n - q ∧
    Deligne824 m (i - q) r r' ∧ p = r + q ∧ p' = r' + q

variable {n δ c i q m k r r' p p' : ℤ}

/-- The dimension of the strata (note, (3.3)): `dim E_I ≤ M_q = min(δ, n − q)`. -/
theorem stratum_dim_le (hδ : m ≤ δ) (hn : m ≤ n - q) : m ≤ min δ (n - q) := by
  omega

/-- The shifted lower bound (proof of Theorem 3.1(ii)): from Hodge III (8.2.4) on a stratum of
dimension `m ≤ M_q = min(δ, n − q)` in degree `k = i − q`, the shifted index `p = r + q`
satisfies `p ≥ max(q, i − M_q) = max(q, i − δ, i − n + q) ≥ max(0, i − δ) = a_i`. -/
theorem lower_shift (h : Deligne824 m (i - q) r r') (hq : 0 ≤ q) (hm : m ≤ min δ (n - q)) :
    max q (i - min δ (n - q)) ≤ r + q ∧
      max q (i - min δ (n - q)) = max q (max (i - δ) (i - n + q)) ∧
      max 0 (i - δ) ≤ max q (i - min δ (n - q)) := by
  have := h.box; omega

/-- The shifted upper bound (proof of Theorem 3.1(ii)): `p = r + q ≤ min(i, M_q + q) =
min(i, δ + q, n) ≤ min(i, δ + c, n) = b_i`. -/
theorem upper_shift (h : Deligne824 m (i - q) r r') (hq : q ≤ c) (hm : m ≤ min δ (n - q)) :
    r + q ≤ min i (min δ (n - q) + q) ∧
      min i (min δ (n - q) + q) = min i (min (δ + q) n) ∧
      min i (min (δ + q) n) ≤ min i (min (δ + c) n) := by
  have := h.box; omega

/-- The weight after the shift (proof of Theorem 3.1(ii)), from Hodge III (8.2.4)(iii):
`p + p' = r + r' + 2q ≤ i + q ≤ i + c`. -/
theorem sum_le (h : Deligne824 m (i - q) r r') (hq : q ≤ c) :
    (r + q) + (r' + q) ≤ i + q ∧ i + q ≤ i + c := by
  have := h.proper; omega

/-- The range of `q` (proof of Theorem 3.1(i)): a stratum `E_I`, `|I| = q`, of dimension
`m ≤ min(δ, n − q)` contributes to `Hⁱ` only if `0 ≤ i − q ≤ 2m`, which forces
`max(0, i − 2δ) ≤ q ≤ min(i, c, 2n − i)`. -/
theorem q_interval (hq : 0 ≤ q) (hc : q ≤ c) (hδ : m ≤ δ) (hn : m ≤ n - q)
    (hk : 0 ≤ i - q ∧ i - q ≤ 2 * m) :
    max 0 (i - 2 * δ) ≤ q ∧ q ≤ min i (min c (2 * n - i)) := by
  omega

/-- `U + δ = min(2δ + c, n + δ)`, with `U = min(δ + c, n)`. -/
theorem U_add : min (δ + c) n + δ = min (2 * δ + c) (n + δ) := by
  omega

/-- Theorem 3.1(i): if a Hodge type of `Hⁱ` comes from a stratum, then
`i ≤ U + δ = min(2δ + c, n + δ)`; so `Hⁱ = 0` for `i > U + δ`. -/
theorem vanishing (h : FromStratum n δ c i p p') :
    0 ≤ i ∧ i ≤ min (δ + c) n + δ := by
  obtain ⟨q, m, r, r', hq, hc, hm, hδ, hn, hD, -, -⟩ := h
  have := hD.deg_le hm
  have := q_interval hq hc hδ hn (by omega)
  omega

/-- The identity closing the proof of Theorem 3.1: `b_i − a_i = min(i, U) − max(0, i − δ)
= min(i, δ, U + δ − i)`, when `δ ≤ U`. -/
theorem width_eq (hU : δ ≤ min (δ + c) n) :
    min i (min (δ + c) n) - max 0 (i - δ) = min i (min δ (min (δ + c) n + δ - i)) := by
  omega

/-- The level on a weight-graded piece (Theorem 3.1(iii), second part): a pair in `[a, b]²` with
`p + p' = w` has `|p − p'| ≤ min(w − 2a, 2b − w) ≤ b − a`. -/
theorem graded_level_le {a b w : ℤ} (hp : a ≤ p ∧ p ≤ b) (hp' : a ≤ p' ∧ p' ≤ b)
    (hw : p + p' = w) : |p - p'| ≤ min (w - 2 * a) (2 * b - w) ∧
      min (w - 2 * a) (2 * b - w) ≤ b - a := by
  refine ⟨abs_le.mpr ⟨by omega, by omega⟩, by omega⟩

/-- Theorem 3.1(ii), (iii) (the relative version): every Hodge type `(p, p')` of `Hⁱ` coming from a
stratum lies in `[a_i, b_i]²`, `a_i = max(0, i − δ)`, `b_i = min(i, U)`, `U = min(δ + c, n)`;
its weight lies in `[2a_i, min(i + c, 2i, 2b_i)]`; its level is
`≤ min(i, δ, U + δ − i) ≤ min(i, δ)`. -/
theorem relative (h : FromStratum n δ c i p p') :
    (max 0 (i - δ) ≤ p ∧ p ≤ min i (min (δ + c) n)) ∧
      (max 0 (i - δ) ≤ p' ∧ p' ≤ min i (min (δ + c) n)) ∧
      (2 * max 0 (i - δ) ≤ p + p' ∧
        p + p' ≤ min (i + c) (min (2 * i) (2 * min i (min (δ + c) n)))) ∧
      |p - p'| ≤ min i (min δ (min (δ + c) n + δ - i)) ∧
      min i (min δ (min (δ + c) n + δ - i)) ≤ min i δ := by
  obtain ⟨q, m, r, r', hq, hc, hm, hδ, hn, hD, rfl, rfl⟩ := h
  have hM := stratum_dim_le hδ hn
  have := lower_shift hD hq hM
  have := upper_shift hD hc hM
  have := sum_le hD hc
  have := hD.box
  refine ⟨by omega, by omega, by omega, abs_le.mpr ⟨by omega, by omega⟩, by omega⟩

/-- Corollary 3.2(a) (`δ ≤ n`, always true): the types lie in `[max(0, i − n), min(i, n)]²`,
`Hⁱ = 0` for `i > 2n`, and the level is `≤ min(i, 2n − i) ≤ min(i, n)`. -/
theorem absolute (h : FromStratum n δ c i p p') (hδ : δ ≤ n) :
    (max 0 (i - n) ≤ p ∧ p ≤ min i n) ∧ (max 0 (i - n) ≤ p' ∧ p' ≤ min i n) ∧
      i ≤ 2 * n ∧ |p - p'| ≤ min i (2 * n - i) ∧ min i (2 * n - i) ≤ min i n := by
  have hv := vanishing h
  have hr := relative h
  obtain ⟨hp, hp', -, hl, -⟩ := hr
  refine ⟨by omega, by omega, by omega, hl.trans (by omega), by omega⟩

/-- Corollaries 3.2(b) and 3.3 (`δ ≤ n − 1`: the fibre gain): the types lie in
`[max(0, i − n + 1), min(i, n)]²`, `Hⁱ = 0` for `i ≥ 2n`, the weight lies in
`[2 max(0, i − n + 1), 2 min(i, n)]`, and the level is `≤ min(i, 2n − 1 − i) ≤ min(i, n − 1)`. -/
theorem box_gain (h : FromStratum n δ c i p p') (hδ : δ ≤ n - 1) :
    (max 0 (i - n + 1) ≤ p ∧ p ≤ min i n) ∧ (max 0 (i - n + 1) ≤ p' ∧ p' ≤ min i n) ∧
      i ≤ 2 * n - 1 ∧
      (2 * max 0 (i - n + 1) ≤ p + p' ∧ p + p' ≤ 2 * min i n) ∧
      |p - p'| ≤ min i (2 * n - 1 - i) ∧ min i (2 * n - 1 - i) ≤ min i (n - 1) := by
  have hv := vanishing h
  have hr := relative h
  obtain ⟨hp, hp', hw, hl, -⟩ := hr
  refine ⟨by omega, by omega, by omega, by omega, hl.trans (by omega), by omega⟩

/-- Folder 12, p. 119, boxed: « poids `≤ 2 Inf(i, n)`, niveau `≤ Inf(i, n − 1)` », read for a
Hodge type `(p, p')` of `Hⁱ(X ∩ B_y)` (weight `p + p'`, level `|p − p'|`; this reading is the
edition's). Here the local fibre `E = π⁻¹(y)` lies in `D`, so `δ ≤ n − 1` (hypothesis); the
proof is the note's (HUA-Q03, Corollary 3.3; AI-produced, checked by no person). -/
@[montpellier "12, 119"]
theorem page119 (h : FromStratum n δ c i p p') (hδ : δ ≤ n - 1) :
    p + p' ≤ 2 * min i n ∧ |p - p'| ≤ min i (n - 1) := by
  obtain ⟨-, -, -, ⟨-, hw⟩, hl, hl'⟩ := box_gain h hδ
  exact ⟨hw, hl.trans hl'⟩

/-! ### The induction of Corollary 3.2 for singular `X`: boxes under the blow-up triangle -/

/-- `(p, p') ∈ [a, b]²`. -/
def InBox (a b p p' : ℤ) : Prop := a ≤ p ∧ p ≤ b ∧ a ≤ p' ∧ p' ≤ b

/-- Monotonicity in `n` used when a piece has dimension `n' ≤ n`: the box
`[max(0, i − n' + e), min(i, n')]` lies in `[max(0, i − n + e), min(i, n)]`. -/
theorem box_mono {n' e : ℤ} (hn : n' ≤ n) (h : InBox (max 0 (i - n' + e)) (min i n') p p') :
    InBox (max 0 (i - n + e)) (min i n) p p' := by
  unfold InBox at *; omega

/-- Proof of Corollary 3.2(a), the three outer terms of the long exact sequence of the blow-up
triangle `ℚ_X → p_* ℚ_{X₀} ⊕ i_{Z*} ℚ_Z → (i_Z p_Z)_* ℚ_{E_Z} →`: if a type of `Hⁱ(X)` is a type of
`Hⁱ(X₀)` (box `[max(0, i − n), min(i, n)]`, vanishing for `i > 2n`), of `Hⁱ(Z)` (dimension
`≤ n − 1`, by induction), or of `H^{i−1}(E_Z)` (dimension `≤ n − 1`, by induction, in degree
`i − 1`), then it lies in `[max(0, i − n), min(i, n)]²`, and `i ≤ 2n`. Which of the three it is
(Hodge II (2.3.5) on the exact sequence) is the hypothesis. -/
theorem blowup_absolute
    (h : (InBox (max 0 (i - n)) (min i n) p p' ∧ i ≤ 2 * n) ∨
      (InBox (max 0 (i - (n - 1))) (min i (n - 1)) p p' ∧ i ≤ 2 * (n - 1)) ∨
      (InBox (max 0 ((i - 1) - (n - 1))) (min (i - 1) (n - 1)) p p' ∧
        i - 1 ≤ 2 * (n - 1))) :
    InBox (max 0 (i - n)) (min i n) p p' ∧ i ≤ 2 * n := by
  unfold InBox at *; omega

/-- Proof of Corollary 3.2(b) with `g⁻¹(s) = ∅`, the same three outer terms with the gain:
`X₀` (box `[max(0, i − n + 1), min(i, n)]`, vanishing for `i ≥ 2n`), `Z` (by induction in
dimension `≤ n − 1`), `E_Z` in degree `i − 1` (by induction in dimension `≤ n − 1`); all lie in
`[max(0, i − n + 1), min(i, n)]²`, and `i ≤ 2n − 1`. -/
theorem blowup_gain
    (h : (InBox (max 0 (i - n + 1)) (min i n) p p' ∧ i ≤ 2 * n - 1) ∨
      (InBox (max 0 (i - (n - 1) + 1)) (min i (n - 1)) p p' ∧ i ≤ 2 * (n - 1) - 1) ∨
      (InBox (max 0 ((i - 1) - (n - 1) + 1)) (min (i - 1) (n - 1)) p p' ∧
        i - 1 ≤ 2 * (n - 1) - 1)) :
    InBox (max 0 (i - n + 1)) (min i n) p p' ∧ i ≤ 2 * n - 1 := by
  unfold InBox at *; omega

end Literature.Alderliefste2612_04456
