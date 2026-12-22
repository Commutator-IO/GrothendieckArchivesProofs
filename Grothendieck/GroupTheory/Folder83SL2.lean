/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 83, pages 23–36: computations in `SL₂`

Folder 83 of the Montpellier archive: the drafts of pages 21–28 and the redaction « Structure
du groupe `SL(2, Λ)` » of pages 29–36 (his pages 1–4, formulas (1)–(41)). With `L₀ = L₁ = Λ`
the formulas are identities between `2 × 2` matrices whose entries are the parameters and
their inverses. They are checked here over a field `F`; the page works over a ring `Λ` with
the parameters invertible, which is not formalised. Page numbers are those of our
transcription.

Notation of the pages: `e(α) = [[1, α], [0, 1]]` (`e₀`), `e'(β) = [[1, 0], [β, 1]]` (`e₁`),
`u(λ) = diag(λ, λ⁻¹)`, `N(c) = [[0, −c⁻¹], [c, 0]]` (also `σ₁(c)`),
`σ₀(β) = [[0, β], [−β⁻¹, 0]]`.

## Main results

`big_cell`, `big_cell_decomp`, `big_cell_inj` (page 23), `commutator` (page 23), `exchange`,
`exchange_neg` (page 25), `N_conj`, `product_formula`, `product_formula_page_false`,
`product_formula_singular` (page 27: the page has `λ'⁻²` where `λ'²` is right), `torus_conj`
((14)–(15), page 31), `sigma0_relations` ((20), (24), page 32), `fundamental` ((25), page 33),
`conj_e0`, `transporter_iff` ((28)–(29), page 33), `braid_matrix`, `braid_equiv`, `rho_cube`,
`rho_page_false` ((32)–(37), page 34), `braid_iff`, `dual_scale` ((38)–(40), page 35).

## References

* A. Grothendieck, Folder 83 of the Montpellier archive, pages 21–36.
-/

@[expose] public section

namespace Grothendieck.Folder83SL2

open Matrix

variable {F : Type*} [Field F]

/-- `e(α) = e₀(α)`, upper unipotent. -/
def eU (a : F) : Matrix (Fin 2) (Fin 2) F := !![1, a; 0, 1]
/-- `e'(β) = e₁(β)`, lower unipotent. -/
def eL (b : F) : Matrix (Fin 2) (Fin 2) F := !![1, 0; b, 1]
/-- `u(λ) = diag(λ, λ⁻¹)`. -/
def tor (l : F) : Matrix (Fin 2) (Fin 2) F := !![l, 0; 0, l⁻¹]
/-- `N(c) = σ₁(c) = [[0, −c⁻¹], [c, 0]]`. -/
def Nm (c : F) : Matrix (Fin 2) (Fin 2) F := !![0, -c⁻¹; c, 0]
/-- `σ₀(β) = [[0, β], [−β⁻¹, 0]]` (page 32, (19)). -/
def sig0 (b : F) : Matrix (Fin 2) (Fin 2) F := !![0, b; -b⁻¹, 0]

omit [Field F] in
theorem mat_eq {a b c d a' b' c' d' : F} :
    !![a, b; c, d] = !![a', b'; c', d'] ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun (congrFun h 0) 0, by simpa using congrFun (congrFun h 0) 1,
      by simpa using congrFun (congrFun h 1) 0, by simpa using congrFun (congrFun h 1) 1⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- Page 23 (boxed): `e(α)u(λ)e'(β) = [[λ + λ⁻¹αβ, λ⁻¹α], [λ⁻¹β, λ⁻¹]]`. -/
@[montpellier "83, 23"]
theorem big_cell (a l b : F) :
    eU a * tor l * eL b = !![l + l⁻¹ * a * b, l⁻¹ * a; l⁻¹ * b, l⁻¹] := by
  simp only [eU, tor, eL, mul_fin_two, mat_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Page 23: every `g` of determinant `1` with `d` invertible is `e(b/d)u(d⁻¹)e'(c/d)`. -/
@[montpellier "83, 23"]
theorem big_cell_decomp (a b c d : F) (hg : a * d - b * c = 1) (hd : d ≠ 0) :
    !![a, b; c, d] = eU (b / d) * tor d⁻¹ * eL (c / d) := by
  rw [big_cell, mat_eq, inv_inv]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp
  linear_combination hg

/-- Page 23: `U₀ × T × U₁ → H` is injective. -/
@[montpellier "83, 23"]
theorem big_cell_inj (a l b a' l' b' : F) (hl : l ≠ 0)
    (h : eU a * tor l * eL b = eU a' * tor l' * eL b') : a = a' ∧ l = l' ∧ b = b' := by
  rw [big_cell, big_cell, mat_eq] at h
  obtain ⟨-, h01, h10, h11⟩ := h
  have hl' : l = l' := inv_injective h11
  subst hl'
  exact ⟨mul_left_cancel₀ (inv_ne_zero hl) h01, rfl, mul_left_cancel₀ (inv_ne_zero hl) h10⟩

/-- Page 23: for `αβ = 1`, `[e(α), e'(β)] = [[3, −α], [α⁻¹, 0]]`; it lies in `N⁻` (`a = d = 0`)
only if `3 = 0`. -/
@[montpellier "83, 23"]
theorem commutator (a b : F) (h : a * b = 1) :
    eU a * eL b * eU (-a) * eL (-b) = !![3, -a; b, 0] := by
  simp only [eU, eL, mul_fin_two, mat_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (a * b + 2) * h
  · linear_combination (-a) * h
  · linear_combination b * h
  · linear_combination -h

/-- Page 25 (boxed): if `s = 1 + αβ` is invertible,
`e'(β)e(α) = e(α/s)u(1/s)e'(β/s)`. -/
@[montpellier "83, 25"]
theorem exchange (a b : F) (hs : 1 + a * b ≠ 0) :
    eL b * eU a = eU (a / (1 + a * b)) * tor (1 / (1 + a * b)) * eL (b / (1 + a * b)) := by
  have hs' : 1 + b * a ≠ 0 := by rwa [mul_comm]
  rw [big_cell]
  simp only [eU, eL, mul_fin_two, mat_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Page 25 (boxed): `e'(β)e(−β⁻¹)e'(β) = N(β)`. -/
@[montpellier "83, 25"]
theorem exchange_neg (b : F) (hb : b ≠ 0) : eL b * eU (-b⁻¹) * eL b = Nm b := by
  simp only [eU, eL, Nm, mul_fin_two, mat_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Page 27 (boxed): `N(t)e(α)N(t)⁻¹ = e'(−t²α)`, with `N(t)⁻¹ = N(−t)`. -/
@[montpellier "83, 27"]
theorem N_conj (t a : F) (ht : t ≠ 0) :
    Nm t * Nm (-t) = 1 ∧ Nm t * eU a * Nm (-t) = eL (-t ^ 2 * a) := by
  simp only [eU, eL, Nm, mul_fin_two, one_fin_two, mat_eq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> field_simp <;> ring

/-- Page 27, first boxed formula, corrected: for `s = 1 + α'β` invertible,
`e(α)u(λ)e'(β) · e(α')u(λ')e'(β') = e(α + λ²α'/s) u(λλ'/s) e'(β' + λ'²β/s)`.
The page writes `λ'⁻²` for `λ'²` (both transcriptions); see `product_formula_page_false`. -/
@[montpellier "83, 27"]
theorem product_formula (a l b a' l' b' : F) (hl : l ≠ 0) (hl' : l' ≠ 0)
    (hs : 1 + a' * b ≠ 0) :
    eU a * tor l * eL b * (eU a' * tor l' * eL b') =
      eU (a + l ^ 2 * a' / (1 + a' * b)) * tor (l * l' / (1 + a' * b)) *
        eL (b' + l' ^ 2 * b / (1 + a' * b)) := by
  have hs' : 1 + b * a' ≠ 0 := by rwa [mul_comm]
  rw [big_cell, big_cell, big_cell]
  simp only [mul_fin_two, mat_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Page 27: the first boxed formula as written (with `λ'⁻²`) fails for `α = α' = β' = 0`,
`β = 1`, `λ = 1`, `λ' = 2` over `ℚ`. -/
@[montpellier "83, 27"]
theorem product_formula_page_false :
    eU (0 : ℚ) * tor 1 * eL 1 * (eU 0 * tor 2 * eL 0) ≠
      eU (0 + 1 ^ 2 * 0 / (1 + 0 * 1)) * tor (1 * 2 / (1 + 0 * 1)) *
        eL (0 + 2⁻¹ ^ 2 * 1 / (1 + 0 * 1)) := by
  rw [big_cell, big_cell, big_cell]
  simp only [mul_fin_two]
  rw [Ne, mat_eq]
  norm_num

/-- Page 27, second boxed formula, corrected: if `α'β = −1`,
`e(α)u(λ)e'(β)e(α')u(λ')e'(β') = N(βλ⁻¹λ') e'(β' − λ'²β − αβ²λ'²λ⁻²)`
(the page has `λ'⁻²β` in the second term). -/
@[montpellier "83, 27"]
theorem product_formula_singular (a l b a' l' b' : F) (hl : l ≠ 0) (hl' : l' ≠ 0)
    (hb : b ≠ 0) (h : a' * b = -1) :
    eU a * tor l * eL b * (eU a' * tor l' * eL b') =
      Nm (b * l⁻¹ * l') * eL (b' - l' ^ 2 * b - a * b ^ 2 * l' ^ 2 * l⁻¹ ^ 2) := by
  have ha' : a' = -b⁻¹ := by field_simp; linear_combination h
  subst ha'
  rw [big_cell, big_cell]
  simp only [Nm, eL, mul_fin_two, mat_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Page 31, (14)–(15): `u(λ)gu(λ)⁻¹ = [[a, λ²b], [λ⁻²c, d]]`, so
`u(λ)(e₀(β)) = e₀(λ²β)` and `u(λ)(e₁(γ)) = e₁(λ⁻²γ)` (the page writes `e₀` in the second
line). -/
@[montpellier "83, 31"]
theorem torus_conj (l b c : F) (hl : l ≠ 0) :
    tor l * tor l⁻¹ = 1 ∧ tor l * eU b * tor l⁻¹ = eU (l ^ 2 * b) ∧
      tor l * eL c * tor l⁻¹ = eL (l⁻¹ ^ 2 * c) := by
  simp only [tor, eU, eL, mul_fin_two, one_fin_two, mat_eq, inv_inv]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;> field_simp <;> ring

/-- Page 32, (20) and (24): `σ₀(β)² = u(−1) = ω`; `σ₀(β)⁻¹ = σ₀(−β)`;
`σ₀(β)u(λ)σ₀(β)⁻¹ = u(λ⁻¹)`; `σ₀(λβ) = u(λ)σ₀(β) = σ₀(β)u(λ⁻¹)`; `σ₁(γ) = σ₀(−γ⁻¹)`,
`σ₁(λγ) = u(λ⁻¹)σ₁(γ) = σ₁(γ)u(λ)`. -/
@[montpellier "83, 32"]
theorem sigma0_relations (b l c : F) (hb : b ≠ 0) (hl : l ≠ 0) (hc : c ≠ 0) :
    sig0 b * sig0 b = !![-1, 0; 0, -1] ∧ sig0 b * sig0 (-b) = 1 ∧
      sig0 b * tor l * sig0 (-b) = tor l⁻¹ ∧
      sig0 (l * b) = tor l * sig0 b ∧ sig0 (l * b) = sig0 b * tor l⁻¹ ∧
      Nm c = sig0 (-c⁻¹) ∧ Nm (l * c) = tor l⁻¹ * Nm c ∧ Nm (l * c) = Nm c * tor l := by
  simp only [sig0, tor, Nm, mul_fin_two, one_fin_two, mat_eq, inv_inv]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    (try field_simp) <;> (try ring) <;> trivial

/-- Page 33, (25) (boxed) and margin: `σ₀(β)(e₀(λβ)) = e₁(−λβ⁻¹)`; for `λ = 1` the
« formule fondamentale » `σ₀(β)(e₀(β)) = e₁(−β⁻¹)`. -/
@[montpellier "83, 33"]
theorem fundamental (b l : F) (hb : b ≠ 0) :
    sig0 b * eU (l * b) * sig0 (-b) = eL (-l * b⁻¹) := by
  simp only [sig0, eU, eL, mul_fin_two, mat_eq, inv_neg, neg_neg]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- Page 33, (28): for `g = [[a, b], [c, d]]` of determinant `1`,
`ge₀(β)g⁻¹ = [[1 − acβ, a²β], [−c²β, 1 + acβ]]` (`g⁻¹ = adj g = [[d, −b], [−c, a]]`). -/
@[montpellier "83, 33"]
theorem conj_e0 (a b c d β : F) (hg : a * d - b * c = 1) :
    !![a, b; c, d] * eU β * !![d, -b; -c, a] =
      !![1 - a * c * β, a ^ 2 * β; -(c ^ 2 * β), 1 + a * c * β] := by
  simp only [eU, mul_fin_two, mat_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination hg
  · ring
  · ring
  · linear_combination hg

/-- Page 33, (29) with its margin: for `g` of determinant `1`, `g(U₀) ⊂ U₁` iff `a = 0`, and it
suffices that `g(e₀(β)) ∈ U₁` for one `β ≠ 0`; then (28') `g(e₀(β)) = e₁(−c²β)`. -/
@[montpellier "83, 33"]
theorem transporter_iff (a b c d β : F) (hg : a * d - b * c = 1) (hβ : β ≠ 0) :
    (∃ γ, !![a, b; c, d] * eU β * !![d, -b; -c, a] = eL γ) ↔ a = 0 := by
  rw [conj_e0 a b c d β hg]
  simp only [eL, mat_eq]
  constructor
  · rintro ⟨γ, -, h01, -, -⟩
    rcases mul_eq_zero.1 h01 with h | h
    · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
    · exact absurd h hβ
  · rintro rfl
    exact ⟨-(c ^ 2 * β), by ring, by ring, rfl, by ring⟩

/-- Page 34, (35): `e₁(γ)e₀(β)e₁(γ) = [[1 + βγ, β], [γ(2 + βγ), 1 + βγ]]`. -/
@[montpellier "83, 34"]
theorem braid_matrix (b c : F) :
    eL c * eU b * eL c = !![1 + b * c, b; c * (2 + b * c), 1 + b * c] := by
  simp only [eU, eL, mul_fin_two, mat_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Page 34, (37): for `β` invertible, a) `βγ = −1` ⟺ b), c) (the product has `a = 0`, resp.
`d = 0`) ⟺ e) `e₁(γ)e₀(β)e₁(γ) = σ₀(β)`, which is (32) for `γ = −β⁻¹`. -/
@[montpellier "83, 32, 34"]
theorem braid_equiv (b c : F) (hb : b ≠ 0) :
    (b * c = -1 ↔ 1 + b * c = 0) ∧
      (b * c = -1 ↔ eL c * eU b * eL c = sig0 b) := by
  rw [braid_matrix]
  refine ⟨⟨fun h => by linear_combination h, fun h => by linear_combination h⟩, ?_⟩
  simp only [sig0, mat_eq]
  constructor
  · intro h
    have hc : c = -b⁻¹ := by field_simp; linear_combination h
    subst hc
    refine ⟨?_, by simp, ?_, ?_⟩ <;> field_simp <;> ring
  · rintro ⟨h, -, -, -⟩
    linear_combination h

/-- Page 34, (33)–(34): `ρ(β) = σ₀(β)e₀(β) = [[0, β], [−β⁻¹, −1]]` and `ρ(β)³ = 1`. -/
@[montpellier "83, 34"]
theorem rho_cube (b : F) (hb : b ≠ 0) :
    sig0 b * eU b = !![0, b; -b⁻¹, -1] ∧ (sig0 b * eU b) ^ 3 = 1 := by
  have h : sig0 b * eU b = !![0, b; -b⁻¹, -1] := by
    simp only [sig0, eU, mul_fin_two, mat_eq]
    refine ⟨by ring, by ring, by ring, ?_⟩
    field_simp
    ring
  refine ⟨h, ?_⟩
  rw [h, pow_succ, pow_two]
  simp only [mul_fin_two, one_fin_two, mat_eq]
  have hbb : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
  exact ⟨by linear_combination hbb, by linear_combination (-b) * hbb,
    by linear_combination b⁻¹ * hbb, by linear_combination 2 * hbb⟩

/-- Page 34, (34): « `ρ(β) = u(β)ρ'` », `ρ' = ρ(1)`, is false for `β = 2` over `ℚ`, read either
as a product (the transcription) or as the conjugate `u(β)(ρ')` (the second transcription). -/
@[montpellier "83, 34"]
theorem rho_page_false :
    sig0 (2 : ℚ) * eU 2 ≠ tor 2 * (sig0 1 * eU 1) ∧
      sig0 (2 : ℚ) * eU 2 ≠ tor 2 * (sig0 1 * eU 1) * tor 2⁻¹ := by
  simp only [sig0, eU, tor, mul_fin_two, inv_inv]
  refine ⟨?_, ?_⟩ <;> rw [Ne, mat_eq] <;> norm_num

/-- Page 35, (39): for `β` invertible, the braid relation `e₀(β)e₁(γ)e₀(β) = e₁(γ)e₀(β)e₁(γ)`
holds iff `βγ = −1`: the pairing `L₀ ⊗ L₁ ≃ Λ` is read off the group. -/
@[montpellier "83, 35"]
theorem braid_iff (b c : F) (hb : b ≠ 0) :
    eU b * eL c * eU b = eL c * eU b * eL c ↔ b * c = -1 := by
  rw [braid_matrix]
  simp only [eU, eL, mul_fin_two, mat_eq]
  constructor
  · rintro ⟨-, h, -, -⟩
    have h2 : b * (1 + b * c) = 0 := by linear_combination h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 hb
    · linear_combination h3
  · intro h
    refine ⟨by ring, ?_, ?_, by ring⟩
    · linear_combination b * h
    · linear_combination (-c) * h

/-- Page 35, (40): the bijection `β ↦ β^∨ = −β⁻¹` of `U₀*` onto `U₁*` satisfies
`(λβ)^∨ = λ⁻¹β^∨`. -/
@[montpellier "83, 35"]
theorem dual_scale (l b : F) : -(l * b)⁻¹ = l⁻¹ * -b⁻¹ := by
  rw [mul_inv]; ring

end Grothendieck.Folder83SL2
