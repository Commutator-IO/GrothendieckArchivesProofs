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
their inverses. They are checked first over a field `F`, then (namespace `OverRing`) over a
commutative ring `Λ` as on the page, with the inverted parameters in `Λ^*`. Page numbers are
those of our transcription.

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

Over a commutative ring `Λ`: `OverRing.big_cell`, `OverRing.big_cell_decomp`,
`OverRing.big_cell_inj`, `OverRing.commutator`, `OverRing.exchange`, `OverRing.exchange_neg`,
`OverRing.N_conj`, `OverRing.product_formula`, `OverRing.product_formula_singular`,
`OverRing.torus_conj`, `OverRing.sigma0_relations`, `OverRing.fundamental`, `OverRing.conj_e0`,
`OverRing.transporter_iff` and `OverRing.transporter_all_iff` ((29) by the page's argument
`a = a(ad − bc) = 0`), `OverRing.transporter_strict` ((28')), `OverRing.braid_matrix`,
`OverRing.braid_equiv`, `OverRing.rho_cube`, `OverRing.braid_iff`, `OverRing.dual_scale`.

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

/-! ## Over a commutative ring `Λ` (pages 23–36)

The redaction of pages 29–36 works in `SL(2, Λ)` for a ring `Λ`, with `L₀ = L₁ = Λ` once `L₀` is
free (margin of page 32); the parameters that are inverted are units of `Λ`. The definitions and
statements below are those of the field section with `Λ` a commutative ring and the inverted
parameters in `Λˣ`; the proofs only use `λλ⁻¹ = 1`. -/

namespace OverRing

variable {Λ : Type*} [CommRing Λ]

/-- `e(α) = e₀(α)` over `Λ`. -/
def eU (a : Λ) : Matrix (Fin 2) (Fin 2) Λ := !![1, a; 0, 1]
/-- `e'(β) = e₁(β)` over `Λ`. -/
def eL (b : Λ) : Matrix (Fin 2) (Fin 2) Λ := !![1, 0; b, 1]
/-- `u(λ) = diag(λ, λ⁻¹)` for `λ ∈ Λ^*` (page 30, (10)). -/
def tor (l : Λˣ) : Matrix (Fin 2) (Fin 2) Λ := !![(l : Λ), 0; 0, ((l⁻¹ : Λˣ) : Λ)]
/-- `N(c) = σ₁(c) = [[0, −c⁻¹], [c, 0]]` for `c ∈ Λ^*`. -/
def Nm (c : Λˣ) : Matrix (Fin 2) (Fin 2) Λ := !![0, -((c⁻¹ : Λˣ) : Λ); (c : Λ), 0]
/-- `σ₀(β) = [[0, β], [−β⁻¹, 0]]` for `β ∈ Λ^*` (page 32, (19)). -/
def sig0 (b : Λˣ) : Matrix (Fin 2) (Fin 2) Λ := !![(0 : Λ), b; -((b⁻¹ : Λˣ) : Λ), 0]

/-- Page 23 (boxed), over `Λ`: `e(α)u(λ)e'(β) = [[λ + λ⁻¹αβ, λ⁻¹α], [λ⁻¹β, λ⁻¹]]`. -/
@[montpellier "83, 23"]
theorem big_cell (a : Λ) (l : Λˣ) (b : Λ) :
    eU a * tor l * eL b =
      !![(l : Λ) + ↑l⁻¹ * a * b, ↑l⁻¹ * a; ↑l⁻¹ * b, ↑l⁻¹] := by
  simp only [eU, tor, eL, mul_fin_two, mat_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Page 23, over `Λ`: every `g` of determinant `1` with `d ∈ Λ^*` is `e(b/d)u(d⁻¹)e'(c/d)`;
with `big_cell`, the big cell is `{d ∈ Λ^*}`. -/
@[montpellier "83, 23"]
theorem big_cell_decomp (a b c : Λ) (d : Λˣ) (hg : a * d - b * c = 1) :
    !![a, b; c, (d : Λ)] = eU (b * ↑d⁻¹) * tor d⁻¹ * eL (c * ↑d⁻¹) := by
  rw [big_cell, inv_inv]
  revert hg
  obtain ⟨d, di, hd, -⟩ := d
  simp only [Units.inv_mk, Units.val_mk, mat_eq]
  intro hg
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (-a - b * c * di) * hd + di * hg
  · linear_combination (-b) * hd
  · linear_combination (-c) * hd
  · trivial

/-- Page 23, over `Λ`: `U₀ × T × U₁ → H` is injective. -/
@[montpellier "83, 23"]
theorem big_cell_inj (a b a' b' : Λ) (l l' : Λˣ)
    (h : eU a * tor l * eL b = eU a' * tor l' * eL b') : a = a' ∧ l = l' ∧ b = b' := by
  rw [big_cell, big_cell, mat_eq] at h
  obtain ⟨-, h01, h10, h11⟩ := h
  have hl : l = l' := inv_injective (Units.ext h11)
  subst hl
  have hc (x y : Λ) (hxy : (↑l⁻¹ : Λ) * x = ↑l⁻¹ * y) : x = y := by
    simpa only [← mul_assoc, Units.mul_inv, one_mul] using congrArg ((l : Λ) * ·) hxy
  exact ⟨hc a a' h01, rfl, hc b b' h10⟩

/-- Page 23, over `Λ`: for `αβ = 1`, `[e(α), e'(β)] = [[3, −α], [α⁻¹, 0]]`. -/
@[montpellier "83, 23"]
theorem commutator (a b : Λ) (h : a * b = 1) :
    eU a * eL b * eU (-a) * eL (-b) = !![3, -a; b, 0] := by
  simp only [eU, eL, mul_fin_two, mat_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (a * b + 2) * h
  · linear_combination (-a) * h
  · linear_combination b * h
  · linear_combination -h

/-- Page 25 (boxed), over `Λ`: if `s = 1 + αβ` is a unit,
`e'(β)e(α) = e(α/s)u(1/s)e'(β/s)`. -/
@[montpellier "83, 25"]
theorem exchange (a b : Λ) (s : Λˣ) (hs : (s : Λ) = 1 + a * b) :
    eL b * eU a = eU (a * ↑s⁻¹) * tor s⁻¹ * eL (b * ↑s⁻¹) := by
  rw [big_cell, inv_inv]
  revert hs
  obtain ⟨s, si, hsi, -⟩ := s
  simp only [Units.inv_mk, Units.val_mk]
  rintro rfl
  simp only [eU, eL, mul_fin_two, mat_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (-a * b * si - 1) * hsi
  · linear_combination (-a) * hsi
  · linear_combination (-b) * hsi
  · ring

/-- Page 25 (boxed), over `Λ`: `e'(β)e(−β⁻¹)e'(β) = N(β)` for `β ∈ Λ^*`. -/
@[montpellier "83, 25"]
theorem exchange_neg (b : Λˣ) :
    eL (b : Λ) * eU (-((b⁻¹ : Λˣ) : Λ)) * eL (b : Λ) = Nm b := by
  obtain ⟨b, bi, hb, -⟩ := b
  simp only [eU, eL, Nm, Units.inv_mk, Units.val_mk, mul_fin_two, mat_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (-1) * hb
  · ring
  · linear_combination (-b) * hb
  · linear_combination (-1) * hb

/-- Page 27 (boxed), over `Λ`: `N(t)e(α)N(t)⁻¹ = e'(−t²α)`, with `N(t)⁻¹ = N(−t)`. -/
@[montpellier "83, 27"]
theorem N_conj (t : Λˣ) (a : Λ) :
    Nm t * Nm (-t) = 1 ∧ Nm t * eU a * Nm (-t) = eL (-(t : Λ) ^ 2 * a) := by
  simp only [Nm, inv_neg, Units.val_neg]
  obtain ⟨t, ti, ht, -⟩ := t
  simp only [eU, eL, Units.inv_mk, Units.val_mk, mul_fin_two, one_fin_two, mat_eq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · linear_combination ht
  · ring
  · ring
  · linear_combination ht
  · linear_combination ht
  · ring
  · ring
  · linear_combination ht

/-- Page 27, first boxed formula, corrected, over `Λ`: for `s = 1 + α'β` a unit,
`e(α)u(λ)e'(β) · e(α')u(λ')e'(β') = e(α + λ²α'/s) u(λλ'/s) e'(β' + λ'²β/s)`. -/
@[montpellier "83, 27"]
theorem product_formula (a b a' b' : Λ) (l l' s : Λˣ) (hs : (s : Λ) = 1 + a' * b) :
    eU a * tor l * eL b * (eU a' * tor l' * eL b') =
      eU (a + (l : Λ) ^ 2 * a' * ↑s⁻¹) * tor (l * l' * s⁻¹) *
        eL (b' + (l' : Λ) ^ 2 * b * ↑s⁻¹) := by
  rw [big_cell, big_cell, big_cell]
  obtain ⟨l, li, hl, -⟩ := l
  obtain ⟨l', li', hl2, -⟩ := l'
  revert hs
  obtain ⟨s, si, hsi, -⟩ := s
  simp only [Units.val_mul, _root_.mul_inv_rev, Units.inv_mk, Units.val_mk]
  rintro rfl
  simp only [mul_fin_two, mat_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (a * a' * b ^ 2 * li * l' ^ 2 * li' * si - a * a' * b ^ 2 * li * l' * si +
      a * b * li * l' ^ 2 * li' * si - a * b * li * l' * si - a * b * li * l' +
      a' ^ 2 * b * b' * l ^ 2 * li * li' * si - a' ^ 2 * b * b' * l * li' * si -
      a' * b * l * l' * si + a' * b' * l ^ 2 * li * li' * si - a' * b' * l * li' * si -
      a' * b' * l * li' - l * l') * hsi +
      (-a' * l * li' * si ^ 2 * (a' * b + 1) * (a' * b * b' + b * l' ^ 2 + b')) * hl +
      (-b * l' * si ^ 2 * (a' * b + 1) * (a * a' * b * li + a * li + a' * l)) * hl2
  · linear_combination (-a' * l * li') * hsi + (-a' * l * li' * si * (a' * b + 1)) * hl
  · linear_combination (-b * li * l') * hsi + (-b * li * l' * si * (a' * b + 1)) * hl2
  · ring

/-- Page 27, second boxed formula, corrected, over `Λ`: if `β ∈ Λ^*` and `α'β = −1`,
`e(α)u(λ)e'(β)e(α')u(λ')e'(β') = N(βλ⁻¹λ') e'(β' − λ'²β − αβ²λ'²λ⁻²)`. -/
@[montpellier "83, 27"]
theorem product_formula_singular (a a' b' : Λ) (l l' b : Λˣ) (h : a' * b = -1) :
    eU a * tor l * eL (b : Λ) * (eU a' * tor l' * eL b') =
      Nm (b * l⁻¹ * l') *
        eL (b' - (l' : Λ) ^ 2 * b - a * (b : Λ) ^ 2 * (l' : Λ) ^ 2 * (↑l⁻¹ : Λ) ^ 2) := by
  have ha' : a' = -↑b⁻¹ := by
    linear_combination ((b⁻¹ : Λˣ) : Λ) * h - a' * Units.inv_mul b
  subst ha'
  rw [big_cell, big_cell]
  obtain ⟨l, li, hl, -⟩ := l
  obtain ⟨l', li', hl2, -⟩ := l'
  obtain ⟨b, bi, hb, -⟩ := b
  simp only [Nm, eL, Units.val_mul, _root_.mul_inv_rev, Units.inv_mk, Units.val_mk, mul_fin_two,
    mat_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (-a * b ^ 2 * bi * li * l' ^ 2 * li') * hl +
      (-b * bi * l' * (a * b * li + l)) * hl2 + (-a * b * li * l' - a * b' * li * li' - l * l') * hb
  · linear_combination (-a * li * li') * hb
  · linear_combination (-b' * li * li') * hb
  · linear_combination (-li * li') * hb

/-- Page 31, (14)–(15), over `Λ`: `u(λ)u(λ⁻¹) = 1`, `u(λ)(e₀(β)) = e₀(λ²β)` and
`u(λ)(e₁(γ)) = e₁(λ⁻²γ)`. -/
@[montpellier "83, 31"]
theorem torus_conj (l : Λˣ) (b c : Λ) :
    tor l * tor l⁻¹ = 1 ∧ tor l * eU b * tor l⁻¹ = eU ((l : Λ) ^ 2 * b) ∧
      tor l * eL c * tor l⁻¹ = eL ((↑l⁻¹ : Λ) ^ 2 * c) := by
  obtain ⟨l, li, hl, -⟩ := l
  simp only [tor, eU, eL, Units.inv_mk, Units.val_mk, mul_fin_two, one_fin_two, mat_eq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    first | ring1 | linear_combination hl

/-- Page 32, (20) and (24), over `Λ`: `σ₀(β)² = u(−1) = ω`; `σ₀(β)⁻¹ = σ₀(−β)`;
`σ₀(β)u(λ)σ₀(β)⁻¹ = u(λ⁻¹)`; `σ₀(λβ) = u(λ)σ₀(β) = σ₀(β)u(λ⁻¹)`; `σ₁(γ) = σ₀(−γ⁻¹)`,
`σ₁(λγ) = u(λ⁻¹)σ₁(γ) = σ₁(γ)u(λ)`. -/
@[montpellier "83, 32"]
theorem sigma0_relations (b l c : Λˣ) :
    sig0 b * sig0 b = !![-1, 0; 0, -1] ∧ sig0 b * sig0 (-b) = 1 ∧
      sig0 b * tor l * sig0 (-b) = tor l⁻¹ ∧
      sig0 (l * b) = tor l * sig0 b ∧ sig0 (l * b) = sig0 b * tor l⁻¹ ∧
      Nm c = sig0 (-c⁻¹) ∧ Nm (l * c) = tor l⁻¹ * Nm c ∧ Nm (l * c) = Nm c * tor l := by
  simp only [sig0, tor, Nm, inv_neg, inv_inv, Units.val_neg, Units.val_mul, mul_inv]
  obtain ⟨b, bi, hb, -⟩ := b
  obtain ⟨l, li, hl, -⟩ := l
  obtain ⟨c, ci, hc, -⟩ := c
  simp only [Units.inv_mk, Units.val_mk, mul_fin_two, one_fin_two, mat_eq]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    first | trivial | ring1 | linear_combination hb | linear_combination -hb |
      linear_combination li * hb | linear_combination l * hb

/-- Page 33, (25) (boxed) and margin, over `Λ`: `σ₀(β)(e₀(λβ)) = e₁(−λβ⁻¹)`. -/
@[montpellier "83, 33"]
theorem fundamental (b : Λˣ) (l : Λ) :
    sig0 b * eU (l * b) * sig0 (-b) = eL (-l * ↑b⁻¹) := by
  simp only [sig0, inv_neg, Units.val_neg]
  obtain ⟨b, bi, hb, -⟩ := b
  simp only [eU, eL, Units.inv_mk, Units.val_mk, mul_fin_two, mat_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination hb
  · ring
  · linear_combination (-bi * l) * hb
  · linear_combination hb

/-- Page 33, (28), over `Λ`: `ge₀(β)g⁻¹ = [[1 − acβ, a²β], [−c²β, 1 + acβ]]`. -/
@[montpellier "83, 33"]
theorem conj_e0 (a b c d β : Λ) (hg : a * d - b * c = 1) :
    !![a, b; c, d] * eU β * !![d, -b; -c, a] =
      !![1 - a * c * β, a ^ 2 * β; -(c ^ 2 * β), 1 + a * c * β] := by
  simp only [eU, mul_fin_two, mat_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination hg
  · ring
  · ring
  · linear_combination hg

/-- Page 33, (29) with its margin, over `Λ`, by the page's argument (`a²β = acβ = 0`, so
`a = a(ad − bc) = 0`): for one `β ∈ Λ^*`, `g(e₀(β)) ∈ U₁` iff `a = 0`. -/
@[montpellier "83, 33"]
theorem transporter_iff (a b c d : Λ) (β : Λˣ) (hg : a * d - b * c = 1) :
    (∃ γ, !![a, b; c, d] * eU (β : Λ) * !![d, -b; -c, a] = eL γ) ↔ a = 0 := by
  rw [conj_e0 a b c d β hg]
  simp only [eL, mat_eq]
  constructor
  · rintro ⟨γ, h00, h01, -, -⟩
    have hβ := Units.mul_inv β
    have hac : a * c = 0 := by linear_combination (-(↑β⁻¹ : Λ)) * h00 - a * c * hβ
    have ha2 : a ^ 2 = 0 := by linear_combination (↑β⁻¹ : Λ) * h01 - a ^ 2 * hβ
    linear_combination (-a) * hg + d * ha2 - b * hac
  · rintro rfl
    exact ⟨-(c ^ 2 * β), by ring, by ring, rfl, by ring⟩

/-- Page 33, (28'), over `Λ`: if `a = 0` then `−bc = 1`, `c` is a unit and
`g(e₀(β)) = e₁(−c²β)`, so `int(g)` maps `U₀` onto `U₁`. -/
@[montpellier "83, 33"]
theorem transporter_strict (b c d β : Λ) (hg : 0 * d - b * c = 1) :
    IsUnit c ∧ !![0, b; c, d] * eU β * !![d, -b; -c, 0] = eL (-(c ^ 2 * β)) := by
  refine ⟨⟨⟨c, -b, by linear_combination hg, by linear_combination hg⟩, rfl⟩, ?_⟩
  rw [conj_e0 0 b c d β hg]
  simp only [eL, mat_eq]
  refine ⟨?_, ?_, trivial, ?_⟩ <;> ring

/-- Page 33, (29), over `Λ`: `Transp_H(U₀, U₁) = {a = 0}`, i.e. `g(U₀) ⊂ U₁` iff `a = 0`. -/
@[montpellier "83, 33"]
theorem transporter_all_iff (a b c d : Λ) (hg : a * d - b * c = 1) :
    (∀ β : Λ, ∃ γ, !![a, b; c, d] * eU β * !![d, -b; -c, a] = eL γ) ↔ a = 0 := by
  refine ⟨fun h => (transporter_iff a b c d 1 hg).1 (h 1), fun ha β => ?_⟩
  subst ha
  exact ⟨_, (transporter_strict b c d β hg).2⟩

/-- Page 34, (35), over `Λ`: `e₁(γ)e₀(β)e₁(γ) = [[1 + βγ, β], [γ(2 + βγ), 1 + βγ]]`. -/
@[montpellier "83, 34"]
theorem braid_matrix (b c : Λ) :
    eL c * eU b * eL c = !![1 + b * c, b; c * (2 + b * c), 1 + b * c] := by
  simp only [eU, eL, mul_fin_two, mat_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Page 34, (37), over `Λ`: for `β ∈ Λ^*`, a) `βγ = −1` ⟺ b), c) (`a = 0`, resp. `d = 0`)
⟺ e) `e₁(γ)e₀(β)e₁(γ) = σ₀(β)`, which is (32). -/
@[montpellier "83, 32, 34"]
theorem braid_equiv (b : Λˣ) (c : Λ) :
    ((b : Λ) * c = -1 ↔ 1 + b * c = 0) ∧
      ((b : Λ) * c = -1 ↔ eL c * eU (b : Λ) * eL c = sig0 b) := by
  rw [braid_matrix]
  refine ⟨⟨fun h => by linear_combination h, fun h => by linear_combination h⟩, ?_⟩
  obtain ⟨b, bi, hb, -⟩ := b
  simp only [sig0, Units.inv_mk, Units.val_mk, mat_eq]
  constructor
  · intro h
    refine ⟨by linear_combination h, trivial, by linear_combination (c + bi) * h - c * hb,
      by linear_combination h⟩
  · rintro ⟨h, -, -, -⟩
    linear_combination h

/-- Page 34, (33)–(34), over `Λ`: `ρ(β) = σ₀(β)e₀(β) = [[0, β], [−β⁻¹, −1]]` and
`ρ(β)³ = 1`. -/
@[montpellier "83, 34"]
theorem rho_cube (b : Λˣ) :
    sig0 b * eU (b : Λ) = !![0, (b : Λ); -↑b⁻¹, -1] ∧ (sig0 b * eU (b : Λ)) ^ 3 = 1 := by
  obtain ⟨b, bi, hb, -⟩ := b
  simp only [sig0, eU, Units.inv_mk, Units.val_mk]
  have h : !![(0 : Λ), b; -bi, 0] * !![1, b; 0, 1] = !![0, b; -bi, -1] := by
    simp only [mul_fin_two, mat_eq]
    refine ⟨by ring, by ring, by ring, by linear_combination (-1) * hb⟩
  refine ⟨h, ?_⟩
  rw [h, pow_succ, pow_two]
  simp only [mul_fin_two, one_fin_two, mat_eq]
  exact ⟨by linear_combination hb, by linear_combination (-b) * hb,
    by linear_combination bi * hb, by linear_combination 2 * hb⟩

/-- Page 35, (39), over `Λ`: for `β ∈ Λ^*`, `e₀(β)e₁(γ)e₀(β) = e₁(γ)e₀(β)e₁(γ)` iff
`βγ = −1`. -/
@[montpellier "83, 35"]
theorem braid_iff (b : Λˣ) (c : Λ) :
    eU (b : Λ) * eL c * eU (b : Λ) = eL c * eU (b : Λ) * eL c ↔ (b : Λ) * c = -1 := by
  rw [braid_matrix]
  simp only [eU, eL, mul_fin_two, mat_eq]
  constructor
  · rintro ⟨-, h, -, -⟩
    linear_combination (↑b⁻¹ : Λ) * h - (1 + (b : Λ) * c) * Units.inv_mul b
  · intro h
    refine ⟨by ring, ?_, ?_, by ring⟩
    · linear_combination (b : Λ) * h
    · linear_combination (-c) * h

/-- Page 35, (40), over `Λ`: `β ↦ β^∨ = −β⁻¹` on `Λ^*` satisfies `(λβ)^∨ = λ⁻¹β^∨`. -/
@[montpellier "83, 35"]
theorem dual_scale (l b : Λˣ) : -(l * b)⁻¹ = l⁻¹ * -b⁻¹ := by
  rw [mul_inv, mul_neg]

end OverRing

end Grothendieck.Folder83SL2
