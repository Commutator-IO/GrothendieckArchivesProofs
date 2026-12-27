/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder140_2AffinePlane
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Grothendieck.Attr

/-!
# Folder 140-2, pages 549, 551, 555, 565, 573, 574: `n` points on a line and the cross-ratio

The end of the first part of *La Longue Marche*. `M^!_{0,n}` classifies the projective lines with
`n` disjoint sections, numbered. Here only its points over a field `K` are treated: the families of
`n` distinct points of `ℙ¹(K) = OnePoint K`, up to the group `GL(2, K)`.

## Main results

* `lam`: the cross-ratio, with its values in `ℙ¹(K)`; `lam_coe`: the formula (79);
  `smul_eq_lam`: (77), (78), it is the image of `x₄` by the homography which sends `(x₁, x₂, x₃)` to
  `(0, 1, ∞)`; `lam_smul`, `lam_zero_one_infty`, `eq_lam`: a) and b) of page 574, which characterise
  it.
* `exists_smul_iff`, `lam_mem`, `exists_family` (page 549, (30)):
  `M^!_{0,n} ≃ Mon(I_{n-3}, U_{0,3})` on the points over `K`, by
  `x ↦ (λ(x₁, x₂, x₃, x_i))_{3 < i ≤ n}`.
* `exists_involution`, `existsUnique_involution` (page 555, Corollaire): for four points and a
  permutation of type `(2, 2)` of the indices, there is one and only one automorphism of the line
  which induces it.
* `exists_smul_of_inV` (page 551, Proposition): `V(I)` acts trivially on `M^!_{0,I}`, the points at
  infinity included, which completes `Folder140_2Klein`.
* `exists_phi` (page 574, c), (80)): the homomorphism `σ ↦ φ_σ` from `𝔖₄` to the group of the
  homographies, through `𝔖₃`, with `λ(x_{σ⁻¹1}, …, x_{σ⁻¹4}) = φ_σ(λ(x₁, …, x₄))`.
* `f_one_neg_one` (page 565, (62), (63)).

## Where the page differs

Read on the facsimile.

* Page 552: « l'opération naïve » of `𝔖₃` on `U_{0,3}` corresponds to the subgroup `𝔖₃ × 𝔖₁` of
  `𝔖₄` « qui fixe les trois premiers éléments ». It is the subgroup which *permutes* the first three
  elements and fixes the last one (the permutations which fix the first three elements are trivial).
* Page 565, (62): `f₁(λ) = λ²(λ - 1)²/(λ² - λ + 1)² = (2²/3³) f(λ)`. The exponent of the denominator
  must be `3`, as in (58), page 563; with it `f₁(-1) = 2²/3³`, which is (63), and with `2` one finds
  `2²/3²` (`f_one_neg_one`).
* Page 555: the page notes that the Corollaire does not need `s₃` and `s₄` to be disjoint. This is
  right, and `s₁`, `s₂` need not be disjoint either for the existence (`exists_involution`).

## Not formalised

The scheme `M^!_{0,n}`, its functor (29), the statements over a base; the elliptic curves.

## References

* A. Grothendieck, folder 140-2, pages 549 to 555, 565, 573 and 574, facsimile;
  `docs/review/folder-140-inventory.md`

The proofs were produced by an AI and are checked by Lean; no person has reviewed them. No claim of
novelty is made.
-/

@[expose] public section

namespace Grothendieck.Folder140_2CrossRatio

open Matrix OnePoint Equiv Folder140_2 Folder140_2AffinePlane

variable {K : Type*} [Field K] [DecidableEq K]

/-! ### Homogeneous coordinates -/

/-- Homogeneous coordinates of a point of `ℙ¹(K)`: `(1, 0)` for `∞` and `(z, 1)` for `z ∈ K`. -/
def hom : OnePoint K → K × K
  | ∞ => (1, 0)
  | (z : K) => (z, 1)

omit [DecidableEq K] in
@[simp] theorem hom_infty : hom (∞ : OnePoint K) = (1, 0) := rfl

omit [DecidableEq K] in
@[simp] theorem hom_coe (z : K) : hom (z : OnePoint K) = (z, 1) := rfl

/-- The determinant of the homogeneous coordinates of two points. -/
def br (p q : OnePoint K) : K := (hom p).1 * (hom q).2 - (hom p).2 * (hom q).1

omit [DecidableEq K] in
theorem br_eq_zero {p q : OnePoint K} : br p q = 0 ↔ p = q := by
  induction p using OnePoint.rec <;> induction q using OnePoint.rec <;>
    simp [br, sub_eq_zero, eq_comm]

theorem smul_eq_iff (g : GL (Fin 2) K) (p q : OnePoint K) :
    g • p = q ↔ (g 0 0 * (hom p).1 + g 0 1 * (hom p).2) * (hom q).2 -
      (g 1 0 * (hom p).1 + g 1 1 * (hom p).2) * (hom q).1 = 0 := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 ≠ 0 := by
    have := g.det_ne_zero
    rwa [det_fin_two] at this
  induction p using OnePoint.rec with
  | infty =>
    rw [smul_infty_eq_ite]
    induction q using OnePoint.rec with
    | infty => split_ifs with h <;> simp [h]
    | coe z =>
      split_ifs with h
      · have h1 : g 0 0 ≠ 0 := fun h0 => hdet (by rw [h, h0]; ring)
        simp [h, h1]
      · rw [OnePoint.coe_eq_coe, div_eq_iff h]
        simp [sub_eq_zero, mul_comm]
  | coe y =>
    rw [smul_some_eq_ite]
    induction q using OnePoint.rec with
    | infty =>
      split_ifs with h
      · simp [h]
      · simp only [hom_coe, hom_infty, mul_one, mul_zero, zero_sub, neg_eq_zero, h, iff_false]
        exact OnePoint.coe_ne_infty _
    | coe z =>
      split_ifs with h
      · have h1 : g 0 0 * y + g 0 1 ≠ 0 := by
          intro h0
          by_cases hc : g 1 0 = 0
          · rw [hc, zero_mul, zero_add] at h
            exact hdet (by rw [h, hc]; ring)
          · exact mul_ne_zero hc hdet (by linear_combination g 1 0 * g 0 0 * h - g 1 0 * g 1 0 * h0)
        simp [h, h1]
      · rw [OnePoint.coe_eq_coe, div_eq_iff h]
        simp [sub_eq_zero, mul_comm]

/-- (77), page 573: the homography which sends three distinct points `a, b, c` to `0, 1, ∞`. -/
@[montpellier "140-2, 573"]
theorem exists_smul_zero_one_infty {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : ∃ g : GL (Fin 2) K, g • a = ((0 : K) : OnePoint K) ∧
      g • b = ((1 : K) : OnePoint K) ∧ g • c = ∞ := by
  have h1 : br b a ≠ 0 := fun h => hab (br_eq_zero.1 h).symm
  have h2 : br a c ≠ 0 := fun h => hac (br_eq_zero.1 h)
  have h3 : br b c ≠ 0 := fun h => hbc (br_eq_zero.1 h)
  let N : Matrix (Fin 2) (Fin 2) K :=
    !![(hom a).2 * br b c, -(hom a).1 * br b c; (hom c).2 * br b a, -(hom c).1 * br b a]
  have hN : N.det ≠ 0 := by
    have : N.det = br b c * br b a * br a c := by
      rw [det_fin_two_of]; simp only [br]; ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero h3 h1) h2
  refine ⟨GeneralLinearGroup.mkOfDetNeZero N hN, ?_, ?_, ?_⟩ <;> rw [smul_eq_iff] <;>
    simp [N, GeneralLinearGroup.mkOfDetNeZero, br] <;> ring

/-- A homography which fixes three distinct points is the identity. -/
theorem smul_eq_self {g : GL (Fin 2) K} {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha : g • a = a) (hb : g • b = b) (hc : g • c = c) (p : OnePoint K) :
    g • p = p := by
  obtain ⟨h, h0, h1, h2⟩ := exists_smul_zero_one_infty hab hac hbc
  have key : ∀ {x y : OnePoint K}, h • x = y → g • x = x → (h * g * h⁻¹) • y = y := by
    rintro x _ rfl hx
    rw [mul_smul, mul_smul, inv_smul_smul, hx]
  have e0 := (smul_eq_iff _ _ _).1 (key h0 ha)
  have e1 := (smul_eq_iff _ _ _).1 (key h1 hb)
  have e2 := (smul_eq_iff _ _ _).1 (key h2 hc)
  have e3 : (h * g * h⁻¹) • h • p = h • p := by
    rw [smul_eq_iff]
    generalize h * g * h⁻¹ = k at *
    simp only [hom_coe, hom_infty] at e0 e1 e2
    linear_combination ((hom (h • p)).2 * (hom (h • p)).2 - (hom (h • p)).1 * (hom (h • p)).2) * e0
      + (hom (h • p)).1 * (hom (h • p)).2 * e1
      + ((hom (h • p)).1 * (hom (h • p)).1 - (hom (h • p)).1 * (hom (h • p)).2) * e2
  rw [mul_smul, mul_smul, inv_smul_smul] at e3
  exact MulAction.injective h e3

/-- Two homographies which agree on three distinct points are equal on `ℙ¹(K)`. -/
theorem smul_eq_smul {g g' : GL (Fin 2) K} {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha : g • a = g' • a) (hb : g • b = g' • b) (hc : g • c = g' • c)
    (p : OnePoint K) : g • p = g' • p := by
  have h : ∀ {x : OnePoint K}, g • x = g' • x ↔ (g'⁻¹ * g) • x = x := by
    intro x; rw [mul_smul, inv_smul_eq_iff]
  exact h.2 (smul_eq_self hab hac hbc (h.1 ha) (h.1 hb) (h.1 hc) p)

/-! ### The cross-ratio -/

/-- The cross-ratio `λ(a, b, c, d)` of four points of `ℙ¹(K)`, in homogeneous coordinates. -/
def lam (a b c d : OnePoint K) : OnePoint K :=
  if br d c * br b a = 0 then ∞ else ((br d a * br b c / (br d c * br b a) : K) : OnePoint K)

/-- (79), page 574: `λ(x₁, x₂, x₃, x₄) = (x₄ - x₁)(x₂ - x₃)/((x₂ - x₁)(x₄ - x₃))`. -/
@[montpellier "140-2, 574"]
theorem lam_coe {x₁ x₂ x₃ x₄ : K} (h : x₁ ≠ x₂) (h' : x₄ ≠ x₃) :
    lam (x₁ : OnePoint K) x₂ x₃ x₄ =
      (((x₄ - x₁) * (x₂ - x₃) / ((x₂ - x₁) * (x₄ - x₃)) : K) : OnePoint K) := by
  have h1 : (x₄ - x₃) * (x₂ - x₁) ≠ 0 := mul_ne_zero (sub_ne_zero.2 h') (sub_ne_zero.2 h.symm)
  rw [lam, ite_eq_right (by simpa [br] using h1)]
  simp only [br, hom_coe, mul_one, one_mul]
  rw [mul_comm (x₄ - x₃)]

/-- (78), page 573: `λ(a, b, c, d) = u(d)`, if `u` is a homography sending `(a, b, c)` to
`(0, 1, ∞)`. -/
@[montpellier "140-2, 573"]
theorem smul_eq_lam {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {g : GL (Fin 2) K} (ha : g • a = ((0 : K) : OnePoint K)) (hb : g • b = ((1 : K) : OnePoint K))
    (hc : g • c = ∞) (d : OnePoint K) : g • d = lam a b c d := by
  have h1 : br b a ≠ 0 := fun h => hab (br_eq_zero.1 h).symm
  have h2 : br a c ≠ 0 := fun h => hac (br_eq_zero.1 h)
  have h3 : br b c ≠ 0 := fun h => hbc (br_eq_zero.1 h)
  let N : Matrix (Fin 2) (Fin 2) K :=
    !![(hom a).2 * br b c, -(hom a).1 * br b c; (hom c).2 * br b a, -(hom c).1 * br b a]
  have hN : N.det ≠ 0 := by
    have : N.det = br b c * br b a * br a c := by
      rw [det_fin_two_of]; simp only [br]; ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero h3 h1) h2
  have e0 : GeneralLinearGroup.mkOfDetNeZero N hN • a = ((0 : K) : OnePoint K) := by
    rw [smul_eq_iff]; simp [N, GeneralLinearGroup.mkOfDetNeZero]; ring
  have e1 : GeneralLinearGroup.mkOfDetNeZero N hN • b = ((1 : K) : OnePoint K) := by
    rw [smul_eq_iff]; simp [N, GeneralLinearGroup.mkOfDetNeZero, br]; ring
  have e2 : GeneralLinearGroup.mkOfDetNeZero N hN • c = ∞ := by
    rw [smul_eq_iff]; simp [N, GeneralLinearGroup.mkOfDetNeZero]; ring
  rw [smul_eq_smul hab hac hbc (ha.trans e0.symm) (hb.trans e1.symm) (hc.trans e2.symm) d,
    smul_eq_iff, lam]
  have r0 : (hom a).2 * br b c * (hom d).1 + -(hom a).1 * br b c * (hom d).2 =
      br d a * br b c := by simp only [br]; ring
  have r1 : (hom c).2 * br b a * (hom d).1 + -(hom c).1 * br b a * (hom d).2 =
      br d c * br b a := by simp only [br]; ring
  change (((hom a).2 * br b c * (hom d).1 + -(hom a).1 * br b c * (hom d).2) * _ -
    ((hom c).2 * br b a * (hom d).1 + -(hom c).1 * br b a * (hom d).2) * _ = 0)
  rw [r0, r1]
  split_ifs with h
  · rw [h, hom_infty, mul_zero, zero_mul, sub_zero]
  · rw [hom_coe, mul_one, mul_div_cancel₀ _ h, sub_self]

/-- a), page 574: the cross-ratio is invariant under the homographies. -/
@[montpellier "140-2, 574"]
theorem lam_smul {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (g : GL (Fin 2) K) (d : OnePoint K) : lam (g • a) (g • b) (g • c) (g • d) = lam a b c d := by
  obtain ⟨h, h0, h1, h2⟩ := exists_smul_zero_one_infty hab hac hbc
  have hi := MulAction.injective (β := OnePoint K) g
  rw [← smul_eq_lam hab hac hbc h0 h1 h2, ← smul_eq_lam (hi.ne hab) (hi.ne hac) (hi.ne hbc)
    (g := h * g⁻¹) (by rw [mul_smul, inv_smul_smul, h0]) (by rw [mul_smul, inv_smul_smul, h1])
    (by rw [mul_smul, inv_smul_smul, h2]), mul_smul, inv_smul_smul]

/-- b), page 574: `λ(0, 1, ∞, x) = x`. -/
@[montpellier "140-2, 574"]
theorem lam_zero_one_infty (x : OnePoint K) :
    lam ((0 : K) : OnePoint K) ((1 : K) : OnePoint K) ∞ x = x := by
  rw [← smul_eq_lam (g := 1) (by simp) (by simp) (by simp) (one_smul _ _) (one_smul _ _)
    (one_smul _ _), one_smul]

/-- Page 574: the cross-ratio is characterised by a) and b). (The page speaks of rational functions;
here `f` is any function on the four points, the first three being distinct.) -/
@[montpellier "140-2, 574"]
theorem eq_lam (f : OnePoint K → OnePoint K → OnePoint K → OnePoint K → OnePoint K)
    (ha : ∀ (g : GL (Fin 2) K) a b c d, a ≠ b → a ≠ c → b ≠ c →
      f (g • a) (g • b) (g • c) (g • d) = f a b c d)
    (hb : ∀ x, f ((0 : K) : OnePoint K) ((1 : K) : OnePoint K) ∞ x = x) {a b c : OnePoint K}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (d : OnePoint K) : f a b c d = lam a b c d := by
  obtain ⟨g, h0, h1, h2⟩ := exists_smul_zero_one_infty hab hac hbc
  rw [← ha g a b c d hab hac hbc, h0, h1, h2, hb, smul_eq_lam hab hac hbc h0 h1 h2]

/-! ### The families of `n` points, (30) -/

/-- (30), page 549: two families of `n = m + 3` distinct points are images of one another by a
homography if and only if they have the same `λ(x₁, x₂, x₃, x_i)`, `3 < i ≤ n`. -/
@[montpellier "140-2, 549"]
theorem exists_smul_iff {ι : Type*} {a b c a' b' c' : OnePoint K} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hab' : a' ≠ b') (hac' : a' ≠ c') (hbc' : b' ≠ c') (y y' : ι → OnePoint K) :
    (∃ g : GL (Fin 2) K, g • a = a' ∧ g • b = b' ∧ g • c = c' ∧ ∀ i, g • y i = y' i) ↔
      ∀ i, lam a b c (y i) = lam a' b' c' (y' i) := by
  constructor
  · rintro ⟨g, rfl, rfl, rfl, h⟩ i
    rw [← h, lam_smul hab hac hbc]
  · intro h
    obtain ⟨g, h0, h1, h2⟩ := exists_smul_zero_one_infty hab hac hbc
    obtain ⟨g', h0', h1', h2'⟩ := exists_smul_zero_one_infty hab' hac' hbc'
    refine ⟨g'⁻¹ * g, ?_, ?_, ?_, fun i => ?_⟩ <;> rw [mul_smul, inv_smul_eq_iff]
    · rw [h0, h0']
    · rw [h1, h1']
    · rw [h2, h2']
    · rw [smul_eq_lam hab hac hbc h0 h1 h2, h, smul_eq_lam hab' hac' hbc' h0' h1' h2']

/-- (30), page 549: for distinct points, `λ(x₁, x₂, x₃, x_i)` belongs to `U_{0,3}`, and
`λ(x₁, x₂, x₃, x_i) = λ(x₁, x₂, x₃, x_j)` only if `x_i = x_j`. -/
@[montpellier "140-2, 549"]
theorem lam_mem {a b c : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (lam a b c) ∧ ∀ d, (lam a b c d ≠ ((0 : K) : OnePoint K) ∧
      lam a b c d ≠ ((1 : K) : OnePoint K) ∧ lam a b c d ≠ ∞) ↔ d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  obtain ⟨g, h0, h1, h2⟩ := exists_smul_zero_one_infty hab hac hbc
  have h : lam a b c = fun d => g • d := funext fun d => (smul_eq_lam hab hac hbc h0 h1 h2 d).symm
  have hi := MulAction.injective (β := OnePoint K) g
  refine ⟨h ▸ hi, fun d => ?_⟩
  rw [h, ← h0, ← h1, ← h2]
  simp only [hi.ne_iff]

/-- (30), page 549: every injective family of points of `U_{0,3}` is obtained. -/
@[montpellier "140-2, 549"]
theorem exists_family {ι : Type*} (y : ι → OnePoint K) :
    ∀ i, lam ((0 : K) : OnePoint K) ((1 : K) : OnePoint K) ∞ (y i) = y i :=
  fun i => lam_zero_one_infty (y i)

/-! ### The involutions, page 555 -/

/-- Page 555, Corollaire, the existence: if `{a, b}` and `{c, d}` are disjoint, there is a
homography which exchanges `a` and `b`, and `c` and `d`. For `(a, b) = (0, ∞)` it is `z ↦ cd/z`. -/
@[montpellier "140-2, 555"]
theorem exists_involution {a b c d : OnePoint K} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) : ∃ g : GL (Fin 2) K, g • a = b ∧ g • b = a ∧ g • c = d ∧ g • d = c := by
  have h1 : br a c ≠ 0 := fun h => hac (br_eq_zero.1 h)
  have h2 : br a d ≠ 0 := fun h => had (br_eq_zero.1 h)
  have h3 : br b c ≠ 0 := fun h => hbc (br_eq_zero.1 h)
  have h4 : br b d ≠ 0 := fun h => hbd (br_eq_zero.1 h)
  -- the coefficients of the two binary quadratic forms with roots `a, b` and `c, d`
  let A := (hom a).2 * (hom b).2
  let B := -((hom a).2 * (hom b).1 + (hom a).1 * (hom b).2)
  let C := (hom a).1 * (hom b).1
  let A' := (hom c).2 * (hom d).2
  let B' := -((hom c).2 * (hom d).1 + (hom c).1 * (hom d).2)
  let C' := (hom c).1 * (hom d).1
  let N : Matrix (Fin 2) (Fin 2) K :=
    !![C * A' - C' * A, C * B' - C' * B; B' * A - B * A', -(C * A' - C' * A)]
  have hN : N.det ≠ 0 := by
    have : N.det = -(br a c * br a d * (br b c * br b d)) := by
      rw [det_fin_two_of]; simp only [A, B, C, A', B', C', br]; ring
    rw [this]
    exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero h3 h4))
  refine ⟨GeneralLinearGroup.mkOfDetNeZero N hN, ?_, ?_, ?_, ?_⟩ <;> rw [smul_eq_iff] <;>
    simp [N, A, B, C, A', B', C', GeneralLinearGroup.mkOfDetNeZero] <;> ring

/-- **Page 555, Corollaire.** Let `x` be four points with `x₀, x₁, x₂` distinct and `x₃ ≠ x₀, x₁`
(the page notes that `x₂ ≠ x₃` is not needed). There is one and only one automorphism of the line
which exchanges `x₀` and `x₁`, and `x₂` and `x₃`. -/
@[montpellier "140-2, 555"]
theorem existsUnique_involution {a b c d : OnePoint K} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) :
    ∃! u : (MulAction.toPermHom (GL (Fin 2) K) (OnePoint K)).range,
      u.val a = b ∧ u.val b = a ∧ u.val c = d ∧ u.val d = c := by
  obtain ⟨g, h1, h2, h3, h4⟩ := exists_involution hac had hbc hbd
  refine ⟨⟨_, g, rfl⟩, ⟨h1, h2, h3, h4⟩, ?_⟩
  rintro ⟨_, g', rfl⟩ ⟨h1', h2', h3', -⟩
  exact Subtype.ext (Equiv.ext fun p => smul_eq_smul hab hac hbc (h1'.trans h1.symm)
    (h2'.trans h2.symm) (h3'.trans h3.symm) p)

/-- **Page 551, Proposition.** `V(I)` acts trivially on the points of `M^!_{0,I}`, `card I = 4`: for
four distinct points `x` and `σ ∈ V(I)`, the family `x ∘ σ` is the image of `x` by a homography. -/
@[montpellier "140-2, 551"]
theorem exists_smul_of_inV {x : Fin 4 → OnePoint K} (hx : Function.Injective x)
    {σ : Perm (Fin 4)} (hσ : InV σ) : ∃ g : GL (Fin 2) K, ∀ i, g • x i = x (σ i) := by
  have key : ∀ i j k l, i ≠ k → i ≠ l → j ≠ k → j ≠ l → ∃ g : GL (Fin 2) K,
      g • x i = x j ∧ g • x j = x i ∧ g • x k = x l ∧ g • x l = x k := fun i j k l h1 h2 h3 h4 =>
    exists_involution (hx.ne h1) (hx.ne h2) (hx.ne h3) (hx.ne h4)
  rcases (inV_iff σ).1 hσ with rfl | rfl | rfl | rfl
  · exact ⟨1, fun i => one_smul _ _⟩
  · obtain ⟨g, h0, h1, h2, h3⟩ := key 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
    refine ⟨g, fun i => ?_⟩
    fin_cases i
    exacts [h0, h1, h2, h3]
  · obtain ⟨g, h0, h1, h2, h3⟩ := key 0 2 1 3 (by decide) (by decide) (by decide) (by decide)
    refine ⟨g, fun i => ?_⟩
    fin_cases i
    exacts [h0, h2, h1, h3]
  · obtain ⟨g, h0, h1, h2, h3⟩ := key 0 3 1 2 (by decide) (by decide) (by decide) (by decide)
    refine ⟨g, fun i => ?_⟩
    fin_cases i
    exacts [h0, h2, h3, h1]

/-! ### The homomorphism `σ ↦ φ_σ`, page 574 -/

/-- The three points `0, 1, ∞`, numbered as the partitions of type `(2, 2)`: `k` corresponds to the
element `j` of `{1, 2, 3}` (that is, of `{0, 1, 2}` here) paired with the last one. -/
def cusp : Fin 3 → OnePoint K := ![((0 : K) : OnePoint K), ∞, ((1 : K) : OnePoint K)]

omit [DecidableEq K] in
theorem cusp_injective : Function.Injective (cusp (K := K)) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [cusp]

/-- The action of `𝔖₃` on the line by the homographies which permute `0, 1, ∞`. -/
theorem exists_psi : ∃ ψ : Perm (Fin 3) →* (MulAction.toPermHom (GL (Fin 2) K) (OnePoint K)).range,
    ∀ τ k, (ψ τ).val (cusp k) = cusp (τ k) := by
  have ex : ∀ τ : Perm (Fin 3), ∃ g : GL (Fin 2) K,
      ∀ k, g • (cusp k : OnePoint K) = cusp (τ k) := by
    intro τ
    have hi := (cusp_injective (K := K)).comp τ.injective
    obtain ⟨g, h0, h1, h2⟩ := exists_smul_zero_one_infty (hi.ne (show (0 : Fin 3) ≠ 2 by decide))
      (hi.ne (show (0 : Fin 3) ≠ 1 by decide)) (hi.ne (show (2 : Fin 3) ≠ 1 by decide))
    refine ⟨g⁻¹, fun k => ?_⟩
    rw [inv_smul_eq_iff]
    fin_cases k
    exacts [h0.symm, h2.symm, h1.symm]
  choose g hg using ex
  have uniq : ∀ h h' : GL (Fin 2) K, (∀ k, h • (cusp k : OnePoint K) = h' • cusp k) →
      ∀ p : OnePoint K, h • p = h' • p := fun h h' e =>
    smul_eq_smul (cusp_injective.ne (show (0 : Fin 3) ≠ 1 by decide))
      (cusp_injective.ne (show (0 : Fin 3) ≠ 2 by decide))
      (cusp_injective.ne (show (1 : Fin 3) ≠ 2 by decide)) (e 0) (e 1) (e 2)
  refine ⟨{ toFun τ := ⟨_, g τ, rfl⟩, map_one' := ?_, map_mul' := fun τ τ' => ?_ }, hg⟩
  · exact Subtype.ext (Equiv.ext fun p => (uniq (g 1) 1 (fun k => by
      rw [hg, one_smul, Perm.one_apply]) p).trans (one_smul _ p))
  · refine Subtype.ext (Equiv.ext fun p => (uniq (g (τ * τ')) (g τ * g τ') (fun k => ?_) p).trans
      (mul_smul _ _ p))
    rw [hg, mul_smul, hg, hg, Perm.mul_apply]

/-- **Page 574, c), (80).** There is a homomorphism `σ ↦ φ_σ` from `𝔖₄` to the group of the
homographies, which factors through `𝔖₄ → 𝔖₃` (`toThree`), such that
`λ(x_{σ⁻¹1}, x_{σ⁻¹2}, x_{σ⁻¹3}, x_{σ⁻¹4}) = φ_σ(λ(x₁, x₂, x₃, x₄))`. The image of `𝔖₃` permutes
`0, 1, ∞` (first part). -/
@[montpellier "140-2, 574"]
theorem exists_phi :
    ∃ ψ : Perm (Fin 3) →* (MulAction.toPermHom (GL (Fin 2) K) (OnePoint K)).range,
      (∀ τ k, (ψ τ).val (cusp k) = cusp (τ k)) ∧
        ∀ (σ : Perm (Fin 4)) (x : Fin 4 → OnePoint K), Function.Injective x →
          lam (x (σ⁻¹ 0)) (x (σ⁻¹ 1)) (x (σ⁻¹ 2)) (x (σ⁻¹ 3)) =
            (ψ (toThree σ)).val (lam (x 0) (x 1) (x 2) (x 3)) := by
  obtain ⟨ψ, hψ⟩ := exists_psi (K := K)
  refine ⟨ψ, hψ, fun σ x hx => ?_⟩
  -- first for the permutations which fix the last point
  have fix : ∀ (s : Perm (Fin 4)), s 3 = 3 → ∀ x : Fin 4 → OnePoint K, Function.Injective x →
      lam (x (s⁻¹ 0)) (x (s⁻¹ 1)) (x (s⁻¹ 2)) (x (s⁻¹ 3)) =
          (ψ (toThree s)).val (lam (x 0) (x 1) (x 2) (x 3)) := by
    intro s hs x hx
    obtain ⟨g, h0, h1, h2⟩ := exists_smul_zero_one_infty (hx.ne (show (0 : Fin 4) ≠ 1 by decide))
      (hx.ne (show (0 : Fin 4) ≠ 2 by decide)) (hx.ne (show (1 : Fin 4) ≠ 2 by decide))
    have hg : ∀ j : Fin 4, j ≠ 3 → g • x j = cusp (label 3 j) := by
      intro j hj
      fin_cases j
      exacts [h0, h1, h2, absurd rfl hj]
    obtain ⟨u, hu⟩ := (ψ (toThree s)).property
    have hu' : ∀ p, (ψ (toThree s)).val p = u • p := fun p => by rw [← hu]; rfl
    have hs' : s⁻¹ 3 = 3 := by rw [Perm.inv_eq_iff_eq, hs]
    have hmove : ∀ i : Fin 4, i ≠ 3 → (u * g) • x (s⁻¹ i) = cusp (label 3 i) := by
      intro i hi
      have h3 : s⁻¹ i ≠ 3 := fun h => hi (by rw [Perm.inv_eq_iff_eq, hs] at h; exact h)
      rw [mul_smul, hg _ h3, ← hu', hψ, label_toThree s 3 _ hs h3]
      exact congrArg (fun j => cusp (label 3 j)) (s.apply_symm_apply i)
    rw [hs', hu', ← smul_eq_lam (hx.ne (by decide)) (hx.ne (by decide)) (hx.ne (by decide))
      h0 h1 h2, ← mul_smul]
    have hxs := hx.comp (s⁻¹).injective
    exact (smul_eq_lam (hxs.ne (show (0 : Fin 4) ≠ 1 by decide))
      (hxs.ne (show (0 : Fin 4) ≠ 2 by decide)) (hxs.ne (show (1 : Fin 4) ≠ 2 by decide))
      (hmove 0 (by decide)) (hmove 1 (by decide)) (hmove 2 (by decide)) _).symm
  obtain ⟨s, ⟨hs, hst⟩, -⟩ := existsUnique_stabilizer 3 (toThree σ)
  have hv : InV (σ * s⁻¹)⁻¹ := by
    rw [← mem_ker_toThree, MonoidHom.mem_ker, map_inv, map_mul, map_inv, hst,
      mul_inv_cancel, inv_one]
  have hxs := hx.comp (s⁻¹).injective
  obtain ⟨g, hg⟩ := exists_smul_of_inV hxs hv
  have e : ∀ i, x (σ⁻¹ i) = g • x (s⁻¹ i) := by
    intro i
    refine Eq.trans ?_ (hg i).symm
    simp [_root_.mul_inv_rev]
  rw [e, e, e, e, ← hst, ← fix s hs x hx]
  exact lam_smul (hxs.ne (show (0 : Fin 4) ≠ 1 by decide))
    (hxs.ne (show (0 : Fin 4) ≠ 2 by decide)) (hxs.ne (show (1 : Fin 4) ≠ 2 by decide)) g _

/-! ### Page 565 -/

/-- Page 565, (62) and (63): `f₁(λ) = λ²(λ - 1)²/(λ² - λ + 1)³` has the value `2²/3³` at `-1`. The
page has the exponent `2` in the denominator of (62), which would give `2²/3²`. -/
@[montpellier "140-2, 565"]
theorem f_one_neg_one : ((-1 : ℚ) ^ 2 * (-1 - 1) ^ 2 / ((-1) ^ 2 - (-1) + 1) ^ 3 = 2 ^ 2 / 3 ^ 3) ∧
    ((-1 : ℚ) ^ 2 * (-1 - 1) ^ 2 / ((-1) ^ 2 - (-1) + 1) ^ 2 = 2 ^ 2 / 3 ^ 2) := by
  constructor <;> norm_num

end Grothendieck.Folder140_2CrossRatio
