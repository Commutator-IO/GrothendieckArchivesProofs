/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder16Formulaire
public import Grothendieck.AlgebraicGeometry.Folder16Graduation
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic
import Grothendieck.Attr

/-!
# Folder 16: graded rings, the Lefschetz condition and the pseudo-inverse

Complements to `Folder16.lean`, `Folder16Primitive.lean` and `Folder16Graduation.lean`, in the same
model: a ring graded by orthogonal idempotents `πₐ`, applied to `End(M)` for the module forms.
A `Systeme` gathers `L`, the projectors `p j β` onto the `L^β P^j` and the pseudo-inverse `Λ`.

## Main results

* `Orthogonale.isInternal`, `Orthogonale.mem_degre_iff`, `Orthogonale.mul_mem`,
  `Orthogonale.proj_central`: the grading defined by an orthogonal family (pages 2–4).
* `unicite_projecteurs_lt`: uniqueness of the projectors (pages 4–5).
* `decomposition_primitive`, `pseudo_inverse`, `theoreme_lefschetz`: module forms (pages 8–13).
* `Systeme.p_zero_eq`, `Systeme.p_eq_of_inverses`, `Systeme.Λ_p_eq`, `Systeme.p_eq_word`: closed
  formulas for the projectors.
* `Systeme.sl2_relations`, `Systeme.lambdaHodge_unique`, `Systeme.casimir`,
  `Systeme.mem_iff_lambdaHodge_mem`: comparison with the operator of an `𝔰𝔩₂`-triple.
* `Systeme.adjoint`, `Systeme.ne_aeval`, `Systeme.dual`, `Systeme.necessaires`,
  `Systeme.alpha_beta` (pages 17–21).
* `Systeme.mem_of_inverses`, `Systeme.mem_iff_inverses`: the Lemme and its Corollaire (page 50),
  without stability under transposition.

## References

* A. Grothendieck, Folder 16, pp. 2–21, 50–54
-/

@[expose] public section

namespace Grothendieck.Folder16.Lefschetz

open Finset

section Systeme

variable {E : Type*} [Ring E] {π : ℤ → E} {n : ℕ} {L Λ : E} {p : ℕ → ℕ → E}

/-- A Lefschetz element `L`, the projectors `p j β` onto the pieces `L^β P^j` of its primitive
decomposition, and its pseudo-inverse `Λ`: of degree `-2`, with `LΛ = 1 - ∑ p j 0` and
`ΛL = 1 - ∑ p j (n - j)`. -/
structure Systeme (π : ℤ → E) (n : ℕ) (L Λ : E) (p : ℕ → ℕ → E) : Prop where
  grad : Graduation π n
  degL : Homogene π 2 L
  degΛ : Homogene π (-2) Λ
  dec : DecompositionPrimitive π n L p
  L_mul : L * Λ = 1 - ∑ j ∈ range (n + 1), p j 0
  Λ_mul : Λ * L = 1 - ∑ j ∈ range (n + 1), p j (n - j)

/-- The one-sided inverses of `(6.3)` give a system. -/
theorem Systeme.of_lefschetz {w : ℕ → E} (H : Folder16.Lefschetz π n L w) :
    Systeme π n L (pseudoInverse n L w (blocPrimitif π n L w)) (blocPrimitif π n L w) :=
  ⟨H.grad, H.hL, H.decompositionPrimitive.homogene_pseudoInverse H.grad H.hL H.hw,
    H.decompositionPrimitive, H.decompositionPrimitive.mul_pseudoInverse H.gauche,
    H.decompositionPrimitive.pseudoInverse_mul H.gauche⟩

namespace Systeme

variable (S : Systeme π n L Λ p)
include S

/-- In a system, `wᵢ = Λ^{n-i}` satisfies `(6.3)`. -/
theorem lefschetz : Folder16.Lefschetz π n L (fun i => Λ ^ (n - i)) := by
  have K := (lefschetz_of_pseudoInverse ⊤ S.grad (Subring.mem_top _) S.degL S.dec
    (Subring.mem_top _) S.degΛ S.L_mul S.Λ_mul).1
  exact ⟨S.grad, S.degL, fun i hi => (K i hi).2.1, fun i hi => (K i hi).2.2.1,
    fun i hi => (K i hi).2.2.2⟩

/-- The projectors of a system are those computed from any inverses `wᵢ` of `(6.3)`. -/
theorem p_eq {w : ℕ → E} (H : Folder16.Lefschetz π n L w) :
    ∀ j ≤ n, ∀ β ≤ n - j, p j β = blocPrimitif π n L w j β :=
  decomposition_primitive_unique H.gauche H.droite S.dec H.decompositionPrimitive

/-- A system is determined by the grading and by `L`. -/
theorem unique {Λ' : E} {p' : ℕ → ℕ → E} (S' : Systeme π n L Λ' p') :
    Λ = Λ' ∧ ∀ j ≤ n, ∀ β ≤ n - j, p j β = p' j β := by
  have h := decomposition_primitive_unique S.lefschetz.gauche S.lefschetz.droite S.dec S'.dec
  refine ⟨S.dec.pseudo_inverse_unique_degre S.grad S.degΛ S'.degΛ S.L_mul S.Λ_mul ?_ ?_, h⟩
  · rw [S'.L_mul]
    exact congrArg _ (sum_congr rfl fun j hj => (h j (by simp at hj; omega) 0 (by omega)).symm)
  · rw [S'.Λ_mul]
    exact congrArg _ (sum_congr rfl fun j hj =>
      (h j (by simp at hj; omega) (n - j) le_rfl).symm)

/-- The matrix units attached to a system. -/
theorem exists_units : ∃ φ : HomPhi0 E n, φ.L = L ∧ φ.Λ = Λ ∧ (∀ a, φ.proj a = π a) ∧
    ∀ j ≤ n, ∀ β ≤ n - j, φ.e j β β = p j β := by
  obtain ⟨φ, -, hL, hπ⟩ := (proposition_page_14 ⊤ S.grad (Subring.mem_top L) S.degL).1
    ⟨_, S.lefschetz, fun _ _ => Subring.mem_top _⟩
  have hΛ := φ.homogene_Λ
  have D := φ.decomposition
  have r₁ := φ.L_mul_Λ
  have r₂ := φ.Λ_mul_L
  rw [funext hπ] at hΛ D
  rw [hL] at r₁ r₂ D
  have := unique ⟨S.grad, S.degL, hΛ, D, r₁, r₂⟩ S
  exact ⟨φ, hL, this.1, hπ, this.2⟩

end Systeme

end Systeme

section Units

variable {E : Type*} [Ring E] {n : ℕ} (φ : HomPhi0 E n)

/-- Two elements that agree on all the diagonal units are equal. -/
theorem units_ext {x y : E}
    (h : ∀ j ≤ n, ∀ β ≤ n - j, x * φ.e j β β = y * φ.e j β β) : x = y := by
  rw [← mul_one x, ← mul_one y, ← φ.unit]
  simp only [mul_sum]
  refine sum_congr rfl fun j hj => sum_congr rfl fun β hβ => h j ?_ β ?_ <;> simp at hj hβ <;> omega

theorem units_L_pow {j β α : ℕ} (hj : j ≤ n) (hβ : β ≤ n - j) (hα : α ≤ n - j) (m : ℕ) :
    φ.L ^ m * φ.e j β α = if β + m ≤ n - j then φ.e j (β + m) α else 0 := by
  induction m with
  | zero => simp [hβ]
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih]
    by_cases h : β + m ≤ n - j
    · rw [ite_eq_left h, φ.L_mul hj h hα]
      exact if_congr (by omega) rfl rfl
    · rw [ite_eq_right h, ite_eq_right (by omega), mul_zero]

theorem units_Λ_pow {j β α : ℕ} (hj : j ≤ n) (hβ : β ≤ n - j) (hα : α ≤ n - j) (m : ℕ) :
    φ.Λ ^ m * φ.e j β α = if m ≤ β then φ.e j (β - m) α else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, ih]
    by_cases h : m ≤ β
    · rw [ite_eq_left h, φ.Λ_mul hj (by omega) hα]
      exact if_congr (by omega) (by rw [Nat.sub_sub]) rfl
    · rw [ite_eq_right h, ite_eq_right (by omega), mul_zero]

theorem units_bases {j β α : ℕ} (hj : j ≤ n) (hβ : β ≤ n - j) (hα : α ≤ n - j) :
    (1 - φ.L * φ.Λ) * φ.e j β α = if β = 0 then φ.e j β α else 0 := by
  rw [sub_mul, one_mul, mul_assoc, φ.Λ_mul hj hβ hα]
  rcases Nat.eq_zero_or_pos β with rfl | h
  · simp
  · rw [ite_eq_left (by omega), φ.L_mul hj (by omega) hα, ite_eq_left (by omega),
      ite_eq_right (by omega),
      show β - 1 + 1 = β by omega, sub_self]

theorem units_sommets {j β α : ℕ} (hj : j ≤ n) (hβ : β ≤ n - j) (hα : α ≤ n - j) :
    (1 - φ.Λ * φ.L) * φ.e j β α = if β = n - j then φ.e j β α else 0 := by
  rw [sub_mul, one_mul, mul_assoc, φ.L_mul hj hβ hα]
  by_cases h : β < n - j
  · rw [ite_eq_left h, φ.Λ_mul hj (by omega) hα, ite_eq_left (by omega), ite_eq_right (by omega),
      show β + 1 - 1 = β by omega, sub_self]
  · rw [ite_eq_right h, ite_eq_left (by omega), mul_zero, sub_zero]

/-- Every unit is a word in `L` and `Λ` around the projector on the base of its chain. -/
theorem units_eq {j β α : ℕ} (hj : j ≤ n) (hβ : β ≤ n - j) (hα : α ≤ n - j) :
    φ.e j β α = φ.L ^ β * φ.e j 0 0 * φ.Λ ^ α := by
  refine units_ext φ fun k hk γ hγ => ?_
  rw [mul_assoc, units_Λ_pow φ hk hγ hγ, φ.table j hj β hβ α hα k hk γ hγ γ hγ]
  by_cases h : α ≤ γ
  · rw [ite_eq_left h, mul_assoc, φ.table j hj 0 (by omega) 0 (by omega) k hk _ (by omega) γ hγ]
    by_cases h' : j = k ∧ α = γ
    · obtain ⟨rfl, rfl⟩ := h'
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, by omega⟩, units_L_pow φ hj (by omega) hα,
        ite_eq_left (by omega), zero_add]
    · rw [ite_eq_right h', ite_eq_right (by omega), mul_zero]
  · rw [ite_eq_right h, ite_eq_right (by omega), mul_zero]

/-- The projector on the base of the chain `j`, as a word in `L` and `Λ`. -/
theorem units_base_eq {j : ℕ} (hj : j ≤ n) : φ.e j 0 0 =
    φ.Λ ^ (n - j) * (1 - φ.Λ * φ.L) * φ.L ^ (n - j) * (1 - φ.L * φ.Λ) := by
  refine units_ext φ fun k hk γ hγ => ?_
  rw [mul_assoc, units_bases φ hk hγ hγ, φ.table j hj 0 (by omega) 0 (by omega) k hk γ hγ γ hγ]
  rcases Nat.eq_zero_or_pos γ with rfl | h
  · rw [ite_eq_left rfl, mul_assoc, units_L_pow φ hk hγ hγ]
    by_cases h : 0 + (n - j) ≤ n - k
    · rw [ite_eq_left h, mul_assoc, units_sommets φ hk h hγ]
      by_cases h' : j = k
      · subst h'
        rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left (by omega), units_Λ_pow φ hj h hγ,
          ite_eq_left (by omega),
          show 0 + (n - j) - (n - j) = 0 by omega]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]
    · rw [ite_eq_right h, ite_eq_right (by omega), mul_zero]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]

/-- The images of the `πₐ` form a grading family. -/
theorem units_graduation : Graduation φ.proj n := by
  have hp : ∀ a b, φ.proj a * φ.proj b = if a = b then φ.proj a else 0 := fun a b => by
    refine units_ext φ fun j hj β hβ => ?_
    rw [mul_assoc, φ.proj_mul hj hβ hβ]
    by_cases h : b = (j : ℤ) + 2 * β
    · rw [ite_eq_left h, φ.proj_mul hj hβ hβ]
      by_cases h' : a = b
      · rw [ite_eq_left (h'.trans h), ite_eq_left h', φ.proj_mul hj hβ hβ, ite_eq_left (h'.trans h)]
      · rw [ite_eq_right (by omega), ite_eq_right h', zero_mul]
    · rw [ite_eq_right h, mul_zero]
      by_cases h' : a = b
      · rw [ite_eq_left h', φ.proj_mul hj hβ hβ, ite_eq_right (by omega)]
      · rw [ite_eq_right h', zero_mul]
  refine ⟨fun a => by rw [hp, ite_eq_left rfl], fun a b h => by rw [hp, ite_eq_right h],
    fun a ha => ?_, ?_⟩
  · refine units_ext φ fun j hj β hβ => ?_
    rw [φ.proj_mul hj hβ hβ, ite_eq_right, zero_mul]
    rintro rfl; exact ha (by simp only [mem_Icc]; omega)
  · refine units_ext φ fun j hj β hβ => ?_
    rw [sum_mul, sum_congr rfl fun a _ => φ.proj_mul hj hβ hβ a, sum_ite_eq',
      ite_eq_left (by simp only [mem_Icc]; omega), one_mul]

theorem units_homogene_L : Homogene φ.proj 2 φ.L := by
  intro a b hab
  refine units_ext φ fun j hj β hβ => ?_
  rw [mul_assoc, φ.proj_mul hj hβ hβ, zero_mul]
  by_cases h : a = (j : ℤ) + 2 * β
  · rw [ite_eq_left h, mul_assoc, φ.L_mul hj hβ hβ]
    by_cases h' : β < n - j
    · rw [ite_eq_left h', φ.proj_mul hj (by omega) hβ, ite_eq_right (by push_cast; omega)]
    · rw [ite_eq_right h', mul_zero]
  · rw [ite_eq_right h, mul_zero]

/-- A family of matrix units gives a system. -/
theorem units_systeme : Systeme φ.proj n φ.L φ.Λ (fun j β => φ.e j β β) :=
  ⟨units_graduation φ, units_homogene_L φ, φ.homogene_Λ, φ.decomposition, φ.L_mul_Λ, φ.Λ_mul_L⟩

end Units

namespace Systeme

section Formules

variable {E : Type*} [Ring E] {π : ℤ → E} {n : ℕ} {L Λ : E} {p : ℕ → ℕ → E}
  (S : Systeme π n L Λ p)
include S

/-- The projectors as words in `L` and `Λ` alone. -/
theorem p_eq_word {j β : ℕ} (hj : j ≤ n) (hβ : β ≤ n - j) :
    p j β = L ^ β * Λ ^ (n - j) * (1 - Λ * L) * L ^ (n - j) * (1 - L * Λ) * Λ ^ β := by
  obtain ⟨φ, rfl, rfl, -, h⟩ := S.exists_units
  rw [← h j hj β hβ, units_eq φ hj hβ hβ, units_base_eq φ hj]
  simp only [mul_assoc]

theorem p_eq_conj {j β : ℕ} (hj : j ≤ n) (hβ : β ≤ n - j) : p j β = L ^ β * p j 0 * Λ ^ β := by
  obtain ⟨φ, rfl, rfl, -, h⟩ := S.exists_units
  rw [← h j hj β hβ, ← h j hj 0 (by omega), units_eq φ hj hβ hβ]

theorem Λ_L_Λ : Λ * L * Λ = Λ := by
  obtain ⟨φ, rfl, rfl, -, -⟩ := S.exists_units
  refine units_ext φ fun j hj β hβ => ?_
  rw [mul_assoc, φ.Λ_mul hj hβ hβ]
  split_ifs with h
  · have := units_sommets φ hj (β := β - 1) (α := β) (by omega) hβ
    rw [ite_eq_right (by omega), sub_mul, one_mul, sub_eq_zero] at this
    exact this.symm
  · rw [mul_zero]

theorem L_Λ_L : L * Λ * L = L := by
  obtain ⟨φ, rfl, rfl, -, -⟩ := S.exists_units
  refine units_ext φ fun j hj β hβ => ?_
  rw [mul_assoc, φ.L_mul hj hβ hβ]
  split_ifs with h
  · have := units_bases φ hj (β := β + 1) (α := β) (by omega) hβ
    rw [ite_eq_right (by omega), sub_mul, one_mul, sub_eq_zero] at this
    exact this.symm
  · rw [mul_zero]

/-- `[L, Λ]` is the projector on the tops minus the projector on the bases. -/
theorem commutator : L * Λ - Λ * L =
    ∑ j ∈ range (n + 1), p j (n - j) - ∑ j ∈ range (n + 1), p j 0 := by
  rw [S.L_mul, S.Λ_mul]; abel

/-- `Λ^{n-i} L^{n-i}` is the identity on `Mⁱ`, and `L^{n-i} Λ^{n-i}` on `M^{2n-i}`. -/
theorem powers {i : ℕ} (hi : i ≤ n) : Λ ^ (n - i) * L ^ (n - i) * π i = π i ∧
    L ^ (n - i) * Λ ^ (n - i) * π (2 * n - i) = π (2 * n - i) :=
  ⟨S.lefschetz.gauche i hi, S.lefschetz.droite i hi⟩

/-- `p_{j,0} = π_j - L w_{j-2} L^{n-j+1} π_j`, the second term being absent for `j < 2`. -/
theorem p_zero_eq {w : ℕ → E} (H : Folder16.Lefschetz π n L w) {j : ℕ} (hj : j ≤ n) :
    p j 0 = π j - L * (if 2 ≤ j then w (j - 2) else 0) * L ^ (n - j + 1) * π j := by
  rw [S.p_eq H j hj 0 (by omega), H.blocPrimitif_zero hj, projPrimitif]
  split_ifs <;> simp

/-- `p_{j,β} = L^β p_{j,0} w_j L^{n-j-β} π_{j+2β}`. -/
theorem p_eq_of_inverses {w : ℕ → E} (H : Folder16.Lefschetz π n L w) {j β : ℕ} (hj : j ≤ n)
    (hβ : β ≤ n - j) : p j β = L ^ β * p j 0 * w j * L ^ (n - j - β) * π ((j : ℤ) + 2 * β) := by
  rw [S.p_eq H j hj β hβ, S.p_eq H j hj 0 (by omega), H.blocPrimitif_zero hj, blocPrimitif]

/-- `Λ p_{j,β} = L^{β-1} w_j L^{n-j-β} p_{j,β}` for `β ≥ 1`. -/
theorem Λ_p_eq {w : ℕ → E} (H : Folder16.Lefschetz π n L w) {j β : ℕ} (hj : j ≤ n)
    (hβ : β < n - j) :
    Λ * p j (β + 1) = L ^ β * w j * L ^ (n - j - (β + 1)) * p j (β + 1) := by
  have e := S.dec.inverse_bloc H.gauche hj (β := β + 1) (by omega)
  have key : L ^ β * w j * L ^ (n - j - (β + 1)) * p j (β + 1) =
      p j β * (L ^ β * w j * L ^ (n - j - (β + 1)) * p j (β + 1)) := by
    obtain ⟨y, hy⟩ := S.dec.image j hj (β + 1) (by omega)
    have h0 := S.dec.inverse_bloc H.gauche hj (β := 0) (by omega)
    simp only [pow_zero, one_mul, Nat.sub_zero] at h0
    have : w j * L ^ (n - j - (β + 1)) * p j (β + 1) = p j 0 * y := by
      rw [hy, show w j * L ^ (n - j - (β + 1)) * (L ^ (β + 1) * p j 0 * y) =
        w j * (L ^ (n - j - (β + 1)) * L ^ (β + 1)) * p j 0 * y by simp only [mul_assoc],
        ← pow_add, show n - j - (β + 1) + (β + 1) = n - j by omega, h0]
    have hq := S.dec.pow_mul_of_le hj (β := 0) (k := β) (by omega)
    rw [zero_add] at hq
    calc _ = L ^ β * (w j * L ^ (n - j - (β + 1)) * p j (β + 1)) := by simp only [mul_assoc]
      _ = L ^ β * p j 0 * y := by rw [this, mul_assoc]
      _ = p j β * (L ^ β * p j 0 * y) := by
          rw [hq, ← mul_assoc, ← mul_assoc, S.dec.idem j hj β (by omega)]
      _ = _ := by rw [mul_assoc (L ^ β), ← this]; simp only [mul_assoc]
  have hlam := S.dec.lambda_L_bloc S.Λ_mul hj hβ
  calc Λ * p j (β + 1)
      = Λ * (L ^ (β + 1) * w j * L ^ (n - j - (β + 1)) * p j (β + 1)) := by rw [e]
    _ = Λ * L * (L ^ β * w j * L ^ (n - j - (β + 1)) * p j (β + 1)) := by
        rw [pow_succ']; simp only [mul_assoc]
    _ = _ := by rw [key, ← mul_assoc, hlam]

/-- `Λ = ∑_j ∑_{β ≥ 1} Λ p_{j,β}`: `Λ` kills the bases. -/
theorem Λ_eq_sum : Λ = ∑ j ∈ range (n + 1), ∑ β ∈ range (n - j), Λ * p j (β + 1) := by
  conv_lhs => rw [← mul_one Λ, ← S.dec.sum, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mul_sum, sum_range_succ', S.dec.lambda_mul_bas S.grad S.degΛ S.L_mul S.Λ_mul
    (by simp at hj; omega), add_zero]

end Formules

end Systeme

section Familles

variable {E : Type*} [Ring E] {π : ℤ → E}

/-- **Page 2, `(1.1)`.** A finitely supported family of orthogonal idempotents of sum `1`. -/
@[montpellier "16, 2–3"]
structure Orthogonale (π : ℤ → E) : Prop where
  fin : (Function.support π).Finite
  idem : ∀ a, π a * π a = π a
  orth : ∀ a b, a ≠ b → π a * π b = 0
  sum : ∑ᶠ a, π a = 1

/-- `ℰ^{(ν)} = ∑ₐ π_{a+ν} ℰ πₐ`. -/
def degre (π : ℤ → E) (ν : ℤ) : AddSubgroup E :=
  ⨆ a, ((AddMonoidHom.mulRight (π a)).comp (AddMonoidHom.mulLeft (π (a + ν)))).range

/-- `pr_ν(u) = ∑ₐ π_{a+ν} u πₐ`. -/
noncomputable def pr (π : ℤ → E) (ν : ℤ) (u : E) : E := ∑ᶠ a, π (a + ν) * u * π a

namespace Orthogonale

variable (O : Orthogonale π)
include O

theorem exists_finset : ∃ s : Finset ℤ, (∀ a ∉ s, π a = 0) ∧ ∑ a ∈ s, π a = 1 := by
  refine ⟨O.fin.toFinset, fun a ha => by simpa using ha, ?_⟩
  rw [← O.sum, finsum_eq_sum _ O.fin]

theorem ext_right {x y : E} (h : ∀ a, x * π a = y * π a) : x = y := by
  obtain ⟨s, -, h1⟩ := O.exists_finset
  rw [← mul_one x, ← mul_one y, ← h1, mul_sum, mul_sum]
  exact sum_congr rfl fun a _ => h a

/-- **Page 3, `(1.4)`.** `u ∈ ℰ^{(ν)}` if and only if `u πₐ = π_{a+ν} u` for all `a`. -/
@[montpellier "16, 2–3"]
theorem mem_degre_iff {ν : ℤ} {u : E} : u ∈ degre π ν ↔ ∀ a, u * π a = π (a + ν) * u := by
  constructor
  · intro hu
    refine AddSubgroup.iSup_induction (C := fun u => ∀ a, u * π a = π (a + ν) * u) _ hu ?_ ?_ ?_
    · rintro b _ ⟨x, rfl⟩ a
      change π (b + ν) * x * π b * π a = π (a + ν) * (π (b + ν) * x * π b)
      by_cases h : b = a
      · subst h; rw [mul_assoc, O.idem, ← mul_assoc, ← mul_assoc, O.idem]
      · rw [mul_assoc, O.orth b a h, mul_zero, ← mul_assoc, ← mul_assoc,
          O.orth (a + ν) (b + ν) (by omega), zero_mul, zero_mul]
    · intro a; rw [zero_mul, mul_zero]
    · intro x y hx hy a; rw [add_mul, mul_add, hx, hy]
  · intro h
    obtain ⟨s, -, h1⟩ := O.exists_finset
    rw [← mul_one u, ← h1, mul_sum]
    refine sum_mem fun a _ => AddSubgroup.mem_iSup_of_mem a ⟨u, ?_⟩
    change π (a + ν) * u * π a = _
    rw [← h, mul_assoc, O.idem]

theorem pr_mul_proj (ν : ℤ) (u : E) (a : ℤ) : pr π ν u * π a = π (a + ν) * u * π a := by
  have hf : (Function.support fun b => π (b + ν) * u * π b).Finite :=
    O.fin.subset fun b hb h0 => hb (by simp only [h0, mul_zero])
  rw [pr, finsum_mul' _ _ hf, finsum_eq_single _ a, mul_assoc, O.idem]
  intro b hb; rw [mul_assoc, O.orth b a hb, mul_zero]

/-- `pr_ν` takes its values in `ℰ^{(ν)}`. -/
theorem pr_mem (ν : ℤ) (u : E) : pr π ν u ∈ degre π ν := by
  refine O.mem_degre_iff.2 fun a => O.ext_right fun b => ?_
  rw [mul_assoc (π (a + ν)), mul_assoc (pr π ν u)]
  by_cases h : a = b
  · subst h; rw [O.idem, O.pr_mul_proj, ← mul_assoc, ← mul_assoc, O.idem]
  · rw [O.orth a b h, mul_zero, O.pr_mul_proj, ← mul_assoc, ← mul_assoc,
      O.orth (a + ν) (b + ν) (by omega),
      zero_mul, zero_mul]

/-- `pr_μ` is the identity on `ℰ^{(μ)}` and vanishes on `ℰ^{(ν)}`, `ν ≠ μ`. -/
theorem pr_of_mem {ν : ℤ} {u : E} (hu : u ∈ degre π ν) (μ : ℤ) :
    pr π μ u = if μ = ν then u else 0 := by
  refine O.ext_right fun a => ?_
  rw [O.pr_mul_proj, mul_assoc, O.mem_degre_iff.1 hu, ← mul_assoc]
  split_ifs with h
  · rw [h, O.idem, O.mem_degre_iff.1 hu]
  · rw [O.orth _ _ (by omega), zero_mul, zero_mul]

theorem pr_add (ν : ℤ) (u v : E) : pr π ν (u + v) = pr π ν u + pr π ν v := by
  refine O.ext_right fun a => ?_
  rw [add_mul, O.pr_mul_proj, O.pr_mul_proj, O.pr_mul_proj, mul_add, add_mul]

theorem pr_coe (x : DirectSum ℤ fun ν => degre π ν) (ν : ℤ) :
    pr π ν (DirectSum.coeAddMonoidHom (degre π) x) = x ν := by
  induction x using DirectSum.induction_on with
  | zero =>
    rw [map_zero]
    refine O.ext_right fun a => ?_
    rw [O.pr_mul_proj]; simp
  | of μ x =>
    rw [DirectSum.coeAddMonoidHom_of, O.pr_of_mem x.property, DirectSum.coe_of_apply]
    split_ifs with h h' h' <;> first | rfl | exact absurd h.symm h' | exact absurd h'.symm h
  | add x y hx hy => rw [map_add, O.pr_add, hx, hy, DirectSum.add_apply]; rfl

/-- **Pages 2–3.** `ℰ` is the direct sum of the `ℰ^{(ν)}`; by `pr_coe` the `pr_ν` are the
projectors of this decomposition. -/
@[montpellier "16, 2–3"]
theorem isInternal : DirectSum.IsInternal (degre π) := by
  constructor
  · intro x y h
    refine DFinsupp.ext fun ν => Subtype.ext ?_
    rw [← O.pr_coe x ν, ← O.pr_coe y ν, h]
  · intro u
    obtain ⟨s, -, h1⟩ := O.exists_finset
    have hu : u = ∑ b ∈ s, ∑ a ∈ s, π b * u * π a := by
      simp_rw [← mul_sum, h1, mul_one, ← sum_mul, h1, one_mul]
    have : u ∈ (DirectSum.coeAddMonoidHom (degre π)).range := by
      rw [hu]
      refine sum_mem fun b _ => sum_mem fun a _ => ?_
      refine ⟨DirectSum.of (fun ν => degre π ν) (b - a) ⟨π b * u * π a,
        AddSubgroup.mem_iSup_of_mem a ⟨u, ?_⟩⟩, DirectSum.coeAddMonoidHom_of _ _ _⟩
      change π (a + (b - a)) * u * π a = _
      rw [add_sub_cancel]
    exact this

/-- `ℰ^{(ν)} ℰ^{(μ)} ⊂ ℰ^{(ν+μ)}`. -/
@[montpellier "16, 2–3"]
theorem mul_mem {ν μ : ℤ} {u v : E} (hu : u ∈ degre π ν) (hv : v ∈ degre π μ) :
    u * v ∈ degre π (ν + μ) := by
  refine O.mem_degre_iff.2 fun a => ?_
  rw [mul_assoc, O.mem_degre_iff.1 hv, ← mul_assoc, O.mem_degre_iff.1 hu, mul_assoc]
  congr 2; ring

/-- `ℰ^{(0)}` is the commutant of the `πₐ`. -/
@[montpellier "16, 3–4"]
theorem mem_degre_zero_iff {u : E} : u ∈ degre π 0 ↔ ∀ a, Commute u (π a) := by
  rw [O.mem_degre_iff]; simp only [add_zero]; rfl

/-- The `πₐ` lie in the centre of `ℰ^{(0)}`. -/
@[montpellier "16, 3–4"]
theorem proj_central (a : ℤ) : π a ∈ degre π 0 ∧ ∀ u ∈ degre π 0, Commute (π a) u := by
  refine ⟨O.mem_degre_zero_iff.2 fun b => ?_, fun u hu => (O.mem_degre_zero_iff.1 hu a).symm⟩
  by_cases h : a = b
  · rw [h]
  · rw [Commute, SemiconjBy, O.orth a b h, O.orth b a (Ne.symm h)]

/-- The shifted family is orthogonal and defines the same degrees. -/
theorem shift (c : ℤ) : Orthogonale (fun a => π (a + c)) ∧
    ∀ ν, degre (fun a => π (a + c)) ν = degre π ν := by
  have O' : Orthogonale (fun a => π (a + c)) :=
    ⟨O.fin.preimage (Function.Injective.injOn (add_left_injective c)), fun a => O.idem _,
      fun a b h => O.orth _ _ (by omega),
      by rw [← O.sum]; exact finsum_comp_equiv (Equiv.addRight c)⟩
  refine ⟨O', fun ν => AddSubgroup.ext fun u => ?_⟩
  rw [O'.mem_degre_iff, O.mem_degre_iff]
  refine ⟨fun h a => ?_, fun h a => ?_⟩
  · have := h (a - c)
    rwa [sub_add_cancel, show a - c + ν + c = a + ν by ring] at this
  · rw [h, show a + c + ν = a + ν + c by ring]

end Orthogonale

/-- In a commutative ring an orthogonal family defines the trivial grading only. -/
theorem degre_eq_bot_of_comm {A : Type*} [CommRing A] {π : ℤ → A} (O : Orthogonale π) {ν : ℤ}
    (hν : ν ≠ 0) : degre π ν = ⊥ := by
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun u hu => O.ext_right fun a => ?_
  rw [← O.idem a, ← mul_assoc, O.mem_degre_iff.1 hu, mul_comm (π (a + ν)), mul_assoc,
    O.orth _ _ (by omega), mul_zero, zero_mul]

/-- No orthogonal family of `k[t]` gives `t` the degree `1`. -/
theorem not_exists_polynomial (k : Type*) [CommRing k] [Nontrivial k] :
    ¬ ∃ π : ℤ → Polynomial k, Orthogonale π ∧ Polynomial.X ∈ degre π 1 := by
  rintro ⟨π, O, h⟩
  rw [degre_eq_bot_of_comm O one_ne_zero, AddSubgroup.mem_bot] at h
  exact Polynomial.X_ne_zero h

/-- An orthogonal family zero outside `[0, 2n]` is a `Graduation`. -/
theorem graduation_iff {n : ℕ} : Graduation π n ↔
    Orthogonale π ∧ ∀ a, a ∉ Icc (0 : ℤ) (2 * n) → π a = 0 := by
  have key : (∀ a, a ∉ Icc (0 : ℤ) (2 * n) → π a = 0) →
      ∑ᶠ a, π a = ∑ a ∈ Icc (0 : ℤ) (2 * n), π a := fun h =>
    finsum_eq_sum_of_support_subset _ fun a ha => by
      by_contra h'; exact ha (h a (by simpa using h'))
  constructor
  · intro G
    exact ⟨⟨(Icc (0 : ℤ) (2 * n)).finite_toSet.subset fun a ha => by
      by_contra h'; exact ha (G.supp a (by simpa using h')), G.idem, G.orth,
      by rw [key G.supp, G.sum]⟩, G.supp⟩
  · rintro ⟨O, h⟩
    exact ⟨O.idem, O.orth, h, by rw [← key h, O.sum]⟩

/-- For a `Graduation`, `ℰ^{(ν)}` is the set of `Homogene` elements of degree `ν`. -/
theorem mem_degre_iff_homogene {n : ℕ} (G : Graduation π n) {ν : ℤ} {u : E} :
    u ∈ degre π ν ↔ Homogene π ν u := by
  rw [(graduation_iff.1 G).1.mem_degre_iff, homogene_iff_comm G]

/-- **Pages 4–5: uniqueness of the grading projectors**, from `(3.1)ᵢ` and `(3.2)ᵢ` for `i < n`
only: the middle projector is determined by the others. -/
@[montpellier "16, 4–5"]
theorem unicite_projecteurs_lt {π' : ℤ → E} {n : ℕ} (G : Graduation π n) (G' : Graduation π' n)
    (hH : ∀ ν, degre π ν = degre π' ν)
    (h31 : ∀ i < n, Condition31 π n i) (h32 : ∀ i < n, Condition32 π n i)
    (h31' : ∀ i < n, Condition31 π' n i) (h32' : ∀ i < n, Condition32 π' n i) : π = π' := by
  have hH1 : ∀ d x, Homogene π d x ↔ Homogene π' d x := fun d x => by
    rw [← mem_degre_iff_homogene G, hH, mem_degre_iff_homogene G']
  have hH2 : ∀ d x, Homogene π' d x ↔ Homogene π d x := fun d x => (hH1 d x).symm
  have idem_eq : ∀ a, π a * (1 - π' a) = 0 → π' a * (1 - π a) = 0 → π a = π' a := by
    intro a h h'
    have c : π a * π' a = π' a * π a :=
      ((CentreDegreZero.of_proj G' hH1 a).2 _ (G.homogene_proj a)).symm
    rw [mul_sub, mul_one, sub_eq_zero] at h h'
    rw [h, c, ← h']
  have step : ∀ i : ℕ, i ≤ n → ∀ a : ℤ, (a < i ∨ 2 * n - i < a) → π a = π' a := by
    intro i
    induction i with
    | zero =>
      intro _ a ha
      rw [G.supp a (by simp only [mem_Icc]; omega), G'.supp a (by simp only [mem_Icc]; omega)]
    | succ i ih =>
      intro hi
      have ih := ih (by omega)
      obtain ⟨d₁, d₂⟩ := demi_pas G G' hH1 (by omega) ih (h31 i hi) (h32 i hi)
      obtain ⟨d₁', d₂'⟩ := demi_pas G' G hH2 (by omega) (fun a ha => (ih a ha).symm)
        (h31' i hi) (h32' i hi)
      intro a ha
      push_cast at ha
      rcases lt_trichotomy a i with h | h | h
      · exact ih a (Or.inl h)
      · exact h ▸ idem_eq _ d₁ d₁'
      · rcases lt_trichotomy a (2 * n - i) with h' | h' | h'
        · omega
        · exact h' ▸ idem_eq _ d₂ d₂'
        · exact ih a (Or.inr h')
  have off : ∀ a : ℤ, a ≠ n → π a = π' a := fun a ha => step n le_rfl a (by omega)
  funext a
  by_cases ha : a = n
  · have hn : (n : ℤ) ∈ Icc (0 : ℤ) (2 * n) := by simp only [mem_Icc]; omega
    have e := G.sum.trans G'.sum.symm
    rw [← add_sum_erase _ _ hn, ← add_sum_erase _ _ hn,
      sum_congr rfl fun b hb => off b (ne_of_mem_erase hb)] at e
    rw [ha]; exact add_right_cancel e
  · exact off a ha

end Familles

section Sl2

variable {E : Type*} [Ring E] [Algebra ℚ E] {π : ℤ → E} {n : ℕ} {L Λ : E} {p : ℕ → ℕ → E}

/-- `H = ∑ₐ (a - n) πₐ`. -/
def poids (π : ℤ → E) (n : ℕ) : E := ∑ a ∈ Icc (0 : ℤ) (2 * n), ((a : ℚ) - n) • π a

/-- The operator completing `L` in an `𝔰𝔩₂`-triple:
`∑_j ∑_{1 ≤ β ≤ n-j} β (n - j - β + 1) Λ p_{j,β}`, summed over `β - 1`. -/
def lambdaHodge (n : ℕ) (Λ : E) (p : ℕ → ℕ → E) : E :=
  ∑ j ∈ range (n + 1), ∑ β ∈ range (n - j),
    (((β : ℚ) + 1) * ((n : ℚ) - j - (β + 1) + 1)) • (Λ * p j (β + 1))

theorem poids_mul_proj (G : Graduation π n) (a : ℤ) :
    poids π n * π a = ((a : ℚ) - n) • π a := by
  rw [poids, sum_mul]
  by_cases ha : a ∈ Icc (0 : ℤ) (2 * n)
  · rw [sum_eq_single a, smul_mul_assoc, G.idem]
    · intro b _ hb; rw [smul_mul_assoc, G.orth b a hb, smul_zero]
    · exact fun h => absurd ha h
  · rw [G.supp a ha, smul_zero]; exact sum_eq_zero fun b _ => mul_zero _

theorem proj_mul_poids (G : Graduation π n) (a : ℤ) :
    π a * poids π n = ((a : ℚ) - n) • π a := by
  rw [poids, mul_sum]
  by_cases ha : a ∈ Icc (0 : ℤ) (2 * n)
  · rw [sum_eq_single a, mul_smul_comm, G.idem]
    · intro b _ hb; rw [mul_smul_comm, G.orth a b (Ne.symm hb), smul_zero]
    · exact fun h => absurd ha h
  · rw [G.supp a ha, smul_zero]; exact sum_eq_zero fun b _ => zero_mul _

/-- An element of degree `d` is an eigenvector of `[H, ·]` for the eigenvalue `d`. -/
theorem poids_commutator (G : Graduation π n) {d : ℤ} {x : E} (hx : Homogene π d x) :
    poids π n * x - x * poids π n = (d : ℚ) • x := by
  refine (graduation_iff.1 G).1.ext_right fun a => ?_
  have h := G.mul_proj hx a
  have hc : poids π n * π a = π a * poids π n := by
    rw [poids_mul_proj G, proj_mul_poids G]
  rw [sub_mul, mul_assoc x, poids_mul_proj G, mul_smul_comm, smul_mul_assoc, mul_assoc, h,
    ← mul_assoc, ← mul_assoc, poids_mul_proj G, smul_mul_assoc, smul_mul_assoc, ← sub_smul]
  congr 1; push_cast; ring

section Actions

variable (φ : HomPhi0 E n)

theorem lambdaHodge_mul_unit {j β α : ℕ} (hj : j ≤ n) (hβ : β ≤ n - j) (hα : α ≤ n - j) :
    lambdaHodge n φ.Λ (fun j β => φ.e j β β) * φ.e j β α =
      if 1 ≤ β then ((β : ℚ) * ((n : ℚ) - j - β + 1)) • φ.e j (β - 1) α else 0 := by
  simp only [lambdaHodge, sum_mul]
  rw [sum_congr rfl fun k hk => sum_congr rfl fun δ hδ => show _ =
    if k = j ∧ δ + 1 = β then (((δ : ℚ) + 1) * ((n : ℚ) - k - (δ + 1) + 1)) •
      φ.e k δ α else 0 from ?_]
  · refine (HomPhi0.somme_ite (m := fun k => n - k) hj (fun k δ => k = j ∧ δ + 1 = β)
      (fun δ => δ + 1 = β) (fun _ _ => Iff.rfl) (fun k δ => (((δ : ℚ) + 1) *
        ((n : ℚ) - k - (δ + 1) + 1)) • φ.e k δ α)).trans ?_
    split_ifs with h
    · obtain ⟨γ, rfl⟩ : ∃ γ, β = γ + 1 := ⟨β - 1, by omega⟩
      simp only [Nat.add_right_cancel_iff]
      rw [sum_ite_eq', ite_eq_left (by simp only [mem_range]; omega)]
      push_cast; rfl
    · exact sum_eq_zero fun δ _ => ite_eq_right (by omega)
  · simp only [mem_range] at hk hδ
    rw [smul_mul_assoc, mul_assoc, φ.table k (by omega) (δ + 1) (by omega) (δ + 1) (by omega) j hj
      β hβ α hα]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      rw [φ.Λ_mul hj hβ hα, ite_eq_left (by omega), Nat.add_sub_cancel]
    · rw [mul_zero, smul_zero]

theorem L_lambdaHodge_mul_unit {j β α : ℕ} (hj : j ≤ n) (hβ : β ≤ n - j) (hα : α ≤ n - j) :
    φ.L * lambdaHodge n φ.Λ (fun j β => φ.e j β β) * φ.e j β α =
      ((β : ℚ) * ((n : ℚ) - j - β + 1)) • φ.e j β α := by
  rw [mul_assoc, lambdaHodge_mul_unit φ hj hβ hα]
  split_ifs with h
  · rw [mul_smul_comm, φ.L_mul hj (by omega) hα, ite_eq_left (by omega), Nat.sub_add_cancel h]
  · obtain rfl : β = 0 := by omega
    simp

theorem lambdaHodge_L_mul_unit {j β α : ℕ} (hj : j ≤ n) (hβ : β ≤ n - j) (hα : α ≤ n - j) :
    lambdaHodge n φ.Λ (fun j β => φ.e j β β) * φ.L * φ.e j β α =
      (((β : ℚ) + 1) * ((n : ℚ) - j - β)) • φ.e j β α := by
  rw [mul_assoc, φ.L_mul hj hβ hα]
  split_ifs with h
  · rw [lambdaHodge_mul_unit φ hj (by omega) hα, ite_eq_left (by omega), Nat.add_sub_cancel]
    congr 1; push_cast; ring
  · obtain rfl : β = n - j := by omega
    rw [mul_zero, Nat.cast_sub hj, sub_self, mul_zero, zero_smul]

theorem poids_mul_unit {j β α : ℕ} (hj : j ≤ n) (hβ : β ≤ n - j) (hα : α ≤ n - j) :
    poids φ.proj n * φ.e j β α = ((j : ℚ) + 2 * β - n) • φ.e j β α := by
  have h : φ.e j β α = φ.proj ((j : ℤ) + 2 * β) * φ.e j β α := by
    rw [φ.proj_mul hj hβ hα, ite_eq_left rfl]
  rw [h, ← mul_assoc, poids_mul_proj (units_graduation φ), smul_mul_assoc]
  push_cast; rfl

end Actions

theorem lambdaHodge_congr {p p' : ℕ → ℕ → E} (h : ∀ j ≤ n, ∀ β ≤ n - j, p j β = p' j β) :
    lambdaHodge n Λ p = lambdaHodge n Λ p' :=
  sum_congr rfl fun j hj => sum_congr rfl fun β hβ => by
    simp only [mem_range] at hj hβ; rw [h j (by omega) (β + 1) (by omega)]

variable (S : Systeme π n L Λ p)
include S

theorem Systeme.homogene_lambdaHodge : Homogene π (-2) (lambdaHodge n Λ p) := by
  refine homogene_sum _ fun j hj => homogene_sum _ fun β hβ => ?_
  simp only [mem_range] at hj hβ
  have h : Homogene π (-2) (Λ * p j (β + 1)) := homogene_congr (by norm_num)
    (S.grad.homogene_mul S.degΛ (S.dec.homogene_zero (by omega) (by omega)))
  intro a b hab
  rw [mul_smul_comm, smul_mul_assoc, h a b hab, smul_zero]

/-- The relations of an `𝔰𝔩₂`-triple for `L`, `Λʰ = ∑ β (n - j - β + 1) Λ p_{j,β}` and `H`. -/
theorem Systeme.sl2_relations :
    L * lambdaHodge n Λ p - lambdaHodge n Λ p * L = poids π n ∧
    poids π n * L - L * poids π n = (2 : ℚ) • L ∧
    poids π n * lambdaHodge n Λ p - lambdaHodge n Λ p * poids π n =
      (-2 : ℚ) • lambdaHodge n Λ p := by
  refine ⟨?_, by simpa using poids_commutator S.grad S.degL,
    by simpa using poids_commutator S.grad S.homogene_lambdaHodge⟩
  obtain ⟨φ, rfl, rfl, hπ, h⟩ := S.exists_units
  obtain rfl := funext hπ
  rw [← lambdaHodge_congr h]
  refine units_ext φ fun j hj β hβ => ?_
  rw [sub_mul, L_lambdaHodge_mul_unit φ hj hβ hβ, lambdaHodge_L_mul_unit φ hj hβ hβ,
    poids_mul_unit φ hj hβ hβ, ← sub_smul]
  congr 1; ring

omit [Algebra ℚ E] in
/-- An element of degree `-2` commuting with `L` is zero. -/
theorem Systeme.eq_zero_of_commute {X : E} (hX : Homogene π (-2) X) (hc : L * X = X * L) :
    X = 0 := by
  have hpow : ∀ m, L ^ m * X = X * L ^ m := fun m =>
    (Commute.pow_left (show Commute L X from hc) m)
  have base : ∀ j ≤ n, X * p j 0 = 0 := fun j hj => by
    have hp : p j 0 = π j * p j 0 := by
      rw [S.dec.left j hj 0 (by omega), ite_eq_left (by simp)]
    have h1 : X * p j 0 = π (j + -2 : ℤ) * (X * p j 0) := by
      rw [hp, ← mul_assoc, ← mul_assoc, ← mul_assoc, S.grad.mul_proj hX j]
    rcases Nat.lt_or_ge j 2 with h2 | h2
    · rw [h1, S.grad.supp _ (by simp only [mem_Icc]; omega), zero_mul]
    · have h0 : L ^ (n - j + 1) * (X * p j 0) = 0 := by
        rw [← mul_assoc, hpow, mul_assoc, S.dec.primitif hj, mul_zero]
      have hinv := (S.powers (i := j - 2) (by omega)).1
      rw [show ((j - 2 : ℕ) : ℤ) = j + -2 by omega] at hinv
      rw [h1, ← hinv, mul_assoc _ (π _), ← h1, mul_assoc,
        show n - (j - 2) = (n - j + 1) + 1 by omega, pow_succ' L, mul_assoc L, h0, mul_zero,
        mul_zero]
  rw [← mul_one X, ← S.dec.sum, mul_sum]
  refine sum_eq_zero fun j hj => ?_
  rw [mul_sum]
  refine sum_eq_zero fun β hβ => ?_
  simp only [mem_range] at hj hβ
  rw [S.p_eq_conj (by omega) (by omega), ← mul_assoc, ← mul_assoc, ← hpow, mul_assoc (L ^ β),
    base j (by omega), mul_zero, zero_mul]

/-- `Λʰ` is the only element of degree `-2` whose commutator with `L` is `H`. -/
theorem Systeme.lambdaHodge_unique {X : E} (hX : Homogene π (-2) X)
    (h : L * X - X * L = poids π n) : X = lambdaHodge n Λ p := by
  refine sub_eq_zero.1 (S.eq_zero_of_commute (homogene_sub hX S.homogene_lambdaHodge) ?_)
  have := h.trans S.sl2_relations.1.symm
  rw [mul_sub, sub_mul, sub_eq_sub_iff_sub_eq_sub]; exact this

/-- `C = H² + 2(LΛʰ + ΛʰL)` acts on the chain `j` by `(n - j)(n - j + 2)`. -/
theorem Systeme.casimir {j β : ℕ} (hj : j ≤ n) (hβ : β ≤ n - j) :
    (poids π n ^ 2 + (2 : ℚ) • (L * lambdaHodge n Λ p + lambdaHodge n Λ p * L)) * p j β =
      (((n : ℚ) - j) * ((n : ℚ) - j + 2)) • p j β := by
  obtain ⟨φ, rfl, rfl, hπ, h⟩ := S.exists_units
  obtain rfl := funext hπ
  rw [← lambdaHodge_congr h, ← h j hj β hβ, add_mul, smul_mul_assoc, add_mul,
    L_lambdaHodge_mul_unit φ hj hβ hβ, lambdaHodge_L_mul_unit φ hj hβ hβ, pow_two, mul_assoc,
    poids_mul_unit φ hj hβ hβ, mul_smul_comm, poids_mul_unit φ hj hβ hβ, smul_smul, ← add_smul,
    smul_smul, ← add_smul]
  congr 1; ring

omit S in
theorem aeval_mul_eq {T x : E} {c : ℚ} (h : T * x = c • x) (P : Polynomial ℚ) :
    Polynomial.aeval T P * x = P.eval c • x := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, add_mul, hP, hQ, Polynomial.eval_add, add_smul]
  | monomial m a =>
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial]
    have : ∀ m : ℕ, T ^ m * x = c ^ m • x := fun m => by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, mul_assoc, h, mul_smul_comm, ih, smul_smul, pow_succ']
    rw [mul_assoc, this, mul_smul_comm, ← Algebra.smul_def, smul_smul, mul_comm]

omit S in
/-- A polynomial with value `1` at `v` and `0` at the other points of a finite set. -/
theorem exists_interpolation (s : Finset ℚ) (v : ℚ) :
    ∃ P : Polynomial ℚ, P.eval v = 1 ∧ ∀ c ∈ s, c ≠ v → P.eval c = 0 := by
  refine ⟨∏ c ∈ s.erase v, Polynomial.C (v - c)⁻¹ * (Polynomial.X - Polynomial.C c), ?_, ?_⟩
  · rw [Polynomial.eval_prod]
    refine prod_eq_one fun c hc => ?_
    have : v - c ≠ 0 := sub_ne_zero.2 (ne_of_mem_erase hc).symm
    simp [this]
  · intro c hc hcv
    rw [Polynomial.eval_prod]
    exact prod_eq_zero (mem_erase.2 ⟨hcv, hc⟩) (by simp)

/-- A subalgebra over `ℚ` containing `L` contains `Λ` if and only if it contains `Λʰ`. -/
theorem Systeme.mem_iff_lambdaHodge_mem (𝒜 : Subalgebra ℚ E) (hL : L ∈ 𝒜) :
    Λ ∈ 𝒜 ↔ lambdaHodge n Λ p ∈ 𝒜 := by
  constructor
  · intro hΛ
    refine sum_mem fun j hj => sum_mem fun β hβ => 𝒜.smul_mem (𝒜.mul_mem hΛ ?_) _
    simp only [mem_range] at hj hβ
    rw [S.p_eq_word (by omega) (by omega)]
    exact 𝒜.mul_mem (𝒜.mul_mem (𝒜.mul_mem (𝒜.mul_mem (𝒜.mul_mem (𝒜.pow_mem hL _) (𝒜.pow_mem hΛ _))
      (𝒜.sub_mem 𝒜.one_mem (𝒜.mul_mem hΛ hL))) (𝒜.pow_mem hL _))
      (𝒜.sub_mem 𝒜.one_mem (𝒜.mul_mem hL hΛ))) (𝒜.pow_mem hΛ _)
  · intro hM
    have hH : poids π n ∈ 𝒜 := by
      rw [← S.sl2_relations.1]; exact 𝒜.sub_mem (𝒜.mul_mem hL hM) (𝒜.mul_mem hM hL)
    have hC : poids π n ^ 2 + (2 : ℚ) • (L * lambdaHodge n Λ p + lambdaHodge n Λ p * L) ∈ 𝒜 :=
      𝒜.add_mem (𝒜.pow_mem hH _)
        (𝒜.smul_mem (𝒜.add_mem (𝒜.mul_mem hL hM) (𝒜.mul_mem hM hL)) _)
    set C := poids π n ^ 2 + (2 : ℚ) • (L * lambdaHodge n Λ p + lambdaHodge n Λ p * L) with hCdef
    have hev : ∀ T ∈ 𝒜, ∀ P : Polynomial ℚ, Polynomial.aeval T P ∈ 𝒜 := fun T hT P => by
      rw [Polynomial.aeval_eq_sum_range]
      exact sum_mem fun i _ => 𝒜.smul_mem (𝒜.pow_mem hT i) _
    have hp : ∀ j ≤ n, ∀ β ≤ n - j, p j β ∈ 𝒜 := by
      intro j hj β hβ
      obtain ⟨P, hP1, hP0⟩ := exists_interpolation
        ((range (n + 1)).image fun k : ℕ => ((n : ℚ) - k) * ((n : ℚ) - k + 2))
        (((n : ℚ) - j) * ((n : ℚ) - j + 2))
      obtain ⟨Q, hQ1, hQ0⟩ := exists_interpolation
        ((range (2 * n + 1)).image fun a : ℕ => (a : ℚ) - n) ((j : ℚ) + 2 * β - n)
      have key : p j β = Polynomial.aeval C P * Polynomial.aeval (poids π n) Q := by
        rw [← mul_one (p j β), ← mul_one (Polynomial.aeval C P * _), ← S.dec.sum]
        simp only [mul_sum]
        refine sum_congr rfl fun k hk => sum_congr rfl fun γ hγ => ?_
        simp only [mem_range] at hk hγ
        have hk' : k ≤ n := by omega
        have hγ' : γ ≤ n - k := by omega
        have e1 : poids π n * p k γ = ((k : ℚ) + 2 * γ - n) • p k γ := by
          have := S.dec.left k hk' γ hγ' ((k : ℤ) + 2 * γ)
          rw [ite_eq_left rfl] at this
          rw [← this, ← mul_assoc, poids_mul_proj S.grad, smul_mul_assoc]; push_cast; rfl
        rw [mul_assoc, aeval_mul_eq e1, mul_smul_comm, aeval_mul_eq (S.casimir hk' hγ'), smul_smul]
        by_cases h : (j, β) = (k, γ)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          rw [hP1, hQ1, S.dec.idem j hj β hβ, one_mul, one_smul]
        · rw [S.dec.orth j hj β hβ k hk' γ hγ' h]
          by_cases hjk : j = k
          · subst hjk
            have hne : γ ≠ β := fun h' => h (by rw [h'])
            rw [hQ0, zero_mul, zero_smul]
            · refine mem_image.2 ⟨j + 2 * γ, mem_range.2 (by omega), by push_cast; ring⟩
            · intro h'
              exact hne (by exact_mod_cast (by linarith : (γ : ℚ) = β))
          · rw [hP0, mul_zero, zero_smul]
            · exact mem_image.2 ⟨k, mem_range.2 (by omega), rfl⟩
            · intro h'
              have hj1 : (j : ℚ) ≤ n := by exact_mod_cast hj
              have hk1 : (k : ℚ) ≤ n := by exact_mod_cast hk'
              have : ((k : ℚ) - j) * (2 * n - j - k + 2) = 0 := by linear_combination -h'
              rcases mul_eq_zero.1 this with h0 | h0
              · exact hjk (by exact_mod_cast (by linarith : (j : ℚ) = k))
              · linarith
      rw [key]
      exact 𝒜.mul_mem (hev _ hC P) (hev _ hH Q)
    have hΛ : Λ = ∑ j ∈ range (n + 1), ∑ β ∈ range (n - j),
        (((β : ℚ) + 1) * ((n : ℚ) - j - (β + 1) + 1))⁻¹ • (lambdaHodge n Λ p * p j (β + 1)) := by
      conv_lhs => rw [S.Λ_eq_sum]
      refine sum_congr rfl fun j hj => sum_congr rfl fun β hβ => ?_
      simp only [mem_range] at hj hβ
      have hj' : j ≤ n := by omega
      have hne : ((β : ℚ) + 1) * ((n : ℚ) - j - (β + 1) + 1) ≠ 0 := by
        have h1 : (j : ℚ) + β + 1 ≤ n := by exact_mod_cast (by omega : j + β + 1 ≤ n)
        have h2 : (0 : ℚ) ≤ β := Nat.cast_nonneg β
        exact mul_ne_zero (by linarith) (by linarith)
      obtain ⟨φ, rfl, rfl, hπ, h⟩ := S.exists_units
      rw [← lambdaHodge_congr h, ← h j hj' (β + 1) (by omega),
        lambdaHodge_mul_unit φ hj' (by omega) (by omega), φ.Λ_mul hj' (by omega) (by omega),
        ite_eq_left (by omega), ite_eq_left (by omega), smul_smul]
      push_cast
      rw [inv_mul_cancel₀ hne, one_smul]
    rw [hΛ]
    refine sum_mem fun j hj => sum_mem fun β hβ => 𝒜.smul_mem (𝒜.mul_mem hM ?_) _
    simp only [mem_range] at hj hβ
    exact hp j (by omega) _ (by omega)

end Sl2

section Polynome

variable {k E : Type*} [CommRing k] [Ring E] [Algebra k E] {π : ℤ → E} {n : ℕ} {L Λ : E}
  {p : ℕ → ℕ → E}

/-- **Page 19.** If `L ≠ 0`, its pseudo-inverse is not a polynomial in `L`. -/
theorem Systeme.ne_aeval (S : Systeme π n L Λ p) (hL : L ≠ 0) (P : Polynomial k) :
    Λ ≠ Polynomial.aeval L P := by
  intro h
  have hdeg : ∀ (P : Polynomial k) (a : ℤ), π (a + -2) * Polynomial.aeval L P * π a = 0 := by
    intro P a
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add, mul_add, add_mul, hP, hQ, add_zero]
    | monomial m c =>
      rw [Polynomial.aeval_monomial, ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc,
        S.grad.homogene_pow S.degL m a (a + -2) (by omega), smul_zero]
  have h0 : Λ = 0 := (graduation_iff.1 S.grad).1.ext_right fun a => by
    rw [S.grad.mul_proj S.degΛ, h, hdeg, zero_mul]
  exact hL (by rw [← S.L_Λ_L, h0, mul_zero, zero_mul])

end Polynome

section Anneaux

variable {E : Type*} [Ring E] {π : ℤ → E} {n : ℕ} {L Λ : E} {p : ℕ → ℕ → E}

/-- **Page 17: `L` and `Λ` play symmetric roles.** For the opposite degrees and `πₐ^∨ = π_{2n-a}`,
`Λ` is a Lefschetz element with pseudo-inverse `L`; the block `(j, β)` becomes
`(j, n - j - β)`. -/
@[montpellier "16, 17"]
theorem Systeme.dual (S : Systeme π n L Λ p) :
    Systeme (fun a => π (2 * n - a)) n Λ L (fun j β => p j (n - j - β)) := by
  have hdeg : ∀ {d : ℤ} {x : E}, Homogene π d x → Homogene (fun a => π (2 * n - a)) (-d) x :=
    fun h => homogene_reverse h
  refine ⟨S.grad.reverse, homogene_congr (by norm_num) (hdeg S.degΛ),
    homogene_congr (by norm_num) (hdeg S.degL), ?_, ?_, ?_⟩
  · obtain ⟨φ, rfl, rfl, hπ, h⟩ := S.exists_units
    have D := S.dec
    refine ⟨fun j hj β hβ => D.idem j hj _ (by omega), fun j hj β hβ k hk γ hγ hne =>
      D.orth j hj _ (by omega) k hk _ (by omega) (fun e => hne ?_), ?_, fun j hj β hβ a => ?_,
      fun j hj β hβ a => ?_, fun j hj β hβ => ?_, fun j hj => ?_, fun j hj β hβ => ?_⟩
    · obtain ⟨rfl, e2⟩ := Prod.mk.inj e
      rw [show β = γ by omega]
    · rw [← D.sum]
      refine sum_congr rfl fun j hj => ?_
      rw [← sum_range_reflect]
      refine sum_congr rfl fun β hβ => ?_
      simp only [mem_range] at hβ
      congr 1; omega
    · rw [D.left j hj _ (by omega)]
      exact if_congr (by omega) rfl rfl
    · rw [D.right j hj _ (by omega)]
      exact if_congr (by omega) rfl rfl
    · rw [← h j hj _ (by omega), ← h j hj _ (by omega), φ.Λ_mul hj (by omega) (by omega),
        φ.mul_Λ hj (by omega) (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      congr 1; omega
    · rw [← h j hj _ (by omega), φ.Λ_mul hj (by omega) (by omega), ite_eq_right (by omega)]
    · rw [← h j hj _ (by omega), ← h j hj _ (by omega)]
      refine ⟨φ.e j (n - j) (n - j - β), ?_⟩
      rw [mul_assoc, φ.table j hj _ (by omega) _ (by omega) j hj _ (by omega) _ (by omega),
        ite_eq_left ⟨rfl, by omega⟩, units_Λ_pow φ hj (by omega) (by omega),
        ite_eq_left (by omega)]
      congr 1
  · exact S.Λ_mul.trans (by simp only [Nat.sub_zero])
  · exact S.L_mul.trans (by simp only [Nat.sub_self])

/-- The degrees for `π^∨` are the opposite degrees. -/
@[montpellier "16, 17"]
theorem mem_degre_dual_iff (G : Graduation π n) {ν : ℤ} {u : E} :
    u ∈ degre (fun a => π (2 * n - a)) ν ↔ u ∈ degre π (-ν) := by
  rw [mem_degre_iff_homogene G.reverse, mem_degre_iff_homogene G]
  refine ⟨fun h => ?_, fun h => homogene_congr (neg_neg ν) (homogene_reverse h)⟩
  intro a b hab
  have := h (2 * n - a) (2 * n - b) (by omega)
  simpa only [sub_sub_cancel] using this

/-- **Page 17: the necessary conditions are all equivalent.** -/
@[montpellier "16, 17"]
theorem Systeme.necessaires (S : Systeme π n L Λ p) :
    [π 0 ≠ 0, π (2 * n) ≠ 0, L ^ n ≠ 0, Λ ^ n ≠ 0, degre π (2 * n) ≠ ⊥,
      degre π (-(2 * n)) ≠ ⊥].TFAE := by
  have H := S.lefschetz
  obtain ⟨h1, h2, h3, h4, h5⟩ := H.conditions_necessaires
  simp only [Nat.sub_zero] at h5
  have hb : ∀ ν, degre π ν ≠ ⊥ ↔ ∃ x, Homogene π ν x ∧ x ≠ 0 := fun ν => by
    rw [Ne, AddSubgroup.eq_bot_iff_forall]
    push Not
    simp only [mem_degre_iff_homogene S.grad]
  tfae_have 1 ↔ 2 := h3.symm
  tfae_have 1 ↔ 3 := h4.symm
  tfae_have 1 ↔ 4 := h5.symm
  tfae_have 1 ↔ 5 := by rw [hb]; exact h1.symm
  tfae_have 1 ↔ 6 := by rw [hb]; exact h2.symm
  tfae_finish

/-- **Page 21.** If `L'ⁿ = α Lⁿ`, `Λ'ⁿ = β Λⁿ` and `Lⁿ` generates a free module, then `αβ = 1`. -/
@[montpellier "16, 21"]
theorem Systeme.alpha_beta {k : Type*} [CommRing k] [Algebra k E] (S : Systeme π n L Λ p)
    {L' Λ' : E} {p' : ℕ → ℕ → E} (S' : Systeme π n L' Λ' p') {α β : k} (hα : L' ^ n = α • L ^ n)
    (hβ : Λ' ^ n = β • Λ ^ n) (hfree : ∀ c : k, c • L ^ n = 0 → c = 0) : α * β = 1 := by
  have h := (S.powers (i := 0) (by omega)).1
  have h' := (S'.powers (i := 0) (by omega)).1
  simp only [Nat.sub_zero, Nat.cast_zero] at h h'
  rw [hα, hβ, smul_mul_smul_comm, smul_mul_assoc, h, mul_comm β] at h'
  have e : L ^ n * π 0 = L ^ n := (S.grad.eq_mul_proj_zero (homogene_congr (by omega)
    (S.grad.homogene_pow S.degL n))).symm
  refine sub_eq_zero.1 (hfree _ ?_)
  rw [sub_smul, one_smul, sub_eq_zero]
  conv_rhs => rw [← e, ← h']
  rw [mul_smul_comm, e]

/-- **Pages 50–54, the Lemme.** Let `A` be a subring closed under homogeneous components and
containing `L`. If for every `i < n` some `uᵢ ∈ A` satisfies `uᵢ L^{n-i} x = x` on `Mⁱ`, then `A`
contains `Λ`, the `πₐ` and the projectors `p_{j,β}`. No stability under transposition is needed. -/
@[montpellier "16, 50–54"]
theorem Systeme.mem_of_inverses (S : Systeme π n L Λ p) (A : Subring E)
    (hpr : ∀ x ∈ A, ∀ ν, composante π n ν x ∈ A) (hLA : L ∈ A) {u : ℕ → E}
    (huA : ∀ i < n, u i ∈ A) (hu : ∀ i < n, u i * L ^ (n - i) * π i = π i) :
    Λ ∈ A ∧ (∀ a, π a ∈ A) ∧ ∀ j ≤ n, ∀ β ≤ n - j, p j β ∈ A := by
  have G := S.grad
  set w : ℕ → E := fun i => if i < n then composante π n (-(2 * ((n : ℤ) - i))) (u i) else 1
  have hw : ∀ i < n, w i = composante π n (-(2 * ((n : ℤ) - i))) (u i) := fun i hi =>
    ite_eq_left hi
  have hwn : ∀ i ≤ n, ¬ i < n → w i = 1 := fun i _ hi => ite_eq_right hi
  have hwdeg : ∀ i ≤ n, Homogene π (-(2 * ((n : ℤ) - i))) (w i) := fun i hi => by
    by_cases h : i < n
    · rw [hw i h]; exact composante_homogene G _ _
    · rw [hwn i hi h]
      exact homogene_congr (by omega) G.homogene_one
  have hwA : ∀ i ≤ n, w i ∈ A := fun i hi => by
    by_cases h : i < n
    · rw [hw i h]; exact hpr _ (huA i h) _
    · rw [hwn i hi h]; exact A.one_mem
  have hg : ∀ i ≤ n, w i * L ^ (n - i) * π i = π i := fun i hi => by
    by_cases h : i < n
    · have c : L ^ (n - i) * π i = π (2 * n - i) * L ^ (n - i) :=
        (S.lefschetz.pow_comm (n - i) (by omega)).symm
      rw [mul_assoc, c, ← mul_assoc, hw i h, composante_mul_proj G _ _
        (by simp only [mem_Icc]; omega), show 2 * (n : ℤ) - i + -(2 * ((n : ℤ) - i)) = i by ring,
        mul_assoc, ← c, mul_assoc, ← mul_assoc (u i), hu i h, G.idem]
    · rw [hwn i hi h, show n - i = 0 by omega, pow_zero, one_mul, one_mul]
  have hd : ∀ i ≤ n, L ^ (n - i) * w i * π (2 * n - i) = π (2 * n - i) := fun i hi => by
    have hr := (S.powers hi).2
    have c : Λ ^ (n - i) * π (2 * n - i) = π i * Λ ^ (n - i) := by
      have h1 := G.homogene_pow' S.degΛ (n - i)
      exact (G.comm h1 (a := 2 * n - i) (b := i) (by omega)).symm
    calc _ = L ^ (n - i) * w i * (L ^ (n - i) * Λ ^ (n - i) * π (2 * n - i)) := by rw [hr]
      _ = L ^ (n - i) * (w i * L ^ (n - i) * π i) * Λ ^ (n - i) := by
          rw [mul_assoc (L ^ (n - i)) (Λ ^ (n - i)), c]; simp only [mul_assoc]
      _ = L ^ (n - i) * Λ ^ (n - i) * π (2 * n - i) := by
          rw [hg i hi, mul_assoc, ← c, mul_assoc]
      _ = _ := hr
  have H : Folder16.Lefschetz π n L w := ⟨G, S.degL, hwdeg, hg, hd⟩
  have hpA := S.dec.projecteurs_primitifs_mem A G hLA S.degL hwA hwdeg hg hd
  refine ⟨?_, projecteurs_mem_lefschetz A G hLA S.degL w hwA hwdeg hg hd, hpA⟩
  rw [S.Λ_eq_sum]
  refine sum_mem fun j hj => sum_mem fun β hβ => ?_
  simp only [mem_range] at hj hβ
  rw [S.Λ_p_eq H (by omega) (by omega)]
  exact A.mul_mem (A.mul_mem (A.mul_mem (A.pow_mem hLA _) (hwA j (by omega))) (A.pow_mem hLA _))
    (hpA j (by omega) _ (by omega))

/-- **Page 50, Corollaire.** `Λ ∈ A` if and only if for every `i < n` the inverse of
`L^{n-i} : Mⁱ → M^{2n-i}` is induced by an element of `A`, whatever it does in the other
degrees; the `πₐ` are then in `A`. -/
@[montpellier "16, 50"]
theorem Systeme.mem_iff_inverses (S : Systeme π n L Λ p) (A : Subring E)
    (hpr : ∀ x ∈ A, ∀ ν, composante π n ν x ∈ A) (hLA : L ∈ A) :
    (Λ ∈ A ↔ ∀ i < n, ∃ u ∈ A, u * L ^ (n - i) * π i = π i) ∧ (Λ ∈ A → ∀ a, π a ∈ A) := by
  have h1 : Λ ∈ A → ∀ i < n, ∃ u ∈ A, u * L ^ (n - i) * π i = π i := fun h i hi =>
    ⟨_, A.pow_mem h _, (S.powers hi.le).1⟩
  have h2 : (∀ i < n, ∃ u ∈ A, u * L ^ (n - i) * π i = π i) → Λ ∈ A ∧ ∀ a, π a ∈ A := fun h => by
    choose! u huA hu using h
    have := S.mem_of_inverses A hpr hLA huA hu
    exact ⟨this.1, this.2.1⟩
  exact ⟨⟨h1, fun h => (h2 h).1⟩, fun h => (h2 (h1 h)).2⟩

end Anneaux

section Modules

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {π : ℤ → Module.End R M}
  {n : ℕ} {L Λ : Module.End R M} {p : ℕ → ℕ → Module.End R M}

/-- **Page 8, `(6.1)`.** The Lefschetz condition: `L^{n-i} : Mⁱ → M^{2n-i}` is bijective for
`0 ≤ i ≤ n`. -/
@[montpellier "16, 8"]
def ConditionLefschetz (π : ℤ → Module.End R M) (n : ℕ) (L : Module.End R M) : Prop :=
  ∀ i ≤ n, Condition61 π n L i

/-- The primitive part `P^j = {x ∈ M^j : L^{n-j+1} x = 0}`. -/
def primitif (π : ℤ → Module.End R M) (n : ℕ) (L : Module.End R M) (j : ℕ) : Submodule R M :=
  LinearMap.range (π j) ⊓ LinearMap.ker (L ^ (n - j + 1))

/-- An isomorphism `L^{n-i} : Mⁱ → M^{2n-i}` has an inverse of degree `-(2n - 2i)` in `End(M)`. -/
theorem condition62_top (G : Graduation π n) {i : ℕ} (h : Condition61 π n L i) :
    Condition62 ⊤ π n L i := by
  have maps : ∀ x ∈ LinearMap.range (π i), (L ^ (n - i)) x ∈ LinearMap.range (π (2 * n - i)) :=
    fun x hx => h.mapsTo hx
  let f := (L ^ (n - i)).restrict maps
  have hf : Function.Bijective f := by
    refine ⟨fun x y hxy => Subtype.ext (h.injOn x.property y.property
      (congrArg Subtype.val hxy)), fun y => ?_⟩
    obtain ⟨x, hx, hxy⟩ := h.surjOn y.property
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  let e := LinearEquiv.ofBijective f hf
  let w : Module.End R M :=
    (LinearMap.range (π i)).subtype ∘ₗ e.symm.toLinearMap ∘ₗ (π (2 * n - i)).rangeRestrict
  have hwval : ∀ m, w m = (e.symm ((π (2 * n - i)).rangeRestrict m) : M) := fun _ => rfl
  refine ⟨w, Subring.mem_top _, fun a b hab => LinearMap.ext fun m => ?_, fun y hy => ?_⟩
  · simp only [mul_apply_eq_comp, LinearMap.zero_apply]
    by_cases ha : a = 2 * n - i
    · have h1 := (G.mem_range_iff i _).1 (e.symm ((π (2 * n - i)).rangeRestrict (π a m))).property
      rw [hwval, ← h1, ← mul_apply_eq_comp, G.orth b i (by omega), LinearMap.zero_apply]
    · have h1 : (π (2 * n - i)).rangeRestrict (π a m) = 0 := by
        refine Subtype.ext ?_
        change π (2 * n - i) (π a m) = 0
        rw [← mul_apply_eq_comp, G.orth _ a (Ne.symm ha), LinearMap.zero_apply]
      rw [hwval, h1, map_zero, Submodule.coe_zero, map_zero]
  · have h1 : (π (2 * n - i)).rangeRestrict y = ⟨y, hy⟩ :=
      Subtype.ext ((G.mem_range_iff _ _).1 hy)
    rw [hwval, h1]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)

/-- The Lefschetz condition on `M` is the existence of the inverses `wᵢ` of `(6.3)` in `End(M)`. -/
theorem conditionLefschetz_iff (G : Graduation π n) (hL : Homogene π 2 L) :
    ConditionLefschetz π n L ↔ ∃ w, Folder16.Lefschetz π n L w := by
  constructor
  · intro h
    have : ∀ i ≤ n, _ := fun i hi =>
      (lefschetz_module_iff ⊤ G hL hi).1 ⟨h i hi, condition62_top G (h i hi)⟩
    choose! w _ hw h1 h2 using this
    exact ⟨w, G, hL, hw, h1, h2⟩
  · rintro ⟨w, H⟩ i hi
    exact ((lefschetz_module_iff ⊤ G hL hi).2
      ⟨w i, Subring.mem_top _, H.hw i hi, H.gauche i hi, H.droite i hi⟩).1

/-- Under the Lefschetz condition the projectors `p_{j,β}` and the pseudo-inverse exist. -/
theorem ConditionLefschetz.exists_systeme (h : ConditionLefschetz π n L) (G : Graduation π n)
    (hL : Homogene π 2 L) : ∃ Λ p, Systeme π n L Λ p := by
  obtain ⟨w, H⟩ := (conditionLefschetz_iff G hL).1 h
  exact ⟨_, _, Systeme.of_lefschetz H⟩

namespace Systeme

variable (S : Systeme π n L Λ p)
include S

theorem conditionLefschetz : ConditionLefschetz π n L :=
  (conditionLefschetz_iff S.grad S.degL).2 ⟨_, S.lefschetz⟩

theorem range_p_zero {j : ℕ} (hj : j ≤ n) : LinearMap.range (p j 0) = primitif π n L j := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨⟨p j 0 y, ?_⟩, LinearMap.mem_ker.2 ?_⟩
    · rw [← mul_apply_eq_comp, S.dec.left j hj 0 (by omega), ite_eq_left (by simp)]
    · rw [← mul_apply_eq_comp, S.dec.primitif hj, LinearMap.zero_apply]
  · rintro ⟨hx, hx'⟩
    have h1 := (S.grad.mem_range_iff _ _).1 hx
    refine ⟨x, ?_⟩
    rw [S.p_zero_eq S.lefschetz hj, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      h1, LinearMap.mem_ker.1 hx', map_zero, sub_zero]

/-- `p_{j,β}` is a projector onto `L^β P^j`. -/
theorem range_p {j β : ℕ} (hj : j ≤ n) (hβ : β ≤ n - j) :
    LinearMap.range (p j β) = (primitif π n L j).map (L ^ β) := by
  rw [← S.range_p_zero hj]
  have hq := S.dec.pow_mul_of_le hj (β := 0) (k := β) (by omega)
  rw [zero_add] at hq
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨p j 0 ((Λ ^ β) y), ⟨_, rfl⟩, ?_⟩
    rw [S.p_eq_conj hj hβ]; rfl
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨(L ^ β) y, by rw [← mul_apply_eq_comp, ← hq]; rfl⟩

theorem p_apply_of_mem {j : ℕ} (hj : j ≤ n) {x : M} (hx : x ∈ primitif π n L j) : p j 0 x = x := by
  rw [← S.range_p_zero hj] at hx
  obtain ⟨y, rfl⟩ := hx
  rw [← mul_apply_eq_comp, S.dec.idem j hj 0 (by omega)]

/-- `Λ(L^β x) = L^{β-1} x` for `x ∈ P^j`, `1 ≤ β ≤ n - j`. -/
theorem Λ_apply_pow {j β : ℕ} (hj : j ≤ n) (hβ : β + 1 ≤ n - j) {x : M}
    (hx : x ∈ primitif π n L j) : Λ ((L ^ (β + 1)) x) = (L ^ β) x := by
  rw [← S.p_apply_of_mem hj hx]
  have hq := S.dec.pow_mul_of_le hj (β := 0) (k := β) (by omega)
  rw [zero_add] at hq
  have := S.dec.lambda_L_bloc S.Λ_mul hj (γ := β) (by omega)
  have e : Λ * L ^ (β + 1) * p j 0 = L ^ β * p j 0 := by
    rw [pow_succ', ← mul_assoc, mul_assoc _ (L ^ β), hq, ← mul_assoc, this]
  exact LinearMap.congr_fun e x

/-- `Λ` vanishes on the primitive parts. -/
theorem Λ_apply_primitif {j : ℕ} (hj : j ≤ n) {x : M} (hx : x ∈ primitif π n L j) : Λ x = 0 := by
  rw [← S.p_apply_of_mem hj hx, ← mul_apply_eq_comp,
    S.dec.lambda_mul_bas S.grad S.degΛ S.L_mul S.Λ_mul hj, LinearMap.zero_apply]

theorem pow_injOn {j β : ℕ} (hj : j ≤ n) (hβ : β ≤ n - j) :
    Set.InjOn (L ^ β) (primitif π n L j) := by
  have h := S.dec.lambda_pow_L_pow_bloc S.Λ_mul hj (β := 0) (m := β) (by omega)
  have key : ∀ x ∈ primitif π n L j, (Λ ^ β) ((L ^ β) x) = x := fun x hx => by
    have := LinearMap.congr_fun h x
    simpa only [mul_apply_eq_comp, S.p_apply_of_mem hj hx] using this
  intro x hx y hy hxy
  rw [← key x hx, ← key y hy, hxy]

end Systeme

/-- **Page 8, `(6.4)`: the primitive decomposition.** Under the Lefschetz condition, `L^β` is
injective on `P^j` for `β ≤ n - j`, and `Mᵃ` is the direct sum of the `L^β P^j`, `j + 2β = a`. -/
@[montpellier "16, 8"]
theorem decomposition_primitive (G : Graduation π n) (hL : Homogene π 2 L)
    (h : ConditionLefschetz π n L) :
    (∀ j ≤ n, ∀ β ≤ n - j, Set.InjOn (L ^ β) (primitif π n L j)) ∧
    ∀ a : ℤ,
      iSupIndep (fun x : {x : ℕ × ℕ // x.1 ≤ n ∧ x.2 ≤ n - x.1 ∧ (x.1 : ℤ) + 2 * x.2 = a} =>
        (primitif π n L x.val.1).map (L ^ x.val.2)) ∧
      ⨆ x : {x : ℕ × ℕ // x.1 ≤ n ∧ x.2 ≤ n - x.1 ∧ (x.1 : ℤ) + 2 * x.2 = a},
        (primitif π n L x.val.1).map (L ^ x.val.2) = LinearMap.range (π a) := by
  obtain ⟨Λ, p, S⟩ := h.exists_systeme G hL
  refine ⟨fun j hj β hβ => S.pow_injOn hj hβ, fun a => ?_⟩
  have hr : (fun x : {x : ℕ × ℕ // x.1 ≤ n ∧ x.2 ≤ n - x.1 ∧ (x.1 : ℤ) + 2 * x.2 = a} =>
      (primitif π n L x.val.1).map (L ^ x.val.2)) = fun x => LinearMap.range (p x.val.1 x.val.2) :=
    funext fun x => (S.range_p x.property.1 x.property.2.1).symm
  rw [hr]
  constructor
  · intro x
    rw [Submodule.disjoint_def]
    intro m hm hm'
    have hle : (⨆ (y) (_ : y ≠ x), LinearMap.range (p y.val.1 y.val.2)) ≤
        LinearMap.ker (p x.val.1 x.val.2) := by
      refine iSup_le fun y => iSup_le fun hy => ?_
      rintro _ ⟨z, rfl⟩
      rw [LinearMap.mem_ker, ← mul_apply_eq_comp,
        S.dec.orth _ x.property.1 _ x.property.2.1 _ y.property.1 _ y.property.2.1
        (fun e => hy (Subtype.ext e.symm)), LinearMap.zero_apply]
    obtain ⟨z, rfl⟩ := hm
    have := LinearMap.mem_ker.1 (hle hm')
    rwa [← mul_apply_eq_comp, S.dec.idem _ x.property.1 _ x.property.2.1] at this
  · refine le_antisymm (iSup_le fun x => ?_) ?_
    · rintro _ ⟨z, rfl⟩
      refine ⟨p x.val.1 x.val.2 z, ?_⟩
      rw [← mul_apply_eq_comp, S.dec.left _ x.property.1 _ x.property.2.1,
        ite_eq_left x.property.2.2.symm]
    · rintro _ ⟨z, rfl⟩
      rw [S.dec.proj_eq_sum a, LinearMap.sum_apply]
      refine sum_mem fun j hj => ?_
      rw [LinearMap.sum_apply]
      refine sum_mem fun β hβ => ?_
      simp only [mem_range] at hj hβ
      split_ifs with h
      · exact Submodule.mem_iSup_of_mem (p := fun x : {x : ℕ × ℕ // x.1 ≤ n ∧ x.2 ≤ n - x.1 ∧
          (x.1 : ℤ) + 2 * x.2 = a} => LinearMap.range (p x.val.1 x.val.2))
          ⟨(j, β), by omega, by omega, h.symm⟩ ⟨z, rfl⟩
      · exact Submodule.zero_mem _

/-- **Pages 9, 12–13: the pseudo-inverse.** Under the Lefschetz condition there are projectors
`p_{j,β}` onto the `L^β P^j` attached to the primitive decomposition, and a unique `Λ` of degree
`-2` with `LΛ = 1 - ∑ p_{j,0}` and `ΛL = 1 - ∑ p_{j,n-j}`; it satisfies the formulas listed. -/
@[montpellier "16, 9, 12–13"]
theorem pseudo_inverse (G : Graduation π n) (hL : Homogene π 2 L)
    (h : ConditionLefschetz π n L) :
    ∃ p : ℕ → ℕ → Module.End R M, DecompositionPrimitive π n L p ∧
      (∀ j ≤ n, ∀ β ≤ n - j, LinearMap.range (p j β) = (primitif π n L j).map (L ^ β)) ∧
      (∃! Λ, Homogene π (-2) Λ ∧ L * Λ = 1 - ∑ j ∈ range (n + 1), p j 0 ∧
        Λ * L = 1 - ∑ j ∈ range (n + 1), p j (n - j)) ∧
      ∀ Λ, Homogene π (-2) Λ → L * Λ = 1 - ∑ j ∈ range (n + 1), p j 0 →
        Λ * L = 1 - ∑ j ∈ range (n + 1), p j (n - j) →
        (∀ j ≤ n, ∀ x ∈ primitif π n L j, Λ x = 0 ∧
          ∀ β, β + 1 ≤ n - j → Λ ((L ^ (β + 1)) x) = (L ^ β) x) ∧
        Λ * L * Λ = Λ ∧ L * Λ * L = L ∧
        L * Λ - Λ * L = ∑ j ∈ range (n + 1), p j (n - j) - ∑ j ∈ range (n + 1), p j 0 ∧
        ∀ i ≤ n, Λ ^ (n - i) * L ^ (n - i) * π i = π i ∧
          L ^ (n - i) * Λ ^ (n - i) * π (2 * n - i) = π (2 * n - i) := by
  obtain ⟨Λ, p, S⟩ := h.exists_systeme G hL
  refine ⟨p, S.dec, fun j hj β hβ => S.range_p hj hβ, ⟨Λ, ⟨S.degΛ, S.L_mul, S.Λ_mul⟩, ?_⟩, ?_⟩
  · rintro Λ' ⟨h1, h2, h3⟩
    exact (Systeme.unique (⟨G, hL, h1, S.dec, h2, h3⟩ : Systeme π n L Λ' p) S).1
  · intro Λ' h1 h2 h3
    have S' : Systeme π n L Λ' p := ⟨G, hL, h1, S.dec, h2, h3⟩
    exact ⟨fun j hj x hx => ⟨S'.Λ_apply_primitif hj hx, fun β hβ => S'.Λ_apply_pow hj hβ hx⟩,
      S'.Λ_L_Λ, S'.L_Λ_L, S'.commutator, fun i hi => S'.powers hi⟩

/-- **Page 9, the Théorème.** For a subring `ℰ ⊂ End(M)` and `L ∈ ℰ` of degree `2`, the following
are equivalent: the Lefschetz condition holds, the `πₐ` are in `ℰ` and the inverses of the
`L^{n-i}` are induced by elements of `ℰ` of degree `-(2n - 2i)`; the `wᵢ` of `(6.3)` exist in
`ℰ`; the Lefschetz condition holds and the pseudo-inverse is in `ℰ`. The projectors `p_{j,β}`
are then in `ℰ`. -/
@[montpellier "16, 9"]
theorem theoreme_lefschetz (ℰ : Subring (Module.End R M)) (G : Graduation π n) (hLE : L ∈ ℰ)
    (hL : Homogene π 2 L) :
    [ConditionLefschetz π n L ∧ (∀ a, π a ∈ ℰ) ∧ ∀ i ≤ n, Condition62 ℰ π n L i,
      ∀ i ≤ n, ∃ w ∈ ℰ, Homogene π (-(2 * ((n : ℤ) - i))) w ∧ (w * L ^ (n - i) - 1) * π i = 0 ∧
        (L ^ (n - i) * w - 1) * π (2 * n - i) = 0,
      ConditionLefschetz π n L ∧ ∀ Λ p, Systeme π n L Λ p → Λ ∈ ℰ].TFAE ∧
    (ConditionLefschetz π n L → (∀ Λ p, Systeme π n L Λ p → Λ ∈ ℰ) →
      ∀ Λ p, Systeme π n L Λ p → ∀ j ≤ n, ∀ β ≤ n - j, p j β ∈ ℰ) := by
  have h63 : ∀ {i : ℕ} {w : Module.End R M},
      ((w * L ^ (n - i) - 1) * π i = 0 ∧ (L ^ (n - i) * w - 1) * π (2 * n - i) = 0) ↔
      (w * L ^ (n - i) * π i = π i ∧ L ^ (n - i) * w * π (2 * n - i) = π (2 * n - i)) := by
    intro i w; rw [sub_mul, sub_mul, one_mul, one_mul, sub_eq_zero, sub_eq_zero]
  simp only [h63]
  constructor
  · tfae_have 1 → 2 := fun h i hi =>
      (lefschetz_module_iff ℰ G hL hi).1 ⟨h.1 i hi, h.2.2 i hi⟩
    tfae_have 2 → 1 := fun h => by
      have h' := fun i (hi : i ≤ n) => (lefschetz_module_iff ℰ G hL hi).2 (h i hi)
      choose! w hwE hw h1 h2 using h
      exact ⟨fun i hi => (h' i hi).1, projecteurs_mem_lefschetz ℰ G hLE hL w hwE hw h1 h2,
        fun i hi => (h' i hi).2⟩
    tfae_have 2 → 3 := fun h => by
      have h' := fun i (hi : i ≤ n) => ((lefschetz_module_iff ℰ G hL hi).2 (h i hi)).1
      choose! w hwE hw h1 h2 using h
      refine ⟨h', fun Λ p S => ?_⟩
      have hp := S.dec.projecteurs_primitifs_mem ℰ G hLE hL hwE hw h1 h2
      rw [S.Λ_eq_sum]
      refine sum_mem fun j hj => sum_mem fun β hβ => ?_
      simp only [mem_range] at hj hβ
      rw [S.Λ_p_eq ⟨G, hL, hw, h1, h2⟩ (by omega) (by omega)]
      exact ℰ.mul_mem (ℰ.mul_mem (ℰ.mul_mem (ℰ.pow_mem hLE _) (hwE j (by omega)))
        (ℰ.pow_mem hLE _)) (hp j (by omega) _ (by omega))
    tfae_have 3 → 2 := fun h i hi => by
      obtain ⟨Λ, p, S⟩ := h.1.exists_systeme G hL
      exact ⟨_, ℰ.pow_mem (h.2 Λ p S) _, S.lefschetz.hw i hi, S.powers hi⟩
    tfae_finish
  · intro _ h Λ p S j hj β hβ
    have hΛ := h Λ p S
    rw [S.p_eq_word hj hβ]
    exact ℰ.mul_mem (ℰ.mul_mem (ℰ.mul_mem (ℰ.mul_mem (ℰ.mul_mem (ℰ.pow_mem hLE _)
      (ℰ.pow_mem hΛ _)) (ℰ.sub_mem ℰ.one_mem (ℰ.mul_mem hΛ hLE))) (ℰ.pow_mem hLE _))
      (ℰ.sub_mem ℰ.one_mem (ℰ.mul_mem hLE hΛ))) (ℰ.pow_mem hΛ _)

section Adjoint

variable {B : LinearMap.BilinForm R M}

/-- The blocks `L^β P^j` and `L^γ P^k` are orthogonal unless `k = j` and `γ = n - j - β`. -/
theorem Systeme.blocs_orthogonaux (S : Systeme π n L Λ p)
    (hB : ∀ a c : ℤ, a + c ≠ 2 * n → ∀ x y, B (π a x) (π c y) = 0)
    (hLB : ∀ x y, B (L x) y = B x (L y)) {j β k γ : ℕ} (hj : j ≤ n) (hβ : β ≤ n - j) (hk : k ≤ n)
    (hγ : γ ≤ n - k) (hne : ¬ (k = j ∧ γ = n - j - β)) (x y : M) :
    B (p j β x) (p k γ y) = 0 := by
  have hpow : ∀ m x y, B ((L ^ m) x) y = B x ((L ^ m) y) := fun m => by
    induction m with
    | zero => intro x y; rfl
    | succ m ih =>
      intro x y
      rw [pow_succ, mul_apply_eq_comp, ih, hLB, ← mul_apply_eq_comp, ← pow_succ', pow_succ]
  have hadd : ∀ a b z, (L ^ a) ((L ^ b) z) = (L ^ (a + b)) z := fun a b z => by
    rw [pow_add]; rfl
  have hdeg : ∀ {j β : ℕ}, j ≤ n → β ≤ n - j → ∀ x, π ((j : ℤ) + 2 * β) (p j β x) = p j β x :=
    fun hj hβ x => by rw [← mul_apply_eq_comp, S.dec.left _ hj _ hβ, ite_eq_left rfl]
  by_cases hd : (j : ℤ) + 2 * β + (k + 2 * γ) = 2 * n
  · have e : ∀ {j β : ℕ}, j ≤ n → β ≤ n - j → ∀ x, p j β x = (L ^ β) (p j 0 ((Λ ^ β) x)) :=
      fun hj hβ x => by rw [S.p_eq_conj hj hβ]; rfl
    have z : ∀ {j m : ℕ}, j ≤ n → n - j < m → ∀ x, (L ^ m) (p j 0 x) = 0 := fun hj hm x => by
      rw [← mul_apply_eq_comp, S.dec.pow_mul_eq_zero hj (by omega) (by omega),
        LinearMap.zero_apply]
    rcases lt_trichotomy j k with h | h | h
    · rw [e hj hβ, e hk hγ, hpow, hadd, z hk (by omega), map_zero]
    · exact absurd ⟨h.symm, by omega⟩ hne
    · rw [e hj hβ, e hk hγ, ← hpow, hadd, z hj (by omega), map_zero,
        LinearMap.zero_apply]
  · rw [← hdeg hj hβ, ← hdeg hk hγ, hB _ _ hd]

/-- If `L` is self-adjoint for a bilinear form pairing `Mᵃ` with `M^{2n-a}` only, the adjoint of
`p_{j,β}` is `p_{j,n-j-β}` and `Λ` is self-adjoint. -/
theorem Systeme.adjoint (S : Systeme π n L Λ p)
    (hB : ∀ a c : ℤ, a + c ≠ 2 * n → ∀ x y, B (π a x) (π c y) = 0)
    (hLB : ∀ x y, B (L x) y = B x (L y)) :
    (∀ j ≤ n, ∀ β ≤ n - j, ∀ x y, B (p j β x) y = B x (p j (n - j - β) y)) ∧
      ∀ x y, B (Λ x) y = B x (Λ y) := by
  have hsum : ∀ y : M, y = ∑ k ∈ range (n + 1), ∑ γ ∈ range (n - k + 1), p k γ y := fun y => by
    have := LinearMap.congr_fun S.dec.sum y
    simpa only [LinearMap.sum_apply, one_apply_eq_self] using this.symm
  have hp : ∀ j ≤ n, ∀ β ≤ n - j, ∀ x y, B (p j β x) y = B x (p j (n - j - β) y) := by
    intro j hj β hβ x y
    have h1 : B (p j β x) y = B (p j β x) (p j (n - j - β) y) := by
      conv_lhs => rw [hsum y]
      simp only [map_sum]
      rw [sum_eq_single j, sum_eq_single (n - j - β)]
      · intro γ hγ hne
        simp only [mem_range] at hγ
        exact S.blocs_orthogonaux hB hLB hj hβ hj (by omega) (fun h => hne h.2) x y
      · intro h; simp only [mem_range] at h; omega
      · intro k hk hne
        refine sum_eq_zero fun γ hγ => ?_
        simp only [mem_range] at hk hγ
        exact S.blocs_orthogonaux hB hLB hj hβ (by omega) (by omega) (fun h => hne h.1) x y
      · intro h; simp only [mem_range] at h; omega
    have h2 : B x (p j (n - j - β) y) = B (p j β x) (p j (n - j - β) y) := by
      conv_lhs => rw [hsum x]
      simp only [map_sum, LinearMap.sum_apply]
      rw [sum_eq_single j, sum_eq_single β]
      · intro γ hγ hne
        simp only [mem_range] at hγ
        exact S.blocs_orthogonaux hB hLB hj (by omega) hj (by omega) (fun h => hne (by omega)) x y
      · intro h; simp only [mem_range] at h; omega
      · intro k hk hne
        refine sum_eq_zero fun γ hγ => ?_
        simp only [mem_range] at hk hγ
        exact S.blocs_orthogonaux hB hLB (by omega) (by omega) hj (by omega)
          (fun h => hne h.1.symm) x y
      · intro h; simp only [mem_range] at h; omega
    rw [h1, h2]
  refine ⟨hp, fun x y => ?_⟩
  have hb : ∀ x y, B ((1 - L * Λ) x) y = B x ((1 - Λ * L) y) := fun x y => by
    rw [S.L_mul, S.Λ_mul, sub_sub_cancel, sub_sub_cancel]
    simp only [LinearMap.sum_apply, map_sum]
    refine sum_congr rfl fun j hj => ?_
    simp only [mem_range] at hj
    rw [hp j (by omega) 0 (by omega), Nat.sub_zero]
  have z1 : (1 - Λ * L) * Λ = 0 := by rw [sub_mul, one_mul, S.Λ_L_Λ, sub_self]
  have h1 : B ((1 - L * Λ) x) (Λ y) = 0 := by
    rw [hb, ← mul_apply_eq_comp, z1, LinearMap.zero_apply, map_zero]
  have hb' : ∀ x y, B ((1 - Λ * L) x) y = B x ((1 - L * Λ) y) := fun x y => by
    rw [S.L_mul, S.Λ_mul, sub_sub_cancel, sub_sub_cancel]
    simp only [LinearMap.sum_apply, map_sum]
    refine sum_congr rfl fun j hj => ?_
    simp only [mem_range] at hj
    rw [hp j (by omega) (n - j) (by omega), Nat.sub_self]
  have h2 : B (Λ x) ((1 - L * Λ) y) = 0 := by
    rw [← hb', ← mul_apply_eq_comp, z1, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  rw [LinearMap.sub_apply, map_sub, LinearMap.sub_apply, sub_eq_zero] at h1
  rw [LinearMap.sub_apply, map_sub, sub_eq_zero] at h2
  calc B (Λ x) y = B (Λ x) (L (Λ y)) := h2
    _ = B (L (Λ x)) (Λ y) := (hLB _ _).symm
    _ = B x (Λ y) := h1.symm

end Adjoint

end Modules

end Grothendieck.Folder16.Lefschetz
