/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder16Primitive
import Grothendieck.Attr

/-!
# Folder 16, pages 32–48: the « Formulaire de `L`, `Λ` » and the letters of January 1967

Issue #235, step 2. The algebraic core of the formulary of pages 32–39 and 41 (an annotated
typescript, then manuscript) and of two remarks of the letters (pages 47–48). The geometry — a
smooth hyperplane section `φ : Y → X`, weak Lefschetz, the decomposition of `H*(Y)` — is not
formalised; where a formula of the page rests on it, it is a hypothesis, named after the page.

The model is that of `Folder16.lean`: `H*(X)` is a ring `E` (or `End(H*(X))`) graded by
idempotents `πₐ`, `L_X = L` of degree `2` with its primitive decomposition `p` (a
`DecompositionPrimitive`), and `Λ_X = Λ` of degree `-2` satisfying `(6.7)`. The page's `p^X_i`
is `p i 0` for `i ≤ n` (projection on `Pⁱ(X)`) and `p (2n-i) (i-n)` for `i ≥ n` (projection on
the top `L^{i-n}P^{2n-i}(X)` of a chain); `p^X_n = p n 0` is both.

## Main results

* A) (page 32): `bas_mul_L`, `L_mul_haut`, `haut_mul_lambda`, `lambda_mul_bas` — formulas
  `(2)`, `(2')`, `(3)`; `mem_range_L_iff`, `L_apply_eq_zero_iff`, `mem_range_lambda_iff`,
  `lambda_apply_eq_zero_iff` — formulas `(1)`, `(1')` on `H*(X)`.
* C) (page 32): `formule_cinq` (the second equality of `(5)`) and `formule_sept` (`(7)`, from
  `(5)` and `(3)`).
* Page 39: `formule_encadree_q` (`φ_*Λ_Yφ^* = q`) and `formule_encadree`
  (`Λ_Y = φ^*Λ_X²φ_*`), from the formulas of page 37 taken as hypotheses;
  `C_X_implique_C_Y` (« Donc `C(X)` implique `C(Y)` »).
* Page 41: `formule_page_41`; page 45, margin: `formule_marge_page_45`, its transpose.
* Page 48: `rationalite_car_zero` (in characteristic `0` the rationality of characteristic
  polynomials in b) is automatic when the algebraic maps come from a `ℚ`-form) and
  `inverse_algebrique_car_zero`; `classe_algebrique_of_image` (the consequence drawn from the
  Corollary).

## References

* A. Grothendieck, Folder 16, pp. 32–48 (transcription `transcripts/16/batch-02.fr.tex`,
  `batch-03.fr.tex`; reading `transcripts/16/16.modern.tex`)
-/

@[expose] public section

namespace Grothendieck.Folder16

section Formulaire

variable {E : Type*} [Ring E] {π : ℤ → E} {n : ℕ} {L : E} {p : ℕ → ℕ → E}

namespace DecompositionPrimitive

variable (D : DecompositionPrimitive π n L p)
include D

/-- **Page 32, `(2)`.** `p^X_i L_X = 0` for `i ≤ n`: the image of `L` meets no primitive part. -/
@[montpellier "16, 32"]
theorem bas_mul_L {j : ℕ} (hj : j ≤ n) : p j 0 * L = 0 := by
  calc p j 0 * L = p j 0 * L * ∑ k ∈ Finset.range (n + 1), ∑ γ ∈ Finset.range (n - k + 1),
        p k γ := by rw [D.sum, mul_one]
    _ = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun γ hγ => ?_
      rw [Finset.mem_range] at hk hγ
      rcases Nat.lt_or_ge γ (n - k) with h | h
      · rw [mul_assoc, D.comm k (by omega) γ h, ← mul_assoc,
          D.orth j hj 0 (Nat.zero_le _) k (by omega) (γ + 1) (by omega)
            (fun e => by simp only [Prod.mk.injEq] at e; omega), zero_mul]
      · have : γ = n - k := by omega
        subst this
        rw [mul_assoc, D.top k (by omega), mul_zero]

/-- **Page 32, `(2)`.** `L_X p^X_i = 0` for `i ≥ n`: `L` kills the tops of the chains. -/
@[montpellier "16, 32"]
theorem L_mul_haut {j : ℕ} (hj : j ≤ n) : L * p j (n - j) = 0 := D.top j hj

/-- `Λ` kills the primitive parts, from `(6.7)` and the degree `-2` (the computation of
`pseudo_inverse_unique_degre`). -/
@[montpellier "16, 32"]
theorem lambda_mul_bas (G : Graduation π n) {Λ : E} (hΛ : Homogene π (-2) Λ)
    (r₁ : L * Λ = 1 - ∑ j ∈ Finset.range (n + 1), p j 0)
    (r₂ : Λ * L = 1 - ∑ j ∈ Finset.range (n + 1), p j (n - j)) {j : ℕ} (hj : j ≤ n) :
    Λ * p j 0 = 0 := by
  have hLΛ : L * (Λ * p j 0) = 0 := by
    rw [← mul_assoc, r₁, sub_mul, one_mul, Finset.sum_mul,
      Finset.sum_eq_single j (fun k hk hkj => D.orth k (by simp at hk; omega) 0 (Nat.zero_le _)
        j hj 0 (Nat.zero_le _) (fun e => hkj (by simp only [Prod.mk.injEq] at e; omega)))
        (fun h => absurd (Finset.mem_range.2 (by omega)) h),
      D.idem j hj 0 (Nat.zero_le _), sub_self]
  calc Λ * p j 0 = (∑ k ∈ Finset.range (n + 1), ∑ γ ∈ Finset.range (n - k + 1), p k γ) *
        (Λ * p j 0) := by rw [D.sum, one_mul]
    _ = 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun γ hγ => ?_
      rw [Finset.mem_range] at hk hγ
      rcases Nat.lt_or_ge γ (n - k) with h | h
      · rw [← D.lambda_L_bloc r₂ (by omega) h, mul_assoc, mul_assoc, ← mul_assoc L,
          D.comm k (by omega) γ h, mul_assoc, hLΛ, mul_zero, mul_zero]
      · have hγe : γ = n - k := by omega
        subst hγe
        have e1 : p k (n - k) = p k (n - k) * π (2 * n - k) := by
          rw [D.right k (by omega) (n - k) le_rfl, ite_eq_left (by omega)]
        have e2 : Λ * p j 0 = π (j + -2) * Λ * π j * p j 0 := by
          rw [← G.mul_proj hΛ, mul_assoc, D.left j hj 0 (Nat.zero_le _), ite_eq_left (by omega)]
        rw [e1, e2]
        simp only [mul_assoc]
        rw [← mul_assoc (π (2 * (n : ℤ) - k)), G.orth _ _ (by omega), zero_mul, mul_zero]

/-- **Page 32, `(2')`.** `p^X_i Λ_X = 0` for `i ≥ n`: the image of `Λ` meets no top. -/
@[montpellier "16, 32"]
theorem haut_mul_lambda (G : Graduation π n) {Λ : E} (hΛ : Homogene π (-2) Λ)
    (r₁ : L * Λ = 1 - ∑ j ∈ Finset.range (n + 1), p j 0)
    (r₂ : Λ * L = 1 - ∑ j ∈ Finset.range (n + 1), p j (n - j)) {j : ℕ} (hj : j ≤ n) :
    p j (n - j) * Λ = 0 := by
  calc p j (n - j) * Λ = p j (n - j) * Λ *
        ∑ k ∈ Finset.range (n + 1), ∑ γ ∈ Finset.range (n - k + 1), p k γ := by
        rw [D.sum, mul_one]
    _ = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun γ hγ => ?_
      rw [Finset.mem_range] at hk hγ
      rcases Nat.eq_zero_or_pos γ with h | h
      · subst h; rw [mul_assoc, D.lambda_mul_bas G hΛ r₁ r₂ (by omega), mul_zero]
      · rw [mul_assoc, D.lambda_mul_bloc r₂ (by omega) h (by omega), ← mul_assoc,
          D.orth j hj (n - j) le_rfl k (by omega) (γ - 1) (by omega)
            (fun e => by simp only [Prod.mk.injEq] at e; omega), zero_mul]

end DecompositionPrimitive

section Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {π : ℤ → Module.End R M}
  {L Λ : Module.End R M} {p : ℕ → ℕ → Module.End R M}

/-- **Page 32, `(1)`.** `Im L_X = ⋂_{0 ≤ i ≤ n} Ker p^X_i`. -/
@[montpellier "16, 32"]
theorem mem_range_L_iff (D : DecompositionPrimitive π n L p)
    (r₁ : L * Λ = 1 - ∑ j ∈ Finset.range (n + 1), p j 0) (x : M) :
    x ∈ LinearMap.range L ↔ ∀ j ≤ n, p j 0 x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ j hj
    rw [← mul_apply_eq_comp, D.bas_mul_L hj, LinearMap.zero_apply]
  · intro h
    refine ⟨Λ x, ?_⟩
    rw [← mul_apply_eq_comp, r₁, LinearMap.sub_apply, one_apply_eq_self,
      LinearMap.sum_apply]
    rw [Finset.sum_eq_zero fun j hj => h j (by simp at hj; omega), sub_zero]

/-- **Page 32, `(1)`.** `Ker L_X = ∑_{n ≤ i ≤ 2n} Im p^X_i`: `Lx = 0` iff `x` is the sum of its
components on the tops. -/
@[montpellier "16, 32"]
theorem L_apply_eq_zero_iff (D : DecompositionPrimitive π n L p)
    (r₂ : Λ * L = 1 - ∑ j ∈ Finset.range (n + 1), p j (n - j)) (x : M) :
    L x = 0 ↔ x = ∑ j ∈ Finset.range (n + 1), p j (n - j) x := by
  constructor
  · intro h
    have := LinearMap.congr_fun r₂ x
    rw [mul_apply_eq_comp, h, map_zero, LinearMap.sub_apply, one_apply_eq_self,
      LinearMap.sum_apply] at this
    exact (sub_eq_zero.1 this.symm)
  · intro h
    rw [h, map_sum]
    exact Finset.sum_eq_zero fun j hj => by
      rw [← mul_apply_eq_comp, D.L_mul_haut (by simp at hj; omega),
        LinearMap.zero_apply]

/-- **Page 32, `(1')`.** `Im Λ_X = ⋂_{n ≤ i ≤ 2n} Ker p^X_i`. -/
@[montpellier "16, 32"]
theorem mem_range_lambda_iff (D : DecompositionPrimitive π n L p) (G : Graduation π n)
    (hΛ : Homogene π (-2) Λ) (r₁ : L * Λ = 1 - ∑ j ∈ Finset.range (n + 1), p j 0)
    (r₂ : Λ * L = 1 - ∑ j ∈ Finset.range (n + 1), p j (n - j)) (x : M) :
    x ∈ LinearMap.range Λ ↔ ∀ j ≤ n, p j (n - j) x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ j hj
    rw [← mul_apply_eq_comp, D.haut_mul_lambda G hΛ r₁ r₂ hj, LinearMap.zero_apply]
  · intro h
    refine ⟨L x, ?_⟩
    rw [← mul_apply_eq_comp, r₂, LinearMap.sub_apply, one_apply_eq_self,
      LinearMap.sum_apply]
    rw [Finset.sum_eq_zero fun j hj => h j (by simp at hj; omega), sub_zero]

/-- **Page 32, `(1')`.** `Ker Λ_X = ∑_{0 ≤ i ≤ n} Im p^X_i`. -/
@[montpellier "16, 32"]
theorem lambda_apply_eq_zero_iff (D : DecompositionPrimitive π n L p) (G : Graduation π n)
    (hΛ : Homogene π (-2) Λ) (r₁ : L * Λ = 1 - ∑ j ∈ Finset.range (n + 1), p j 0)
    (r₂ : Λ * L = 1 - ∑ j ∈ Finset.range (n + 1), p j (n - j)) (x : M) :
    Λ x = 0 ↔ x = ∑ j ∈ Finset.range (n + 1), p j 0 x := by
  constructor
  · intro h
    have := LinearMap.congr_fun r₁ x
    rw [mul_apply_eq_comp, h, map_zero, LinearMap.sub_apply, one_apply_eq_self,
      LinearMap.sum_apply] at this
    exact (sub_eq_zero.1 this.symm)
  · intro h
    rw [h, map_sum]
    exact Finset.sum_eq_zero fun j hj => by
      rw [← mul_apply_eq_comp, D.lambda_mul_bas G hΛ r₁ r₂ (by simp at hj; omega),
        LinearMap.zero_apply]

end Module

/-- The page's `∑_{0 ≤ i ≤ 2n} p^X_i`: the primitive parts and the tops, `p^X_n = p n 0` once. -/
def sommeExtremites (n : ℕ) (p : ℕ → ℕ → E) : E :=
  ∑ j ∈ Finset.range (n + 1), p j 0 + ∑ j ∈ Finset.range n, p j (n - j)

/-- **Page 32, C), `(5)`, the equality in the margin.** `id - ∑_{0 ≤ i ≤ 2n} p^X_i =
(Λ_XL_X + L_XΛ_X) - id + p^X_n`, from `(4)`. -/
@[montpellier "16, 32"]
theorem formule_cinq {Λ : E} (r₁ : L * Λ = 1 - ∑ j ∈ Finset.range (n + 1), p j 0)
    (r₂ : Λ * L = 1 - ∑ j ∈ Finset.range (n + 1), p j (n - j)) :
    1 - sommeExtremites n p = (Λ * L + L * Λ) - 1 + p n 0 := by
  rw [r₁, r₂, sommeExtremites, Finset.sum_range_succ (fun j => p j (n - j)), Nat.sub_self]
  abel

/-- **Page 32, C), `(7)`.** With `T_X = id + φ_*Λ_Yφ^*` (`(6)`) and `(5)`,
`φ_*Λ_Yφ^* = id - ∑ p^X_i`: `L_X²Λ_X + 2L_XΛ_XL_X + Λ_XL_X² = L_XT_X + T_XL_X`, « compte tenu
de `(3)` ». The first equality of `(5)` is a hypothesis here (it is proved on page 39,
`formule_encadree_q`). -/
@[montpellier "16, 32"]
theorem formule_sept (D : DecompositionPrimitive π n L p) {Λ c : E}
    (r₁ : L * Λ = 1 - ∑ j ∈ Finset.range (n + 1), p j 0)
    (r₂ : Λ * L = 1 - ∑ j ∈ Finset.range (n + 1), p j (n - j))
    (h5 : c = 1 - sommeExtremites n p) :
    L ^ 2 * Λ + 2 * (L * Λ * L) + Λ * L ^ 2 = L * (1 + c) + (1 + c) * L := by
  rw [h5, formule_cinq r₁ r₂]
  have h1 : L * p n 0 = 0 := by simpa using D.L_mul_haut (j := n) le_rfl
  have h2 : p n 0 * L = 0 := D.bas_mul_L le_rfl
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, h1, h2, pow_two, two_mul]
  noncomm_ring

section Section

variable {R HX HY : Type*} [CommRing R] [AddCommGroup HX] [Module R HX] [AddCommGroup HY]
  [Module R HY] {π : ℤ → Module.End R HX} {L Λ : Module.End R HX} {p : ℕ → ℕ → Module.End R HX}

theorem bas_mul_hauts (D : DecompositionPrimitive π n L p) :
    (∑ j ∈ Finset.range (n + 1), p j 0) * ∑ j ∈ Finset.range n, p j (n - j) = 0 := by
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Finset.mem_range] at hj hk
  exact D.orth j (by omega) 0 (Nat.zero_le _) k (by omega) (n - k) le_rfl
    (fun e => by simp only [Prod.mk.injEq] at e; omega)

/-- **Page 39, first line: `φ_*Λ_Yφ^* = q = id - ∑_{0 ≤ j ≤ 2n} p^j_X`** (the first equality of
`(5)`), from `φ_*φ^* = L_X` (page 35) and the formula of page 37
`Λ_Yφ^* = φ^*Λ_X(id - ∑_{n+1 ≤ j ≤ 2n} p^j_X)`, taken as hypotheses. -/
@[montpellier "16, 39"]
theorem formule_encadree_q (D : DecompositionPrimitive π n L p)
    (r₁ : L * Λ = 1 - ∑ j ∈ Finset.range (n + 1), p j 0)
    {φs : HX →ₗ[R] HY} {φl : HY →ₗ[R] HX} {ΛY : Module.End R HY}
    (hφ : φl ∘ₗ φs = L)
    (h37 : ΛY ∘ₗ φs = φs ∘ₗ (Λ * (1 - ∑ j ∈ Finset.range n, p j (n - j)))) :
    φl ∘ₗ ΛY ∘ₗ φs = 1 - sommeExtremites n p := by
  rw [h37, ← LinearMap.comp_assoc, hφ, ← Module.End.mul_eq_comp, ← mul_assoc, r₁,
    sommeExtremites, sub_mul, one_mul, mul_sub, mul_one, bas_mul_hauts D]
  abel

/-- **Page 39, the boxed formula `Λ_Y = φ^*Λ_X²φ_*`.** From the formula of page 37 and
`φ^*Λ_Xφ_* = id_Y - p_E`, `Λ_Yp_E = 0` (taken as hypotheses), and `(2')`: the tops kill the image
of `Λ_X`. -/
@[montpellier "16, 39"]
theorem formule_encadree (D : DecompositionPrimitive π n L p) (G : Graduation π n)
    (hΛ : Homogene π (-2) Λ) (r₁ : L * Λ = 1 - ∑ j ∈ Finset.range (n + 1), p j 0)
    (r₂ : Λ * L = 1 - ∑ j ∈ Finset.range (n + 1), p j (n - j))
    {φs : HX →ₗ[R] HY} {φl : HY →ₗ[R] HX} {ΛY pE : Module.End R HY}
    (h37 : ΛY ∘ₗ φs = φs ∘ₗ (Λ * (1 - ∑ j ∈ Finset.range n, p j (n - j))))
    (hE : φs ∘ₗ Λ ∘ₗ φl = 1 - pE) (hΛE : ΛY * pE = 0) :
    ΛY = φs ∘ₗ (Λ * Λ) ∘ₗ φl := by
  have hS : (∑ j ∈ Finset.range n, p j (n - j)) * Λ = 0 := by
    rw [Finset.sum_mul]
    exact Finset.sum_eq_zero fun j hj => D.haut_mul_lambda G hΛ r₁ r₂ (by simp at hj; omega)
  calc ΛY = ΛY * (1 - pE) := by rw [mul_sub, mul_one, hΛE, sub_zero]
    _ = ΛY ∘ₗ φs ∘ₗ Λ ∘ₗ φl := by rw [← hE, Module.End.mul_eq_comp]
    _ = φs ∘ₗ (Λ * (1 - ∑ j ∈ Finset.range n, p j (n - j)) * Λ) ∘ₗ φl := by
        rw [← LinearMap.comp_assoc, h37, Module.End.mul_eq_comp (_ * _) Λ]
        simp only [LinearMap.comp_assoc]
    _ = φs ∘ₗ (Λ * Λ) ∘ₗ φl := by rw [mul_assoc, sub_mul, one_mul, hS, sub_zero]

/-- **Page 39, « Donc `C(X)` implique `C(Y)` ».** If « algebraic » is a class of maps stable
under composition containing `φ^*`, `φ_*` and `Λ_X`, then `Λ_Y` is algebraic, by the boxed
formula (whose hypotheses are those of `formule_encadree`). -/
@[montpellier "16, 39"]
theorem C_X_implique_C_Y (D : DecompositionPrimitive π n L p) (G : Graduation π n)
    (hΛ : Homogene π (-2) Λ) (r₁ : L * Λ = 1 - ∑ j ∈ Finset.range (n + 1), p j 0)
    (r₂ : Λ * L = 1 - ∑ j ∈ Finset.range (n + 1), p j (n - j))
    {φs : HX →ₗ[R] HY} {φl : HY →ₗ[R] HX} {ΛY pE : Module.End R HY}
    (h37 : ΛY ∘ₗ φs = φs ∘ₗ (Λ * (1 - ∑ j ∈ Finset.range n, p j (n - j))))
    (hE : φs ∘ₗ Λ ∘ₗ φl = 1 - pE) (hΛE : ΛY * pE = 0)
    (AX : Set (Module.End R HX)) (AY : Set (Module.End R HY)) (AXY : Set (HX →ₗ[R] HY))
    (AYX : Set (HY →ₗ[R] HX)) (hΛX : Λ ∈ AX) (hs : φs ∈ AXY) (hl : φl ∈ AYX)
    (hXX : ∀ f ∈ AX, ∀ g ∈ AX, f * g ∈ AX)
    (hcomp : ∀ f ∈ AXY, ∀ g ∈ AX, ∀ h ∈ AYX, f ∘ₗ g ∘ₗ h ∈ AY) : ΛY ∈ AY := by
  rw [formule_encadree D G hΛ r₁ r₂ h37 hE hΛE]
  exact hcomp _ hs _ (hXX _ hΛX _ hΛX) _ hl

/-- **Page 41.** `(Λ_Xφ_*)L_Y + L_X(Λ_Xφ_*) = (φ_*Λ_Yφ^* + id_X)φ_*`, from `(4)` and the margin
of `(5)`, with three hypotheses: formula `(5)` of page 32, `φ_*Λ_Yφ^* = 1 - ∑ p^X_i` (`h5`),
`L_Xφ_* = φ_*L_Y` and `p^X_nφ_* = 0` (page 35). The page uses it to see that `Λ_Xφ_*`
is primitive for `L_{X×Y}`; that step and the equivalence `C(X) ⟺ C(Y) ∧ A⁰(X × Y)` are not
formalised. -/
@[montpellier "16, 41"]
theorem formule_page_41 (r₁ : L * Λ = 1 - ∑ j ∈ Finset.range (n + 1), p j 0)
    (r₂ : Λ * L = 1 - ∑ j ∈ Finset.range (n + 1), p j (n - j))
    {φs : HX →ₗ[R] HY} {φl : HY →ₗ[R] HX} {ΛY LY : Module.End R HY}
    (h5 : φl ∘ₗ ΛY ∘ₗ φs = 1 - sommeExtremites n p) (hL : L ∘ₗ φl = φl ∘ₗ LY)
    (hp : p n 0 ∘ₗ φl = 0) :
    (Λ ∘ₗ φl) ∘ₗ LY + L ∘ₗ (Λ ∘ₗ φl) = (φl ∘ₗ ΛY ∘ₗ φs + 1) ∘ₗ φl := by
  rw [h5, formule_cinq r₁ r₂, LinearMap.comp_assoc, ← hL, ← LinearMap.comp_assoc,
    ← LinearMap.comp_assoc, ← LinearMap.add_comp]
  rw [show (Λ * L + L * Λ - 1 + p n 0 + 1 : Module.End R HX) = (Λ * L + L * Λ) + p n 0 by abel,
    LinearMap.add_comp φl (p n 0) (Λ * L + L * Λ), hp, add_zero, LinearMap.add_comp]
  rfl

/-- **Page 45, margin N.B.** `(φ^*Λ_X)L_X + L_Y(φ^*Λ_X) = φ^*(φ_*Λ_Yφ^* + id_X)`: the transpose
of `formule_page_41`, from `(4)` and the margin of `(5)`, with formula `(5)` of page 32
(`h5`), `φ^*L_X = L_Yφ^*` and `φ^*p^X_n = 0` (`Pⁿ(X) = Ker φ^*`, page 33) as hypotheses. -/
@[montpellier "16, 45"]
theorem formule_marge_page_45 (r₁ : L * Λ = 1 - ∑ j ∈ Finset.range (n + 1), p j 0)
    (r₂ : Λ * L = 1 - ∑ j ∈ Finset.range (n + 1), p j (n - j))
    {φs : HX →ₗ[R] HY} {φl : HY →ₗ[R] HX} {ΛY LY : Module.End R HY}
    (h5 : φl ∘ₗ ΛY ∘ₗ φs = 1 - sommeExtremites n p) (hL : φs ∘ₗ L = LY ∘ₗ φs)
    (hp : φs ∘ₗ p n 0 = 0) :
    (φs ∘ₗ Λ) ∘ₗ L + LY ∘ₗ (φs ∘ₗ Λ) = φs ∘ₗ (φl ∘ₗ ΛY ∘ₗ φs + 1) := by
  rw [h5, formule_cinq r₁ r₂, ← LinearMap.comp_assoc, ← hL, LinearMap.comp_assoc,
    LinearMap.comp_assoc, ← LinearMap.comp_add]
  rw [show (Λ * L + L * Λ - 1 + p n 0 + 1 : Module.End R HX) = (Λ * L + L * Λ) + p n 0 by abel]
  simp only [LinearMap.comp_add, hp, add_zero, Module.End.mul_eq_comp]

end Section

end Formulaire

section CaracteristiqueZero

variable {K : Type*} [Field K]

/-- **Page 48, NB: « In char. 0, … the preliminary condition in b) is then automatically
satisfied ».** If `F ⊆ K` is a subfield and the algebraic endomorphisms of `V = K ⊗_F V₀` all come
from `F`-linear maps of an `F`-form `V₀` (in characteristic `0`, algebraic correspondences act on
rational Betti cohomology), their characteristic polynomials have coefficients in `F`. -/
@[montpellier "16, 48"]
theorem rationalite_car_zero (F : Subfield K) {V₀ : Type*} [AddCommGroup V₀] [Module F V₀]
    [FiniteDimensional F V₀] (𝒜 : Set (Module.End K (TensorProduct F K V₀)))
    (h𝒜 : ∀ g ∈ 𝒜, ∃ f : V₀ →ₗ[F] V₀, g = f.baseChange K) :
    ∀ g ∈ 𝒜, ∀ j, g.charpoly.coeff j ∈ F := by
  intro g hg j
  obtain ⟨f, rfl⟩ := h𝒜 g hg
  rw [LinearMap.charpoly_baseChange, Polynomial.coeff_map]
  exact (f.charpoly.coeff j).property

/-- **Page 48, NB, the conclusion.** Under the same hypothesis, *some* algebraic isomorphism
`u : H^{2n-i} → Hⁱ` makes the inverse of the isomorphism `v` induced by `L^{n-i}` algebraic
(`inverse_Lefschetz_algebrique` of page 47 with its first condition discharged). -/
@[montpellier "16, 48"]
theorem inverse_algebrique_car_zero (F : Subfield K) {V₀ W : Type*} [AddCommGroup V₀]
    [Module F V₀] [FiniteDimensional F V₀] [AddCommGroup W] [Module K W]
    (𝒜V : Subring (Module.End K (TensorProduct F K V₀)))
    (h𝒜 : ∀ g ∈ 𝒜V, ∃ f : V₀ →ₗ[F] V₀, g = f.baseChange K)
    (𝒜WV : Set (W →ₗ[K] TensorProduct F K V₀)) (𝒜VW : Set (TensorProduct F K V₀ →ₗ[K] W))
    (hsmul : ∀ c ∈ F, ∀ g ∈ 𝒜V, c • g ∈ 𝒜V)
    (hcomp₁ : ∀ g ∈ 𝒜V, ∀ h ∈ 𝒜WV, g ∘ₗ h ∈ 𝒜WV)
    (hcomp₂ : ∀ h ∈ 𝒜WV, ∀ k ∈ 𝒜VW, h ∘ₗ k ∈ 𝒜V)
    {u : W →ₗ[K] TensorProduct F K V₀} (hu : u ∈ 𝒜WV) (hub : Function.Bijective u)
    {v : TensorProduct F K V₀ →ₗ[K] W} (hv : v ∈ 𝒜VW) (hvb : Function.Bijective v) :
    ∃ v' ∈ 𝒜WV, v' ∘ₗ v = LinearMap.id ∧ v ∘ₗ v' = LinearMap.id :=
  inverse_Lefschetz_algebrique F 𝒜V 𝒜WV 𝒜VW hsmul (rationalite_car_zero F _ h𝒜) hcomp₁ hcomp₂
    hu hub hv hvb

/-- **Page 48, after the Corollary: « if `x ∈ Hⁱ(X)` is such that `u(x)` is algebraic … then so
is `x` ».** Once `u⁻¹` is algebraic (the Corollary, an instance of `inverse_Lefschetz_algebrique`
with `v := u` and `u :=` the algebraic transpose `u'`), and algebraic maps carry algebraic
classes to algebraic classes. -/
@[montpellier "16, 48"]
theorem classe_algebrique_of_image {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (𝒜WV : Set (W →ₗ[K] V)) (ZV : Set V) (ZW : Set W)
    (hZ : ∀ g ∈ 𝒜WV, ∀ y ∈ ZW, g y ∈ ZV) {u : V →ₗ[K] W} {u' : W →ₗ[K] V} (hu' : u' ∈ 𝒜WV)
    (hinv : u' ∘ₗ u = LinearMap.id) {x : V} (hx : u x ∈ ZW) : x ∈ ZV := by
  have := hZ u' hu' _ hx
  rwa [← LinearMap.comp_apply, hinv, LinearMap.id_apply] at this

end CaracteristiqueZero

end Grothendieck.Folder16
