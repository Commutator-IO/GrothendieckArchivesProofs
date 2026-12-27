/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 10, pages 3–30: the linear algebra of polarisations

Pages 3–16 axiomatise polarisations of a graded ⊗-category through « Weil forms »: a
non-degenerate symmetric or alternating `φ : M ⊗ M → L` gives an anti-involution `u ↦ u*` of
`End(M)`, and `φ` is a Weil form when `Tr(u* u) > 0` for `u ≠ 0`; two forms are compatible when
`φ ⊕ ψ` is a Weil form. Pages 18–30 (« notes anciennes ») redo this with the adjoint `u^φ` and
cones of positive forms.

We take the linear-algebra core, with `M = ℝⁿ` and `End(M)` the full matrix algebra: a form is an
invertible matrix `F` with `Fᵀ = ε F`, `ε = ±1` (`φ(x, y) = xᵀ F y`), and the adjoint is
`u* = F⁻¹ uᵀ F`, so that `φ(u x, y) = φ(x, u* y)`. For two forms `F` on `M` and `G` on `N` and
`c : M → N`, the cross adjoint is `F⁻¹ cᵀ G : N → M`. The category (subobjects, twists, ⊗,
duality, generators) is not modelled: in a ⊗-category `End(M)` is a `*`-stable subalgebra, and
the statements below hold for it a fortiori whenever they are about all `u`.

## Main results

* `adj_adj`, `adj_mul`, `adj_add`, `adj_one` (p. 3, §1; p. 22): `u ↦ u*` is an additive involutive
  anti-automorphism, for `Fᵀ = ε F`.
* `transpose_form_eq` (p. 3, §1): under `Hom(M ⊗ M, L) ≃ End(M)`, `ψ = φ(·, a ·)`, the transpose
  of `ψ` corresponds to `ε a*`.
* `adj_mul_form` (p. 22): for `ψ = φ a` (`a* = a`), `u^ψ = a⁻¹ u^φ a`; `adj_smul_form` (p. 23): `λφ`
  has the same involution as `φ`, so the form is finer than the involution.
* `trace_sum_form` and `isWeil_sum_iff` (p. 3, §3): `φ ⊕ ψ` is a Weil form iff `φ` and `ψ` are and
  `Tr(c† c) > 0` for every non-zero `c : M → N` and every non-zero `c : N → M`.
* `cross_cross`, `crossPos_comm`, `isWeil_sum_iff_same_parity` (p. 3, §3): when `φ` and `ψ` are
  both `ε`-symmetric, as on the page, `(c†)† = c`, so the two halves are equivalent and `φ ⊕ ψ`
  is a Weil form iff `φ`, `ψ` are and `Tr(c† c) > 0` for `c : M → N` only, as the page states.
* `not_compatible_neg` (p. 4, §4): `x²` and `-x²` on `ℝ` are Weil forms and not compatible — the
  ingredient of the non-transitivity of compatibility, together with two objects without maps
  between them (not modelled).
* `compatible_self_iff` (pp. 4–5, §5): `ψ = φ(·, α ·)` on the same `M` is compatible with `φ` iff
  `Tr(u* α u) > 0` for `u ≠ 0`.
* `trace_mul_nonneg_of_posSemidef`, `posSemidef_of_trace_mul_nonneg` (p. 25): for
  `A = M_n(ℝ)` with the transpose, the cone `A⁺` of the `uᵀ u` (positive semidefinite matrices)
  satisfies `Tr(v w) ≥ 0` and is its own polar among symmetric matrices.

## Not formalised

Everything that needs the graded ⊗-category: prepolarisations and polarisations, their
maximality, stability under `⊗`, duality and twists, the reduction to generators, the passage to
`ℝ` and `ℂ`, Hodge-type elements `C` and real algebraic groups (pp. 5–16); semisimplicity of
`End(M)` for a Weil form (p. 3, §2) for a `*`-stable subalgebra; cones of positive forms beyond
the matrix case (pp. 24–30).

## References

* A. Grothendieck, cote 10, pp. 3–5, 22–25; modernised reading `transcripts/10/10.modern.tex`
* P. Deligne, J. Milne, *Tannakian categories*, LNM 900, 1982, §4 (polarisations, Weil forms),
  §5 (the graded setting); section titles checked on the table of contents of the 2022 revision
  only.
-/

@[expose] public section

namespace Grothendieck.Folder10.Polarisations

open Matrix

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The adjoint `u* = F⁻¹ uᵀ F` of `u` for the form `φ(x, y) = xᵀ F y`. -/
noncomputable def adj (F u : Matrix n n ℝ) : Matrix n n ℝ := F⁻¹ * uᵀ * F

/-- The cross adjoint `c† = F⁻¹ cᵀ G : N → M` of `c : M → N`, for forms `F` on `M`, `G` on `N`. -/
noncomputable def cross (F : Matrix n n ℝ) (G : Matrix m m ℝ) (c : Matrix m n ℝ) :
    Matrix n m ℝ :=
  F⁻¹ * cᵀ * G

/-- `φ` is a Weil form: `Tr(u* u) > 0` for `u ≠ 0`. -/
def IsWeil (F : Matrix n n ℝ) : Prop := ∀ u : Matrix n n ℝ, u ≠ 0 → 0 < (adj F u * u).trace

/-- `Tr(c† c) > 0` for every non-zero `c : M → N` (one half of compatibility). -/
def CrossPos (F : Matrix n n ℝ) (G : Matrix m m ℝ) : Prop :=
  ∀ c : Matrix m n ℝ, c ≠ 0 → 0 < (cross F G c * c).trace

lemma adj_def (F u : Matrix n n ℝ) : adj F u = F⁻¹ * uᵀ * F := rfl

/-- Page 3, §1 (and p. 22): `u ↦ u*` is involutive when `Fᵀ = ε F`, `ε = ±1`. -/
@[montpellier "10, 3"]
theorem adj_adj {F : Matrix n n ℝ} (hF : IsUnit F.det) {ε : ℝ} (hε : ε * ε = 1)
    (hsym : Fᵀ = ε • F) (u : Matrix n n ℝ) : adj F (adj F u) = u := by
  have hFi : F⁻¹ * F = 1 := nonsing_inv_mul F hF
  have hinvT : (F⁻¹)ᵀ = ε • F⁻¹ := by
    rw [transpose_nonsing_inv, hsym]
    apply inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hε, one_smul, hFi]
  simp only [adj_def, transpose_mul, transpose_transpose, hsym, hinvT, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, hε, one_smul, Matrix.mul_assoc]
  rw [hFi, Matrix.mul_one, ← Matrix.mul_assoc, hFi, Matrix.one_mul]

/-- Page 22: `u ↦ u*` is anti-multiplicative. -/
theorem adj_mul {F : Matrix n n ℝ} (hF : IsUnit F.det) (u v : Matrix n n ℝ) :
    adj F (u * v) = adj F v * adj F u := by
  have hFi' : F * F⁻¹ = 1 := mul_nonsing_inv F hF
  simp only [adj_def, transpose_mul, mul_assoc]
  rw [← mul_assoc F F⁻¹, hFi', one_mul]

/-- Page 22: `u ↦ u*` is additive. -/
theorem adj_add (F u v : Matrix n n ℝ) : adj F (u + v) = adj F u + adj F v := by
  simp [adj_def, mul_add, add_mul]

/-- `1* = 1`. -/
theorem adj_one {F : Matrix n n ℝ} (hF : IsUnit F.det) : adj F 1 = 1 := by
  simp [adj_def, nonsing_inv_mul F hF]

/-- Page 3, §1: under `Hom(M ⊗ M, L) ≃ End(M)`, `ψ(x, y) = φ(x, a y)` (matrix `F a`), the
transpose `ψᵀ` corresponds to `ε a*`. -/
@[montpellier "10, 3"]
theorem transpose_form_eq {F : Matrix n n ℝ} (hF : IsUnit F.det) {ε : ℝ} (hsym : Fᵀ = ε • F)
    (a : Matrix n n ℝ) : (F * a)ᵀ = F * (ε • adj F a) := by
  rw [adj_def, transpose_mul, hsym, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, mul_nonsing_inv F hF, Matrix.one_mul]

/-- Page 22: for `ψ = φ a`, `u^ψ = a⁻¹ u^φ a`: the involution is determined modulo inner
automorphisms. -/
@[montpellier "10, 22"]
theorem adj_mul_form (F a u : Matrix n n ℝ) : adj (F * a) u = a⁻¹ * adj F u * a := by
  rw [adj_def, adj_def, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]

/-- Page 23: `λφ` (`λ ≠ 0`) has the same involution as `φ`: the form is finer than the
involution. -/
@[montpellier "10, 23"]
theorem adj_smul_form {F : Matrix n n ℝ} (hF : IsUnit F.det) {c : ℝ} (hc : c ≠ 0)
    (u : Matrix n n ℝ) : adj (c • F) u = adj F u := by
  have hinv : (c • F)⁻¹ = c⁻¹ • F⁻¹ := by
    apply inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      nonsing_inv_mul F hF]
  rw [adj_def, adj_def, hinv, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

section Sum

/-- The form `φ ⊕ ψ` on `M ⊕ N`. -/
def sumForm (F : Matrix n n ℝ) (G : Matrix m m ℝ) : Matrix (n ⊕ m) (n ⊕ m) ℝ :=
  fromBlocks F 0 0 G

lemma sumForm_inv {F : Matrix n n ℝ} {G : Matrix m m ℝ} (hF : IsUnit F.det)
    (hG : IsUnit G.det) : (sumForm F G)⁻¹ = fromBlocks F⁻¹ 0 0 G⁻¹ := by
  apply inv_eq_left_inv
  rw [sumForm, fromBlocks_multiply]
  simp [nonsing_inv_mul F hF, nonsing_inv_mul G hG, fromBlocks_one]

/-- Page 3, §3: for `u = (a, b; c, d)` on `M ⊕ N`, `Tr(u* u)` for `φ ⊕ ψ` is the sum
`Tr(a* a) + Tr(c† c) + Tr(b† b) + Tr(d* d)`. -/
theorem trace_sum_form {F : Matrix n n ℝ} {G : Matrix m m ℝ} (hF : IsUnit F.det)
    (hG : IsUnit G.det) (a : Matrix n n ℝ) (b : Matrix n m ℝ) (c : Matrix m n ℝ)
    (d : Matrix m m ℝ) :
    (adj (sumForm F G) (fromBlocks a b c d) * fromBlocks a b c d).trace =
      (adj F a * a).trace + (cross F G c * c).trace + (cross G F b * b).trace +
        (adj G d * d).trace := by
  rw [adj_def, sumForm_inv hF hG, sumForm, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_multiply, trace_fromBlocks]
  simp only [adj_def, cross, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, trace_add,
    Matrix.mul_assoc]
  ring

/-- Page 3, §3: `φ ⊕ ψ` is a Weil form iff `φ` and `ψ` are Weil forms and `Tr(c† c) > 0` for all
non-zero `c : M → N` and `c : N → M` (« compatibles »). -/
@[montpellier "10, 3"]
theorem isWeil_sum_iff {F : Matrix n n ℝ} {G : Matrix m m ℝ} (hF : IsUnit F.det)
    (hG : IsUnit G.det) :
    IsWeil (sumForm F G) ↔ IsWeil F ∧ IsWeil G ∧ CrossPos F G ∧ CrossPos G F := by
  constructor
  · intro h
    refine ⟨fun a ha => ?_, fun d hd => ?_, fun c hc => ?_, fun b hb => ?_⟩
    · have := h (fromBlocks a 0 0 0) fun h0 => ha (by
        rw [← toBlocks_fromBlocks₁₁ a (0 : Matrix n m ℝ) (0 : Matrix m n ℝ)
          (0 : Matrix m m ℝ), h0]; rfl)
      simpa [trace_sum_form hF hG] using this
    · have := h (fromBlocks 0 0 0 d) fun h0 => hd (by
        rw [← toBlocks_fromBlocks₂₂ (0 : Matrix n n ℝ) (0 : Matrix n m ℝ) (0 : Matrix m n ℝ) d,
          h0]; rfl)
      simpa [trace_sum_form hF hG] using this
    · have := h (fromBlocks 0 0 c 0) fun h0 => hc (by
        rw [← toBlocks_fromBlocks₂₁ (0 : Matrix n n ℝ) (0 : Matrix n m ℝ) c (0 : Matrix m m ℝ),
          h0]; rfl)
      simpa [trace_sum_form hF hG] using this
    · have := h (fromBlocks 0 b 0 0) fun h0 => hb (by
        rw [← toBlocks_fromBlocks₁₂ (0 : Matrix n n ℝ) b (0 : Matrix m n ℝ) (0 : Matrix m m ℝ),
          h0]; rfl)
      simpa [trace_sum_form hF hG] using this
  · rintro ⟨hWF, hWG, hFG, hGF⟩ u hu
    obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, u = fromBlocks a b c d :=
      ⟨u.toBlocks₁₁, u.toBlocks₁₂, u.toBlocks₂₁, u.toBlocks₂₂, (fromBlocks_toBlocks u).symm⟩
    rw [trace_sum_form hF hG]
    have h1 : 0 ≤ (adj F a * a).trace := by
      by_cases ha : a = 0
      · simp [ha]
      · exact (hWF a ha).le
    have h2 : 0 ≤ (cross F G c * c).trace := by
      by_cases hc : c = 0
      · simp [hc]
      · exact (hFG c hc).le
    have h3 : 0 ≤ (cross G F b * b).trace := by
      by_cases hb : b = 0
      · simp [hb]
      · exact (hGF b hb).le
    have h4 : 0 ≤ (adj G d * d).trace := by
      by_cases hd : d = 0
      · simp [hd]
      · exact (hWG d hd).le
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · by_cases hc : c = 0
        · have hd : d ≠ 0 := by
            rintro rfl; apply hu; simp [ha, hb, hc, fromBlocks_zero]
          linarith [hWG d hd]
        · linarith [hFG c hc]
      · linarith [hGF b hb]
    · linarith [hWF a ha]

/-- With `Fᵀ = ε F`, `Gᵀ = ε G` (the same `ε = ±1`), the cross adjoint is involutive:
`(c†)† = c` for `c : N → M`. -/
theorem cross_cross {F : Matrix n n ℝ} {G : Matrix m m ℝ} (hF : IsUnit F.det)
    (hG : IsUnit G.det) {ε : ℝ} (hε : ε * ε = 1) (hsF : Fᵀ = ε • F) (hsG : Gᵀ = ε • G)
    (b : Matrix n m ℝ) : cross F G (cross G F b) = b := by
  have hGi : G⁻¹ * G = 1 := nonsing_inv_mul G hG
  have hinvT : (G⁻¹)ᵀ = ε • G⁻¹ := by
    rw [transpose_nonsing_inv, hsG]
    apply inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hε, one_smul, hGi]
  simp only [cross, transpose_mul, transpose_transpose, hsF, hinvT, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul, hε, one_smul, Matrix.mul_assoc]
  rw [hGi, Matrix.mul_one, ← Matrix.mul_assoc, nonsing_inv_mul F hF, Matrix.one_mul]

/-- Page 3, §3, under the page's hypothesis that `φ` and `ψ` are both `ε`-symmetric: the two
halves of compatibility are equivalent, `Tr(c† c) > 0` for all non-zero `c : M → N` iff for all
non-zero `c : N → M` (with `c ↦ c†` and `Tr(c c†) = Tr(c† c)`). -/
theorem crossPos_comm {F : Matrix n n ℝ} {G : Matrix m m ℝ} (hF : IsUnit F.det)
    (hG : IsUnit G.det) {ε : ℝ} (hε : ε * ε = 1) (hsF : Fᵀ = ε • F) (hsG : Gᵀ = ε • G) :
    CrossPos F G → CrossPos G F := by
  intro h b hb
  have hc : cross G F b ≠ 0 := by
    intro h0
    apply hb
    rw [← cross_cross hF hG hε hsF hsG b, h0]
    simp [cross]
  have := h _ hc
  rwa [cross_cross hF hG hε hsF hsG, trace_mul_comm] at this

/-- Page 3, §3, as on the page: for `φ`, `ψ` both `ε`-symmetric, `φ ⊕ ψ` is a Weil form iff `φ`
and `ψ` are Weil forms and `Tr(u* u) > 0` for every non-zero `u : M → N`. -/
@[montpellier "10, 3"]
theorem isWeil_sum_iff_same_parity {F : Matrix n n ℝ} {G : Matrix m m ℝ} (hF : IsUnit F.det)
    (hG : IsUnit G.det) {ε : ℝ} (hε : ε * ε = 1) (hsF : Fᵀ = ε • F) (hsG : Gᵀ = ε • G) :
    IsWeil (sumForm F G) ↔ IsWeil F ∧ IsWeil G ∧ CrossPos F G := by
  rw [isWeil_sum_iff hF hG]
  exact ⟨fun ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, crossPos_comm hF hG hε hsF hsG h3⟩⟩

/-- Page 4, §4: on `M = N = ℝ`, `φ = x²` and `χ = -x²` are Weil forms and are not compatible
(`Tr(c† c) = -c² < 0`). With an object `N` that has no maps to or from `M`, any Weil form on `N`
is compatible with both, so compatibility is not transitive (not modelled here). -/
@[montpellier "10, 4"]
theorem not_compatible_neg :
    IsWeil (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧ IsWeil (-1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      ¬ CrossPos (1 : Matrix (Fin 1) (Fin 1) ℝ) (-1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have key : ∀ u : Matrix (Fin 1) (Fin 1) ℝ, u ≠ 0 → 0 < u 0 0 * u 0 0 := by
    intro u hu
    have : u 0 0 ≠ 0 := fun h => hu (by ext i j; fin_cases i; fin_cases j; exact h)
    exact mul_self_pos.mpr this
  have hm : (-1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = -1 := inv_eq_left_inv (by simp)
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun h => ?_⟩
  · have e : (adj 1 u * u).trace = u 0 0 * u 0 0 := by
      rw [trace, Fin.sum_univ_one, adj_def, inv_one, Matrix.one_mul, Matrix.mul_one, diag_apply,
        Matrix.mul_apply, Fin.sum_univ_one, transpose_apply]
    rw [e]; exact key u hu
  · have e : (adj (-1) u * u).trace = u 0 0 * u 0 0 := by
      rw [trace, Fin.sum_univ_one, adj_def, hm, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg,
        Matrix.mul_one, neg_neg, diag_apply, Matrix.mul_apply, Fin.sum_univ_one,
        transpose_apply]
    rw [e]; exact key u hu
  · have := h 1 one_ne_zero
    simp [cross, trace] at this
    linarith

end Sum

/-- Pages 4–5, §5: for `ψ = φ(·, α ·)` on the same `M` (matrix `F α`), compatibility of `ψ` with
`φ` is the condition `Tr(u* α u) > 0` for `u ≠ 0`. -/
@[montpellier "10, 4"]
theorem compatible_self_iff (F α : Matrix n n ℝ) :
    CrossPos F (F * α) ↔ ∀ u : Matrix n n ℝ, u ≠ 0 → 0 < (adj F u * α * u).trace := by
  simp only [CrossPos, cross, adj_def, Matrix.mul_assoc]

section Cone

open scoped MatrixOrder

omit [DecidableEq n] in
/-- Page 25: for `v, w` in the cone `A⁺` of `M_n(ℝ)` with the transpose (positive semidefinite
matrices), `Tr(v w) ≥ 0`. -/
@[montpellier "10, 25"]
theorem trace_mul_nonneg_of_posSemidef {v w : Matrix n n ℝ} (hv : v.PosSemidef)
    (hw : w.PosSemidef) : 0 ≤ (v * w).trace := by
  have hv0 : 0 ≤ v := nonneg_iff_posSemidef.mpr hv
  rw [StarOrderedRing.nonneg_iff] at hv0
  clear hv
  induction hv0 using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
    have := (hw.mul_mul_conjTranspose_same s).trace_nonneg
    simpa [star_eq_conjTranspose, Matrix.mul_assoc] using this
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.add_mul, trace_add]; exact add_nonneg hx hy

omit [DecidableEq n] in
/-- Page 25: `A⁺` is its own polar in the symmetric part: a symmetric `w` with `Tr(v w) ≥ 0` for
all `v ∈ A⁺` is in `A⁺`. -/
@[montpellier "10, 25"]
theorem posSemidef_of_trace_mul_nonneg {w : Matrix n n ℝ} (hw : w.IsHermitian)
    (h : ∀ v : Matrix n n ℝ, v.PosSemidef → 0 ≤ (v * w).trace) : w.PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg hw fun x => ?_
  have := h _ (posSemidef_vecMulVec_self_star x)
  rw [vecMulVec_mul, trace_vecMulVec] at this
  simpa [star_trivial, dotProduct_mulVec, dotProduct_comm] using this

end Cone

end Grothendieck.Folder10.Polarisations
