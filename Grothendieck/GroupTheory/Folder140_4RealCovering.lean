/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder140_4Covering
import Grothendieck.Attr

/-!
# DOC
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_4RealCovering

open Folder140_4Covering
open Matrix (SpecialLinearGroup)
open Topology
open scoped MatrixGroups unitInterval

/-! ## The action of real matrices on the circle and its lifts -/

/-- The linear action of a real matrix on `ℂ ≃ ℝ²`. -/
def linR (A : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) : ℂ :=
  ⟨A 0 0 * z.re + A 0 1 * z.im, A 1 0 * z.re + A 1 1 * z.im⟩

lemma linR_one (z : ℂ) : linR 1 z = z := by simp [linR]

lemma linR_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    linR (A * B) z = linR A (linR B z) := by
  apply Complex.ext <;> simp only [linR, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma linR_smul (A : Matrix (Fin 2) (Fin 2) ℝ) (c : ℝ) (z : ℂ) :
    linR A (c * z) = c * linR A z := by
  apply Complex.ext <;>
    simp only [linR, Complex.re_ofReal_mul, Complex.im_ofReal_mul] <;> ring

lemma linR_neg (A : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) : linR A (-z) = -linR A z := by
  apply Complex.ext <;> simp only [linR, Complex.neg_re, Complex.neg_im] <;> ring

/-- On integral matrices the action is that of `Folder140_4Covering`. -/
lemma linR_map (A : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) :
    linR (A.map (fun n : ℤ => (n : ℝ))) z = lin A z := by simp [linR, lin]

lemma linR_ne_zero {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    linR A z ≠ 0 := by
  intro h
  have h2 : linR (A.adjugate * A) z = 0 := by
    rw [linR_mul, h]
    simp [linR, Complex.ext_iff]
  rw [Matrix.adjugate_mul, Matrix.det_fin_two] at h2
  rw [Matrix.det_fin_two] at hA
  apply hz
  have hr := congrArg Complex.re h2
  have hi := congrArg Complex.im h2
  simp only [linR, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.zero_re,
    Complex.zero_im, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, mul_zero,
    zero_mul, add_zero, one_ne_zero, zero_add] at hr hi
  exact Complex.ext ((mul_eq_zero.1 hr).resolve_left hA) ((mul_eq_zero.1 hi).resolve_left hA)

lemma continuous_linR (A : Matrix (Fin 2) (Fin 2) ℝ) : Continuous (linR A) := by
  have h : linR A = fun z : ℂ => ((A 0 0 * z.re + A 0 1 * z.im : ℝ) : ℂ) +
      (A 1 0 * z.re + A 1 1 * z.im : ℝ) * Complex.I := by
    ext z
    simp [linR, Complex.ext_iff]
  rw [h]
  fun_prop

/-- `f` is a lift to `ℝ` of the action of the real matrix `A` on the circle of the half-lines:
`A(exp 2iπt) ∈ ℝ₊* exp 2iπf(t)`, (10)–(12) of pages 227 and 228. -/
@[montpellier "140-4, 227, 228"]
def IsLiftR (A : Matrix (Fin 2) (Fin 2) ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ t, ∃ c : ℝ, 0 < c ∧ linR A (e t) = c * e (f t)

/-- For an integral matrix, `IsLiftR` is the `IsLift` of `Folder140_4Covering`. -/
lemma isLiftR_map (A : Matrix (Fin 2) (Fin 2) ℤ) (f : ℝ → ℝ) :
    IsLiftR (A.map (fun n : ℤ => (n : ℝ))) f ↔ IsLift A f := by
  simp only [IsLiftR, IsLift, linR_map]

lemma isLiftR_one (f : ℝ → ℝ) : IsLiftR 1 f ↔ IsLift 1 f := by
  simp only [IsLiftR, IsLift, linR_one, lin_one]

lemma IsLiftR.comp {A B : Matrix (Fin 2) (Fin 2) ℝ} {f g : ℝ → ℝ} (hA : IsLiftR A f)
    (hB : IsLiftR B g) : IsLiftR (A * B) (f ∘ g) := by
  intro t
  obtain ⟨c, hc, h⟩ := hB t
  obtain ⟨d, hd, h'⟩ := hA (g t)
  refine ⟨c * d, mul_pos hc hd, ?_⟩
  rw [linR_mul, h, linR_smul, h', Function.comp_apply]
  push_cast
  ring

lemma IsLiftR.symm {A B : Matrix (Fin 2) (Fin 2) ℝ} (hBA : B * A = 1) {f : ℝ ≃ₜ ℝ}
    (h : IsLiftR A f) : IsLiftR B f.symm := by
  intro t
  obtain ⟨c, hc, h'⟩ := h (f.symm t)
  refine ⟨c⁻¹, inv_pos.2 hc, ?_⟩
  rw [Homeomorph.apply_symm_apply] at h'
  have h2 : linR B (linR A (e (f.symm t))) = e (f.symm t) := by rw [← linR_mul, hBA, linR_one]
  rw [h', linR_smul] at h2
  rw [← h2, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one,
    one_mul]

/-- The covering `ℝ → 𝕌`, `t ↦ exp 2iπt`, of (11), page 228. -/
@[montpellier "140-4, 228"]
def cov (t : ℝ) : Circle := ⟨e t, mem_sphere_zero_iff_norm.2 (norm_e t)⟩

lemma cov_eq_exp (t : ℝ) : cov t = Circle.exp (2 * Real.pi * t) := by
  apply Circle.ext
  rw [Circle.coe_exp]
  change e t = _
  rw [e]
  push_cast
  rfl

/-- (11) of page 228 is a covering. -/
@[montpellier "140-4, 228"]
theorem isCoveringMap_cov : IsCoveringMap cov := by
  have h : cov = Circle.exp ∘ Homeomorph.mulLeft₀ (2 * Real.pi) Real.two_pi_pos.ne' := by
    ext t
    rw [cov_eq_exp]
    rfl
  rw [h]
  exact Circle.isCoveringMap_exp.comp_homeomorph _

lemma continuous_cov : Continuous cov := isCoveringMap_cov.continuous

/-- The unit vector `z/|z|`. -/
def unitOf (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / ‖z‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)])⟩

lemma coe_unitOf (z : ℂ) (hz : z ≠ 0) : (unitOf z hz : ℂ) = z / ‖z‖ := rfl

lemma cov_eq_unitOf_iff {z : ℂ} (hz : z ≠ 0) (s : ℝ) :
    cov s = unitOf z hz ↔ ∃ c : ℝ, 0 < c ∧ z = c * e s := by
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)
  constructor
  · intro h
    have h2 : e s = z / ‖z‖ := congrArg (fun w : Circle => (w : ℂ)) h
    exact ⟨‖z‖, norm_pos_iff.2 hz, by rw [h2, mul_div_cancel₀ _ hn]⟩
  · rintro ⟨c, hc, h⟩
    apply Circle.ext
    have h2 : ‖z‖ = c := by
      rw [h, norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg hc.le]
    rw [coe_unitOf, h2]
    change e s = _
    rw [h, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hc.ne')]

lemma isLiftR_iff {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) (f : ℝ → ℝ) :
    IsLiftR A f ↔ ∀ t, cov (f t) = unitOf (linR A (e t)) (linR_ne_zero hA (e_ne_zero t)) :=
  forall_congr' fun _ => (cov_eq_unitOf_iff _ _).symm

lemma continuous_unitOf {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f)
    (h : ∀ x, f x ≠ 0) : Continuous fun x => unitOf (f x) (h x) := by
  refine continuous_induced_rng.2 ?_
  change Continuous fun x => f x / (‖f x‖ : ℂ)
  exact hf.div (Complex.continuous_ofReal.comp hf.norm)
    fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h x))

/-- The action of an invertible matrix lifts to a continuous map with a prescribed value. -/
lemma exists_lift {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) {t₀ s : ℝ}
    (hs : ∃ c : ℝ, 0 < c ∧ linR A (e t₀) = c * e s) :
    ∃ f : ℝ → ℝ, Continuous f ∧ f t₀ = s ∧ IsLiftR A f := by
  obtain ⟨F, ⟨h0, h1⟩, -⟩ := isCoveringMap_cov.existsUnique_continuousMap_lifts
    ⟨fun t => unitOf (linR A (e t)) (linR_ne_zero hA (e_ne_zero t)),
      continuous_unitOf ((continuous_linR A).comp continuous_e) _⟩ t₀ s
    ((cov_eq_unitOf_iff (linR_ne_zero hA (e_ne_zero t₀)) s).2 hs)
  exact ⟨F, F.continuous, h0, (isLiftR_iff hA F).2 (congrFun h1)⟩

/-- « Un relèvement revient au choix de `t` » with (12), page 228: existence of the lift. -/
lemma exists_homeo_lift {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) {t₀ s : ℝ}
    (hs : ∃ c : ℝ, 0 < c ∧ linR A (e t₀) = c * e s) :
    ∃ f : ℝ ≃ₜ ℝ, f t₀ = s ∧ IsLiftR A f := by
  have hAB : A * A⁻¹ = 1 := A.mul_nonsing_inv (isUnit_iff_ne_zero.2 hA)
  have hBA : A⁻¹ * A = 1 := A.nonsing_inv_mul (isUnit_iff_ne_zero.2 hA)
  have hB : (A⁻¹).det ≠ 0 := by
    intro h
    have := congrArg Matrix.det hBA
    rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  obtain ⟨f, hf, hf0, hfl⟩ := exists_lift hA hs
  have hs' : ∃ c : ℝ, 0 < c ∧ linR A⁻¹ (e s) = c * e t₀ := by
    obtain ⟨c, hc, h⟩ := hs
    refine ⟨c⁻¹, inv_pos.2 hc, ?_⟩
    have h2 : linR A⁻¹ (linR A (e t₀)) = e t₀ := by rw [← linR_mul, hBA, linR_one]
    rw [h, linR_smul] at h2
    rw [← h2, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne', Complex.ofReal_one,
      one_mul]
  obtain ⟨g, hg, hg0, hgl⟩ := exists_lift hB hs'
  have key : ∀ {F G : ℝ → ℝ} {C D : Matrix (Fin 2) (Fin 2) ℝ} {a : ℝ}, Continuous F →
      Continuous G → C * D = 1 → IsLiftR C F → IsLiftR D G → F (G a) = a → ∀ t, F (G t) = t := by
    intro F G C D a hF hG hCD h1 h2 ha t
    have h3 := h1.comp h2
    rw [hCD, isLiftR_one] at h3
    obtain ⟨n, hn⟩ := lift_one (hF.comp hG) h3
    simp only [Function.comp_apply] at hn
    have h4 := hn a
    rw [ha] at h4
    rw [hn t]
    linarith
  exact ⟨⟨⟨f, g, key hg hf hBA hgl hfl (by rw [hf0, hg0]), key hf hg hAB hfl hgl
    (by rw [hg0, hf0])⟩, hf, hg⟩, hf0, hfl⟩

/-- Two lifts of the same action with a common value are equal. -/
lemma lift_unique {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.det ≠ 0) {f g : ℝ ≃ₜ ℝ}
    (hf : IsLiftR A f) (hg : IsLiftR A g) {t₀ : ℝ} (h : f t₀ = g t₀) : f = g := by
  have hBA : A⁻¹ * A = 1 := A.nonsing_inv_mul (isUnit_iff_ne_zero.2 hA)
  have h1 := (hg.symm hBA).comp hf
  rw [hBA, isLiftR_one] at h1
  obtain ⟨n, hn⟩ := lift_one (g.symm.continuous.comp f.continuous) h1
  simp only [Function.comp_apply] at hn
  have h2 := hn t₀
  rw [h, g.symm_apply_apply] at h2
  ext t
  rw [← g.symm_apply_eq, hn t]
  linarith

/-! ## `SL(2, ℝ)` and the circle -/

/-- The matrix `(z, iz)·(eˡ, x; 0, e⁻ˡ)`, a rotation followed by an upper triangular matrix. -/
def iwM (z : Circle) (l x : ℝ) : SL(2, ℝ) :=
  ⟨!![(z : ℂ).re * Real.exp l, (z : ℂ).re * x - (z : ℂ).im * Real.exp (-l);
      (z : ℂ).im * Real.exp l, (z : ℂ).im * x + (z : ℂ).re * Real.exp (-l)], by
    have h : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    have h2 : Real.exp l * Real.exp (-l) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [Matrix.det_fin_two_of]
    linear_combination Real.exp l * Real.exp (-l) * h + h2⟩

lemma det_ne (M : SL(2, ℝ)) : (M : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
  rw [M.det_coe]
  exact one_ne_zero

/-- The image `u(1)` of `1`, that is the first column. -/
def col (M : SL(2, ℝ)) : ℂ := linR M 1

lemma col_ne_zero (M : SL(2, ℝ)) : col M ≠ 0 := linR_ne_zero (det_ne M) one_ne_zero

lemma e_zero : e 0 = 1 := by simp [e]

lemma col_re (M : SL(2, ℝ)) : (col M).re = M 0 0 := by simp [col, linR]

lemma col_im (M : SL(2, ℝ)) : (col M).im = M 1 0 := by simp [col, linR]

lemma continuous_col : Continuous col := by
  have h : col = fun M : SL(2, ℝ) => ((M 0 0 : ℝ) : ℂ) + (M 1 0 : ℝ) * Complex.I := by
    ext M
    apply Complex.ext <;> simp [col_re, col_im]
  rw [h]
  have h1 : ∀ i j, Continuous fun M : SL(2, ℝ) => M i j := fun i j => by fun_prop
  exact (Complex.continuous_ofReal.comp (h1 0 0)).add
    ((Complex.continuous_ofReal.comp (h1 1 0)).mul continuous_const)

lemma col_iwM (z : Circle) (l x : ℝ) : col (iwM z l x) = Real.exp l * (z : ℂ) := by
  apply Complex.ext
  · rw [col_re, Complex.re_ofReal_mul, mul_comm]
    rfl
  · rw [col_im, Complex.im_ofReal_mul, mul_comm]
    rfl

lemma norm_col_iwM (z : Circle) (l x : ℝ) : ‖col (iwM z l x)‖ = Real.exp l := by
  rw [col_iwM, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos l).le]

/-- `SL(2, ℝ)` is homeomorphic to `𝕌 × ℝ²`, by the decomposition `u = (z, iz)·(eˡ, x; 0, e⁻ˡ)`
where `z = u(1)/|u(1)|` and `l = log |u(1)|`: page 229, « s'identifie (topologiquement) à
l'inclusion `𝕌 → 𝕌 × ℝ²` ». -/
@[montpellier "140-4, 229"]
def iwasawa : SL(2, ℝ) ≃ₜ Circle × ℝ × ℝ where
  toFun M := (unitOf (col M) (col_ne_zero M), Real.log ‖col M‖,
    (M 0 0 * M 0 1 + M 1 0 * M 1 1) / ‖col M‖)
  invFun p := iwM p.1 p.2.1 p.2.2
  left_inv M := by
    have hr : ‖col M‖ ≠ 0 := norm_ne_zero_iff.2 (col_ne_zero M)
    have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
      rw [← Matrix.det_fin_two, M.det_coe]
    have hn : ‖col M‖ ^ 2 = M 0 0 * M 0 0 + M 1 0 * M 1 0 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, col_re, col_im]
    have h1 : (unitOf (col M) (col_ne_zero M) : ℂ).re = M 0 0 / ‖col M‖ := by
      rw [coe_unitOf, Complex.div_ofReal_re, col_re]
    have h2 : (unitOf (col M) (col_ne_zero M) : ℂ).im = M 1 0 / ‖col M‖ := by
      rw [coe_unitOf, Complex.div_ofReal_im, col_im]
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [iwM, h1, h2, Real.exp_neg, Real.exp_log (norm_pos_iff.2 (col_ne_zero M)),
        Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · field_simp
    · field_simp
      linear_combination (-M 0 1) * hn + M 1 0 * hd
    · field_simp
    · field_simp
      linear_combination (-M 1 1) * hn - M 0 0 * hd
  right_inv := by
    rintro ⟨z, l, x⟩
    have he : (Real.exp l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos l).ne'
    have h : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
      rw [← Complex.normSq_apply, Circle.normSq_coe]
    refine Prod.ext (Circle.ext ?_) (Prod.ext ?_ ?_)
    · rw [coe_unitOf, norm_col_iwM, col_iwM, mul_div_cancel_left₀ _ he]
    · change Real.log ‖col (iwM z l x)‖ = l
      rw [norm_col_iwM, Real.log_exp]
    · change ((z : ℂ).re * Real.exp l * ((z : ℂ).re * x - (z : ℂ).im * Real.exp (-l)) +
        (z : ℂ).im * Real.exp l * ((z : ℂ).im * x + (z : ℂ).re * Real.exp (-l))) /
          ‖col (iwM z l x)‖ = x
      rw [norm_col_iwM, div_eq_iff (Real.exp_pos l).ne']
      linear_combination x * Real.exp l * h
  continuous_toFun := by
    have h1 : ∀ i j, Continuous fun M : SL(2, ℝ) => M i j := fun i j => by fun_prop
    have h2 : ∀ M, ‖col M‖ ≠ 0 := fun M => norm_ne_zero_iff.2 (col_ne_zero M)
    exact (continuous_unitOf continuous_col col_ne_zero).prodMk
      ((continuous_col.norm.log h2).prodMk
        ((((h1 0 0).mul (h1 0 1)).add ((h1 1 0).mul (h1 1 1))).div continuous_col.norm h2))
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> fun_prop

lemma iwasawa_symm_apply (p : Circle × ℝ × ℝ) : iwasawa.symm p = iwM p.1 p.2.1 p.2.2 := rfl

/-- The inclusion (15) of page 229, `𝕌 → SL(2, ℝ)`: `z` acts by the multiplication by `z`. -/
@[montpellier "140-4, 229"]
def rot : Circle →* SL(2, ℝ) where
  toFun z := iwM z 0 0
  map_one' := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [iwM]
  map_mul' z w := by
    apply Subtype.ext
    change (iwM (z * w) 0 0).val = (iwM z 0 0).val * (iwM w 0 0).val
    ext i j
    fin_cases i <;> fin_cases j <;> simp [iwM, Matrix.mul_apply] <;> ring

lemma linR_rot (z : Circle) (w : ℂ) : linR (rot z) w = z * w := by
  change linR (iwM z 0 0).val w = z * w
  apply Complex.ext <;> simp [linR, iwM] <;> ring

/-- Under `SL(2, ℝ) ≃ 𝕌 × ℝ²`, (15) is the inclusion `z ↦ (z, 0)`. -/
@[montpellier "140-4, 229"]
lemma iwasawa_rot (z : Circle) : iwasawa (rot z) = (z, 0, 0) :=
  iwasawa.apply_symm_apply (z, 0, 0)

/-- « L'inclusion (15) est une équivalence d'homotopie », page 229. -/
@[montpellier "140-4, 229"]
def rotEquiv : ContinuousMap.HomotopyEquiv Circle SL(2, ℝ) where
  toFun := ⟨rot, iwasawa.symm.continuous.comp (by fun_prop : Continuous fun z : Circle =>
    (z, (0 : ℝ), (0 : ℝ)))⟩
  invFun := ⟨fun M => (iwasawa M).1, by fun_prop⟩
  left_inv := by
    have h : (⟨fun M => (iwasawa M).1, by fun_prop⟩ : C(SL(2, ℝ), Circle)).comp
        ⟨rot, iwasawa.symm.continuous.comp (by fun_prop : Continuous fun z : Circle =>
          (z, (0 : ℝ), (0 : ℝ)))⟩ = ContinuousMap.id Circle := by
      ext z
      exact congrArg (fun p : Circle × ℝ × ℝ => (p.1 : ℂ)) (iwasawa_rot z)
    rw [h]
  right_inv := ⟨{
    toFun := fun p => iwM (iwasawa p.2).1 (p.1 * (iwasawa p.2).2.1) (p.1 * (iwasawa p.2).2.2)
    continuous_toFun := iwasawa.symm.continuous.comp (by fun_prop :
      Continuous fun p : I × SL(2, ℝ) => ((iwasawa p.2).1, (p.1 : ℝ) * (iwasawa p.2).2.1,
        (p.1 : ℝ) * (iwasawa p.2).2.2))
    map_zero_left := fun M => by simp [rot]
    map_one_left := fun M => by
      simp only [Set.Icc.coe_one, one_mul, ContinuousMap.id_apply]
      exact iwasawa.symm_apply_apply M }⟩

lemma rotEquiv_apply (z : Circle) : rotEquiv z = rot z := rfl

/-! ## The group `SL(2, ℝ)~` -/

/-- `SL(2, ℝ)~`, the group of the pairs of a matrix `u ∈ SL(2, ℝ)` and a lift of its action on the
circle to the universal covering `ℝ`. -/
@[montpellier "140-4, 228"]
def SLRt : Subgroup (SL(2, ℝ) × (ℝ ≃ₜ ℝ)) where
  carrier := {p | IsLiftR p.1 p.2}
  one_mem' := (isLiftR_one _).2 ((isLift_one_iff _).2 fun t => ⟨0, by simp⟩)
  mul_mem' := fun ha hb => ha.comp hb
  inv_mem' := fun {p} h => IsLiftR.symm (A := p.1) (B := (p.1⁻¹ : SL(2, ℝ)))
    ((Matrix.SpecialLinearGroup.coe_mul p.1⁻¹ p.1).symm.trans (by
      rw [inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one])) h

/-- The projection of (14), page 228. -/
@[montpellier "140-4, 228"]
def projR : SLRt →* SL(2, ℝ) := (MonoidHom.fst _ _).comp SLRt.subtype

/-- The lift of an element of `SL(2, ℝ)~`. -/
def lift (p : SLRt) : ℝ ≃ₜ ℝ := p.val.2

lemma isLiftR_lift (p : SLRt) : IsLiftR (projR p) (lift p) := p.property

@[simp] lemma lift_one' (t : ℝ) : lift 1 t = t := rfl

@[simp] lemma lift_mul (p q : SLRt) (t : ℝ) : lift (p * q) t = lift p (lift q t) := rfl

lemma lift_inv (p : SLRt) (t : ℝ) : lift p⁻¹ t = (lift p).symm t := rfl

/-- An element is determined by the matrix and the value of the lift at one point. -/
lemma slrt_ext {p q : SLRt} (h1 : projR p = projR q) {t₀ : ℝ} (h2 : lift p t₀ = lift q t₀) :
    p = q := by
  refine Subtype.ext (Prod.ext h1 (lift_unique (det_ne (projR p)) (isLiftR_lift p) ?_ h2))
  rw [h1]
  exact isLiftR_lift q

/-- The topology of `SL(2, ℝ)~`: by (12) of page 228 a lift of `u` is the choice of an argument
`t = ũ(0)` of `u(1)`, and `SL(2, ℝ)~` has the topology of the set of the pairs `(u, t)`, the fibre
product of `SL(2, ℝ)` and `ℝ` over the circle. -/
instance : TopologicalSpace SLRt :=
  TopologicalSpace.induced (fun p => (projR p, lift p 0)) inferInstance

lemma continuous_pair : Continuous fun p : SLRt => (projR p, lift p 0) := continuous_induced_dom

lemma continuous_projR : Continuous projR :=
  (continuous_fst (X := SL(2, ℝ)) (Y := ℝ)).comp continuous_pair

lemma col_projR (p : SLRt) : cov (lift p 0) = unitOf (col (projR p)) (col_ne_zero _) := by
  refine (cov_eq_unitOf_iff _ _).2 ?_
  have h := isLiftR_lift p 0
  rwa [e_zero] at h

/-- (12) of page 228: the lifts of `u` are the arguments `t` of `u(1)`. -/
@[montpellier "140-4, 228"]
theorem relation_12 (u : SL(2, ℝ)) (t : ℝ) :
    (∃ p : SLRt, projR p = u ∧ lift p 0 = t) ↔ e t = linR u 1 / ‖linR u 1‖ := by
  constructor
  · rintro ⟨p, rfl, rfl⟩
    exact congrArg (fun w : Circle => (w : ℂ)) (col_projR p)
  · intro h
    have h2 : cov t = unitOf (col u) (col_ne_zero u) := Circle.ext h
    have h3 := (cov_eq_unitOf_iff _ _).1 h2
    rw [col, ← e_zero] at h3
    obtain ⟨f, hf, hl⟩ := exists_homeo_lift (det_ne u) h3
    exact ⟨⟨(u, f), hl⟩, rfl, hf⟩

lemma exists_mk (s l x : ℝ) : ∃ p : SLRt, projR p = iwM (cov s) l x ∧ lift p 0 = s := by
  refine (relation_12 _ _).2 ?_
  change _ = col _ / (‖col _‖ : ℂ)
  rw [norm_col_iwM, col_iwM,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (Real.exp_pos l).ne')]
  rfl

/-- Proposition of page 228: `SL(2, ℝ)~` is homeomorphic to `ℝ³`, by the argument `t` of `u(1)`
and the coordinates of `SL(2, ℝ) ≃ 𝕌 × ℝ²`. -/
@[montpellier "140-4, 228"]
def coords : SLRt ≃ₜ ℝ × ℝ × ℝ where
  toFun p := (lift p 0, (iwasawa (projR p)).2)
  invFun v := (exists_mk v.1 v.2.1 v.2.2).choose
  left_inv p := by
    have h := (exists_mk (lift p 0) (iwasawa (projR p)).2.1 (iwasawa (projR p)).2.2).choose_spec
    refine slrt_ext (h.1.trans ?_) h.2
    rw [col_projR]
    exact iwasawa.symm_apply_apply (projR p)
  right_inv := by
    rintro ⟨s, l, x⟩
    have h := (exists_mk s l x).choose_spec
    refine Prod.ext h.2 ?_
    change (iwasawa (projR _)).2 = (l, x)
    rw [h.1]
    exact congrArg Prod.snd (iwasawa.apply_symm_apply (cov s, l, x))
  continuous_toFun := (continuous_snd.comp continuous_pair).prodMk
    (continuous_snd.comp (iwasawa.continuous.comp continuous_projR))
  continuous_invFun := by
    refine continuous_induced_rng.2 ?_
    have h : (fun p : SLRt => (projR p, lift p 0)) ∘
        (fun v : ℝ × ℝ × ℝ => (exists_mk v.1 v.2.1 v.2.2).choose) =
        fun v => (iwasawa.symm (cov v.1, v.2), v.1) := by
      ext1 v
      have h := (exists_mk v.1 v.2.1 v.2.2).choose_spec
      exact Prod.ext h.1 h.2
    rw [h]
    exact (iwasawa.symm.continuous.comp ((continuous_cov.comp continuous_fst).prodMk
      continuous_snd)).prodMk continuous_fst

/-- In the coordinates, the projection is `(t, v) ↦ (exp 2iπt, v)`. -/
lemma iwasawa_projR (p : SLRt) : iwasawa (projR p) = (cov (coords p).1, (coords p).2) :=
  Prod.ext (col_projR p).symm rfl

/-- Proposition of page 228, with `ℝ³` written as the Euclidean space. -/
@[montpellier "140-4, 228"]
theorem homeomorph_R3 : Nonempty (SLRt ≃ₜ EuclideanSpace ℝ (Fin 3)) := by
  have h : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  exact ⟨coords.trans h.toHomeomorph⟩

instance : ContractibleSpace SLRt := coords.contractibleSpace

/-- Proposition of page 228: `SL(2, ℝ)~` is 1-connected. -/
@[montpellier "140-4, 228"]
theorem simplyConnected : SimplyConnectedSpace SLRt := inferInstance

end Grothendieck.Folder140_4RealCovering
