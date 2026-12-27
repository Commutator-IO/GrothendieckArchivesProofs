/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 146, pages 35 to 39 and 46 to 54: the complexification of an oriented plane

On the pages `V` is a real plane, and an orientation `ω` of `V` gives the rotation `u_ω` by a right
angle, with `u_ω² = -1`, so a structure `V_(ω)` of complex vector space on `V`. Here we start with
the complex vector space `V`, of any dimension, and `u_ω` is the multiplication by `i`. The
complexification of the underlying real space is `V_ℂ = ℂ ⊗_ℝ V`. For the opposite orientation `ω'`
the structure of `V` is the conjugate one, so the `ℂ`-linear maps to `V_(ω')` are the maps to `V`
that are linear for the conjugation of `ℂ`.

## Main results

* `proj`, `projBar`: page 48, (17'), the maps `p_ω`, `p_ω'`; `splitEquiv`: (18), the isomorphism
  `V_ℂ ≃ V_(ω) × V_(ω')`;
* `ker_projBar`, `ker_proj`: (19), the subspaces `V_ℂ^ω` and `V_ℂ^ω'`, and the marginal note;
* `eigenvector_iff`: page 46, the lines of `V_ℂ` stable by a rotation that is not `±1` are in one of
  the two subspaces;
* `segment_avoids`: Lemma 1 of page 35; `homotopy_avoids`, `halfCircle_avoids`, `rotation_avoids`:
  Lemmas 2, 3 and 4 of pages 37 and 39;
* `toMu`, `card_ker_toMu`, `mem_range_toMu_iff`, `index_range_toMu`: page 53, (34) and (35);
* `mem_range_toUnits_iff`: page 54, (36) and (37).

The pages are read on the facsimile. In the homotopy of page 37 the page omits the factor `s` of the
second term, which is in the homotopy of page 35. In the second diagram of page 39 the page writes
`L_{-x,φ_ω(x)}` for the segment from `-φ_ω(x)` to `-x`.
-/

@[expose] public section

namespace Grothendieck.Folder146.Plane

open scoped TensorProduct ComplexConjugate

variable (V : Type*) [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]

/-- The complexification `V_ℂ` of the real vector space `V`. -/
abbrev Cplx : Type _ := ℂ ⊗[ℝ] V

/-- P. 48, (17'): the `ℂ`-linear map `p_ω : V_ℂ → V_(ω)`, `z ⊗ x ↦ z x`. -/
@[montpellier "146, 48"]
noncomputable def proj : Cplx V →ₗ[ℂ] V :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun z =>
        { toFun := fun x => z • x
          map_add' := smul_add z
          map_smul' := fun r x => smul_comm z r x }
      map_add' := fun z w => LinearMap.ext fun x => add_smul z w x
      map_smul' := fun z w => LinearMap.ext fun x => mul_smul z w x }

@[simp] theorem proj_tmul (z : ℂ) (x : V) : proj V (z ⊗ₜ x) = z • x := rfl

/-- The real linear map under `projBar`. -/
noncomputable def projBarAux : Cplx V →ₗ[ℝ] V :=
  ((proj V).restrictScalars ℝ).comp (TensorProduct.map Complex.conjAe.toLinearMap LinearMap.id)

theorem projBarAux_tmul (z : ℂ) (x : V) : projBarAux V (z ⊗ₜ x) = conj z • x := rfl

/-- P. 48, (17'): the map `p_ω' : V_ℂ → V_(ω')` for the opposite orientation, `z ⊗ x ↦ z̄ x`. -/
@[montpellier "146, 48"]
noncomputable def projBar : Cplx V →ₛₗ[starRingEnd ℂ] V where
  toFun := projBarAux V
  map_add' := map_add _
  map_smul' z v := by
    induction v using TensorProduct.inductionOn with
    | add v w hv hw => rw [smul_add, map_add, map_add, hv, hw, smul_add]
    | tmul w x =>
      rw [TensorProduct.smul_tmul', projBarAux_tmul, projBarAux_tmul, smul_eq_mul, map_mul,
        mul_smul]

@[simp] theorem projBar_tmul (z : ℂ) (x : V) : projBar V (z ⊗ₜ x) = conj z • x := rfl

/-- P. 48, margin: the map `φ_ω : V → V_ℂ`, `x ↦ x - i u_ω(x)`. -/
@[montpellier "146, 48"]
noncomputable def phi : V →ₗ[ℝ] Cplx V :=
  TensorProduct.mk ℝ ℂ V 1 - (TensorProduct.mk ℝ ℂ V Complex.I).comp
    ((Complex.I • LinearMap.id : V →ₗ[ℂ] V).restrictScalars ℝ)

/-- The map `φ_ω'`, for the opposite orientation: `x ↦ x + i u_ω(x)`. -/
@[montpellier "146, 48"]
noncomputable def phiBar : V →ₗ[ℝ] Cplx V :=
  TensorProduct.mk ℝ ℂ V 1 + (TensorProduct.mk ℝ ℂ V Complex.I).comp
    ((Complex.I • LinearMap.id : V →ₗ[ℂ] V).restrictScalars ℝ)

variable {V}

theorem phi_apply (x : V) : phi V x = 1 ⊗ₜ x - Complex.I ⊗ₜ (Complex.I • x) := rfl

theorem phiBar_apply (x : V) : phiBar V x = 1 ⊗ₜ x + Complex.I ⊗ₜ (Complex.I • x) := rfl

omit [Module ℂ V] [IsScalarTower ℝ ℂ V] in
theorem two_smul' (x : V) : x + x = (2 : ℝ) • x := (two_smul ℝ x).symm

theorem proj_phi (x : V) : proj V (phi V x) = (2 : ℝ) • x ∧ projBar V (phi V x) = 0 ∧
    proj V (phiBar V x) = 0 ∧ projBar V (phiBar V x) = (2 : ℝ) • x := by
  simp [phi_apply, phiBar_apply, smul_smul, ← two_smul']

/-- The elements of `V_ℂ` are the sums of their two components. -/
theorem phi_add_phiBar (v : Cplx V) :
    phi V (proj V v) + phiBar V (projBar V v) = (2 : ℝ) • v := by
  induction v using TensorProduct.inductionOn with
  | add v w hv hw =>
    rw [map_add, map_add, map_add, map_add, smul_add, ← hv, ← hw]
    abel
  | tmul z x =>
    have hz : z = (z.re : ℂ) + z.im * Complex.I := (Complex.re_add_im z).symm
    have r (a : ℝ) (y : V) : (a : ℂ) • y = a • y := algebraMap_smul ℂ a y
    have h1 : z • x = z.re • x + z.im • (Complex.I • x) := by
      nth_rw 1 [hz]
      rw [add_smul, mul_smul, r, r]
    have h2 : conj z • x = z.re • x - z.im • (Complex.I • x) := by
      nth_rw 1 [hz]
      rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I, add_smul,
        mul_smul, r, r, neg_smul, smul_neg, sub_eq_add_neg]
    have h3 : z ⊗ₜ[ℝ] x = z.re • ((1 : ℂ) ⊗ₜ[ℝ] x) + z.im • (Complex.I ⊗ₜ[ℝ] x) := by
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
      congr 1
      simp
    have h4 : Complex.I • Complex.I • x = -x := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    rw [proj_tmul, projBar_tmul, h1, h2, h3, map_add, map_sub, (phi V).map_smul,
      (phi V).map_smul, (phiBar V).map_smul, (phiBar V).map_smul, phi_apply, phi_apply,
      phiBar_apply, phiBar_apply, h4, TensorProduct.tmul_neg,
      two_smul]
    module

variable (V) in
/-- P. 48, (18): the isomorphism `p = (p_ω, p_ω') : V_ℂ ≃ V_(ω) × V_(ω')`. It is written as a real
linear map; `proj` and `projBar` have the complex linearity. -/
@[montpellier "146, 48"]
noncomputable def splitEquiv : Cplx V ≃ₗ[ℝ] V × V where
  toFun v := (proj V v, projBar V v)
  invFun a := (2⁻¹ : ℝ) • (phi V a.1 + phiBar V a.2)
  map_add' v w := Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' r v := Prod.ext (((proj V).restrictScalars ℝ).map_smul r v)
    ((projBarAux V).map_smul r v)
  left_inv v := by
    change (2⁻¹ : ℝ) • (phi V (proj V v) + phiBar V (projBar V v)) = v
    rw [phi_add_phiBar, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  right_inv a := by
    obtain ⟨x, y⟩ := a
    have h1 : proj V ((2⁻¹ : ℝ) • (phi V x + phiBar V y)) = x := by
      rw [LinearMap.map_smul_of_tower, map_add, (proj_phi x).1, (proj_phi y).2.2.1, add_zero,
        smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    have h2 : projBar V ((2⁻¹ : ℝ) • (phi V x + phiBar V y)) = y := by
      refine ((projBarAux V).map_smul _ _).trans ?_
      change (2⁻¹ : ℝ) • projBar V (phi V x + phiBar V y) = y
      rw [map_add, (proj_phi x).2.1, (proj_phi y).2.2.2, zero_add, smul_smul,
        inv_mul_cancel₀ two_ne_zero, one_smul]
    exact Prod.ext h1 h2

variable (V) in
/-- The operation on `V_ℂ`, by complexification, of the multiplication by `a ∈ ℂ` in `V`: for
`|a| = 1` and `V` a plane, a rotation. -/
noncomputable def rot (a : ℂ) : Cplx V →ₗ[ℂ] Cplx V :=
  ((a • LinearMap.id : V →ₗ[ℂ] V).restrictScalars ℝ).baseChange ℂ

@[simp] theorem rot_tmul (a z : ℂ) (x : V) : rot V a (z ⊗ₜ x) = z ⊗ₜ (a • x) := rfl

/-- P. 48, margin: `p_ω` and `p_ω'` commute with the rotations. -/
@[montpellier "146, 48"]
theorem proj_rot (a : ℂ) (v : Cplx V) :
    proj V (rot V a v) = a • proj V v ∧ projBar V (rot V a v) = a • projBar V v := by
  induction v using TensorProduct.inductionOn with
  | add v w hv hw => simp only [map_add, smul_add, hv.1, hv.2, hw.1, hw.2, and_self]
  | tmul z x => exact ⟨smul_comm z a x, smul_comm (conj z) a x⟩

theorem ext_proj {v w : Cplx V} (h1 : proj V v = proj V w) (h2 : projBar V v = projBar V w) :
    v = w := (splitEquiv V).injective (Prod.ext h1 h2)

/-- P. 48, (19) and margin: the subspace `V_ℂ^ω`, the kernel of `p_ω'`, is the set of the `v` such
that `u_ω v = i v`, and the set of the `φ_ω(x) = x - i u_ω(x)`, `x ∈ V`. -/
@[montpellier "146, 48"]
theorem ker_projBar (v : Cplx V) : (projBar V v = 0 ↔ rot V Complex.I v = Complex.I • v) ∧
    (projBar V v = 0 ↔ ∃ x, v = phi V x) := by
  constructor
  · constructor
    · intro h
      refine ext_proj ?_ ?_
      · rw [(proj_rot _ _).1, map_smul]
      · rw [(proj_rot _ _).2, map_smulₛₗ, h, smul_zero, smul_zero]
    · intro h
      have h1 := congrArg (projBar V) h
      rw [(proj_rot _ _).2, map_smulₛₗ, Complex.conj_I, neg_smul, eq_neg_iff_add_eq_zero,
        ← two_smul ℂ, smul_smul] at h1
      exact (smul_eq_zero.1 h1).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  · constructor
    · intro h
      refine ⟨(2⁻¹ : ℝ) • proj V v, ?_⟩
      have h1 := phi_add_phiBar v
      rw [h, map_zero, add_zero] at h1
      rw [map_smul, h1, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    · rintro ⟨x, rfl⟩
      exact (proj_phi x).2.1

/-- P. 48, (19): the same for `V_ℂ^ω'`, where `u_ω' = -u_ω`. -/
@[montpellier "146, 48"]
theorem ker_proj (v : Cplx V) : (proj V v = 0 ↔ rot V Complex.I v = -(Complex.I • v)) ∧
    (proj V v = 0 ↔ ∃ x, v = phiBar V x) := by
  constructor
  · constructor
    · intro h
      refine ext_proj ?_ ?_
      · rw [(proj_rot _ _).1, map_neg, map_smul, h, smul_zero, neg_zero]
      · rw [(proj_rot _ _).2, map_neg, map_smulₛₗ, Complex.conj_I, neg_smul, neg_neg]
    · intro h
      have h1 := congrArg (proj V) h
      rw [(proj_rot _ _).1, map_neg, map_smul, eq_neg_iff_add_eq_zero, ← two_smul ℂ,
        smul_smul] at h1
      exact (smul_eq_zero.1 h1).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  · constructor
    · intro h
      refine ⟨(2⁻¹ : ℝ) • projBar V v, ?_⟩
      have h1 := phi_add_phiBar v
      rw [h, map_zero, zero_add] at h1
      rw [map_smul, h1, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    · rintro ⟨x, rfl⟩
      exact (proj_phi x).2.2.1

/-- P. 46: a rotation `a` that is not real has its eigenvectors in the two subspaces `V_ℂ^ω` and
`V_ℂ^ω'`. For a plane `V`, these two lines are so the only fixed points of the rotation on the
projective line of `V_ℂ`. -/
@[montpellier "146, 46"]
theorem eigenvector_iff {a : ℂ} (ha : conj a ≠ a) (v : Cplx V) :
    (∃ c : ℂ, rot V a v = c • v) ↔ projBar V v = 0 ∨ proj V v = 0 := by
  constructor
  · rintro ⟨c, h⟩
    have h1 := congrArg (proj V) h
    have h2 := congrArg (projBar V) h
    rw [(proj_rot _ _).1, map_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero] at h1
    rw [(proj_rot _ _).2, map_smulₛₗ, ← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero] at h2
    obtain rfl | h1 := h1
    · exact .inl (h2.resolve_left fun h3 => ha h3.symm)
    · exact .inr h1
  · rintro (h | h)
    · refine ⟨a, ext_proj ?_ ?_⟩
      · rw [(proj_rot _ _).1, map_smul]
      · rw [(proj_rot _ _).2, map_smulₛₗ, h, smul_zero, smul_zero]
    · refine ⟨conj a, ext_proj ?_ ?_⟩
      · rw [(proj_rot _ _).1, map_smul, h, smul_zero, smul_zero]
      · rw [(proj_rot _ _).2, map_smulₛₗ, Complex.conj_conj]

/-! ### Homotopies that avoid the complexified lines -/

variable (V) in
/-- The real part of an element of `V_ℂ`. -/
noncomputable def re : Cplx V →ₗ[ℝ] V :=
  TensorProduct.lift ((LinearMap.lsmul ℝ V).comp Complex.reLm)

variable (V) in
/-- The imaginary part of an element of `V_ℂ`. -/
noncomputable def im : Cplx V →ₗ[ℝ] V :=
  TensorProduct.lift ((LinearMap.lsmul ℝ V).comp Complex.imLm)

omit [Module ℂ V] [IsScalarTower ℝ ℂ V] in
theorem re_tmul (z : ℂ) (x : V) : re V (z ⊗ₜ x) = z.re • x ∧ im V (z ⊗ₜ x) = z.im • x :=
  ⟨rfl, rfl⟩

theorem re_phi (x : V) : re V (phi V x) = x := by
  rw [phi_apply, map_sub, (re_tmul _ _).1, (re_tmul _ _).1]
  simp

/-- The complexification `Δ_ℂ` of an affine subspace `Δ` of `V` (a line on the pages): the points
with their real part in `Δ` and their imaginary part in the direction of `Δ`. -/
@[montpellier "146, 37"]
def complexify (D : AffineSubspace ℝ V) : Set (Cplx V) := {v | re V v ∈ D ∧ im V v ∈ D.direction}

/-- P. 37, Lemma 2: if the path `ℓ` in `V` does not meet the line `Δ`, the homotopy
`g(s, t) = (1 - s) φ_ω(ℓ(t)) + s ℓ(t)` does not meet `Δ_ℂ`. -/
@[montpellier "146, 37"]
theorem homotopy_avoids {T : Type*} (l : T → V) (D : AffineSubspace ℝ V) (h : ∀ t, l t ∉ D) (s : ℝ)
    (t : T) : (1 - s) • phi V (l t) + s • ((1 : ℂ) ⊗ₜ[ℝ] l t) ∉ complexify D := by
  rintro ⟨h1, -⟩
  rw [map_add, map_smul, map_smul, re_phi, (re_tmul _ _).1, Complex.one_re, one_smul, ← add_smul,
    sub_add_cancel, one_smul] at h1
  exact h t h1

/-- P. 35, margin: the path `ℓ_{y,x}(t) = (x + y)/2 + e(t) (x - y)/2` in `V_ℂ`, `e(t) = exp(iπt)`,
a half circle from `x` to `y`. -/
@[montpellier "146, 35"]
noncomputable def halfCircle (y x : V) (t : ℝ) : Cplx V :=
  (1 : ℂ) ⊗ₜ[ℝ] ((2⁻¹ : ℝ) • (x + y)) +
    Complex.exp ((Real.pi * t : ℝ) * Complex.I) ⊗ₜ[ℝ] ((2⁻¹ : ℝ) • (x - y))

omit [Module ℂ V] [IsScalarTower ℝ ℂ V] in
theorem re_halfCircle (y x : V) (t : ℝ) : re V (halfCircle y x t) =
    (2⁻¹ : ℝ) • (x + y) + Real.cos (Real.pi * t) • (2⁻¹ : ℝ) • (x - y) ∧
      im V (halfCircle y x t) = Real.sin (Real.pi * t) • (2⁻¹ : ℝ) • (x - y) := by
  rw [halfCircle, map_add, map_add, (re_tmul _ _).1, (re_tmul _ _).1, (re_tmul _ _).2,
    (re_tmul _ _).2, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re,
    Complex.one_im, one_smul, zero_smul, zero_add]
  exact ⟨rfl, rfl⟩

theorem im_phi (x : V) : im V (phi V x) = -(Complex.I • x) := by
  rw [phi_apply, map_sub, (re_tmul _ _).2, (re_tmul _ _).2]
  simp

omit [Module ℂ V] [IsScalarTower ℝ ℂ V] in
theorem aux1 (C : ℝ) (x y : V) : (2⁻¹ : ℝ) • (x + y) + C • (2⁻¹ : ℝ) • (x - y) =
    (2⁻¹ + C * 2⁻¹) • x + (2⁻¹ - C * 2⁻¹) • y := by module

omit [Module ℂ V] [IsScalarTower ℝ ℂ V] in
theorem aux2 (s S : ℝ) (z x y : V) : (-(1 - s)) • z + (s * S * 2⁻¹) • (x - y) =
    (1 - s) • -z + s • S • (2⁻¹ : ℝ) • (x - y) := by module

theorem aux3 (a b : ℝ) (q w : ℂ) (x : V) :
    ((a : ℂ) * q + (b : ℂ) * w) • x = a • q • x + b • w • x := by
  rw [add_smul, mul_smul, mul_smul]
  exact congrArg₂ _ (algebraMap_smul ℂ a _) (algebraMap_smul ℂ b _)

/-- P. 35, Lemma 1. Let `[x, y]` be a segment whose line does not contain the origin, oriented as
the boundary of the half plane that contains the origin, for the orientation `ω`: this is the
condition `y = c x` with `Im c > 0`. If the line `Δ` through the origin contains neither `x` nor
`y`, the homotopy `f(s, t) = (1 - s) φ_ω(Re ℓ_{y,x}(t)) + s ℓ_{y,x}(t)` does not meet `Δ_ℂ`. -/
@[montpellier "146, 35"]
theorem segment_avoids {x : V} {c : ℂ} (hc : 0 < c.im) (D : Submodule ℝ V) (hx : x ∉ D)
    (hy : c • x ∉ D) {s t : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1 - s) • phi V (re V (halfCircle (c • x) x t)) + s • halfCircle (c • x) x t ∉
      complexify D.toAffineSubspace := by
  rintro ⟨h1, h2⟩
  have hS : 0 ≤ Real.sin (Real.pi * t) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  set C := Real.cos (Real.pi * t) with hC
  set S := Real.sin (Real.pi * t) with hS'
  -- the real and the imaginary parts are `q x` and `w x`
  let q : ℂ := ⟨(1 + c.re) / 2 + C * (1 - c.re) / 2, c.im / 2 - C * c.im / 2⟩
  let w : ℂ := ⟨(1 - s) * q.im + s * S * (1 - c.re) / 2, -(1 - s) * q.re - s * S * c.im / 2⟩
  have hq : q = ((2⁻¹ + C * 2⁻¹ : ℝ) : ℂ) + ((2⁻¹ - C * 2⁻¹ : ℝ) : ℂ) * c := by
    apply Complex.ext <;> simp [q] <;> ring
  have hw : w = ((-(1 - s) : ℝ) : ℂ) * (Complex.I * q) + ((s * S * 2⁻¹ : ℝ) : ℂ) * (1 - c) := by
    apply Complex.ext <;> simp [w] <;> ring
  have e1 : re V (halfCircle (c • x) x t) = q • x := by
    rw [(re_halfCircle _ x t).1, hq, ← mul_one ((2⁻¹ + C * 2⁻¹ : ℝ) : ℂ), aux3, one_smul]
    exact aux1 C x (c • x)
  have e2 : im V (halfCircle (c • x) x t) = S • (2⁻¹ : ℝ) • (x - c • x) := (re_halfCircle _ x t).2
  have h1 : q • x ∈ D := by
    change re V _ ∈ D at h1
    rw [map_add, map_smul, map_smul, re_phi, e1, ← add_smul, sub_add_cancel, one_smul] at h1
    exact h1
  have h2 : w • x ∈ D := by
    rw [Submodule.toAffineSubspace_direction] at h2
    rw [map_add, map_smul, map_smul, im_phi, e1, e2] at h2
    convert h2 using 1
    rw [hw, aux3, sub_smul, one_smul, mul_smul]
    exact aux2 s S _ x (c • x)
  have hd : q.re * w.im - q.im * w.re = 0 := by
    by_contra hd
    refine hx ?_
    have h3 := D.add_mem (D.smul_mem (w.im / (q.re * w.im - q.im * w.re)) h1)
      (D.smul_mem (-q.im / (q.re * w.im - q.im * w.re)) h2)
    convert h3 using 1
    rw [← aux3]
    conv_lhs => rw [← one_smul ℂ x]
    congr 1
    apply Complex.ext
    · rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.one_re,
        div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hd]
      ring
    · rw [Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.one_im]
      ring
  have hd' : (1 - s) * (q.re ^ 2 + q.im ^ 2) + s * S * c.im / 2 = 0 := by
    have : q.re * w.im - q.im * w.re =
        -((1 - s) * (q.re ^ 2 + q.im ^ 2) + s * S * c.im / 2) := by
      simp only [w, q]
      ring
    linarith
  have hq0 : 0 < q.re ^ 2 + q.im ^ 2 := by
    obtain h | h := eq_or_ne q.im 0
    · have h3 : C = 1 := by
        have : c.im * (1 - C) = 0 := by
          simp only [q] at h
          linarith
        linarith [(mul_eq_zero.1 this).resolve_left hc.ne']
      have h4 : q.re = 1 := by
        simp only [q, h3]
        ring
      rw [h4]
      positivity
    · positivity
  have h5 : 0 ≤ s * S * c.im / 2 := by positivity
  have h6 : 0 ≤ (1 - s) * (q.re ^ 2 + q.im ^ 2) := mul_nonneg (by linarith) hq0.le
  have h7 : s = 1 := by
    have := (mul_eq_zero.1 (show (1 - s) * (q.re ^ 2 + q.im ^ 2) = 0 by linarith)).resolve_right
      hq0.ne'
    linarith
  have h8 : S = 0 := by
    have h9 : S * c.im = 0 := by
      rw [h7] at hd'
      linarith
    exact (mul_eq_zero.1 h9).resolve_right hc.ne'
  obtain h9 | h9 := Real.sin_eq_zero_iff_cos_eq.1 h8
  · refine hx ?_
    rw [hq, hC, h9] at h1
    norm_num at h1
    exact h1
  · refine hy ?_
    rw [hq, hC, h9] at h1
    norm_num at h1
    exact h1

omit [Module ℂ V] [IsScalarTower ℝ ℂ V] in
/-- P. 37, Lemma 3: the path `ℓ_{y,x}` does not meet `Δ_ℂ` if the line `Δ` contains neither `x` nor
`y`. -/
@[montpellier "146, 37"]
theorem halfCircle_avoids {x y : V} (D : AffineSubspace ℝ V) (hx : x ∉ D) (hy : y ∉ D) (t : ℝ) :
    halfCircle y x t ∉ complexify D := by
  rintro ⟨h1, h2⟩
  rw [(re_halfCircle y x t).1] at h1
  rw [(re_halfCircle y x t).2] at h2
  obtain h0 | h0 := eq_or_ne (Real.sin (Real.pi * t)) 0
  · obtain hc | hc := Real.sin_eq_zero_iff_cos_eq.1 h0
    · refine hx ?_
      rw [hc] at h1
      convert h1 using 1
      module
    · refine hy ?_
      rw [hc] at h1
      convert h1 using 1
      module
  · have h3 : (2⁻¹ : ℝ) • (x - y) ∈ D.direction := (D.direction.smul_mem_iff h0).1 h2
    refine hx ?_
    have h4 := AffineSubspace.vadd_mem_of_mem_direction
      (D.direction.smul_mem (1 - Real.cos (Real.pi * t)) h3) h1
    convert h4 using 1
    change x = _ + _
    module

/-- P. 39, Lemma 4: for a line `Δ` through the origin that does not contain `x`, the homotopy
`h(s, t) = e(t) ((1 - s) φ_ω(x) + s x)` does not meet `Δ_ℂ`. -/
@[montpellier "146, 39"]
theorem rotation_avoids {x : V} (D : Submodule ℝ V) (hx : x ∉ D) (s t : ℝ) :
    Complex.exp ((Real.pi * t : ℝ) * Complex.I) • ((1 - s) • phi V x + s • ((1 : ℂ) ⊗ₜ[ℝ] x)) ∉
      complexify D.toAffineSubspace := by
  have key (z : ℂ) (v : Cplx V) : re V (z • v) = z.re • re V v - z.im • im V v ∧
      im V (z • v) = z.re • im V v + z.im • re V v := by
    induction v using TensorProduct.inductionOn with
    | add v w hv hw =>
      rw [smul_add, map_add, map_add, map_add, map_add, hv.1, hv.2, hw.1, hw.2]
      constructor <;> module
    | tmul w y =>
      rw [TensorProduct.smul_tmul', (re_tmul _ _).1, (re_tmul _ _).2, (re_tmul _ _).1,
        (re_tmul _ _).2, smul_eq_mul, Complex.mul_re, Complex.mul_im]
      constructor <;> module
  rintro ⟨h1, h2⟩
  set z := Complex.exp ((Real.pi * t : ℝ) * Complex.I) with hz
  set v := (1 - s) • phi V x + s • ((1 : ℂ) ⊗ₜ[ℝ] x) with hv
  have h1 : re V (z • v) ∈ D := h1
  have h2 : im V (z • v) ∈ D := by simpa using h2
  have h3 : conj z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
    simp
  have h4 : re V (conj z • z • v) = x := by
    rw [smul_smul, h3, one_smul, hv, map_add, map_smul, map_smul, re_phi, (re_tmul _ _).1,
      Complex.one_re, one_smul, ← add_smul, sub_add_cancel, one_smul]
  rw [(key _ _).1] at h4
  exact hx (h4 ▸ D.sub_mem (D.smul_mem _ h1) (D.smul_mem _ h2))

end Grothendieck.Folder146.Plane

namespace Grothendieck.Folder146.Plane

/-! ### The homomorphism of page 53 -/

open scoped ComplexConjugate

variable (n : ℕ)

/-- P. 53, (34): the homomorphism `D⁺ × μ_m → μ_m^ω`, `m = 2n`. The group `D⁺` of the rotations of
the regular `m`-gon is identified with `μ_m` by the choice of an orientation `ω`, and
`(a, b) ↦ (a b, a⁻¹ b)`, the two coordinates being for `ω` and for the opposite orientation `ω'`. -/
@[montpellier "146, 53"]
def toMu : rootsOfUnity (2 * n) ℂ × rootsOfUnity (2 * n) ℂ →*
    rootsOfUnity (2 * n) ℂ × rootsOfUnity (2 * n) ℂ where
  toFun a := (a.1 * a.2, a.1⁻¹ * a.2)
  map_one' := by simp
  map_mul' a b := Prod.ext (mul_mul_mul_comm _ _ _ _) (by
    change (a.1 * b.1)⁻¹ * (a.2 * b.2) = _
    rw [mul_inv, mul_mul_mul_comm]
    rfl)

/-- P. 53: the operation of `D⁺ × μ_m` on `V_ℂ` is through `toMu`. On the second factor, `V_(ω')`,
the scalars operate through the conjugation. -/
@[montpellier "146, 53"]
theorem toMu_smul {V : Type*} [AddCommGroup V] [Module ℝ V] [Module ℂ V] [IsScalarTower ℝ ℂ V]
    (a : rootsOfUnity (2 * n) ℂ × rootsOfUnity (2 * n) ℂ) (hn : n ≠ 0) (v : Cplx V) :
    proj V (((a.2 : ℂˣ) : ℂ) • rot V ((a.1 : ℂˣ) : ℂ) v) =
        (((toMu n a).1 : ℂˣ) : ℂ) • proj V v ∧
      projBar V (((a.2 : ℂˣ) : ℂ) • rot V ((a.1 : ℂˣ) : ℂ) v) =
        conj (((toMu n a).2 : ℂˣ) : ℂ) • projBar V v := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := a
  constructor
  · rw [map_smul, (proj_rot _ _).1, smul_smul, mul_comm]
    rfl
  · rw [map_smulₛₗ, (proj_rot _ _).2, smul_smul]
    congr 1
    have h1 : ‖(a : ℂ)‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
      ((mem_rootsOfUnity' _ _).1 ha) (mul_ne_zero two_ne_zero hn)
    have h2 : conj (a : ℂ) = (a : ℂ)⁻¹ := by
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h1]
      simp
    change conj (b : ℂ) * (a : ℂ) = conj (((a⁻¹ * b : ℂˣ) : ℂ))
    rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, h2, inv_inv, mul_comm]

variable {n}

theorem neg_one_mem : (-1 : ℂˣ) ∈ rootsOfUnity (2 * n) ℂ := by
  rw [mem_rootsOfUnity, pow_mul, neg_one_sq, one_pow]

variable (n) in
/-- The element `(a₀, -1)` of `D⁺ × μ_m`. -/
def kerGen : rootsOfUnity (2 * n) ℂ × rootsOfUnity (2 * n) ℂ :=
  (⟨-1, neg_one_mem⟩, ⟨-1, neg_one_mem⟩)

/-- P. 53: the kernel of (34) is generated by `(a₀, -1)`, where `a₀` is the rotation `x ↦ -x`. -/
@[montpellier "146, 53"]
theorem mem_ker_toMu_iff (a : rootsOfUnity (2 * n) ℂ × rootsOfUnity (2 * n) ℂ) :
    a ∈ (toMu n).ker ↔ a = 1 ∨ a = kerGen n := by
  obtain ⟨a, b⟩ := a
  constructor
  · intro h
    have h1 : a * b = 1 := congrArg Prod.fst (h : toMu n (a, b) = 1)
    have h2 : a⁻¹ * b = 1 := congrArg Prod.snd (h : toMu n (a, b) = 1)
    obtain rfl : a = b := inv_mul_eq_one.1 h2
    have h3 : (a : ℂˣ) * a = 1 := congrArg Subtype.val h1
    obtain h4 | h4 := mul_self_eq_one_iff.1 (congrArg Units.val h3 : (a : ℂˣ).val * a.val = 1)
    · obtain rfl : a = 1 := Subtype.ext (Units.ext h4)
      exact .inl rfl
    · obtain rfl : a = ⟨-1, neg_one_mem⟩ := Subtype.ext (Units.ext (by simpa using h4))
      exact .inr rfl
  · rintro (h | h)
    · rw [h]
      exact one_mem _
    · rw [h]
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> apply Units.ext <;> simp [toMu, kerGen]

/-- P. 53: the kernel of (34) has order 2. -/
@[montpellier "146, 53"]
theorem card_ker_toMu : Nat.card (toMu n).ker = 2 := by
  have hs : ((toMu n).ker : Set (rootsOfUnity (2 * n) ℂ × rootsOfUnity (2 * n) ℂ)) =
      {1, kerGen n} :=
    Set.ext mem_ker_toMu_iff
  change Nat.card ((toMu n).ker : Set (rootsOfUnity (2 * n) ℂ × rootsOfUnity (2 * n) ℂ)) = 2
  rw [hs, Nat.card_coe_set_eq]
  refine Set.ncard_pair fun h => ?_
  have h1 : (1 : ℂ) = -1 := congrArg (fun x => ((x.1 : ℂˣ) : ℂ)) h
  norm_num at h1

/-- P. 53, (35): the image of (34) is the set of the `(α, β)` with `(α β)ⁿ = 1`. -/
@[montpellier "146, 53"]
theorem mem_range_toMu_iff (a : rootsOfUnity (2 * n) ℂ × rootsOfUnity (2 * n) ℂ) :
    a ∈ (toMu n).range ↔ (a.1 * a.2) ^ n = 1 := by
  obtain ⟨a, b⟩ := a
  constructor
  · rintro ⟨⟨x, y⟩, h⟩
    obtain rfl : x * y = a := congrArg Prod.fst h
    obtain rfl : x⁻¹ * y = b := congrArg Prod.snd h
    change (x * y * (x⁻¹ * y)) ^ n = 1
    have h1 : x * y * (x⁻¹ * y) = y ^ 2 := by
      rw [mul_mul_mul_comm, mul_inv_cancel, one_mul, sq]
    rw [h1, ← pow_mul]
    exact Subtype.ext y.property
  · intro h
    have h : (a * b) ^ n = 1 := h
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (((a * b : rootsOfUnity (2 * n) ℂ) : ℂˣ) : ℂ)
      two_pos
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact Units.ne_zero _ (hz.symm.trans (zero_pow two_ne_zero))
    have hy1 : Units.mk0 z hz0 ^ 2 = ((a * b : rootsOfUnity (2 * n) ℂ) : ℂˣ) := Units.ext hz
    have hy : Units.mk0 z hz0 ∈ rootsOfUnity (2 * n) ℂ := by
      rw [mem_rootsOfUnity, pow_mul, hy1]
      exact congrArg Subtype.val h
    let y : rootsOfUnity (2 * n) ℂ := ⟨_, hy⟩
    have hy2 : y * y = a * b := Subtype.ext ((sq _).symm.trans hy1)
    refine ⟨(a * y⁻¹, y), Prod.ext (inv_mul_cancel_right a y) ?_⟩
    change (a * y⁻¹)⁻¹ * y = b
    rw [mul_inv, inv_inv, mul_assoc, hy2, inv_mul_cancel_left]

/-- P. 53: the image of (34) has index 2. -/
@[montpellier "146, 53"]
theorem index_range_toMu (hn : n ≠ 0) : (toMu n).range.index = 2 := by
  have : NeZero (2 * n) := ⟨mul_ne_zero two_ne_zero hn⟩
  have h1 := (toMu n).range.card_mul_index
  have h2 := (toMu n).ker.card_mul_index
  rw [Subgroup.index_ker, card_ker_toMu, ← h1, mul_comm] at h2
  exact (Nat.eq_of_mul_eq_mul_left Nat.card_pos h2).symm

variable (n) in
/-- P. 54, (36): the homomorphism `D⁺ × ℂ* → (ℂ*)^ω`, defined as (34). -/
@[montpellier "146, 54"]
def toUnits : rootsOfUnity (2 * n) ℂ × ℂˣ →* ℂˣ × ℂˣ where
  toFun a := (a.1 * a.2, (a.1 : ℂˣ)⁻¹ * a.2)
  map_one' := by simp
  map_mul' a b := Prod.ext (mul_mul_mul_comm _ _ _ _) (by
    change ((a.1 : ℂˣ) * b.1)⁻¹ * (a.2 * b.2) = _
    rw [mul_inv, mul_mul_mul_comm]
    rfl)

/-- P. 54, (37): the image of (36) is the set of the `(α, β)` with `(α β⁻¹)ⁿ = 1`. The kernel is
`{(1, 1), (-1, -1)}`, as for (34) (`ker_toUnits`). -/
@[montpellier "146, 54"]
theorem mem_range_toUnits_iff (a : ℂˣ × ℂˣ) : a ∈ (toUnits n).range ↔ (a.1 * a.2⁻¹) ^ n = 1 := by
  obtain ⟨a, b⟩ := a
  constructor
  · rintro ⟨⟨x, y⟩, h⟩
    obtain rfl : (x : ℂˣ) * y = a := congrArg Prod.fst h
    obtain rfl : (x : ℂˣ)⁻¹ * y = b := congrArg Prod.snd h
    change ((x : ℂˣ) * y * ((x : ℂˣ)⁻¹ * y)⁻¹) ^ n = 1
    have h1 : (x : ℂˣ) * y * ((x : ℂˣ)⁻¹ * y)⁻¹ = (x : ℂˣ) ^ 2 := by
      rw [mul_inv, inv_inv, mul_mul_mul_comm, mul_inv_cancel, mul_one, sq]
    rw [h1, ← pow_mul]
    exact x.property
  · intro h
    have h : (a * b⁻¹) ^ n = 1 := h
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((a * b⁻¹ : ℂˣ) : ℂ) two_pos
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact Units.ne_zero _ (hz.symm.trans (zero_pow two_ne_zero))
    have hx : Units.mk0 z hz0 ^ 2 = a * b⁻¹ := Units.ext hz
    refine ⟨(⟨Units.mk0 z hz0, by rw [mem_rootsOfUnity, pow_mul, hx, h]⟩,
      (Units.mk0 z hz0)⁻¹ * a), Prod.ext (mul_inv_cancel_left _ _) ?_⟩
    change (Units.mk0 z hz0)⁻¹ * ((Units.mk0 z hz0)⁻¹ * a) = b
    rw [← mul_assoc, ← mul_inv, ← sq, hx, mul_inv, inv_inv, inv_mul_cancel_comm]

/-- The kernel of (36). -/
theorem ker_toUnits (a : rootsOfUnity (2 * n) ℂ × ℂˣ) :
    a ∈ (toUnits n).ker ↔ a = 1 ∨ a = (⟨-1, neg_one_mem⟩, -1) := by
  obtain ⟨a, b⟩ := a
  constructor
  · intro h
    have h1 : (a : ℂˣ) * b = 1 := congrArg Prod.fst (h : toUnits n (a, b) = 1)
    have h2 : (a : ℂˣ)⁻¹ * b = 1 := congrArg Prod.snd (h : toUnits n (a, b) = 1)
    obtain rfl : (a : ℂˣ) = b := inv_mul_eq_one.1 h2
    obtain h4 | h4 := mul_self_eq_one_iff.1 (congrArg Units.val h1 : (a : ℂˣ).val * a.val = 1)
    · obtain rfl : a = 1 := Subtype.ext (Units.ext h4)
      exact .inl rfl
    · obtain rfl : a = ⟨-1, neg_one_mem⟩ := Subtype.ext (Units.ext (by simpa using h4))
      exact .inr rfl
  · rintro (h | h)
    · rw [h]
      exact one_mem _
    · rw [h]
      refine Prod.ext ?_ ?_ <;> apply Units.ext <;> simp [toUnits]

/-- P. 54: for `α`, `β` in `μ_{2n}` the conditions (35) and (37) are equivalent. -/
@[montpellier "146, 54"]
theorem conditions_iff {a b : ℂˣ} (hb : b ∈ rootsOfUnity (2 * n) ℂ) :
    (a * b⁻¹) ^ n = 1 ↔ (a * b) ^ n = 1 := by
  have h : b⁻¹ ^ n = b ^ n := by
    rw [inv_pow, inv_eq_iff_mul_eq_one, ← pow_add, ← two_mul]
    exact hb
  rw [mul_pow, mul_pow, h]

end Grothendieck.Folder146.Plane
