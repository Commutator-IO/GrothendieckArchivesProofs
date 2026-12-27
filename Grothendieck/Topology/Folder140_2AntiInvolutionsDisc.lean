/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Group
public import TauCeti.Analysis.Complex.Conformal.UnitDisc.Homeomorph
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.UpperHalfPlane.Topology
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Grothendieck.Attr

/-!
# The antiholomorphic involutions of the disc and of the half-plane (folder 140-2, page 439)

Page 439 admits a « Lemme »: every anti-involution of the unit disc, or of `ℂ`, is conjugate to
`z ↦ z̄`; so the space of its fixed points is homeomorphic to `ℝ`, and is connected. On that page
an anti-involution of an oriented surface is a homeomorphism of order `2` which reverses the
orientation: the lemma is topological, and the page gives no proof of it. (In (4) the page
writes `sg(σ) = +1` for the anti-involutions, a slip for `−1`.)

We prove the case of the *antiholomorphic* involutions, which the page does not single out; there
the conjugation can be taken holomorphic.

* `lemme_disc`: for an antiholomorphic involution `σ` of the disc there is a holomorphic
  automorphism `E` with `E (σ z) = conj (E z)`;
* `fixed_disc`: the space of the fixed points of `σ` is homeomorphic to `ℝ`;
* `lemme_half_plane`: the same for the half-plane, with `τ ↦ -τ̄`. This one is ours.

The case of `ℂ` is in `Folder140_2AntiInvolutionsSphere`. The topological lemma is not proved here:
it needs the classification of the periodic homeomorphisms of the plane.

The proof. By the classification of the automorphisms of the disc, `σ z = conj (u (z - a)/(1 - āz))`
with `|u| = 1`. The involution then has the fixed point `a'/(1 + √(1 - |a'|²))`, where `a' = σ 0`,
and an automorphism brings this point to `0`; an antiholomorphic involution which fixes `0` is
`z ↦ v z̄`, and a rotation brings it to `z ↦ z̄`. The classification comes from the library
Tau Ceti; no file on the Weierstrass functions is used.

## References

* A. Grothendieck, folder 140-2 (*La Longue Marche à travers la théorie de Galois*),
  p. 439, facsimile
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_2AntiInvolutions

open Complex Metric Set TauCeti
open scoped ComplexConjugate UnitDisc UpperHalfPlane

/-! ### The disc -/

/-- The conjugation `z ↦ z̄` of the unit disc. -/
def starD : 𝔻 ≃ₜ 𝔻 where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  continuous_toFun := UnitDisc.isEmbedding_coe.continuous_iff.2
    (continuous_conj.comp UnitDisc.continuous_coe)
  continuous_invFun := UnitDisc.isEmbedding_coe.continuous_iff.2
    (continuous_conj.comp UnitDisc.continuous_coe)

@[simp] theorem starD_apply (z : 𝔻) : starD z = star z := rfl

/-- `σ : 𝔻 → 𝔻` is antiholomorphic: `z ↦ conj (σ z)` is the restriction to the disc of a function
which is holomorphic there. -/
def IsAntiholD (σ : 𝔻 → 𝔻) : Prop :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) ∧ ∀ z : 𝔻, conj (σ z : ℂ) = f z

/-- An involution of the disc, as a permutation. -/
def permD {σ : 𝔻 → 𝔻} (h : ∀ z, σ (σ z) = z) : Equiv.Perm 𝔻 := ⟨σ, σ, h, h⟩

theorem star_mul_mem {σ : 𝔻 → 𝔻} (h : ∀ z, σ (σ z) = z) (ha : IsAntiholD σ) :
    starD.toEquiv * permD h ∈ unitDiscAut := by
  obtain ⟨f, hf, hfσ⟩ := ha
  have hg : DifferentiableOn ℂ (fun z => conj (f (conj z))) (ball (0 : ℂ) 1) := fun z hz => by
    have hz' : conj z ∈ ball (0 : ℂ) 1 := by simpa using hz
    have h1 := (hf.differentiableAt (isOpen_ball.mem_nhds hz')).conj_conj
    rw [conj_conj] at h1
    exact h1.differentiableWithinAt
  have hgσ : ∀ z : 𝔻, ((σ (star z) : 𝔻) : ℂ) = conj (f (conj z)) := fun z => by
    have h1 := hfσ (star z)
    rw [UnitDisc.coe_star] at h1
    rw [← h1, conj_conj]
  have h1 : ∀ z : 𝔻, conj (f (conj (f z))) = z := fun z => by
    have h2 := hgσ (star (σ z))
    rw [star_star, h, UnitDisc.coe_star, hfσ] at h2
    exact h2.symm
  have h2 : ∀ z : 𝔻, f (conj (f (conj z))) = z := fun z => by
    have h2 := h1 (star z)
    rw [UnitDisc.coe_star] at h2
    rw [← conj_conj (f _), h2, conj_conj]
  obtain ⟨u, a, -, hu⟩ := exists_forall_unitDisc_eq_unitDiscStandardAutomorphismEquiv hf hg
    (mapsTo_ball_of_forall_unitDisc_coe_eq (e := fun z => star (σ z)) hfσ)
    (mapsTo_ball_of_forall_unitDisc_coe_eq (e := fun z => σ (star z)) hgσ)
    (fun z hz => h1 (.mk z (mem_ball_zero_iff.1 hz)))
    (fun z hz => h2 (.mk z (mem_ball_zero_iff.1 hz)))
  exact mem_unitDiscAut_iff.2 ⟨u, a, Equiv.ext fun z =>
    UnitDisc.coe_injective ((hfσ z).trans (hu z))⟩

/-- An antiholomorphic involution of the disc is `z ↦ conj (u (z - a)/(1 - āz))`, `|u| = 1`. -/
theorem exists_std {σ : 𝔻 → 𝔻} (h : ∀ z, σ (σ z) = z) (ha : IsAntiholD σ) :
    ∃ (u : Circle) (a : 𝔻), ∀ z, σ z = star (unitDiscStandardAutomorphismEquiv u a z) := by
  obtain ⟨u, a, hu⟩ := mem_unitDiscAut_iff.1 (star_mul_mem h ha)
  refine ⟨u, a, fun z => ?_⟩
  rw [← hu]
  exact (star_star _).symm

/-- An antiholomorphic involution of the disc has a fixed point (the middle of `0` and `σ 0`, for
the hyperbolic distance). -/
theorem exists_fixed {σ : 𝔻 → 𝔻} (h : ∀ z, σ (σ z) = z) (ha : IsAntiholD σ) : ∃ m, σ m = m := by
  obtain ⟨u, a, hu⟩ := exists_std h ha
  have h0 : σ a = 0 := by rw [hu, unitDiscStandardAutomorphismEquiv_self, UnitDisc.star_zero]
  have h1 : (a : ℂ) = conj ((u : ℂ) * -a) := by
    have h2 := congrArg UnitDisc.coe ((hu 0).symm.trans (by rw [← h0, h]))
    rw [UnitDisc.coe_star, coe_unitDiscStandardAutomorphismEquiv_apply] at h2
    simpa using h2.symm
  set q : ℝ := √(1 - ‖(a : ℂ)‖ ^ 2) with hq
  have ha1 := a.sq_norm_lt_one
  have hq0 : 0 < q := Real.sqrt_pos.2 (by linarith)
  have hq2 : q ^ 2 = 1 - ‖(a : ℂ)‖ ^ 2 := Real.sq_sqrt (by linarith)
  have hs : (0 : ℝ) < 1 / (1 + q) := by positivity
  have hs1 : 1 / (1 + q) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hm : ‖((1 / (1 + q) : ℝ) : ℂ) * a‖ < 1 := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg hs.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans_lt a.norm_lt_one
  refine ⟨.mk _ hm, UnitDisc.coe_injective ?_⟩
  rw [hu, UnitDisc.coe_star, coe_unitDiscStandardAutomorphismEquiv_apply, UnitDisc.coe_mk]
  have h3 : conj (a : ℂ) * a = ((1 - q ^ 2 : ℝ) : ℂ) := by
    rw [hq2, ← normSq_eq_conj_mul_self, normSq_eq_norm_sq]
    congr 1
    ring
  have hqC : (1 : ℂ) + q ≠ 0 := by exact_mod_cast (by linarith : (1 : ℝ) + q ≠ 0)
  have hqC0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have h4 : 1 - conj (a : ℂ) * (((1 / (1 + q) : ℝ) : ℂ) * a) = q := by
    rw [mul_left_comm, h3]
    push_cast
    field_simp
    ring
  rw [h4, show (u : ℂ) * ((((1 / (1 + q) : ℝ) : ℂ) * a - a) / q) =
    (u : ℂ) * -a * ((1 / (1 + q) : ℝ) : ℂ) by push_cast; field_simp; ring, map_mul, ← h1, 
    conj_ofReal, mul_comm]

/-- **Page 439**, « Lemme », for the disc and antiholomorphic involutions: the involution is
conjugate to `z ↦ z̄`, by a holomorphic automorphism `z ↦ u(z - a)/(1 - āz)` of the disc. -/
@[montpellier "140-2, 439"]
theorem lemme_disc {σ : 𝔻 → 𝔻} (h : ∀ z, σ (σ z) = z) (ha : IsAntiholD σ) :
    ∃ (u : Circle) (a : 𝔻), ∀ z, unitDiscStandardAutomorphismHomeomorph u a (σ z) =
      star (unitDiscStandardAutomorphismHomeomorph u a z) := by
  simp only [unitDiscStandardAutomorphismHomeomorph_apply]
  obtain ⟨m, hm⟩ := exists_fixed h ha
  set E := unitDiscStandardAutomorphismEquiv 1 m with hE
  have hE0 : E m = 0 := unitDiscStandardAutomorphismEquiv_self _ _
  -- `z ↦ conj (E z̄)` is an automorphism
  have h1 : starD.toEquiv * E * starD.toEquiv =
      unitDiscStandardAutomorphismEquiv 1 (star m) := by
    refine Equiv.ext fun z => UnitDisc.coe_injective ?_
    change conj ((E (star z) : 𝔻) : ℂ) = _
    rw [hE, coe_unitDiscStandardAutomorphismEquiv_apply,
      coe_unitDiscStandardAutomorphismEquiv_apply]
    simp
  have h2 : (starD.toEquiv * E * starD.toEquiv) * (starD.toEquiv * permD h) * E⁻¹ ∈
      unitDiscAut :=
    mul_mem (mul_mem (h1 ▸ unitDiscStandardAutomorphismEquiv_mem_unitDiscAut _ _)
      (star_mul_mem h ha)) (inv_mem (unitDiscStandardAutomorphismEquiv_mem_unitDiscAut _ _))
  obtain ⟨u, a, hu⟩ := mem_unitDiscAut_iff.1 h2
  have h3 : ∀ z, star (E (σ z)) = unitDiscStandardAutomorphismEquiv u a (E z) := by
    intro z
    rw [← hu]
    change _ = star (E (star (star (σ (E.symm (E z))))))
    rw [star_star, Equiv.symm_apply_apply]
  have h4 : a = 0 := by
    have h5 := h3 m
    rw [hm, hE0, UnitDisc.star_zero] at h5
    have h6 := (unitDiscStandardAutomorphismEquiv_self u a).trans h5
    exact (unitDiscStandardAutomorphismEquiv u a).injective h6
  subst h4
  obtain ⟨w, hw⟩ : ∃ w : Circle, w * w = u := by
    refine ⟨Circle.exp (arg u / 2), ?_⟩
    rw [← Circle.exp_add, add_halves]
    exact Circle.exp_arg u
  refine ⟨w, m, fun z => ?_⟩
  have h5 : ∀ z, unitDiscStandardAutomorphismEquiv w m z = w • E z := fun z => by
    rw [hE, unitDiscStandardAutomorphismEquiv_apply, unitDiscStandardAutomorphismEquiv_apply,
      one_smul]
  have h6 : E (σ z) = star (u • E z) := by
    rw [← star_star (E (σ z)), h3, unitDiscStandardAutomorphismEquiv_zero]
    rfl
  rw [h5, h5, h6]
  refine UnitDisc.coe_injective ?_
  have hww : (w : ℂ) * conj (w : ℂ) = 1 := by
    rw [mul_conj, Circle.normSq_coe, ofReal_one]
  rw [UnitDisc.coe_circle_smul, UnitDisc.coe_star, UnitDisc.coe_star, UnitDisc.coe_circle_smul,
    UnitDisc.coe_circle_smul, ← hw, Circle.coe_mul]
  simp only [map_mul]
  linear_combination conj (w : ℂ) * conj (E z : ℂ) * hww

/-- A homeomorphism which conjugates two maps identifies their fixed points. -/
def fixHomeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {σ : X → X} {τ : Y → Y}
    (φ : X ≃ₜ Y) (h : ∀ x, φ (σ x) = τ (φ x)) : {x // σ x = x} ≃ₜ {y // τ y = y} :=
  φ.subtype fun x => by rw [← h, φ.injective.eq_iff]

theorem re_mem_ball {z : 𝔻} (hz : star z = z) : (z : ℂ).re ∈ ball (0 : ℝ) 1 := by
  have h : (((z : ℂ).re : ℝ) : ℂ) = z := conj_eq_iff_re.1 (congrArg UnitDisc.coe hz)
  rw [mem_ball_zero_iff, ← norm_real, h]
  exact z.norm_lt_one

/-- The fixed points of `z ↦ z̄` in the disc: the interval `(-1, 1)`. -/
def fixStar : {z : 𝔻 // star z = z} ≃ₜ ball (0 : ℝ) 1 where
  toFun z := ⟨(z.val : ℂ).re, re_mem_ball z.property⟩
  invFun x := ⟨.mk (x.val : ℂ) (by
    rw [norm_real]; exact mem_ball_zero_iff.1 x.property),
    UnitDisc.coe_injective (conj_ofReal _)⟩
  left_inv z := Subtype.ext (UnitDisc.coe_injective
    (conj_eq_iff_re.1 (congrArg UnitDisc.coe z.property)))
  right_inv x := Subtype.ext (ofReal_re _)
  continuous_toFun := Continuous.subtype_mk (show Continuous fun z : {z : 𝔻 // star z = z} =>
    (z.val : ℂ).re from
      continuous_re.comp (UnitDisc.continuous_coe.comp continuous_subtypeVal)) fun z =>
        re_mem_ball z.property
  continuous_invFun := Continuous.subtype_mk (UnitDisc.isEmbedding_coe.continuous_iff.2
    (show Continuous fun x : ball (0 : ℝ) 1 => (x.val : ℂ) from
      continuous_ofReal.comp continuous_subtypeVal)) _

/-- **Page 439**, end of the « Lemme », for the disc and antiholomorphic involutions: the space of
the fixed points is homeomorphic to `ℝ`. -/
@[montpellier "140-2, 439"]
theorem fixed_disc {σ : 𝔻 → 𝔻} (h : ∀ z, σ (σ z) = z) (ha : IsAntiholD σ) :
    Nonempty ({z // σ z = z} ≃ₜ ℝ) := by
  obtain ⟨u, a, hu⟩ := lemme_disc h ha
  exact ⟨((fixHomeo _ hu).trans fixStar).trans Homeomorph.unitBall.symm⟩

/-! ### The half-plane -/

theorem add_I_ne_zero {z : ℂ} (hz : 0 < z.im) : z + I ≠ 0 := fun h => by
  have h1 := congrArg Complex.im h
  rw [add_im, I_im, zero_im] at h1
  linarith

theorem one_sub_ne_zero {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := fun h => by
  rw [← sub_eq_zero.1 h, norm_one] at hw
  exact lt_irrefl _ hw

theorem norm_cayley_lt {z : ℂ} (hz : 0 < z.im) : ‖(z - I) / (z + I)‖ < 1 := by
  rw [norm_div, div_lt_one (norm_pos_iff.2 (add_I_ne_zero hz)), ← sq_lt_sq₀ (norm_nonneg _)
    (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, add_re, add_im, I_re, I_im]
  nlinarith

theorem im_cayley_symm {w : ℂ} (hw : ‖w‖ < 1) : 0 < (I * (1 + w) / (1 - w)).im := by
  have h0 := normSq_pos.2 (one_sub_ne_zero hw)
  have h1 : normSq w < 1 := by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg w]
  rw [normSq_apply] at h1
  have h2 : (I * (1 + w) / (1 - w)).im = (1 - (w.re * w.re + w.im * w.im)) / normSq (1 - w) := by
    rw [div_im]
    simp only [mul_im, mul_re, add_re, add_im, sub_re, sub_im, one_re, one_im, I_re, I_im]
    ring
  rw [h2]
  exact div_pos (by linarith) h0

/-- The map `τ ↦ (τ - i)/(τ + i)` of the half-plane on the disc. -/
def cayley : ℍ ≃ₜ 𝔻 where
  toFun τ := .mk ((τ - I) / (τ + I)) (norm_cayley_lt τ.im_pos)
  invFun w := ⟨I * (1 + w) / (1 - w), im_cayley_symm w.norm_lt_one⟩
  left_inv τ := by
    have h := add_I_ne_zero τ.im_pos
    apply UpperHalfPlane.ext
    change I * (1 + ((τ : ℂ) - I) / (τ + I)) / (1 - ((τ : ℂ) - I) / (τ + I)) = τ
    have h1 : 1 - ((τ : ℂ) - I) / (τ + I) = 2 * I / (τ + I) := by field_simp; ring
    have h2 : 1 + ((τ : ℂ) - I) / (τ + I) = 2 * τ / (τ + I) := by field_simp; ring
    rw [h1, h2]
    field_simp
  right_inv w := by
    have h := one_sub_ne_zero w.norm_lt_one
    refine UnitDisc.coe_injective ?_
    change (I * (1 + (w : ℂ)) / (1 - w) - I) / (I * (1 + (w : ℂ)) / (1 - w) + I) = w
    have h1 : I * (1 + (w : ℂ)) / (1 - w) - I = 2 * I * w / (1 - w) := by field_simp; ring
    have h2 : I * (1 + (w : ℂ)) / (1 - w) + I = 2 * I / (1 - w) := by field_simp; ring
    rw [h1, h2]
    field_simp
  continuous_toFun := UnitDisc.isEmbedding_coe.continuous_iff.2
    (Continuous.div (by fun_prop) (by fun_prop) fun τ => add_I_ne_zero τ.im_pos)
  continuous_invFun := UpperHalfPlane.isEmbedding_coe.continuous_iff.2
    (Continuous.div (by fun_prop) (by fun_prop) fun w => one_sub_ne_zero w.norm_lt_one)

theorem coe_cayley (τ : ℍ) : (cayley τ : ℂ) = (τ - I) / (τ + I) := rfl
theorem coe_cayley_symm (w : 𝔻) : (cayley.symm w : ℂ) = I * (1 + w) / (1 - w) := rfl

/-- The reflection `τ ↦ -τ̄` of the half-plane. -/
def reflH (τ : ℍ) : ℍ := ⟨-conj (τ : ℂ), by simpa using τ.im_pos⟩

theorem cayley_reflH (τ : ℍ) : cayley (reflH τ) = star (cayley τ) := by
  refine UnitDisc.coe_injective ?_
  rw [UnitDisc.coe_star, coe_cayley, coe_cayley, map_div₀, map_sub, map_add, conj_I]
  change (-conj (τ : ℂ) - I) / (-conj (τ : ℂ) + I) = _
  rw [← neg_div_neg_eq]
  congr 1 <;> ring

/-- `σ : ℍ → ℍ` is antiholomorphic: `τ ↦ conj (σ τ)` is the restriction to the half-plane of a
function which is holomorphic there. -/
def IsAntiholH (σ : ℍ → ℍ) : Prop :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f {z | 0 < z.im} ∧ ∀ τ : ℍ, conj (σ τ : ℂ) = f τ

/-- `φ : ℍ → ℍ` is holomorphic, in the same sense. -/
def IsHolH (φ : ℍ → ℍ) : Prop :=
  ∃ f : ℂ → ℂ, DifferentiableOn ℂ f {z | 0 < z.im} ∧ ∀ τ : ℍ, (φ τ : ℂ) = f τ

theorem differentiableOn_cayley : DifferentiableOn ℂ (fun z => (z - I) / (z + I)) {z | 0 < z.im} :=
  (differentiableOn_id.sub_const I).div (differentiableOn_id.add_const I) fun _ hz =>
    add_I_ne_zero hz

theorem differentiableOn_cayley_symm :
    DifferentiableOn ℂ (fun w => I * (1 + w) / (1 - w)) (ball 0 1) :=
  ((differentiableOn_id.const_add 1).const_mul I).div (differentiableOn_id.const_sub 1)
    fun _ hw => one_sub_ne_zero (mem_ball_zero_iff.1 hw)

/-- An automorphism of the disc gives one of the half-plane. -/
theorem isHolH_conj {E : Equiv.Perm 𝔻} (hE : E ∈ unitDiscAut) :
    IsHolH fun τ => cayley.symm (E (cayley τ)) := by
  obtain ⟨u, a, rfl⟩ := mem_unitDiscAut_iff.1 hE
  have hf := differentiableOn_unitDiscStandardAutomorphismFormula u a
  have hfE := coe_unitDiscStandardAutomorphismEquiv_apply u a
  refine ⟨_, differentiableOn_cayley_symm.comp (hf.comp differentiableOn_cayley
    fun z hz => mem_ball_zero_iff.2 (norm_cayley_lt hz)) fun z hz => ?_, fun τ => ?_⟩
  · have h := hfE (.mk _ (norm_cayley_lt hz))
    rw [UnitDisc.coe_mk] at h
    refine mem_ball_zero_iff.2 ((congrArg norm h).symm.trans_lt ?_)
    exact UnitDisc.norm_lt_one _
  · rw [coe_cayley_symm, hfE]
    rfl

/-- The « Lemme » of page 439 for the half-plane and antiholomorphic involutions: the involution
is conjugate to the reflection `τ ↦ -τ̄`, by a holomorphic automorphism. -/
theorem lemme_half_plane {σ : ℍ → ℍ} (h : ∀ τ, σ (σ τ) = τ) (ha : IsAntiholH σ) :
    ∃ φ : ℍ ≃ₜ ℍ, IsHolH φ ∧ IsHolH φ.symm ∧ ∀ τ, φ (σ τ) = reflH (φ τ) := by
  have h1 : ∀ w, cayley (σ (cayley.symm (cayley (σ (cayley.symm w))))) = w := fun w => by
    rw [Homeomorph.symm_apply_apply, h, Homeomorph.apply_symm_apply]
  have h2 : IsAntiholD fun w => cayley (σ (cayley.symm w)) := by
    obtain ⟨f, hf, hfσ⟩ := ha
    have hm : MapsTo (fun w : ℂ => I * (1 + w) / (1 - w)) (ball 0 1) {z | 0 < z.im} :=
      fun w hw => im_cayley_symm (mem_ball_zero_iff.1 hw)
    have h3 := hf.comp differentiableOn_cayley_symm hm
    have h4 : ∀ w : 𝔻, conj (σ (cayley.symm w) : ℂ) = f (I * (1 + w) / (1 - w)) := fun w => by
      rw [hfσ, coe_cayley_symm]
    refine ⟨_, (h3.add_const I).div (h3.sub_const I) fun w hw h0 => ?_, fun w => ?_⟩
    · have h5 := h4 (.mk w (mem_ball_zero_iff.1 hw))
      rw [UnitDisc.coe_mk] at h5
      have h6 := add_I_ne_zero (σ (cayley.symm (.mk w (mem_ball_zero_iff.1 hw)))).im_pos
      refine h6 ((map_eq_zero (starRingEnd ℂ)).1 ?_)
      rw [map_add, conj_I, ← sub_eq_add_neg]
      exact (congrArg (· - I) h5).trans h0
    · rw [coe_cayley, map_div₀, map_sub, map_add, conj_I, h4, sub_neg_eq_add, ← sub_eq_add_neg]
      rfl
  obtain ⟨u, a, hu⟩ := lemme_disc h1 h2
  have hE := unitDiscStandardAutomorphismEquiv_mem_unitDiscAut u a
  refine ⟨(cayley.trans (unitDiscStandardAutomorphismHomeomorph u a)).trans cayley.symm,
    ?_, ?_, fun τ => ?_⟩
  · obtain ⟨f, hf, hfE⟩ := isHolH_conj hE
    exact ⟨f, hf, fun τ => (congrArg (fun w => ((cayley.symm w : ℍ) : ℂ))
      (unitDiscStandardAutomorphismHomeomorph_apply u a (cayley τ))).trans (hfE τ)⟩
  · obtain ⟨f, hf, hfE⟩ := isHolH_conj (inv_mem hE)
    exact ⟨f, hf, fun τ => (congrArg UpperHalfPlane.coe (by
      rw [Homeomorph.symm_apply_eq]
      change τ = cayley.symm (unitDiscStandardAutomorphismHomeomorph u a
        (cayley (cayley.symm ((unitDiscStandardAutomorphismEquiv u a).symm (cayley τ)))))
      rw [Homeomorph.apply_symm_apply, unitDiscStandardAutomorphismHomeomorph_apply,
        Equiv.apply_symm_apply, Homeomorph.symm_apply_apply])).trans (hfE τ)⟩
  · refine cayley.injective ?_
    rw [cayley_reflH]
    have h3 := hu (cayley τ)
    simp only [Homeomorph.symm_apply_apply] at h3
    simpa using h3

end Grothendieck.Folder140_2AntiInvolutions
