/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder140_4RealCovering
import Grothendieck.Attr

/-!
# Folder 88, page 11: the upper half-plane, homogeneous space of `SL(2, ℝ)/{±1}`

Page 11 lists the three simply connected surfaces with a transitive group of isometries; the third
is the half-plane of Poincaré, homogeneous space of `SL(2, ℝ)/{±1}`. The metric, the isometries and
the classification are not treated here.

* `p11_half_plane`: `SL(2, ℝ)` acts transitively on the half-plane, and only `±1` act trivially.
* `quotHomeo`: the half-plane is homeomorphic to `SL(2, ℝ)/SO(2)`, where `SO(2)` is the circle
  `rot` of folder 140-4, p. 229, and also the stabiliser of `i` (`stabilizer_I_eq`) and the group
  of the orthogonal matrices (`mem_range_rot_iff`).
* `modular_faithful`, `pslHom_injective`, `modular_proper`: `SL(2, ℤ)/{±1}` acts faithfully and
  properly on the half-plane.

The transitivity, the properness of the action of `SL(2, ℝ)` and the contractibility of the
half-plane are in Mathlib (`UpperHalfPlane`); Tau Ceti has the action of `PSL(2, ℝ)`
(`UpperHalfPlane.PSL.Action`, `UpperHalfPlane.ProperAction`). Except for `p11_half_plane`, the
statements are not on the page.

## References

* A. Grothendieck, folder 88, p. 11, facsimile; transcription `transcripts/88/batch-01.fr.tex`
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder88HalfPlane

open Folder140_4RealCovering
open Matrix (SpecialLinearGroup)
open Topology
open scoped MatrixGroups UpperHalfPlane

theorem smul_eq_iff (g : SL(2, ℝ)) (τ τ' : ℍ) :
    g • τ = τ' ↔ (g 0 0 : ℂ) * τ + g 0 1 = τ' * (g 1 0 * τ + g 1 1) := by
  rw [UpperHalfPlane.ext_iff, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  exact div_eq_iff (UpperHalfPlane.denom_ne_zero (SpecialLinearGroup.mapGL ℝ g) τ)

/-- `g` fixes `i` if and only if `g = (a, -c; c, a)`. -/
theorem smul_I_iff (g : SL(2, ℝ)) :
    g • UpperHalfPlane.I = UpperHalfPlane.I ↔ g 1 1 = g 0 0 ∧ g 0 1 = -g 1 0 := by
  rw [smul_eq_iff, Complex.ext_iff]
  simp only [UpperHalfPlane.coe_I, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, zero_add,
    Complex.add_im, Complex.mul_im, add_zero, zero_mul, zero_sub]
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor <;> linarith

/-- The circle `rot` in `SL(2, ℝ)` is the set of the matrices `(a, -c; c, a)`. -/
theorem mem_range_iff (g : SL(2, ℝ)) :
    g ∈ rot.range ↔ g 1 1 = g 0 0 ∧ g 0 1 = -g 1 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    change (iwM z 0 0).val 1 1 = (iwM z 0 0).val 0 0 ∧ (iwM z 0 0).val 0 1 = -(iwM z 0 0).val 1 0
    simp [iwM]
  · rintro ⟨h1, h2⟩
    have hd := g.det_coe
    rw [Matrix.det_fin_two, h1, h2] at hd
    have hz : ‖(⟨g 0 0, g 1 0⟩ : ℂ)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      linear_combination hd
    refine ⟨⟨_, mem_sphere_zero_iff_norm.2 hz⟩, Matrix.SpecialLinearGroup.ext _ _ fun i k => ?_⟩
    fin_cases i <;> fin_cases k
    · change g 0 0 * Real.exp 0 = g 0 0
      simp
    · change g 0 0 * 0 - g 1 0 * Real.exp (-0) = g 0 1
      simp [h2]
    · change g 1 0 * Real.exp 0 = g 1 0
      simp
    · change g 1 0 * 0 + g 0 0 * Real.exp (-0) = g 1 1
      simp [h1]

/-- The stabiliser of `i` is the circle `rot`. -/
theorem stabilizer_I_eq : MulAction.stabilizer SL(2, ℝ) UpperHalfPlane.I = rot.range := by
  ext g
  rw [MulAction.mem_stabilizer_iff, smul_I_iff, mem_range_iff]

/-- The circle `rot` is the group `SO(2)` of the orthogonal matrices of determinant `1`. -/
theorem mem_range_rot_iff (g : SL(2, ℝ)) : g ∈ rot.range ↔ g.val * g.val.transpose = 1 := by
  rw [mem_range_iff]
  have hd := g.det_coe
  rw [Matrix.det_fin_two] at hd
  rw [← Matrix.ext_iff, Fin.forall_fin_two, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.one_apply_eq, ne_eq,
    zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, h2] at hd ⊢
    exact ⟨⟨by linarith, by ring⟩, by ring, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, -, h4⟩
    have h : (g.val 0 0 - g.val 1 1) ^ 2 + (g.val 0 1 + g.val 1 0) ^ 2 = 0 := by
      linear_combination h1 + h4 - 2 * hd
    have h5 := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
    exact ⟨(sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h5.1)).symm,
      eq_neg_of_add_eq_zero_left (pow_eq_zero_iff two_ne_zero |>.1 h5.2)⟩

theorem neg_one_smul' (τ : ℍ) : (-1 : SL(2, ℝ)) • τ = τ := by
  rw [smul_eq_iff]
  simp

/-- **Page 11**, 3°: the half-plane of Poincaré is a homogeneous space of `SL(2, ℝ)/{±1}`: the
action of `SL(2, ℝ)` is transitive, and the elements which act trivially are `±1`. -/
@[montpellier "88, 11"]
theorem p11_half_plane : MulAction.IsPretransitive SL(2, ℝ) ℍ ∧
    ∀ g : SL(2, ℝ), (∀ τ : ℍ, g • τ = τ) ↔ g = 1 ∨ g = -1 := by
  refine ⟨inferInstance, fun g => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := (smul_I_iff g).1 (h _)
    have h3 := congrArg Complex.re ((smul_eq_iff g _ _).1 (h ⟨2 * Complex.I, by simp⟩))
    have hd := g.det_coe
    rw [Matrix.det_fin_two, h1, h2] at hd
    have h4 : g 0 1 = -4 * g 1 0 := by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, Complex.add_im, Complex.mul_im, Complex.re_ofNat,
        Complex.im_ofNat, sub_zero, zero_mul, add_zero, zero_add, zero_sub] at h3
      linear_combination h3
    have h5 : g 1 0 = 0 := by linarith
    rw [h5] at hd h2
    have h6 : (g 0 0 - 1) * (g 0 0 + 1) = 0 := by linear_combination hd
    rcases mul_eq_zero.1 h6 with h7 | h7
    · refine Or.inl (Matrix.SpecialLinearGroup.ext _ _ fun i k => ?_)
      fin_cases i <;> fin_cases k
      exacts [sub_eq_zero.1 h7, h2.trans neg_zero, h5, h1.trans (sub_eq_zero.1 h7)]
    · refine Or.inr (Matrix.SpecialLinearGroup.ext _ _ fun i k => ?_)
      have h8 := eq_neg_of_add_eq_zero_left h7
      fin_cases i <;> fin_cases k
      exacts [h8, h2, h5.trans neg_zero.symm, h1.trans h8]
  · rintro (rfl | rfl) τ
    · exact one_smul _ τ
    · exact neg_one_smul' τ

/-- The bijection of `SL(2, ℝ)/SO(2)` with the half-plane, `g ↦ g i`. -/
def quotEquiv : SL(2, ℝ) ⧸ rot.range ≃ ℍ :=
  Equiv.ofBijective
    (Quotient.lift (fun g : SL(2, ℝ) => g • UpperHalfPlane.I) fun g h hgh => by
      have h1 := QuotientGroup.leftRel_apply.1 hgh
      rw [← stabilizer_I_eq, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at h1
      exact h1.symm)
    ⟨by
      rintro ⟨g⟩ ⟨h⟩ hgh
      refine Quotient.sound (QuotientGroup.leftRel_apply.2 ?_)
      rw [← stabilizer_I_eq, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
      exact hgh.symm,
    fun τ => by
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I τ
      exact ⟨QuotientGroup.mk g, hg⟩⟩

theorem quotEquiv_mk (g : SL(2, ℝ)) :
    quotEquiv (QuotientGroup.mk g) = g • UpperHalfPlane.I := rfl

/-- The half-plane is homeomorphic to `SL(2, ℝ)/SO(2)`, by `g ↦ g i`. The map `g ↦ g i` is proper
(Mathlib), hence closed. -/
def quotHomeo : SL(2, ℝ) ⧸ rot.range ≃ₜ ℍ :=
  quotEquiv.toHomeomorphOfContinuousClosed
    (UpperHalfPlane.isProperMap_smul_I.continuous.quotient_lift _) (by
      intro C hC
      have h := UpperHalfPlane.isProperMap_smul_I.isClosedMap _
        (hC.preimage QuotientGroup.continuous_mk)
      refine (congrArg IsClosed ?_).mpr h
      ext τ
      constructor
      · rintro ⟨⟨g⟩, hg, rfl⟩
        exact ⟨g, hg, rfl⟩
      · rintro ⟨g, hg, rfl⟩
        exact ⟨_, hg, rfl⟩)

/-- `SL(2, ℝ)/SO(2)` is contractible, as the half-plane is (Mathlib). -/
theorem contractible_quot : ContractibleSpace (SL(2, ℝ) ⧸ rot.range) :=
  quotHomeo.contractibleSpace

/-! ### The modular group -/

theorem map_smul (g : SL(2, ℤ)) (τ : ℍ) :
    (g.map (Int.castRingHom ℝ) : SL(2, ℝ)) • τ = g • τ := by
  rw [UpperHalfPlane.ext_iff, UpperHalfPlane.coe_specialLinearGroup_apply,
    UpperHalfPlane.coe_specialLinearGroup_apply]
  rfl

/-- The elements of `SL(2, ℤ)` which act trivially on the half-plane are `±1`. -/
theorem modular_faithful (g : SL(2, ℤ)) : (∀ τ : ℍ, g • τ = τ) ↔ g = 1 ∨ g = -1 := by
  have h := p11_half_plane.2 (g.map (Int.castRingHom ℝ))
  simp only [map_smul] at h
  have hinj : Function.Injective (SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℝ)) := by
    intro a b hab
    refine Matrix.SpecialLinearGroup.ext _ _ fun i k => ?_
    have := congrArg (fun m : SL(2, ℝ) => m i k) hab
    exact Int.cast_injective (α := ℝ) this
  have h1 : g.map (Int.castRingHom ℝ) = 1 ↔ g = 1 := by
    rw [← hinj.eq_iff (b := 1), _root_.map_one]
  have h2 : g.map (Int.castRingHom ℝ) = -1 ↔ g = -1 := by
    rw [← hinj.eq_iff (b := -1)]
    refine Eq.congr_right (Matrix.SpecialLinearGroup.ext _ _ fun i k => ?_)
    fin_cases i <;> fin_cases k <;> simp
  rw [h, h1, h2]

/-- The action of `PSL(2, ℤ) = SL(2, ℤ)/{±1}` on the half-plane. -/
def pslHom : PSL(2, ℤ) →* Equiv.Perm ℍ :=
  QuotientGroup.lift _ (MulAction.toPermHom SL(2, ℤ) ℍ) fun g hg => by
    obtain ⟨r, hr, h⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 hg
    refine Equiv.ext ((modular_faithful g).2 ?_)
    rw [Fintype.card_fin] at hr
    rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one r (by rw [← sq, hr])) with rfl | rfl
    · refine Or.inl (Subtype.ext (h.symm.trans ?_))
      simp
    · refine Or.inr (Subtype.ext (h.symm.trans ?_))
      ext i k
      fin_cases i <;> fin_cases k <;> simp

theorem pslHom_mk (g : SL(2, ℤ)) (τ : ℍ) : pslHom (QuotientGroup.mk g) τ = g • τ := rfl

/-- `PSL(2, ℤ)` acts faithfully on the half-plane. -/
theorem pslHom_injective : Function.Injective pslHom := by
  refine (injective_iff_map_eq_one _).2 ?_
  rintro ⟨g⟩ hg
  refine (QuotientGroup.eq_one_iff g).2 (Matrix.SpecialLinearGroup.mem_center_iff.2 ?_)
  rcases (modular_faithful g).1 fun τ => DFunLike.congr_fun hg τ with rfl | rfl
  · exact ⟨1, one_pow _, by simp⟩
  · refine ⟨-1, by simp, ?_⟩
    ext i k
    fin_cases i <;> fin_cases k <;> simp

/-- The action of `SL(2, ℤ)` on the half-plane is proper: for `K` and `L` compact, there are
finitely many `g` such that `gK` meets `L`. -/
theorem modular_proper {K L : Set ℍ} (hK : IsCompact K) (hL : IsCompact L) :
    {g : SL(2, ℤ) | ((g • ·) '' K ∩ L).Nonempty}.Finite := by
  have h := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := 𝒮ℒ) hK hL
  let f : SL(2, ℤ) → 𝒮ℒ := fun g => ⟨SpecialLinearGroup.mapGL ℝ g, g, rfl⟩
  have hf : Function.Injective f := fun a b hab =>
    SpecialLinearGroup.mapGL_injective (congrArg Subtype.val hab)
  exact h.preimage (f := f) hf.injOn

end Grothendieck.Folder88HalfPlane
