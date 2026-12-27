/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder140_2Tori
import Grothendieck.Attr

/-!
# Folder 140-2, pages 256, 257 and 562: the Teichmüller space of type `(1, 1)`

Page 256 defines the Teichmüller space `M̃_{g,ν}` as the quotient of the space of the conformal
structures on a surface of genus `g`, smooth for a fixed `C^∞` structure, by the identity component
of the group of the diffeomorphisms which fix `ν` points, and states Teichmüller's theorem: it is
homeomorphic to `ℂ^μ` with `μ = 3g - 3 + ν` for `2g + ν ≥ 3`.

Here the type is `(1, 1)`, and the space is that of the complex tori `ℂ/𝔓` with a direct basis of
`𝔓`, up to isomorphism (`Teich`). That every structure on the torus is isomorphic to some `ℂ/𝔓`, and
that two of them are equivalent under the identity component exactly when the bases of `𝔓` which
they define are homothetic, are not proved: `Teich` is not shown to be the quotient of page 256.

## Main results

* `teichHomeo`, `marked_iso_iff`: `Teich` is homeomorphic to the upper half-plane `ℍ` by
  `τ = ω₂/ω₁`; two tori with bases are isomorphic if and only if they have the same `τ`.
  `teichmuller_one_one`: `Teich` is homeomorphic to `ℂ^μ`, `μ = 3·1 - 3 + 1`.
* `marked_iso_origin`: the same with or without the condition that the origin be fixed (page 257,
  types `(1, 0)` and `(1, 1)`).
* `LinStruct.homeo`, `LinStruct.exists_smul_iff`: the space of the structures on `ℝ²/ℤ²` invariant
  by translation is homeomorphic to `ℍ`; two of them are transformed one into the other by
  `SL(2, ℤ)` if and only if the tori are isomorphic.
* `latticeEquiv`, `moduliEquiv`: the lattices up to homothety, and the complex tori up to
  isomorphism, correspond to the points of `ℍ/SL(2, ℤ)`.
* `coarseHomeo`, `torusEquiv`, `torusEquiv_mk`: `ℍ/SL(2, ℤ)` is homeomorphic to `ℂ` by `j = 1728 J`;
  this is, for the complex points only, the isomorphism of page 562 of the coarse moduli space of
  type `(1, 1)` with the affine line. `j_special`: `j = 0` for the group of automorphisms `ℤ/6`,
  `j = 2⁶·3³` for `ℤ/4`.
* `autEquiv`, `stabEquiv`, `card_pointedAut`: the automorphisms of `ℂ/𝔓` which fix the origin are
  the multiplications by the `a` with `a𝔓 = 𝔓`; for `𝔓 = ℤ + ℤτ` their group is isomorphic to the
  stabiliser of `τ` in `SL(2, ℤ)`; it is cyclic of order `2`, `4` or `6`.

That `J(τ)` determines `τ` up to `SL(2, ℤ)`, takes all values, and the two classes of points with a
non-trivial stabiliser are in `Folder62Modular` and `Folder62Inversion` (folder 62, pp. 91 and 92).
The orders of the stabilisers in `SL(2, ℤ)` are also in Tau Ceti
(`NumberTheory.Modular.Stabilizer`), as is the classification of the elliptic curves over `ℂ` by
lattices (`Elliptic.LatticeClassification`); neither is imported.

## References

* A. Grothendieck, folder 140-2 (*La Longue Marche à travers la théorie de Galois*), pp. 254–257
  and 562, facsimile
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_2Teichmuller

open Complex PeriodPair Filter Folder62Classical Folder62Jacobi Folder62Inversion Folder62Modular
  Folder62PeriodGroup Folder140_2Tori
open scoped Topology Manifold ContDiff MatrixGroups UpperHalfPlane

/-! ### The direct bases, up to homothety -/

/-- The direct bases `(ω₁, ω₂)` of `ℂ` over `ℝ`, that is the lattices of `ℂ` with a direct basis
over `ℤ`; direct means `Im(ω₂/ω₁) > 0`. -/
def DirectBasis : Type := {p : ℂ × ℂ // 0 < (p.2 / p.1).im}

namespace DirectBasis

/-- The topology of `ℂ × ℂ`. -/
instance : TopologicalSpace DirectBasis :=
  inferInstanceAs (TopologicalSpace {p : ℂ × ℂ // 0 < (p.2 / p.1).im})

/-- The first period. -/
def ω₁ (B : DirectBasis) : ℂ := B.val.1

/-- The second period. -/
def ω₂ (B : DirectBasis) : ℂ := B.val.2

theorem ext' {B B' : DirectBasis} (h₁ : B.ω₁ = B'.ω₁) (h₂ : B.ω₂ = B'.ω₂) : B = B' :=
  Subtype.ext (Prod.ext h₁ h₂)

theorem continuous_ω₁ : Continuous ω₁ := continuous_fst.comp continuous_subtypeVal

theorem continuous_ω₂ : Continuous ω₂ := continuous_snd.comp continuous_subtypeVal

theorem ω₁_ne_zero (B : DirectBasis) : B.ω₁ ≠ 0 := by
  intro h
  have h1 : 0 < (B.ω₂ / B.ω₁).im := B.property
  simp [h] at h1

/-- `τ = ω₂/ω₁`, in the upper half-plane. -/
def tau (B : DirectBasis) : ℍ := ⟨B.ω₂ / B.ω₁, B.property⟩

theorem coe_tau (B : DirectBasis) : (B.tau : ℂ) = B.ω₂ / B.ω₁ := rfl

theorem continuous_tau : Continuous tau :=
  UpperHalfPlane.isEmbedding_coe.continuous_iff.2
    (continuous_ω₂.div continuous_ω₁ ω₁_ne_zero)

/-- The basis `(c, cτ)`. -/
def mk' (c : ℂˣ) (τ : ℍ) : DirectBasis :=
  ⟨(c, c * τ), by rw [mul_div_cancel_left₀ _ c.ne_zero]; exact τ.im_pos⟩

theorem mk'_ω₁ (c : ℂˣ) (τ : ℍ) : (mk' c τ).ω₁ = c := rfl

theorem mk'_ω₂ (c : ℂˣ) (τ : ℍ) : (mk' c τ).ω₂ = c * τ := rfl

theorem tau_mk' (c : ℂˣ) (τ : ℍ) : (mk' c τ).tau = τ :=
  UpperHalfPlane.ext (mul_div_cancel_left₀ _ c.ne_zero)

/-- The pair of periods. -/
def pair (B : DirectBasis) : PeriodPair where
  ω₁ := B.ω₁
  ω₂ := B.ω₂
  indep := by
    have h := (tauPair B.tau B.tau.im_pos.ne').indep
    rw [LinearIndependent.pair_iff] at h ⊢
    intro x y hxy
    refine h x y (mul_left_cancel₀ B.ω₁_ne_zero ?_)
    simp only [tauPair, coe_tau, real_smul] at hxy ⊢
    rw [mul_zero, ← hxy]
    field_simp [B.ω₁_ne_zero]

/-- `ℂˣ` acts on the direct bases by the homotheties. -/
instance : MulAction ℂˣ DirectBasis where
  smul c B := ⟨(c * B.ω₁, c * B.ω₂), by
    rw [mul_div_mul_left _ _ c.ne_zero]; exact B.property⟩
  one_smul B := ext' (one_mul _) (one_mul _)
  mul_smul c d B := ext' (mul_assoc (c : ℂ) d _) (mul_assoc (c : ℂ) d _)

theorem smul_ω₁ (c : ℂˣ) (B : DirectBasis) : (c • B).ω₁ = c * B.ω₁ := rfl

theorem smul_ω₂ (c : ℂˣ) (B : DirectBasis) : (c • B).ω₂ = c * B.ω₂ := rfl

theorem tau_smul (c : ℂˣ) (B : DirectBasis) : (c • B).tau = B.tau :=
  UpperHalfPlane.ext (mul_div_mul_left _ _ c.ne_zero)

/-- A direct basis is given by `ω₁` and by `τ`. -/
def coords : DirectBasis ≃ₜ ℂˣ × ℍ where
  toFun B := (Units.mk0 B.ω₁ B.ω₁_ne_zero, B.tau)
  invFun p := mk' p.1 p.2
  left_inv B := ext' rfl (mul_div_cancel₀ _ B.ω₁_ne_zero)
  right_inv p := Prod.ext (Units.ext rfl) (tau_mk' _ _)
  continuous_toFun := by
    refine Continuous.prodMk (Units.isEmbedding_val₀.continuous_iff.2 ?_) continuous_tau
    exact continuous_ω₁
  continuous_invFun := by
    have h1 : Continuous fun p : ℂˣ × ℍ => ((p.1 : ℂˣ) : ℂ) :=
      Units.continuous_val.comp continuous_fst
    exact (h1.prodMk (h1.mul (UpperHalfPlane.continuous_coe.comp continuous_snd))).subtype_mk _

theorem coords_smul (c : ℂˣ) (B : DirectBasis) :
    coords (c • B) = (c * (coords B).1, (coords B).2) :=
  Prod.ext (Units.ext rfl) (tau_smul c B)

/-- Two direct bases have the same `τ` if and only if they are homothetic. -/
theorem tau_eq_iff {B B' : DirectBasis} : B.tau = B'.tau ↔ ∃ c : ℂˣ, c • B = B' := by
  refine ⟨fun h => ?_, fun ⟨c, h⟩ => h ▸ (tau_smul c B).symm⟩
  refine ⟨(coords B').1 * (coords B).1⁻¹, coords.injective ?_⟩
  rw [coords_smul, inv_mul_cancel_right]
  exact Prod.ext rfl h

end DirectBasis

/-- The space of the complex tori `ℂ/𝔓` with a direct basis of `𝔓`, up to
isomorphism. -/
abbrev Teich : Type := MulAction.orbitRel.Quotient ℂˣ DirectBasis

/-- `Teich` is homeomorphic to the upper half-plane, by `τ = ω₂/ω₁`. -/
def teichHomeo : Teich ≃ₜ ℍ where
  toFun := Quotient.lift DirectBasis.tau fun _ _ h => by
    obtain ⟨c, h⟩ := h
    exact (DirectBasis.tau_eq_iff.2 ⟨c, h⟩).symm
  invFun τ := Quotient.mk _ (DirectBasis.mk' 1 τ)
  left_inv := by
    rintro ⟨B⟩
    refine Quotient.sound ?_
    obtain ⟨c, h⟩ := DirectBasis.tau_eq_iff.1 (DirectBasis.tau_mk' 1 B.tau).symm
    exact ⟨c, h⟩
  right_inv τ := DirectBasis.tau_mk' 1 τ
  continuous_toFun := DirectBasis.continuous_tau.quotient_lift _
  continuous_invFun := by
    have h : Continuous fun τ : ℍ => DirectBasis.coords.symm (1, τ) := by fun_prop
    exact continuous_quotient_mk'.comp h

/-- The upper half-plane is homeomorphic to `ℂ`, by `x + iy ↦ x + i log y`. -/
def halfPlaneHomeo : ℍ ≃ₜ ℂ where
  toFun τ := τ.re + Real.log τ.im * I
  invFun z := ⟨z.re + Real.exp z.im * I, by simpa [-ofReal_exp] using Real.exp_pos z.im⟩
  left_inv τ := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [Real.exp_log τ.im_pos]
  right_inv z := by
    apply Complex.ext <;> simp [← UpperHalfPlane.coe_re, ← UpperHalfPlane.coe_im, -ofReal_exp]
  continuous_toFun := by
    have h := UpperHalfPlane.continuous_im.log fun τ => τ.im_pos.ne'
    have h' := UpperHalfPlane.continuous_re
    fun_prop
  continuous_invFun := UpperHalfPlane.isEmbedding_coe.continuous_iff.2 (by
    change Continuous fun z : ℂ => (z.re : ℂ) + Real.exp z.im * I
    fun_prop)

/-- **Page 256**, « Théorème (Teichmüller) », for the type `(1, 1)` and the space `Teich`: it is
homeomorphic to `ℂ^μ` where `μ = 3g - 3 + ν = 1`. `Teich` is the space of the complex tori `ℂ/𝔓`
with a direct basis of `𝔓`, up to isomorphism; its identification with the quotient by which the
page defines `M̃_{1,1}` is not proved. -/
@[montpellier "140-2, 256"]
theorem teichmuller_one_one : Nonempty (Teich ≃ₜ (Fin (3 * 1 - 3 + 1) → ℂ)) :=
  letI : Unique (Fin (3 * 1 - 3 + 1)) := inferInstanceAs (Unique (Fin 1))
  ⟨(teichHomeo.trans halfPlaneHomeo).trans (Homeomorph.funUnique _ ℂ).symm⟩

/-- Two tori `ℂ/𝔓`, `ℂ/𝔓'` with direct bases have the same `τ` if and only if there is an
isomorphism `z ↦ az + b` of the first on the second with `aω₁ = ω₁'`, `aω₂ = ω₂'`. (By
`Folder140_2Tori.affine_unique`, `a` is determined by the isomorphism.) -/
theorem marked_iso_iff (B B' : DirectBasis) :
    (∃ (f : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (Torus B.pair) (Torus B'.pair) ω) (a b : ℂ),
      (∀ z, f (proj B.pair z) = proj B'.pair (a * z + b)) ∧ a * B.ω₁ = B'.ω₁ ∧
        a * B.ω₂ = B'.ω₂) ↔ B.tau = B'.tau := by
  rw [DirectBasis.tau_eq_iff]
  constructor
  · rintro ⟨-, a, -, -, h1, h2⟩
    have ha : a ≠ 0 := fun h => B'.ω₁_ne_zero (by rw [← h1, h, zero_mul])
    exact ⟨Units.mk0 a ha, DirectBasis.ext' h1 h2⟩
  · rintro ⟨c, rfl⟩
    have hs : IsScaled c B.pair (c • B).pair := by
      intro x
      rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice]
      refine exists_congr fun m => exists_congr fun n => ?_
      change (m : ℂ) * (c * B.ω₁) + n * (c * B.ω₂) = c * x ↔ m * B.ω₁ + n * B.ω₂ = x
      rw [← mul_right_inj' c.ne_zero (b := (m : ℂ) * B.ω₁ + n * B.ω₂)]
      ring_nf
    exact ⟨mulDiffeo c.ne_zero hs, c, 0, fun z => by rw [mulDiffeo_proj, add_zero], rfl, rfl⟩

/-- **Page 257** (the types `(1, 0)` and `(1, 1)` have the same Teichmüller space): if there is an
isomorphism of `ℂ/𝔓` on `ℂ/𝔓'` which respects the bases, there is one which also sends `0` on `0`.
The hypothesis is the equality of the `τ`, equivalent by `marked_iso_iff` to that isomorphism.
This is for complex tori with bases, not for the quotients by which the page defines the two
spaces. -/
@[montpellier "140-2, 257"]
theorem marked_iso_origin {B B' : DirectBasis} (h : B.tau = B'.tau) :
    ∃ (f : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (Torus B.pair) (Torus B'.pair) ω) (a : ℂ), f 0 = 0 ∧
      (∀ z, f (proj B.pair z) = proj B'.pair (a * z)) ∧ a * B.ω₁ = B'.ω₁ ∧ a * B.ω₂ = B'.ω₂ := by
  obtain ⟨f, a, b, -, h1, h2⟩ := (marked_iso_iff B B').2 h
  have ha : a ≠ 0 := fun h => B'.ω₁_ne_zero (by rw [← h1, h, zero_mul])
  have hs : IsScaled a B.pair B'.pair := by
    intro x
    rw [PeriodPair.mem_lattice, PeriodPair.mem_lattice]
    refine exists_congr fun m => exists_congr fun n => ?_
    change (m : ℂ) * B'.ω₁ + n * B'.ω₂ = a * x ↔ m * B.ω₁ + n * B.ω₂ = x
    rw [← h1, ← h2, ← mul_right_inj' ha (b := (m : ℂ) * B.ω₁ + n * B.ω₂)]
    ring_nf
  refine ⟨mulDiffeo ha hs, a, ?_, mulDiffeo_proj ha hs, h1, h2⟩
  exact (mulDiffeo_proj ha hs 0).trans (congrArg (proj _) (mul_zero a))

/-! ### The modular group -/

/-- The lattice `ℤ + ℤτ`. -/
abbrev lat (τ : ℍ) : PeriodPair := tauPair τ τ.im_pos.ne'

theorem mem_lat {τ : ℍ} {x : ℂ} : x ∈ (lat τ).lattice ↔ ∃ m n : ℤ, (m : ℂ) + n * τ = x := by
  rw [PeriodPair.mem_lattice]
  change (∃ m n : ℤ, (m : ℂ) * 1 + n * τ = x) ↔ _
  simp only [mul_one]

theorem denom_ne (g : SL(2, ℤ)) (τ : ℍ) : (g 1 0 : ℂ) * τ + g 1 1 ≠ 0 := by
  intro h
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, zero_im, mul_eq_zero,
    UpperHalfPlane.coe_im, τ.im_pos.ne', or_false, Int.cast_eq_zero] at h1
  simp only [h1, Int.cast_zero, zero_mul, zero_add, intCast_re, zero_re, Int.cast_eq_zero] at h2
  simp [h1, h2] at hdet

theorem smul_eq_iff (g : SL(2, ℤ)) (τ τ' : ℍ) :
    g • τ = τ' ↔ (g 0 0 : ℂ) * τ + g 0 1 = τ' * (g 1 0 * τ + g 1 1) := by
  rw [UpperHalfPlane.ext_iff, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, ofReal_intCast]
  exact div_eq_iff (denom_ne g τ)

/-- If `τ' = (aτ + b)/(cτ + d)`, then `(cτ + d)(ℤ + ℤτ') = ℤ + ℤτ`. -/
theorem isScaled_denom {g : SL(2, ℤ)} {τ τ' : ℍ} (h : g • τ = τ') :
    IsScaled (g 1 0 * τ + g 1 1) (lat τ') (lat τ) := by
  have h0 := (smul_eq_iff g τ τ').1 h
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  have hdet' : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by exact_mod_cast hdet
  intro x
  rw [mem_lat, mem_lat]
  constructor
  · rintro ⟨m, n, hx⟩
    refine ⟨g 0 0 * m - g 0 1 * n, g 1 1 * n - g 1 0 * m, mul_left_cancel₀ (denom_ne g τ) ?_⟩
    rw [← hx]
    push_cast
    linear_combination (m + n * (τ : ℂ)) * hdet' -
      ((g 1 1 : ℂ) * n - g 1 0 * m) * h0
  · rintro ⟨m, n, rfl⟩
    refine ⟨m * g 1 1 + n * g 0 1, m * g 1 0 + n * g 0 0, ?_⟩
    push_cast
    linear_combination (n : ℂ) * h0

/-- Conversely, `t(ℤ + ℤτ') = ℤ + ℤτ` implies `τ' = (aτ + b)/(cτ + d)` and `t = cτ + d`, for an
element of `SL(2, ℤ)`. -/
theorem exists_of_isScaled {τ τ' : ℍ} {t : ℂ} (ht : t ≠ 0) (hs : IsScaled t (lat τ') (lat τ)) :
    ∃ g : SL(2, ℤ), g • τ = τ' ∧ (g 1 0 : ℂ) * τ + g 1 1 = t := by
  obtain ⟨N, n1, n2⟩ := exists_homothety (lat τ') ht
  obtain ⟨a, b, c, d, h2, h1, hdet⟩ := exists_unimodular (lattice_eq_of_isScaled ht hs n1 n2).symm
  rw [n1, show (lat τ').ω₁ = 1 from rfl, show (lat τ).ω₁ = 1 from rfl,
    show (lat τ).ω₂ = (τ : ℂ) from rfl, mul_one, mul_one] at h1
  rw [n2, show (lat τ').ω₂ = (τ' : ℂ) from rfl, show (lat τ).ω₁ = 1 from rfl,
    show (lat τ).ω₂ = (τ : ℂ) from rfl, mul_one] at h2
  have him := im_mul_conj a b c d τ
  rw [← h1, ← h2, mul_right_comm, mul_conj, im_ofReal_mul] at him
  have hpos : 0 < normSq t * (τ' : ℂ).im := mul_pos (normSq_pos.2 ht) τ'.im_pos
  have hdet1 : a * d - b * c = 1 := by
    refine hdet.resolve_right fun h' => ?_
    have h3 : 0 < (τ : ℂ).im := τ.im_pos
    rw [him, h'] at hpos
    push_cast at hpos
    linarith
  obtain ⟨g, g1, g2, g3, g4⟩ : ∃ g : SL(2, ℤ), g 0 0 = a ∧ g 0 1 = b ∧ g 1 0 = c ∧ g 1 1 = d :=
    ⟨⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact hdet1⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨g, (smul_eq_iff g τ τ').2 ?_, by rw [g3, g4, h1]⟩
  rw [g1, g2, g3, g4, ← h1, ← h2, mul_comm]

theorem isScaled_symm {L L' : PeriodPair} {a : ℂ} (ha : a ≠ 0) (h : IsScaled a L L') :
    IsScaled a⁻¹ L' L := fun x => by rw [← h, mul_inv_cancel_left₀ ha]

/-- `ℤ + ℤτ` and `ℤ + ℤτ'` are homothetic if and only if `τ' = gτ`, `g ∈ SL(2, ℤ)`. -/
theorem homothetic_iff (τ τ' : ℍ) :
    (∃ t : ℂ, t ≠ 0 ∧ IsScaled t (lat τ) (lat τ')) ↔ ∃ g : SL(2, ℤ), g • τ = τ' := by
  constructor
  · rintro ⟨t, ht, h⟩
    obtain ⟨g, hg, -⟩ := exists_of_isScaled (inv_ne_zero ht) (isScaled_symm ht h)
    exact ⟨g, hg⟩
  · rintro ⟨g, hg⟩
    exact ⟨_, inv_ne_zero (denom_ne g τ), isScaled_symm (denom_ne g τ) (isScaled_denom hg)⟩

/-- Every lattice is homothetic to some `ℤ + ℤτ`. -/
theorem exists_lat (L : PeriodPair) : ∃ (τ : ℍ) (t : ℂ), t ≠ 0 ∧ IsScaled t (lat τ) L := by
  have h0 := Folder62Classical.ω₁_ne_zero L
  rcases lt_or_gt_of_ne (im_div_ne_zero L) with h | h
  · refine ⟨⟨-(L.ω₂ / L.ω₁), by simpa using h⟩, L.ω₁, h0, fun x => ?_⟩
    rw [mem_lat, PeriodPair.mem_lattice]
    constructor
    · rintro ⟨m, n, hx⟩
      refine ⟨m, -n, mul_left_cancel₀ h0 ?_⟩
      rw [← hx]
      push_cast
      field_simp
    · rintro ⟨m, n, rfl⟩
      refine ⟨m, -n, ?_⟩
      push_cast
      field_simp
  · refine ⟨⟨L.ω₂ / L.ω₁, h⟩, L.ω₁, h0, fun x => ?_⟩
    rw [mem_lat, PeriodPair.mem_lattice]
    refine exists_congr fun m => exists_congr fun n => ?_
    change (m : ℂ) * L.ω₁ + n * L.ω₂ = L.ω₁ * x ↔ (m : ℂ) + n * (L.ω₂ / L.ω₁) = x
    rw [← mul_right_inj' h0 (b := (m : ℂ) + n * (L.ω₂ / L.ω₁))]
    field_simp

/-- A discrete subgroup of `ℂ` which generates `ℂ` over `ℝ` is the lattice of a pair of
periods. -/
theorem exists_pair (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∃ L : PeriodPair, L.lattice = Λ := by
  have hr : Module.finrank ℤ Λ = 2 := by rw [ZLattice.rank ℝ Λ, Complex.finrank_real_complex]
  have : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
  have : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
  let e : Module.Basis (Fin 2) ℤ Λ := Module.finBasisOfFinrankEq ℤ Λ hr
  let e' : Module.Basis (Fin 2) ℝ ℂ := e.ofZLatticeBasis ℝ Λ
  have he : ⇑e' = ![e' 0, e' 1] := by
    funext i
    fin_cases i <;> rfl
  refine ⟨⟨e' 0, e' 1, he ▸ e'.linearIndependent⟩, ?_⟩
  change Submodule.span ℤ {e' 0, e' 1} = Λ
  rw [← e.ofZLatticeBasis_span ℝ Λ]
  congr 1
  change _ = Set.range e'
  rw [he, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.insert_eq]
  rfl

/-! ### The lattices up to homothety -/

/-- The lattices of `ℂ`: the discrete subgroups which generate `ℂ` over `ℝ`. -/
def Lattice : Type := {Λ : Submodule ℤ ℂ // ∃ _ : DiscreteTopology Λ, IsZLattice ℝ Λ}

/-- The homothety of lattices: `Λ' = tΛ` with `t ≠ 0`. -/
def homothetySetoid : Setoid Lattice where
  r Λ Λ' := ∃ t : ℂˣ, ∀ x : ℂ, (t : ℂ) * x ∈ Λ'.val ↔ x ∈ Λ.val
  iseqv := ⟨fun _ => ⟨1, fun x => by rw [Units.val_one, one_mul]⟩,
    fun ⟨t, h⟩ => ⟨t⁻¹, fun x => by rw [← h, Units.mul_inv_cancel_left]⟩,
    fun ⟨t, h⟩ ⟨s, h'⟩ => ⟨s * t, fun x => by rw [Units.val_mul, mul_assoc, h', h]⟩⟩

/-- The lattice of a pair of periods. -/
def toLattice (L : PeriodPair) : Lattice := ⟨L.lattice, inferInstance, inferInstance⟩

/-- The lattices of `ℂ` up to homothety correspond to the points of `ℍ/SL(2, ℤ)`, `τ` corresponding
to `ℤ + ℤτ`. -/
def latticeEquiv : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ ≃ Quotient homothetySetoid :=
  Equiv.ofBijective
    (Quotient.lift (fun τ => Quotient.mk homothetySetoid (toLattice (lat τ))) fun τ τ' h => by
      obtain ⟨g, hg⟩ := h
      obtain ⟨t, ht, h⟩ := (homothetic_iff τ' τ).2 ⟨g, hg⟩
      exact (Quotient.sound (⟨Units.mk0 t ht, h⟩ :
        homothetySetoid.r (toLattice (lat τ')) (toLattice (lat τ)))).symm)
    ⟨by
      rintro ⟨τ⟩ ⟨τ'⟩ h
      obtain ⟨t, h⟩ : homothetySetoid.r _ _ := Quotient.exact h
      obtain ⟨g, hg⟩ := (homothetic_iff τ τ').1 ⟨t, t.ne_zero, h⟩
      exact (Quotient.sound (⟨g, hg⟩ : τ' ∈ MulAction.orbit SL(2, ℤ) τ)).symm,
    by
      rintro ⟨⟨Λ, h1, h2⟩⟩
      obtain ⟨L, rfl⟩ := exists_pair Λ
      obtain ⟨τ, t, ht, h⟩ := exists_lat L
      exact ⟨Quotient.mk _ τ, Quotient.sound ⟨Units.mk0 t ht, h⟩⟩⟩

theorem latticeEquiv_mk (τ : ℍ) :
    latticeEquiv (Quotient.mk _ τ) = Quotient.mk _ (toLattice (lat τ)) := rfl

/-! ### The complex tori up to isomorphism, and `j` -/

/-- Isomorphism of the complex tori `ℂ/𝔓`. -/
def torusSetoid : Setoid PeriodPair where
  r L L' := Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (Torus L) (Torus L') ω)
  iseqv := ⟨fun _ => ⟨Diffeomorph.refl _ _ _⟩, fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

/-- The isomorphism classes of complex tori correspond to the points of `ℍ/SL(2, ℤ)`. This is the
case of type `(1, 1)` over `ℂ` of (80), page 255, for the holomorphic isomorphisms; the model, the
complex tori `ℂ/𝔓`, is ours. In (82), page 256, the quotient is by the whole group `Γ_{1,1}`, which
also contains the classes reversing the orientation. -/
def moduliEquiv : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ ≃ Quotient torusSetoid :=
  Equiv.ofBijective
    (Quotient.lift (fun τ => Quotient.mk torusSetoid (lat τ)) fun τ τ' h => by
      obtain ⟨g, hg⟩ := h
      exact Quotient.sound (nonempty_diffeo_iff.2
        ((homothetic_iff τ' τ).2 ⟨g, hg⟩)) |>.symm)
    ⟨by
      rintro ⟨τ⟩ ⟨τ'⟩ h
      obtain ⟨g, hg⟩ := (homothetic_iff τ τ').1 (nonempty_diffeo_iff.1 (Quotient.exact h))
      exact (Quotient.sound (⟨g, hg⟩ : τ' ∈ MulAction.orbit SL(2, ℤ) τ)).symm,
    by
      rintro ⟨L⟩
      obtain ⟨τ, h⟩ := exists_lat L
      exact ⟨Quotient.mk _ τ, Quotient.sound (nonempty_diffeo_iff.2 h)⟩⟩

theorem continuous_Jτ : Continuous fun τ : ℍ => Jτ τ :=
  differentiableOn_Jτ.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
    fun τ => τ.im_pos

theorem isOpenMap_Jτ : IsOpenMap fun τ : ℍ => Jτ τ := by
  intro U hU
  have hH : IsOpen {z : ℂ | 0 < z.im} := UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hρ : 0 < Folder62Classical.ρ.im := by rw [ρ_im]; positivity
  rcases (differentiableOn_Jτ.analyticOnNhd hH).is_constant_or_isOpen
    (convex_halfSpace_im_gt 0).isPreconnected with ⟨w, hw⟩ | h
  · have h1 := hw I (by simp)
    have h2 := hw _ hρ
    rw [Jτ_values.1] at h1
    rw [Jτ_values.2, ← h1] at h2
    exact absurd h2 zero_ne_one
  · have h1 := h (UpperHalfPlane.coe '' U) (by rintro _ ⟨τ, -, rfl⟩; exact τ.im_pos)
      (UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU)
    rwa [Set.image_image] at h1

theorem Jτ_surjective : Function.Surjective fun τ : ℍ => Jτ τ := by
  intro a
  obtain ⟨τ, hτ, h⟩ := p91_J_surjective a
  refine ⟨⟨τ, hτ⟩, ?_⟩
  rw [J_eq_Jτ] at h
  simpa [tauPair] using h

/-- The function `j = 1728 J`. -/
def j (L : PeriodPair) : ℂ := 1728 * J L

theorem j_lat (τ : ℍ) : j (lat τ) = 1728 * Jτ τ := by
  rw [j, J_eq_Jτ]
  exact congrArg (fun z => 1728 * Jτ z) (div_one (τ : ℂ))

/-- The bijection of `ℍ/SL(2, ℤ)` with `ℂ` given by `j`. -/
def coarseEquiv : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ ≃ ℂ :=
    (Equiv.ofBijective
      (Quotient.lift (fun τ => 1728 * Jτ τ) fun τ τ' h => by
        obtain ⟨g, hg⟩ := h
        exact congrArg _ ((Jτ_eq_iff τ' τ).2 ⟨g, hg⟩).symm)
      ⟨by
        rintro ⟨τ⟩ ⟨τ'⟩ h
        obtain ⟨g, hg⟩ := (Jτ_eq_iff τ τ').1 (mul_left_cancel₀ (by norm_num) h)
        exact (Quotient.sound (⟨g, hg⟩ : τ' ∈ MulAction.orbit SL(2, ℤ) τ)).symm,
      fun a => by
        obtain ⟨τ, h⟩ := Jτ_surjective (a / 1728)
        refine ⟨Quotient.mk _ τ, ?_⟩
        change 1728 * Jτ τ = a
        rw [show Jτ τ = a / 1728 from h]
        ring⟩)

/-- `ℍ/SL(2, ℤ)` is homeomorphic to `ℂ`, by `j`. With `moduliEquiv`, this is for the complex points
the isomorphism (54) of page 562 between the coarse moduli space of type `(1, 1)` and the affine
line; the page states it over `ℤ`. The page also states the uniqueness of the isomorphism, once `0`
and the sign are fixed (see `j_special`); it is not treated. -/
@[montpellier "140-2, 562"]
def coarseHomeo : MulAction.orbitRel.Quotient SL(2, ℤ) ℍ ≃ₜ ℂ :=
  Equiv.toHomeomorphOfContinuousOpen coarseEquiv
    ((continuous_const.mul continuous_Jτ).quotient_lift _)
    (by
      intro U hU
      have h1 := (Homeomorph.mulLeft₀ (1728 : ℂ) (by norm_num)).isOpenMap _
        (isOpenMap_Jτ _ (hU.preimage continuous_quotient_mk'))
      refine (congrArg IsOpen ?_).mpr h1
      ext a
      constructor
      · rintro ⟨⟨τ⟩, hτ, rfl⟩
        exact ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩
        exact ⟨_, hτ, rfl⟩)

/-- The complex tori up to isomorphism correspond to the points of `ℂ`, by `j` (`torusEquiv_mk`). -/
def torusEquiv : Quotient torusSetoid ≃ ℂ := moduliEquiv.symm.trans coarseEquiv

theorem j_eq_iff {L L' : PeriodPair} : j L = j L' ↔
    Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (Torus L) (Torus L') ω) := by
  rw [nonempty_diffeo_iff, ← p92_J_eq_homothetic]
  exact mul_right_inj' (by norm_num)

theorem torusEquiv_mk (L : PeriodPair) : torusEquiv (Quotient.mk _ L) = j L := by
  obtain ⟨τ, h⟩ := exists_lat L
  have h1 := nonempty_diffeo_iff.2 h
  rw [← j_eq_iff.2 h1, j_lat, torusEquiv, Equiv.trans_apply]
  have h2 : moduliEquiv.symm (Quotient.mk _ L) = Quotient.mk _ τ :=
    (Equiv.symm_apply_eq _).2 (Quotient.sound h1).symm
  rw [h2]
  rfl

/-! ### The structures on `ℝ²/ℤ²` -/

/-- The complex structures on `ℝ²` compatible with its orientation: the real matrices `J` with
`J² = -1` such that `(e₁, Je₁)` is direct. They are the complex structures on `X₁ = ℝ²/ℤ²` which
are invariant by the translations and compatible with the orientation. -/
def LinStruct : Type := {J : Matrix (Fin 2) (Fin 2) ℝ // J * J = -1 ∧ 0 < J 1 0}

namespace LinStruct

/-- The topology of the space of the matrices. -/
instance : TopologicalSpace LinStruct :=
  inferInstanceAs (TopologicalSpace {J : Matrix (Fin 2) (Fin 2) ℝ // J * J = -1 ∧ 0 < J 1 0})

theorem pos (J : LinStruct) : 0 < J.val 1 0 := J.property.2

theorem entry_11 (J : LinStruct) : J.val 1 1 = -J.val 0 0 := by
  have h := congrFun (congrFun J.property.1 1) 0
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h
  simp only [Matrix.neg_apply, ne_eq, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne,
    neg_zero] at h
  have h1 : J.val 1 0 * (J.val 0 0 + J.val 1 1) = 0 := by linear_combination h
  linear_combination (mul_eq_zero.1 h1).resolve_left J.pos.ne'

theorem entry_mul (J : LinStruct) : J.val 0 1 * J.val 1 0 = -1 - J.val 0 0 ^ 2 := by
  have h := congrFun (congrFun J.property.1 0) 0
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h
  simp only [Matrix.neg_apply, Matrix.one_apply_eq] at h
  linear_combination h

/-- The point `σ = (-a + i)/c` of the upper half-plane, for `J = (a, b; c, -a)`. -/
def sigma (J : LinStruct) : ℍ := ⟨⟨-J.val 0 0 / J.val 1 0, 1 / J.val 1 0⟩, by
  have := J.pos
  change 0 < 1 / J.val 1 0
  positivity⟩

theorem sigma_mul (J : LinStruct) : (J.sigma : ℂ) * J.val 1 0 = -J.val 0 0 + I := by
  have h := J.pos.ne'
  have h1 : (J.sigma : ℂ) = ⟨-J.val 0 0 / J.val 1 0, 1 / J.val 1 0⟩ := rfl
  rw [h1]
  apply Complex.ext <;> simp [h]

/-- The structure with a given `σ`. -/
def ofSigma (σ : ℍ) : LinStruct :=
  ⟨!![-σ.re / σ.im, -(σ.re ^ 2 + σ.im ^ 2) / σ.im; 1 / σ.im, σ.re / σ.im], by
    have h := σ.im_pos.ne'
    constructor
    · ext i k
      fin_cases i <;> fin_cases k <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
    · have := σ.im_pos
      change 0 < 1 / σ.im
      positivity⟩

/-- The space of these structures is homeomorphic to the upper half-plane. -/
def homeo : LinStruct ≃ₜ ℍ where
  toFun := sigma
  invFun := ofSigma
  left_inv J := by
    have h := J.pos.ne'
    have h1 := J.entry_11
    have h2 := J.entry_mul
    refine Subtype.ext (Matrix.ext fun i k => ?_)
    fin_cases i <;> fin_cases k
    · change -(-J.val 0 0 / J.val 1 0) / (1 / J.val 1 0) = J.val 0 0
      field_simp
    · change -((-J.val 0 0 / J.val 1 0) ^ 2 + (1 / J.val 1 0) ^ 2) / (1 / J.val 1 0) = J.val 0 1
      field_simp
      linear_combination -h2
    · change 1 / (1 / J.val 1 0) = J.val 1 0
      field_simp
    · change -J.val 0 0 / J.val 1 0 / (1 / J.val 1 0) = J.val 1 1
      rw [h1]
      field_simp
  right_inv σ := by
    have h := σ.im_pos.ne'
    apply UpperHalfPlane.ext
    apply Complex.ext
    · change -(-σ.re / σ.im) / (1 / σ.im) = σ.re
      field_simp
    · change 1 / (1 / σ.im) = σ.im
      field_simp
  continuous_toFun := by
    have h : ∀ i k, Continuous fun J : LinStruct => J.val i k := fun i k =>
      continuous_subtypeVal.matrix_elem i k
    refine UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((h 0 0).neg.div (h 1 0) fun J => J.pos.ne').prodMk
        (continuous_const.div (h 1 0) fun J => J.pos.ne'))
  continuous_invFun := by
    have h1 := UpperHalfPlane.continuous_re
    have h2 := UpperHalfPlane.continuous_im
    have h3 : ∀ σ : ℍ, σ.im ≠ 0 := fun σ => σ.im_pos.ne'
    refine Continuous.subtype_mk (continuous_matrix fun i k => ?_) _
    fin_cases i <;> fin_cases k
    exacts [h1.neg.div h2 h3, ((h1.pow 2).add (h2.pow 2)).neg.div h2 h3,
      continuous_const.div h2 h3, h1.div h2 h3]

/-- The linear map `ℝ² → ℂ` which sends the basis on `1`, `σ`. -/
def linMap (σ : ℍ) (v : Fin 2 → ℝ) : ℂ := v 0 + v 1 * σ

/-- `(x, y) ↦ x + yσ` transports `J` on the multiplication by `i` if and only if `σ = σ(J)`. -/
theorem linMap_iff (J : LinStruct) (σ : ℍ) :
    (∀ v, linMap σ (J.val.mulVec v) = I * linMap σ v) ↔ σ = J.sigma := by
  have hs := J.sigma_mul
  have hc : (J.val 1 0 : ℂ) ≠ 0 := ofReal_ne_zero.2 J.pos.ne'
  have h1 : (J.val 1 1 : ℂ) = -J.val 0 0 := by exact_mod_cast J.entry_11
  have h2 : (J.val 0 1 : ℂ) * J.val 1 0 = -1 - J.val 0 0 ^ 2 := by exact_mod_cast J.entry_mul
  constructor
  · intro h
    have h3 := h ![1, 0]
    simp only [linMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, add_zero, ofReal_one, ofReal_zero, zero_mul] at h3
    refine UpperHalfPlane.ext (mul_right_cancel₀ hc ?_)
    linear_combination h3 - hs
  · rintro rfl v
    refine mul_left_cancel₀ hc ?_
    simp only [linMap, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    push_cast
    linear_combination ((v 0 : ℂ) * J.val 1 0 + v 1 * J.val 1 1 - I * v 1) * hs + v 1 * h2 +
      (v 1 * (-J.val 0 0 + I)) * h1 - (v 1 : ℂ) * I_sq

/-- `(x, y) ↦ x + yσ` sends `ℤ²` on `ℤ + ℤσ`. -/
theorem linMap_mem_iff (σ : ℍ) (v : Fin 2 → ℝ) :
    linMap σ v ∈ (lat σ).lattice ↔ ∀ i, ∃ n : ℤ, (n : ℝ) = v i := by
  rw [mem_lat, Fin.forall_fin_two]
  change (∃ m n : ℤ, (m : ℂ) + n * σ = v 0 + v 1 * σ) ↔ _
  constructor
  · rintro ⟨m, n, h⟩
    have h1 := congrArg Complex.im h
    have h2 := congrArg Complex.re h
    simp only [add_im, intCast_im, mul_im, intCast_re, zero_mul, add_zero, zero_add,
      ofReal_im, ofReal_re, mul_eq_mul_right_iff, UpperHalfPlane.coe_im, σ.im_pos.ne',
      or_false] at h1
    simp only [add_re, intCast_re, mul_re, intCast_im, zero_mul, sub_zero, ofReal_re,
      ofReal_im, h1, add_left_inj] at h2
    exact ⟨⟨m, h2⟩, n, h1⟩
  · rintro ⟨⟨m, h1⟩, n, h2⟩
    refine ⟨m, n, ?_⟩
    rw [← h1, ← h2]
    push_cast
    ring

/-- `g` as a real matrix. -/
def real (g : SL(2, ℤ)) : SL(2, ℝ) := g.map (Int.castRingHom ℝ)

/-- The structure `g J g⁻¹` transported by `g`, as a matrix. -/
def conj (g : SL(2, ℤ)) (J : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (real g).val * J * (real g)⁻¹.val

theorem conj_10 (g : SL(2, ℤ)) (J : Matrix (Fin 2) (Fin 2) ℝ) : conj g J 1 0 =
    (g 1 0 * J 0 0 + g 1 1 * J 1 0) * g 1 1 - (g 1 0 * J 0 1 + g 1 1 * J 1 1) * g 1 0 := by
  simp only [conj, real, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.map_apply_coe,
    Matrix.map_apply, eq_intCast, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

theorem conj_00 (g : SL(2, ℤ)) (J : Matrix (Fin 2) (Fin 2) ℝ) : conj g J 0 0 =
    (g 0 0 * J 0 0 + g 0 1 * J 1 0) * g 1 1 - (g 0 0 * J 0 1 + g 0 1 * J 1 1) * g 1 0 := by
  simp only [conj, real, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, Matrix.SpecialLinearGroup.map_apply_coe,
    Matrix.map_apply, eq_intCast, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

theorem det_real (g : SL(2, ℤ)) : (g 0 0 : ℝ) * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

theorem conj_10_pos (g : SL(2, ℤ)) (J : LinStruct) : 0 < conj g J.val 1 0 := by
  have h1 := J.entry_11
  have h2 := J.entry_mul
  have hd := det_real g
  have h3 : J.val 1 0 * conj g J.val 1 0 =
      (J.val 1 0 * g 1 1 + J.val 0 0 * g 1 0) ^ 2 + (g 1 0 : ℝ) ^ 2 := by
    rw [conj_10, h1]
    linear_combination -(g 1 0 : ℝ) ^ 2 * h2
  refine pos_of_mul_pos_right (a := J.val 1 0) ?_ J.pos.le
  rw [h3]
  rcases eq_or_ne (g 1 0 : ℝ) 0 with h | h
  · have h4 : (g 1 1 : ℝ) ≠ 0 := fun h' => by simp [h, h'] at hd
    rw [h, mul_zero, add_zero]
    exact add_pos_of_pos_of_nonneg (sq_pos_iff.2 (mul_ne_zero J.pos.ne' h4)) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_iff.2 h)

/-- The action of `SL(2, ℤ)`, the group of the automorphisms of `ℤ²` which preserve the
orientation, on the structures, by transport: `g J g⁻¹`. -/
instance : MulAction SL(2, ℤ) LinStruct where
  smul g J := ⟨conj g J.val, by
    refine ⟨?_, conj_10_pos g J⟩
    have h : (real g)⁻¹.val * (real g).val = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have h' : (real g).val * (real g)⁻¹.val = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    calc conj g J.val * conj g J.val
        = (real g).val * J.val * ((real g)⁻¹.val * (real g).val) * J.val * (real g)⁻¹.val := by
          simp only [conj, mul_assoc]
      _ = -1 := by
        rw [h, mul_one, mul_assoc (real g).val, J.property.1, mul_neg, mul_one, neg_mul, h']⟩
  one_smul J := Subtype.ext (by
    change (real 1).val * J.val * (real 1)⁻¹.val = J.val
    simp [real])
  mul_smul g h J := Subtype.ext (by
    change (real (g * h)).val * J.val * (real (g * h))⁻¹.val =
      (real g).val * ((real h).val * J.val * (real h)⁻¹.val) * (real g)⁻¹.val
    rw [show real (g * h) = real g * real h from map_mul _ _ _, mul_inv_rev,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    simp only [mul_assoc])

/-- The conjugate `(a, -b; -c, d)` of `(a, b; c, d)` by `diag(1, -1)`. -/
def flip (g : SL(2, ℤ)) : SL(2, ℤ) := ⟨!![g 0 0, -g 0 1; -g 1 0, g 1 1], by
  have h := g.det_coe
  rw [Matrix.det_fin_two] at h
  rw [Matrix.det_fin_two_of]
  linear_combination h⟩

theorem flip_flip (g : SL(2, ℤ)) : flip (flip g) = g := by
  refine Matrix.SpecialLinearGroup.ext _ _ fun i k => ?_
  fin_cases i <;> fin_cases k
  exacts [rfl, neg_neg _, neg_neg _, rfl]

/-- `σ(g J g⁻¹) = g' σ(J)`, where `g'` is the conjugate of `g` by `diag(1, -1)`. -/
theorem sigma_smul (g : SL(2, ℤ)) (J : LinStruct) : (g • J).sigma = flip g • J.sigma := by
  symm
  rw [smul_eq_iff]
  have hs := J.sigma_mul
  have hs' := (g • J).sigma_mul
  have e1 : (g • J).val 1 0 = conj g J.val 1 0 := rfl
  have e2 : (g • J).val 0 0 = conj g J.val 0 0 := rfl
  have hc : (J.val 1 0 : ℂ) ≠ 0 := ofReal_ne_zero.2 J.pos.ne'
  have hc' : ((g • J).val 1 0 : ℂ) ≠ 0 := ofReal_ne_zero.2 (g • J).pos.ne'
  have h1 : (J.val 1 1 : ℂ) = -J.val 0 0 := by exact_mod_cast J.entry_11
  have h2 : (J.val 0 1 : ℂ) * J.val 1 0 = -1 - J.val 0 0 ^ 2 := by exact_mod_cast J.entry_mul
  have hd : (g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0 = 1 := by exact_mod_cast det_real g
  have k0 : (conj g J.val 0 0 : ℂ) = (g 0 0 * J.val 0 0 + g 0 1 * J.val 1 0) * g 1 1 -
      (g 0 0 * J.val 0 1 - g 0 1 * J.val 0 0) * g 1 0 := by
    rw [conj_00]; push_cast; rw [h1]; ring
  have k1 : (conj g J.val 1 0 : ℂ) = (g 1 0 * J.val 0 0 + g 1 1 * J.val 1 0) * g 1 1 -
      (g 1 0 * J.val 0 1 - g 1 1 * J.val 0 0) * g 1 0 := by
    rw [conj_10]; push_cast; rw [h1]; ring
  refine mul_right_cancel₀ hc (mul_right_cancel₀ hc' ?_)
  change (((g 0 0 : ℤ) : ℂ) * J.sigma + ((-g 0 1 : ℤ) : ℂ)) * _ * _ =
    (g • J).sigma * (((-g 1 0 : ℤ) : ℂ) * J.sigma + ((g 1 1 : ℤ) : ℂ)) * _ * _
  rw [e1] at hs' ⊢
  rw [e2, k0] at hs'
  rw [k1] at hs' ⊢
  push_cast
  linear_combination ((g 0 0 : ℂ) * ((g 1 0 * J.val 0 0 + g 1 1 * J.val 1 0) * g 1 1 -
      (g 1 0 * J.val 0 1 - g 1 1 * J.val 0 0) * g 1 0) +
      (-((g 0 0 * J.val 0 0 + g 0 1 * J.val 1 0) * g 1 1 -
        (g 0 0 * J.val 0 1 - g 0 1 * J.val 0 0) * g 1 0) + I) * g 1 0) * hs -
    (-(g 1 0 : ℂ) * J.sigma * J.val 1 0 + g 1 1 * J.val 1 0) * hs' +
    (I * (g 1 1 * J.val 1 0 + g 1 0 * J.val 0 0) + g 1 0) * hd -
    g 1 0 * ((g 0 0 : ℂ) * g 1 1 - g 0 1 * g 1 0) * h2 + g 1 0 * I_sq

/-- For two structures `J`, `J'` on `X₁`, there is a `g ∈ SL(2, ℤ)` with `J' = g J g⁻¹` if and only
if the tori `ℂ/(ℤ + ℤσ)`, `ℂ/(ℤ + ℤσ')` are isomorphic. -/
theorem exists_smul_iff (J J' : LinStruct) : (∃ g : SL(2, ℤ), g • J = J') ↔
    Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (Torus (lat J.sigma)) (Torus (lat J'.sigma)) ω) := by
  rw [nonempty_diffeo_iff, homothetic_iff]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨flip g, (sigma_smul g J).symm⟩
  · rintro ⟨g, hg⟩
    refine ⟨flip g, homeo.injective ?_⟩
    change (flip g • J).sigma = J'.sigma
    rw [sigma_smul, flip_flip, hg]

end LinStruct

/-! ### The automorphisms -/

/-- The group of the `a ∈ ℂˣ` with `a𝔓 = 𝔓`. -/
def scal (L : PeriodPair) : Subgroup ℂˣ where
  carrier := {a | IsScaled a L L}
  one_mem' := fun x => by rw [Units.val_one, one_mul]
  mul_mem' {a b} ha hb x := by rw [Units.val_mul, mul_assoc, ha, hb]
  inv_mem' {a} ha := by
    have := isScaled_symm a.ne_zero ha
    rwa [← Units.val_inv_eq_inv_val] at this

theorem scal_eq {L L' : PeriodPair} {t : ℂ} (ht : t ≠ 0) (h : IsScaled t L L') :
    scal L = scal L' := by
  ext a
  constructor
  · intro ha x
    have h1 := h (t⁻¹ * x)
    rw [mul_inv_cancel_left₀ ht] at h1
    rw [h1, ← ha, ← h, mul_left_comm, mul_inv_cancel_left₀ ht]
  · intro ha x
    rw [← h, mul_left_comm, ha, h]

/-- The automorphisms of `ℂ/𝔓` which fix `0`. -/
def PointedAut (L : PeriodPair) : Type :=
  {f : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (Torus L) (Torus L) ω // f 0 = 0}

/-- The composition of automorphisms. -/
instance (L : PeriodPair) : Group (PointedAut L) where
  one := ⟨Diffeomorph.refl _ _ _, rfl⟩
  mul f g := ⟨g.val.trans f.val, (congrArg f.val g.property).trans f.property⟩
  inv f := ⟨f.val.symm, (congrArg f.val.symm f.property.symm).trans (f.val.symm_apply_apply 0)⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel f := Subtype.ext (Diffeomorph.ext fun x => f.val.symm_apply_apply x)

/-- Two automorphisms which agree on the classes of the `z ∈ ℂ` are equal. -/
theorem pointedAut_ext {L : PeriodPair} {f g : PointedAut L}
    (h : ∀ z, f.val (proj L z) = g.val (proj L z)) : f = g := by
  refine Subtype.ext (Diffeomorph.ext fun x => ?_)
  obtain ⟨z, rfl⟩ := proj_surjective x
  exact h z

theorem isScaled_of_mem {L : PeriodPair} {a : ℂˣ} (h : a ∈ scal L) : IsScaled a L L := h

/-- The automorphism `z ↦ az`, for `a𝔓 = 𝔓`. -/
def mulAut (L : PeriodPair) (a : scal L) : PointedAut L :=
  ⟨mulDiffeo a.val.ne_zero (isScaled_of_mem a.property),
    (mulDiffeo_proj a.val.ne_zero (isScaled_of_mem a.property) 0).trans
      (congrArg (proj L) (mul_zero _))⟩

theorem mulAut_proj (L : PeriodPair) (a : scal L) (z : ℂ) :
    (mulAut L a).val (proj L z) = proj L ((a.val : ℂ) * z) := rfl

theorem mulAut_mul (L : PeriodPair) (a b : scal L) :
    mulAut L (a * b) = mulAut L a * mulAut L b := by
  refine pointedAut_ext fun z => ?_
  change _ = (mulAut L a).val ((mulAut L b).val (proj L z))
  rw [mulAut_proj, mulAut_proj, mulAut_proj]
  exact congrArg (proj L) (mul_assoc _ _ _)

theorem mulAut_bijective (L : PeriodPair) : Function.Bijective (mulAut L) := by
  constructor
  · intro a b h
    refine Subtype.ext (Units.ext (affine_unique (L' := L) (b := 0) (b' := 0) fun z => ?_).1)
    have := congrArg (fun f : PointedAut L => f.val (proj L z)) h
    simpa only [mulAut_proj, add_zero] using this
  · intro f
    obtain ⟨a, b, ha, hs, h⟩ := diffeo_affine f.val
    refine ⟨⟨Units.mk0 a ha, hs⟩, pointedAut_ext fun z => ?_⟩
    have hb : b ∈ L.lattice := by
      have := h 0
      rw [proj_zero, f.property, mul_zero, zero_add] at this
      exact proj_eq_zero_iff.1 this.symm
    rw [h, proj_add_period hb, mulAut_proj]
    rfl

/-- The automorphisms of `(ℂ/𝔓, 0)` are the multiplications by the `a` with `a𝔓 = 𝔓`. -/
def autEquiv (L : PeriodPair) : scal L ≃* PointedAut L :=
  { Equiv.ofBijective _ (mulAut_bijective L) with map_mul' := mulAut_mul L }

theorem autEquiv_proj (L : PeriodPair) (a : scal L) (z : ℂ) :
    (autEquiv L a).val (proj L z) = proj L ((a.val : ℂ) * z) := rfl

/-- The stabiliser of `τ` in `SL(2, ℤ)` is isomorphic to the group of the `a` with
`a(ℤ + ℤτ) = ℤ + ℤτ`, by `g ↦ cτ + d`. -/
def stabEquiv (τ : ℍ) : MulAction.stabilizer SL(2, ℤ) τ ≃* scal (lat τ) :=
  MulEquiv.ofBijective
   ({ toFun := fun g => ⟨Units.mk0 _ (denom_ne g.val τ), isScaled_denom g.property⟩
      map_one' := by
        refine Subtype.ext (Units.ext ?_)
        simp
      map_mul' := fun g h => by
        refine Subtype.ext (Units.ext ?_)
        have h1 := (smul_eq_iff h.val τ τ).1 h.property
        have h2 : ∀ i, (g.val * h.val) 1 i = g.val 1 0 * h.val 0 i + g.val 1 1 * h.val 1 i :=
          fun i => by
            rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        change (((g.val * h.val) 1 0 : ℤ) : ℂ) * τ + ((g.val * h.val) 1 1 : ℤ) =
          ((g.val 1 0 : ℂ) * τ + g.val 1 1) * ((h.val 1 0 : ℂ) * τ + h.val 1 1)
        rw [h2, h2]
        push_cast
        linear_combination (g.val 1 0 : ℂ) * h1 } :
      MulAction.stabilizer SL(2, ℤ) τ →* scal (lat τ))
    ⟨(injective_iff_map_eq_one _).2 fun g hg => by
      have h1 : (g.val 1 0 : ℂ) * τ + g.val 1 1 = 1 :=
        congrArg (fun a : scal (lat τ) => (a.val : ℂ)) hg
      have h2 := (smul_eq_iff g.val τ τ).1 g.property
      rw [h1, mul_one] at h2
      have key : ∀ m n : ℤ, (m : ℂ) * τ + n = 0 → m = 0 ∧ n = 0 := by
        intro m n h
        have h3 := congrArg Complex.im h
        have h4 := congrArg Complex.re h
        simp only [add_im, mul_im, intCast_re, intCast_im, zero_mul, add_zero, zero_im,
          mul_eq_zero, UpperHalfPlane.coe_im, τ.im_pos.ne', or_false, Int.cast_eq_zero] at h3
        simp only [h3, Int.cast_zero, zero_mul, zero_add, intCast_re, zero_re,
          Int.cast_eq_zero] at h4
        exact ⟨h3, h4⟩
      obtain ⟨e1, e2⟩ := key (g.val 1 0) (g.val 1 1 - 1) (by
        push_cast; linear_combination h1)
      obtain ⟨e3, e4⟩ := key (g.val 0 0 - 1) (g.val 0 1) (by
        push_cast; linear_combination h2)
      refine Subtype.ext (Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_)
      fin_cases i <;> fin_cases j
      exacts [sub_eq_zero.1 e3, e4, e1, sub_eq_zero.1 e2],
    fun a => by
      obtain ⟨g, h1, h2⟩ := exists_of_isScaled a.val.ne_zero a.property
      exact ⟨⟨g, h1⟩, Subtype.ext (Units.ext h2)⟩⟩

theorem card_stabilizer_smul (g : SL(2, ℤ)) (τ : ℍ) :
    Nat.card (MulAction.stabilizer SL(2, ℤ) (g • τ)) =
      Nat.card (MulAction.stabilizer SL(2, ℤ) τ) :=
  (Nat.card_congr (MulAction.stabilizerEquivStabilizer (rfl : g • τ = g • τ)).toEquiv).symm

theorem card_stabilizer_of_finset {τ : ℍ} (s : Finset SL(2, ℤ))
    (h : ∀ g : SL(2, ℤ), g • τ = τ ↔ g ∈ s) :
    Nat.card (MulAction.stabilizer SL(2, ℤ) τ) = s.card := by
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight h)

/-- The order of the stabiliser of `τ`: `4` for the class of `i`, `6` for that of `½ + i√3/2`,
otherwise `2`. -/
theorem card_stabilizer (τ : ℍ) : Nat.card (MulAction.stabilizer SL(2, ℤ) τ) =
    if Jτ τ = 1 then 4 else if Jτ τ = 0 then 6 else 2 := by
  have hI : Jτ (UpperHalfPlane.I : ℍ) = 1 := Jτ_values.1
  have hρ : Jτ (ρH : ℍ) = 0 := Jτ_values.2
  split_ifs with h1 h0
  · obtain ⟨g, rfl⟩ := (Jτ_eq_iff _ τ).1 (hI.trans h1.symm)
    rw [card_stabilizer_smul, card_stabilizer_of_finset _ fun _ => ModularGroup.stabilizer_I]
    decide
  · obtain ⟨g, rfl⟩ := (Jτ_eq_iff _ τ).1 (hρ.trans h0.symm)
    rw [card_stabilizer_smul, ρH_eq, card_stabilizer_smul,
      card_stabilizer_of_finset _ fun _ => ModularGroup.stabilizer_ρ]
    decide
  · have hd : ¬ IsDouble τ := by
      rw [p92_two_classes.1, ← Jτ_eq_iff, ← Jτ_eq_iff, hI, hρ]
      exact fun h => h.elim (fun h => h1 h.symm) fun h => h0 h.symm
    rw [card_stabilizer_of_finset {1, -1} fun g => ?_]
    · decide
    · rw [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hg
        by_contra h
        rw [not_or] at h
        exact hd ⟨g, h.1, h.2, hg⟩
      · rintro (rfl | rfl)
        · exact one_smul _ τ
        · rw [ModularGroup.SL_neg_smul, one_smul]

/-- The order of the group of the automorphisms of `(ℂ/𝔓, 0)`. -/
theorem card_pointedAut (L : PeriodPair) : Nat.card (PointedAut L) =
    if j L = 1728 then 4 else if j L = 0 then 6 else 2 := by
  obtain ⟨τ, t, ht, h⟩ := exists_lat L
  have h1 : j L = 1728 * Jτ τ := by
    rw [← j_lat, j_eq_iff.2 (nonempty_diffeo_iff.2 ⟨t, ht, h⟩)]
  rw [← Nat.card_congr (autEquiv L).toEquiv, ← scal_eq ht h,
    ← Nat.card_congr (stabEquiv τ).toEquiv, card_stabilizer, h1]
  simp

instance (L : PeriodPair) : Finite (PointedAut L) := by
  refine Nat.finite_of_card_ne_zero ?_
  rw [card_pointedAut]
  split_ifs <;> norm_num

instance (L : PeriodPair) : IsCyclic (PointedAut L) := by
  have : Finite (scal L) := Finite.of_equiv _ (autEquiv L).symm.toEquiv
  exact isCyclic_of_surjective (autEquiv L) (autEquiv L).surjective

/-- The group of the automorphisms of `(ℂ/𝔓, 0)` is cyclic of order `n` if and only if it has `n`
elements. -/
theorem nonempty_mulEquiv_iff (L : PeriodPair) (n : ℕ) :
    Nonempty (PointedAut L ≃* Multiplicative (ZMod n)) ↔ Nat.card (PointedAut L) = n := by
  constructor
  · rintro ⟨f⟩
    rw [Nat.card_congr f.toEquiv]
    exact Nat.card_zmod n
  · intro h
    exact ⟨mulEquivOfCyclicCardEq (h.trans (Nat.card_zmod n).symm)⟩

/-- **Page 562**, over `ℂ`: the elliptic curves whose group of automorphisms is `ℤ/6` are those with
`j = 0`, and those with the group `ℤ/4` are at the value `2^a·3^b`, `a, b ≥ 1`, of `j`. The page
does not give `a`; a margin gives `b = 3`, which page 563 proves. Here `a = 6`. -/
@[montpellier "140-2, 562"]
theorem j_special (L : PeriodPair) :
    (j L = 0 ↔ Nonempty (PointedAut L ≃* Multiplicative (ZMod 6))) ∧
      (j L = 2 ^ 6 * 3 ^ 3 ↔ Nonempty (PointedAut L ≃* Multiplicative (ZMod 4))) := by
  rw [nonempty_mulEquiv_iff, nonempty_mulEquiv_iff, card_pointedAut,
    show (2 ^ 6 * 3 ^ 3 : ℂ) = 1728 by norm_num]
  constructor
  · constructor
    · intro h
      simp [h]
    · intro h
      by_contra h2
      rw [ite_eq_right h2] at h
      split_ifs at h <;> omega
  · constructor
    · intro h
      simp [h]
    · intro h
      by_contra h1
      rw [ite_eq_right h1] at h
      split_ifs at h <;> omega

end Grothendieck.Folder140_2Teichmuller
