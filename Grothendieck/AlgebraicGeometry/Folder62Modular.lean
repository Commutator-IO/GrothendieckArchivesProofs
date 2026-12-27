/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.AlgebraicGeometry.Folder62Classical
public import Grothendieck.AlgebraicGeometry.Folder62Inversion
public import Grothendieck.AlgebraicGeometry.Folder62Jacobi
public import Grothendieck.AlgebraicGeometry.Folder62JacobiComplements
public import Grothendieck.AlgebraicGeometry.Folder62JacobiModulus
import Grothendieck.Attr

/-!
# Folder 62, page 92: the modular function `J`

* `J(τ)` determines `τ` up to `SL(2, ℤ)` (`p92_J_eq_iff`), and the group of periods up to a
  homothety (`p92_J_eq_homothetic`); `g₂` and `g₃` determine the group of periods
  (`lattice_eq_of_g₂_g₃`).
* `J` is injective near `τ` if and only if `τ` is fixed by no element of `SL(2, ℤ)` other than
  `±1` (`p92_locally_injective`).
* The fixed points form two classes, that of `i` and that of `½ + i√3/2` (`p92_two_classes`).
* `g₂ = 0` on the class of `½ + i√3/2` only, `g₃ = 0` on that of `i` only (`p92_g₂_g₃_zero`).
* `J'(τ) = 0` if and only if `J(τ)` is `J(i) = 1` or `J(½ + i√3/2) = 0`
  (`p92_singular_values`). The page exchanges the values `0` and `1`
  (`Folder62Classical.p92_J_square`, `p92_J_hexagonal`).

The page says that the first point is checked « très facilement ». Here `g₂`, `g₃` give the `eᵢ`, a
homothety brings to `e₂ − e₁ = 1`, and the function `sn`, which depends on `k²` only, has the
periods of `℘` as its zeros. For the derivative, `J' = −2πi·E₄²E₆/(1728Δ)` from Ramanujan's
formulas (Mathlib).

## References

* A. Grothendieck, folder 62, p. 92; transcription `transcripts/62/batch-05.fr.tex`; modernised
  reading `transcripts/62/62.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder62Modular

open Complex PeriodPair Filter Folder62Classical Folder62Zeta Folder62Jacobi Folder62Inversion
open scoped Real Topology MatrixGroups Modular

/-! ### `g₂` and `g₃` determine the lattice -/

/-- For two lattices with `e₂ − e₁ = 1` and the same `k²`, the first is contained in the second:
they have the same `sn` (`p65_independent`), whose zeros are the periods. -/
theorem lattice_le_of_k₁_sq {L L' : PeriodPair} (hL : IsLegendre L) (hL' : IsLegendre L')
    (hk : k₁ L ^ 2 = k₁ L' ^ 2) : L.lattice ≤ L'.lattice := by
  have A := (triple L).ha
  have A' := (triple L').ha
  have hcount : ∀ M : PeriodPair, {w : ℂ | w + hω₁ M ∈ M.lattice}.Countable := fun M =>
    (Set.countable_coe_iff.1 (countable_of_Lindelof_of_discrete (X := M.lattice))).preimage
      (add_left_injective (hω₁ M))
  have c1 := (differentiable_weierstrassSigma L).continuous
  have c2 := (differentiable_weierstrassSigma L').continuous
  have c3 := (differentiable_sigmaAt (L := L) (hω₁ L)).continuous
  have c4 := (differentiable_sigmaAt (L := L') (hω₁ L')).continuous
  have key := Continuous.ext_on (((hcount L).union (hcount L')).dense_compl ℂ)
    (f := fun z => weierstrassSigma L z * sigmaAt L' (hω₁ L') z)
    (g := fun z => weierstrassSigma L' z * sigmaAt L (hω₁ L) z)
    (c1.mul c4) (c2.mul c3) (by
      intro z hz
      have h1 : z + hω₁ L ∉ L.lattice := fun h => hz (Or.inl h)
      have h2 : z + hω₁ L' ∉ L'.lattice := fun h => hz (Or.inr h)
      have h := Folder62JacobiComplements.p65_independent hL hL' hk h1 h2
      rw [sn₁, sn₁, snAt, snAt, div_eq_div_iff (fun h => h1 (A.sigmaAt_eq_zero_iff.1 h))
        (fun h => h2 (A'.sigmaAt_eq_zero_iff.1 h))] at h
      exact h)
  intro x hx
  have h := congrFun key x
  rw [(weierstrassSigma_eq_zero_iff L).2 hx, zero_mul, eq_comm, mul_eq_zero,
    or_iff_left (sigmaAt_ne_zero_of_mem hx)] at h
  exact (weierstrassSigma_eq_zero_iff L').1 h

/-- Two lattices with `e₂ − e₁ = 1` and the same `k²` are equal. -/
theorem lattice_eq_of_k₁_sq {L L' : PeriodPair} (hL : IsLegendre L) (hL' : IsLegendre L')
    (hk : k₁ L ^ 2 = k₁ L' ^ 2) : L.lattice = L'.lattice :=
  le_antisymm (lattice_le_of_k₁_sq hL hL' hk) (lattice_le_of_k₁_sq hL' hL hk.symm)

/-- `e₁` and `e₂` determine the lattice. -/
theorem lattice_eq_of_e {L L' : PeriodPair} (h1 : e₁ L = e₁ L') (h2 : e₂ L = e₂ L') :
    L.lattice = L'.lattice := by
  obtain ⟨M, hM⟩ := IsAlgClosed.exists_pow_nat_eq (e₁ L - e₂ L) (n := 2) two_pos
  have h3 : e₃ L = e₃ L' := by
    have s : e₁ L + e₂ L + e₃ L = 0 := (triple L).e_sum.1
    have s' : e₁ L' + e₂ L' + e₃ L' = 0 := (triple L').e_sum.1
    linear_combination s - s' - h1 - h2
  obtain ⟨N, -, -, -, hs, hN, hk, -⟩ := p95_weierstrass_legendre L hM
  obtain ⟨N', -, -, -, hs', hN', hk', -⟩ := p95_weierstrass_legendre L' (M := M)
    (by rw [hM, h1, h2])
  have h := lattice_eq_of_k₁_sq hN hN' (by rw [hk, hk', h1, h2, h3])
  ext x
  rw [← hs, ← hs', h]

/-- `℘` depends on the lattice only. -/
theorem weierstrassP_eq_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) {z : ℂ}
    (hz : z ∉ L.lattice) : ℘[L'] z = ℘[L] z :=
  weierstrassP_eq_of_isScaled_one (fun x => by rw [one_mul, h]) hz

/-- A change of basis, on the half-periods. -/
theorem exists_basis_half (L : PeriodPair) {a b c d : ℤ} (h : (a * d - b * c) ^ 2 = 1) :
    ∃ M : PeriodPair, M.lattice = L.lattice ∧ e₁ M = ℘[L] (a * hω₁ L + b * hω₂ L) ∧
      e₂ M = ℘[L] (c * hω₁ L + d * hω₂ L) := by
  obtain ⟨M, h1, h2, hs⟩ := exists_basis L h
  have hM : L.lattice = M.lattice := by
    ext x; rw [← hs, one_mul]
  have w1 : hω₁ M = a * hω₁ L + b * hω₂ L := by rw [hω₁, hω₁, hω₂, h1]; ring
  have w2 : hω₂ M = c * hω₁ L + d * hω₂ L := by rw [hω₂, hω₁, hω₂, h2]; ring
  refine ⟨M, hM.symm, ?_, ?_⟩
  · rw [← w1, e₁]
    exact weierstrassP_eq_of_lattice_eq hM (by rw [hM]; exact (triple M).ha.notMem)
  · rw [← w2, e₂]
    exact weierstrassP_eq_of_lattice_eq hM (by rw [hM]; exact (triple M).hb.notMem)

/-- Any two of the `eᵢ` are the first two for some basis of the same lattice. -/
theorem exists_reorder (L : PeriodPair) {a b : ℂ} (hab : a ≠ b)
    (ha : (a - e₁ L) * (a - e₂ L) * (a - e₃ L) = 0)
    (hb : (b - e₁ L) * (b - e₂ L) * (b - e₃ L) = 0) :
    ∃ M : PeriodPair, M.lattice = L.lattice ∧ e₁ M = a ∧ e₂ M = b := by
  have w1 : ((1 : ℤ) : ℂ) * hω₁ L + (0 : ℤ) * hω₂ L = hω₁ L := by push_cast; ring
  have w2 : ((0 : ℤ) : ℂ) * hω₁ L + (1 : ℤ) * hω₂ L = hω₂ L := by push_cast; ring
  have w3 : ((-1 : ℤ) : ℂ) * hω₁ L + (-1 : ℤ) * hω₂ L = hω₃ L := by
    rw [hω₁, hω₂, hω₃]; push_cast; ring
  have m12 := exists_basis_half L (a := 1) (b := 0) (c := 0) (d := 1) (by norm_num)
  have m13 := exists_basis_half L (a := 1) (b := 0) (c := -1) (d := -1) (by norm_num)
  have m21 := exists_basis_half L (a := 0) (b := 1) (c := 1) (d := 0) (by norm_num)
  have m23 := exists_basis_half L (a := 0) (b := 1) (c := -1) (d := -1) (by norm_num)
  have m31 := exists_basis_half L (a := -1) (b := -1) (c := 1) (d := 0) (by norm_num)
  have m32 := exists_basis_half L (a := -1) (b := -1) (c := 0) (d := 1) (by norm_num)
  simp only [w1, w2, w3] at m12 m13 m21 m23 m31 m32
  have h : ∀ x : ℂ, (x - e₁ L) * (x - e₂ L) * (x - e₃ L) = 0 →
      x = ℘[L] (hω₁ L) ∨ x = ℘[L] (hω₂ L) ∨ x = ℘[L] (hω₃ L) := by
    intro x hx
    rcases mul_eq_zero.1 hx with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl (sub_eq_zero.1 h)
      · exact Or.inr (Or.inl (sub_eq_zero.1 h))
    · exact Or.inr (Or.inr (sub_eq_zero.1 h))
  rcases h a ha with rfl | rfl | rfl <;> rcases h b hb with rfl | rfl | rfl
  · exact absurd rfl hab
  · exact m12
  · exact m13
  · exact m21
  · exact absurd rfl hab
  · exact m23
  · exact m31
  · exact m32
  · exact absurd rfl hab

/-- `g₂` and `g₃` determine the lattice. -/
theorem lattice_eq_of_g₂_g₃ {L L' : PeriodPair} (h2 : L.g₂ = L'.g₂) (h3 : L.g₃ = L'.g₃) :
    L.lattice = L'.lattice := by
  obtain ⟨s1, s2, s3⟩ := (triple L).e_sum
  obtain ⟨t1, t2, t3⟩ := (triple L').e_sum
  rw [s2, t2] at h2
  rw [s3, t3] at h3
  have key : ∀ x, (x - e₁ L) * (x - e₂ L) * (x - e₃ L) =
      (x - e₁ L') * (x - e₂ L') * (x - e₃ L') := by
    intro x
    simp only [e₁, e₂, e₃]
    linear_combination x ^ 2 * (t1 - s1) - x / 4 * h2 - h3 / 4
  obtain ⟨M, hM, m1, m2⟩ := exists_reorder L (a := e₁ L') (b := e₂ L')
    (fun h => (triple L').e_ne (sub_eq_zero.2 h.symm)) (by rw [key]; ring) (by rw [key]; ring)
  rw [← hM]
  exact lattice_eq_of_e m1 m2

/-- If the lattice of `L'` is `t` times that of `L`, it is that of `(tω₁, tω₂)`. -/
theorem lattice_eq_of_isScaled {L L' N : PeriodPair} {t : ℂ} (ht : t ≠ 0) (hs : IsScaled t L L')
    (n1 : N.ω₁ = t * L.ω₁) (n2 : N.ω₂ = t * L.ω₂) : N.lattice = L'.lattice := by
  ext x
  have h := hs (t⁻¹ * x)
  rw [mul_inv_cancel_left₀ ht] at h
  rw [h, PeriodPair.mem_lattice, PeriodPair.mem_lattice, n1, n2]
  refine exists_congr fun m => exists_congr fun n => ⟨fun e => ?_, fun e => ?_⟩
  · rw [← e]; field_simp
  · rw [show (m : ℂ) * (t * L.ω₁) + n * (t * L.ω₂) = t * (m * L.ω₁ + n * L.ω₂) by ring, e,
      mul_inv_cancel_left₀ ht]

/-- **Page 92** (« [la donnée de `J`] détermine à une homothétie près le groupe des périodes
engendré par `ω₁` et `ω₂` »): two pairs of periods have the same `J` if and only if their lattices
are homothetic. -/
@[montpellier "62, 92"]
theorem p92_J_eq_homothetic {L L' : PeriodPair} :
    J L = J L' ↔ ∃ t : ℂ, t ≠ 0 ∧ IsScaled t L L' := by
  constructor
  · intro h
    have hD := disc_ne_zero L
    have hD' := disc_ne_zero L'
    rw [J, J, div_eq_div_iff hD hD'] at h
    obtain ⟨u, hu, h4, h6⟩ := exists_weight hD hD' h
    obtain ⟨N, n1, n2⟩ := exists_homothety L (inv_ne_zero hu)
    obtain ⟨g2, g3, -⟩ := p91_homogeneous (inv_ne_zero hu) n1 n2
    rw [inv_inv] at g2 g3
    have hN := lattice_eq_of_g₂_g₃ (g2.trans h4) (g3.trans h6)
    refine ⟨u⁻¹, inv_ne_zero hu, fun x => ?_⟩
    rw [← hN, PeriodPair.mem_lattice, PeriodPair.mem_lattice, n1, n2]
    refine exists_congr fun m => exists_congr fun n =>
      ⟨fun e => mul_left_cancel₀ (inv_ne_zero hu) ?_, fun e => ?_⟩
    · linear_combination e
    · linear_combination u⁻¹ * e
  · rintro ⟨t, ht, hs⟩
    obtain ⟨N, n1, n2⟩ := exists_homothety L ht
    have hN := lattice_eq_of_isScaled ht hs n1 n2
    rw [← (p91_homogeneous ht n1 n2).2.2]
    simp only [J, PeriodPair.g₂, PeriodPair.g₃, G_eq_of_lattice_eq hN]

/-! ### Two direct bases of the same lattice -/

/-- Two bases of a lattice differ by a matrix of determinant `±1`. -/
theorem exists_unimodular {L L' : PeriodPair} (h : L.lattice = L'.lattice) :
    ∃ a b c d : ℤ, L'.ω₂ = a * L.ω₂ + b * L.ω₁ ∧ L'.ω₁ = c * L.ω₂ + d * L.ω₁ ∧
      (a * d - b * c = 1 ∨ a * d - b * c = -1) := by
  obtain ⟨b, a, h2⟩ := PeriodPair.mem_lattice.1 (h.symm ▸ L'.ω₂_mem_lattice)
  obtain ⟨d, c, h1⟩ := PeriodPair.mem_lattice.1 (h.symm ▸ L'.ω₁_mem_lattice)
  obtain ⟨b', a', h2'⟩ := PeriodPair.mem_lattice.1 (h ▸ L.ω₂_mem_lattice)
  obtain ⟨d', c', h1'⟩ := PeriodPair.mem_lattice.1 (h ▸ L.ω₁_mem_lattice)
  refine ⟨a, b, c, d, by rw [← h2]; ring, by rw [← h1]; ring, ?_⟩
  have hi : ∀ m n : ℤ, (m : ℂ) * L.ω₁ + n * L.ω₂ = 0 → m = 0 ∧ n = 0 := by
    intro m n hmn
    have := LinearIndependent.pair_iff.1 L.indep m n (by simpa [Complex.real_smul] using hmn)
    exact_mod_cast this
  rw [← h1, ← h2] at h1' h2'
  obtain ⟨p1, p2⟩ := hi (d' * d + c' * b - 1) (d' * c + c' * a) (by
    push_cast; linear_combination h1')
  obtain ⟨p3, p4⟩ := hi (b' * d + a' * b) (b' * c + a' * a - 1) (by
    push_cast; linear_combination h2')
  refine Int.isUnit_iff.1 (IsUnit.of_mul_eq_one (a' * d' - b' * c') ?_)
  linear_combination (b' * c + a' * a) * p1 + p4 - (b' * d + a' * b) * p2

/-- `Im((aτ + b)·conj(cτ + d)) = (ad − bc)·Im τ`. -/
theorem im_mul_conj (a b c d : ℤ) (τ : ℂ) :
    ((a * τ + b) * (starRingEnd ℂ) (c * τ + d)).im = (a * d - b * c : ℤ) * τ.im := by
  simp only [map_add, map_mul, map_intCast, mul_im, add_re, add_im, mul_re, intCast_re, intCast_im,
    conj_re, conj_im]
  push_cast
  ring

/-- `J(τ) = J(τ')` if and only if `τ' = gτ` with `g ∈ SL(2, ℤ)`, for the function `Jτ`. -/
theorem Jτ_eq_iff (τ τ' : UpperHalfPlane) : Jτ τ = Jτ τ' ↔ ∃ g : SL(2, ℤ), g • τ = τ' := by
  constructor
  swap
  · rintro ⟨g, rfl⟩; exact (Jτ_smul g τ).symm
  intro h
  let L := tauPair τ τ.im_pos.ne'
  let L' := tauPair τ' τ'.im_pos.ne'
  have hJ : J L = J L' := by
    rw [J_eq_Jτ, J_eq_Jτ]
    simpa [L, L', tauPair] using h
  obtain ⟨t, ht, hs⟩ := p92_J_eq_homothetic.1 hJ
  obtain ⟨N, n1, n2⟩ := exists_homothety L ht
  obtain ⟨a, b, c, d, h2, h1, hdet⟩ := exists_unimodular (lattice_eq_of_isScaled ht hs n1 n2)
  rw [n1, n2, show L.ω₁ = 1 from rfl, show L.ω₂ = (τ : ℂ) from rfl] at h1 h2
  rw [show L'.ω₂ = (τ' : ℂ) from rfl] at h2
  rw [show L'.ω₁ = 1 from rfl] at h1
  have hq : c * (τ : ℂ) + d ≠ 0 := by
    intro h0
    apply one_ne_zero (α := ℂ)
    linear_combination h1 + t * h0
  have he : (τ' : ℂ) * (c * τ + d) = a * τ + b := by
    linear_combination (c * (τ : ℂ) + d) * h2 - (a * (τ : ℂ) + b) * h1
  have him := im_mul_conj a b c d τ
  rw [← he, mul_assoc, mul_conj, im_mul_ofReal] at him
  have hpos : 0 < (τ' : ℂ).im * normSq (c * τ + d) := mul_pos τ'.im_pos (normSq_pos.2 hq)
  have hdet1 : a * d - b * c = 1 := by
    refine hdet.resolve_right fun h' => ?_
    rw [h'] at him
    have := τ.im_pos
    rw [← UpperHalfPlane.coe_im] at this
    push_cast at him
    linarith
  obtain ⟨g, g1, g2, g3, g4⟩ : ∃ g : SL(2, ℤ), g 0 0 = a ∧ g 0 1 = b ∧ g 1 0 = c ∧ g 1 1 = d :=
    ⟨⟨!![a, b; c, d], by rw [Matrix.det_fin_two_of]; exact hdet1⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨g, UpperHalfPlane.ext ?_⟩
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, g1, g2, g3, g4]
  simp only [algebraMap_int_eq, eq_intCast, ofReal_intCast]
  rw [div_eq_iff hq, he]

/-- **Page 92** (« la donnée de `Jτ = a` … détermine `τ` à une transformation arithmétique près »):
for `τ`, `τ'` in the upper half-plane, the lattices of `1`, `τ` and `1`, `τ'` have the same `J` if
and only if `τ' = (aτ + b)/(cτ + d)` with `a`, `b`, `c`, `d` integers, `ad − bc = 1`. That every
`a ∈ ℂ` is a value of `J` is `Folder62Inversion.p91_J_surjective`. -/
@[montpellier "62, 92"]
theorem p92_J_eq_iff (τ τ' : UpperHalfPlane) :
    J (tauPair τ τ.im_pos.ne') = J (tauPair τ' τ'.im_pos.ne') ↔
      ∃ g : SL(2, ℤ), g • τ = τ' := by
  rw [← Jτ_eq_iff, J_eq_Jτ, J_eq_Jτ]
  simp [tauPair]

/-! ### The derivative of `J` -/

/-- `J = E₄³/(1728Δ)`. -/
theorem Jτ_eq_E₄ (τ : UpperHalfPlane) :
    Jτ τ = ModularForm.E₄ τ ^ 3 / (1728 * ModularForm.discriminant τ) := by
  have h4 : riemannZeta ((4 : ℕ) : ℂ) = π ^ 4 / 90 := by exact_mod_cast riemannZeta_four
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hΔ := ModularForm.discriminant_ne_zero τ
  rw [Jτ, disc_Gτ, Gτ_eq_E (by norm_num), h4]
  field_simp
  ring

open ModularForm UpperHalfPlane EisensteinSeries Derivative in
/-- `J' = −2πi·E₄²E₆/(1728Δ)`. -/
theorem hasDerivAt_Jτ (τ : UpperHalfPlane) :
    HasDerivAt Jτ (-(2 * π * Complex.I) * (E₄ τ ^ 2 * E₆ τ) /
      (1728 * ModularForm.discriminant τ)) τ := by
  have hΔ := ModularForm.discriminant_ne_zero τ
  have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have d4 : HasDerivAt (E₄ ∘ ofComplex) (2 * π * Complex.I * (3⁻¹ * (E2 τ * E₄ τ - E₆ τ))) τ := by
    have h := (UpperHalfPlane.mdifferentiableAt_iff.1 (E₄.holo' τ)).hasDerivAt
    refine h.congr_deriv ?_
    have := congrFun normalizedDerivOfComplex_E₄ τ
    rw [normalizedDerivOfComplex, inv_mul_eq_iff_eq_mul₀ hpi] at this
    exact this
  have dΔ : HasDerivAt (ModularForm.discriminant ∘ ofComplex)
      (2 * π * Complex.I * (E2 τ * ModularForm.discriminant τ)) τ := by
    have hz : deriv (ModularForm.discriminant ∘ ofComplex) τ =
        2 * π * Complex.I * (E2 τ * ModularForm.discriminant τ) := by
      have := congrFun normalizedDerivOfComplex_discriminant τ
      rw [normalizedDerivOfComplex, inv_mul_eq_iff_eq_mul₀ hpi] at this
      exact this
    have hd : DifferentiableAt ℂ (ModularForm.discriminant ∘ ofComplex) τ := by
      have e : ModularForm.discriminant ∘ ofComplex =
          fun w => ((E₄ ∘ ofComplex) w ^ 3 - (E₆ ∘ ofComplex) w ^ 2) / 1728 :=
        funext fun w => discriminant_eq_E₄_cube_sub_E₆_sq _
      rw [e]
      exact (((UpperHalfPlane.mdifferentiableAt_iff.1 (E₄.holo' τ)).pow 3).sub
        ((UpperHalfPlane.mdifferentiableAt_iff.1 (E₆.holo' τ)).pow 2)).div_const _
    rw [← hz]; exact hd.hasDerivAt
  have h := (d4.pow 3).div (dΔ.const_mul 1728) (by simpa [ofComplex_apply] using hΔ)
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
    have := Jτ_eq_E₄ ⟨w, hw⟩
    simp only [Pi.div_apply, Pi.pow_apply, Function.comp_apply, ofComplex_apply_of_im_pos hw]
    exact this
  · simp only [Pi.pow_apply, Function.comp_apply, ofComplex_apply]
    field_simp
    ring

/-- `½ + i√3/2` as a point of the upper half-plane. -/
noncomputable def ρH : UpperHalfPlane := ⟨Folder62Classical.ρ, by rw [ρ_im]; positivity⟩

/-- `½ + i√3/2` is the translate by `1` of Mathlib's `ρ = −½ + i√3/2`. -/
theorem ρH_eq : ρH = ModularGroup.T • UpperHalfPlane.ρ := by
  rw [UpperHalfPlane.modular_T_smul]
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_vadd]
  apply Complex.ext
  · norm_num [ρH, Folder62Classical.ρ, UpperHalfPlane.ρ]
  · norm_num [ρH, Folder62Classical.ρ, UpperHalfPlane.ρ]

/-- **Page 92** (« Par suite, les seuls points singuliers de la fonction inverse `τ(J)` … sont les
deux points `J(i)` et `J(½ + i√3/2)` »; « singuliers » is struck out and the word above it is not
legible), on the side of `J`: `J'(τ) = 0` if and only if `J(τ) = J(i)` or `J(τ) = J(½ + i√3/2)`.
These values are `1` and `0` (`Folder62Classical.p92_J_square`, `p92_J_hexagonal`), which the page
exchanges. The inverse function itself is not here. -/
@[montpellier "62, 92"]
theorem p92_singular_values (τ : UpperHalfPlane) :
    deriv Jτ τ = 0 ↔ Jτ τ = Jτ I ∨ Jτ τ = Jτ Folder62Classical.ρ := by
  have hΔ := ModularForm.discriminant_ne_zero τ
  have hc : (1728 : ℂ) * ModularForm.discriminant τ ≠ 0 := mul_ne_zero (by norm_num) hΔ
  have hd : 1728 * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 - ModularForm.E₆ τ ^ 2 := by
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ, mul_div_cancel₀ _ (by norm_num)]
  rw [(hasDerivAt_Jτ τ).deriv, Jτ_values.1, Jτ_values.2, Jτ_eq_E₄, div_eq_zero_iff,
    div_eq_zero_iff, div_eq_one_iff_eq hc, or_iff_left hc, or_iff_left hc, mul_eq_zero,
    mul_eq_zero, or_iff_right (neg_ne_zero.2 Complex.two_pi_I_ne_zero), hd]
  constructor
  · rintro (h | h)
    · exact Or.inr (by rw [eq_zero_of_pow_eq_zero h]; norm_num)
    · exact Or.inl (by rw [h]; ring)
  · rintro (h | h)
    · exact Or.inr (eq_zero_of_pow_eq_zero (n := 2) (by linear_combination h))
    · exact Or.inl (by rw [eq_zero_of_pow_eq_zero h]; norm_num)

/-! ### The fixed points -/

/-- `τ` is a « point double » (p. 92): it is fixed by some `g ∈ SL(2, ℤ)`, `g ≠ ±1`. -/
def IsDouble (τ : UpperHalfPlane) : Prop := ∃ g : SL(2, ℤ), g ≠ 1 ∧ g ≠ -1 ∧ g • τ = τ

theorem IsDouble.smul {τ : UpperHalfPlane} (h : IsDouble τ) (γ : SL(2, ℤ)) :
    IsDouble (γ • τ) := by
  obtain ⟨g, g1, g2, hg⟩ := h
  refine ⟨γ * g * γ⁻¹, fun h => g1 ?_, fun h => g2 ?_, ?_⟩
  · rw [mul_inv_eq_one] at h
    exact mul_left_cancel (h.trans (mul_one γ).symm)
  · rw [mul_inv_eq_iff_eq_mul] at h
    refine mul_left_cancel (a := γ) (h.trans ?_)
    simp
  · rw [mul_smul, inv_smul_smul, mul_smul, hg]

theorem isDouble_I : IsDouble UpperHalfPlane.I :=
  ⟨ModularGroup.S, by decide, by decide, ModularGroup.stabilizer_I.2 (by simp)⟩

theorem isDouble_ρ : IsDouble UpperHalfPlane.ρ :=
  ⟨ModularGroup.S * ModularGroup.T, by decide, by decide, ModularGroup.stabilizer_ρ.2 (by simp)⟩

/-- **Page 92** (« il y a exactement deux classes de points doubles, savoir `i` … et
`½ + i√3/2` »): the points of the upper half-plane fixed by some `g ∈ SL(2, ℤ)`, `g ≠ ±1`, are the
transforms of `i` and those of `½ + i√3/2`, and these two are not transforms of each other. -/
@[montpellier "62, 92"]
theorem p92_two_classes :
    (∀ τ : UpperHalfPlane, IsDouble τ ↔
      (∃ g : SL(2, ℤ), g • UpperHalfPlane.I = τ) ∨ ∃ g : SL(2, ℤ), g • ρH = τ) ∧
      ¬ ∃ g : SL(2, ℤ), g • UpperHalfPlane.I = ρH := by
  refine ⟨fun τ => ⟨fun h => ?_, ?_⟩, ?_⟩
  · obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd τ
    obtain ⟨g, g1, g2, hg⟩ := h.smul γ
    by_cases h1 : γ • τ = UpperHalfPlane.I
    · exact Or.inl ⟨γ⁻¹, by rw [← h1, inv_smul_smul]⟩
    · right
      by_cases h2 : γ • τ = UpperHalfPlane.ρ
      · exact ⟨γ⁻¹ * ModularGroup.T⁻¹, by
          rw [ρH_eq, mul_smul, inv_smul_smul, ← h2, inv_smul_smul]⟩
      · by_cases h3 : γ • τ = (1 : ℝ) +ᵥ UpperHalfPlane.ρ
        · exact ⟨γ⁻¹, by rw [ρH_eq, UpperHalfPlane.modular_T_smul, ← h3, inv_smul_smul]⟩
        · exact absurd (ModularGroup.stabilizer_of_ne hγ hg h1 h2 h3) (by tauto)
  · rintro (⟨g, rfl⟩ | ⟨g, rfl⟩)
    · exact isDouble_I.smul g
    · rw [ρH_eq]; exact (isDouble_ρ.smul _).smul g
  · rintro ⟨g, hg⟩
    have h := Jτ_smul g UpperHalfPlane.I
    rw [hg] at h
    have h1 : Jτ (ρH : UpperHalfPlane) = 0 := Jτ_values.2
    have h2 : Jτ (UpperHalfPlane.I : UpperHalfPlane) = 1 := Jτ_values.1
    rw [h1, h2] at h
    exact zero_ne_one h

/-- **Page 92** (« en partant de `g₂ = 0` resp. `g₃ = 0`, on trouve bien `ω₂/ω₁ = i` resp.
`ω₂/ω₁ = ½ + i√3/2` »), with the two cases exchanged and up to `SL(2, ℤ)`: for the lattice of `1`,
`τ`, `g₂ = 0` if and only if `τ` is a transform of `½ + i√3/2`, and `g₃ = 0` if and only if `τ` is a
transform of `i`. The page uses an integral; here it is the injectivity of `J`. -/
@[montpellier "62, 92"]
theorem p92_g₂_g₃_zero (τ : UpperHalfPlane) :
    ((tauPair τ τ.im_pos.ne').g₂ = 0 ↔ ∃ g : SL(2, ℤ), g • ρH = τ) ∧
      ((tauPair τ τ.im_pos.ne').g₃ = 0 ↔ ∃ g : SL(2, ℤ), g • UpperHalfPlane.I = τ) := by
  have hJ : J (tauPair τ τ.im_pos.ne') = Jτ τ := by rw [J_eq_Jτ]; simp [tauPair]
  have hD := disc_ne_zero (tauPair τ τ.im_pos.ne')
  have h1 : Jτ (ρH : UpperHalfPlane) = 0 := Jτ_values.2
  have h2 : Jτ (UpperHalfPlane.I : UpperHalfPlane) = 1 := Jτ_values.1
  rw [← Jτ_eq_iff, ← Jτ_eq_iff, h1, h2, ← hJ, eq_comm (a := (0 : ℂ)), eq_comm (a := (1 : ℂ)), J,
    div_eq_zero_iff, or_iff_left hD, div_eq_one_iff_eq hD]
  refine ⟨(pow_eq_zero_iff three_ne_zero).symm, fun h => by rw [h]; ring, fun h => ?_⟩
  exact eq_zero_of_pow_eq_zero (n := 2) (by linear_combination h / 27)

/-- `J'` vanishes exactly at the double points. -/
theorem deriv_Jτ_eq_zero_iff (τ : UpperHalfPlane) : deriv Jτ τ = 0 ↔ IsDouble τ := by
  rw [p92_singular_values, p92_two_classes.1]
  have e1 : Jτ I = Jτ (UpperHalfPlane.I : UpperHalfPlane) := rfl
  have e2 : Jτ Folder62Classical.ρ = Jτ (ρH : UpperHalfPlane) := rfl
  rw [e1, e2, ← Jτ_eq_iff, ← Jτ_eq_iff, eq_comm, eq_comm (a := Jτ τ) (b := Jτ ρH)]

/-- A `g ∈ SL(2, ℤ)` fixing every point near `τ` is `±1`. -/
theorem eq_one_of_eventually_fixed {τ : UpperHalfPlane} {g : SL(2, ℤ)}
    (h : ∀ᶠ z in 𝓝 τ, g • z = z) : g = 1 ∨ g = -1 := by
  have hz : ∀ z : UpperHalfPlane, g • z = z →
      (g 1 0 : ℂ) * z ^ 2 + (g 1 1 - g 0 0) * z - g 0 1 = 0 := by
    intro z h
    have h1 := congrArg UpperHalfPlane.coe h
    rw [UpperHalfPlane.coe_specialLinearGroup_apply] at h1
    simp only [algebraMap_int_eq, eq_intCast, ofReal_intCast] at h1
    have hne : (g 1 0 : ℂ) * z + g 1 1 ≠ 0 := by
      intro h0
      rw [h0, div_zero] at h1
      exact z.ne_zero h1.symm
    rw [div_eq_iff hne] at h1
    linear_combination -h1
  have hev : (fun w : ℂ => (g 1 0 : ℂ) * w ^ 2 + (g 1 1 - g 0 0) * w - g 0 1)
      =ᶠ[𝓝 (τ : ℂ)] fun _ => 0 := by
    rw [← UpperHalfPlane.isOpenEmbedding_coe.map_nhds_eq τ]
    exact h.mono fun z h' => hz z h'
  have hd : HasDerivAt (fun w : ℂ => (g 1 0 : ℂ) * w ^ 2 + (g 1 1 - g 0 0) * w - g 0 1)
      (g 1 0 * (2 * (τ : ℂ)) + (g 1 1 - g 0 0)) τ := by
    have h1 := (((hasDerivAt_pow 2 (τ : ℂ)).const_mul (g 1 0 : ℂ)).add
      ((hasDerivAt_id (τ : ℂ)).const_mul ((g 1 1 : ℂ) - g 0 0))).sub_const (g 0 1 : ℂ)
    exact h1.congr_deriv (by simp)
  have h0 : (g 1 0 : ℂ) * (2 * (τ : ℂ)) + (g 1 1 - g 0 0) = 0 :=
    hd.unique ((hasDerivAt_const (τ : ℂ) (0 : ℂ)).congr_of_eventuallyEq hev)
  have hc : g 1 0 = 0 := by
    have := congrArg Complex.im h0
    simp only [add_im, mul_im, intCast_re, re_ofNat, im_ofNat, zero_mul, add_zero, intCast_im,
      sub_im, sub_self, zero_im, UpperHalfPlane.coe_im] at this
    have h2 : (g 1 0 : ℝ) = 0 := (mul_eq_zero.1 this).resolve_right
      (mul_ne_zero two_ne_zero τ.im_pos.ne')
    exact_mod_cast h2
  have hda : g 1 1 = g 0 0 := by
    rw [hc] at h0
    have h1 : (g 1 1 : ℂ) = g 0 0 := by linear_combination h0
    exact_mod_cast h1
  have hb : g 0 1 = 0 := by
    have h1 := hev.self_of_nhds
    simp only [hc, hda] at h1
    have h2 : (g 0 1 : ℂ) = 0 := by linear_combination -h1
    exact_mod_cast h2
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  rw [hda, hb, zero_mul, sub_zero] at hdet
  rcases mul_self_eq_one_iff.1 hdet with ha | ha
  · left
    ext i j
    fin_cases i <;> fin_cases j
    · exact ha
    · exact hb
    · exact hc
    · exact hda.trans ha
  · right
    ext i j
    fin_cases i <;> fin_cases j
    · exact ha
    · exact hb
    · exact hc
    · exact hda.trans ha

/-- **Page 92** (« `J` est biunivoque au voisinage de point du demi-plan supérieur qui n'est point
double d'aucune transformation … arithmétique, et en ces points seulement »): `J` is injective on
some neighbourhood of `τ` if and only if no `g ∈ SL(2, ℤ)` fixes `τ`, other than `±1`, which act
trivially. -/
@[montpellier "62, 92"]
theorem p92_locally_injective (τ : UpperHalfPlane) :
    (∃ U ∈ 𝓝 (τ : ℂ), Set.InjOn Jτ U) ↔ ¬ IsDouble τ := by
  constructor
  · rintro ⟨U, hU, hinj⟩ ⟨g, g1, g2, hg⟩
    have hc : Tendsto (fun z : UpperHalfPlane => (z : ℂ)) (𝓝 τ) (𝓝 (τ : ℂ)) :=
      UpperHalfPlane.continuous_coe.tendsto τ
    have hc' : Tendsto (fun z : UpperHalfPlane => ((g • z : UpperHalfPlane) : ℂ)) (𝓝 τ)
        (𝓝 (τ : ℂ)) := by
      have hg' : Continuous fun z : UpperHalfPlane => g • z :=
        continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ g)
      have := (UpperHalfPlane.continuous_coe.comp hg').tendsto τ
      rwa [Function.comp_apply, hg] at this
    have hev : ∀ᶠ z in 𝓝 τ, g • z = z := by
      filter_upwards [hc hU, hc' hU] with z h1 h2
      exact UpperHalfPlane.ext (hinj h2 h1 (Jτ_smul g z))
    rcases eq_one_of_eventually_fixed hev with h | h
    · exact g1 h
    · exact g2 h
  · intro h
    rw [← deriv_Jτ_eq_zero_iff] at h
    have ha : AnalyticAt ℂ Jτ τ := differentiableOn_Jτ.analyticAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
    have hs := ha.hasStrictDerivAt.hasStrictFDerivAt_equiv h
    exact ⟨_, (hs.toOpenPartialHomeomorph Jτ).open_source.mem_nhds
      hs.mem_toOpenPartialHomeomorph_source, (hs.toOpenPartialHomeomorph Jτ).injOn⟩

end Grothendieck.Folder62Modular
