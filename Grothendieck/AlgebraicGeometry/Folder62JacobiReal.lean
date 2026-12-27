/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.AlgebraicGeometry.Folder62Jacobi
public import Grothendieck.AlgebraicGeometry.Folder62JacobiModulus
public import Grothendieck.AlgebraicGeometry.Folder62Zeta
import Grothendieck.Attr

/-!
# Folder 62, pages 93–95: `K` and `K'` as integrals, the real case

For a rectangular lattice (`ω₂ = K` real, `ω₁ = iK'` purely imaginary in the notation of
pp. 65–72) with `e₂ − e₁ = 1`:

* p. 93: `0 < k < 1`, `sn K = 1`, and `K`, `K'` are the two integrals of the page (`p93_periods`);
* p. 94, margin: poles, zeros and periods for `u` real (`p94_real`; « `sn` n'a pas de zéros » fails
  at `0`, `p94_margin_sn_fails`);
* p. 95: for `ω₁` real and `ω₂` purely imaginary, the `eᵢ` are real, `e₂ < e₃ < e₁`, and
  `K = Mω₁`, `iK' = Mω₂` (`p95_real`).

## References

* A. Grothendieck, folder 62, pp. 93–95; transcriptions
  `transcripts/62/batch-04.fr.tex`, `transcripts/62/batch-05.fr.tex`; modernised reading
  `transcripts/62/62.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder62Jacobi

open Complex PeriodPair Filter Folder62Zeta
open scoped Real Topology ComplexConjugate

/-! ### Complex conjugation -/

section Conj

variable {L : PeriodPair}

/-- The lattice is stable under complex conjugation. -/
def IsConj (L : PeriodPair) : Prop := ∀ x ∈ L.lattice, conj x ∈ L.lattice

/-- Conjugation on the lattice. -/
def IsConj.equiv (h : IsConj L) : L.lattice ≃ L.lattice where
  toFun x := ⟨conj (x : ℂ), h x x.property⟩
  invFun x := ⟨conj (x : ℂ), h x x.property⟩
  left_inv _ := Subtype.ext (conj_conj _)
  right_inv _ := Subtype.ext (conj_conj _)

theorem IsConj.sigma (h : IsConj L) (z : ℂ) :
    weierstrassSigma L (conj z) = conj (weierstrassSigma L z) := by
  have h1 : conj (∏' l : L.lattice, sigmaFactor L l z) =
      ∏' l : L.lattice, conj (sigmaFactor L l z) :=
    Function.LeftInverse.map_tprod _ continuous_conj continuous_conj conj_conj
  rw [weierstrassSigma, weierstrassSigma, map_mul, h1, ← h.equiv.tprod_eq]
  congr 1
  refine tprod_congr fun l => ?_
  by_cases hl : (l : ℂ) = 0
  · rw [sigmaFactor, sigmaFactor, ite_eq_left hl, ite_eq_left (by
      change conj (l : ℂ) = 0; rw [hl, map_zero])]
    simp
  · rw [sigmaFactor, sigmaFactor, ite_eq_right hl, ite_eq_right (by
      change ¬ conj (l : ℂ) = 0; rwa [map_eq_zero])]
    change (1 - conj z / conj (l : ℂ)) * exp (conj z / conj (l : ℂ) +
      (conj z / conj (l : ℂ)) ^ 2 / 2) = _
    simp only [map_mul, map_sub, map_one, map_div₀, ← exp_conj, map_add, map_pow, map_ofNat]

theorem IsConj.zeta (h : IsConj L) (z : ℂ) :
    weierstrassZeta L (conj z) = conj (weierstrassZeta L z) := by
  rw [weierstrassZeta, weierstrassZeta, zetaExcept, zetaExcept, map_add, conj_tsum,
    ← h.equiv.tsum_eq]
  congr 1
  · simp
  refine tsum_congr fun l => ?_
  by_cases hl : (l : ℂ) = 0
  · rw [zetaSummand, zetaSummand, ite_eq_left hl, ite_eq_left (by
      change conj (l : ℂ) = 0; rw [hl, map_zero])]
    simp
  · rw [zetaSummand, zetaSummand, ite_eq_right hl, ite_eq_right (by
      change ¬ conj (l : ℂ) = 0; rwa [map_eq_zero])]
    change 1 / (conj z - conj (l : ℂ)) + 1 / conj (l : ℂ) + conj z / conj (l : ℂ) ^ 2 = _
    simp only [map_sub, map_one, map_div₀, map_add, map_pow]

theorem IsConj.sigmaAt (h : IsConj L) (w z : ℂ) :
    sigmaAt L (conj w) (conj z) = conj (sigmaAt L w z) := by
  rw [sigmaAt_eq, sigmaAt_eq, ← map_add, h.sigma, h.sigma, h.zeta]
  simp only [map_mul, map_div₀, ← exp_conj, map_neg]

end Conj

/-! ### The rectangular lattices -/

section Real

variable {L : PeriodPair} {K K' : ℝ}

/-- `ω₂ = K` real and `ω₁ = iK'` purely imaginary, `K`, `K' > 0` (the labels of pp. 65–72, with
the pole of `sn` at `ω₁`). -/
structure IsRect (L : PeriodPair) (K K' : ℝ) : Prop where
  /-- `ω₂ = K`. -/
  two : hω₂ L = K
  /-- `ω₁ = iK'`. -/
  one : hω₁ L = I * K'
  /-- `K > 0`. -/
  pos : 0 < K
  /-- `K' > 0`. -/
  pos' : 0 < K'

theorem IsRect.mem_iff (h : IsRect L K K') (x y : ℝ) : (x + y * I : ℂ) ∈ L.lattice ↔
    ∃ m n : ℤ, y = 2 * m * K' ∧ x = 2 * n * K := by
  have e1 : L.ω₁ = 2 * (I * K') := by rw [← h.one, hω₁]; ring
  have e2 : L.ω₂ = 2 * K := by rw [← h.two, hω₂]; ring
  rw [PeriodPair.mem_lattice, e1, e2]
  refine exists_congr fun m => exists_congr fun n => ?_
  rw [Complex.ext_iff]
  simp only [add_re, mul_re, intCast_re, re_ofNat, I_re, ofReal_re, I_im, ofReal_im, im_ofNat,
    mul_im, intCast_im, add_im]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> linarith
  · rintro ⟨h1, h2⟩; constructor <;> linarith

theorem IsRect.isConj (h : IsRect L K K') : IsConj L := by
  intro x hx
  rw [← re_add_im x, h.mem_iff] at hx
  obtain ⟨m, n, h1, h2⟩ := hx
  have : conj x = (x.re + (-x.im : ℝ) * I : ℂ) := by
    apply Complex.ext <;> simp
  rw [this, h.mem_iff]
  exact ⟨-m, n, by push_cast; linarith, h2⟩

theorem IsRect.sigmaAt_real (h : IsRect L K K') (x : ℝ) :
    conj (sigmaAt L (hω₁ L) x) = sigmaAt L (hω₁ L) x ∧
      conj (sigmaAt L (hω₂ L) x) = sigmaAt L (hω₂ L) x ∧
      conj (sigmaAt L (hω₃ L) x) = sigmaAt L (hω₃ L) x := by
  have T := triple L
  have c1 : conj (hω₁ L) = -hω₁ L := by rw [h.one]; simp
  have c2 : conj (hω₂ L) = hω₂ L := by rw [h.two]; simp
  have c3 : conj (hω₃ L) = hω₃ L + 2 * hω₁ L := by
    rw [show hω₃ L = -(hω₁ L + hω₂ L) by linear_combination T.sum, map_neg, map_add, c1, c2]
    ring
  have hc := h.isConj
  refine ⟨?_, ?_, ?_⟩
  · rw [← hc.sigmaAt, conj_ofReal, c1, T.ha.sigmaAt_neg_left]
  · rw [← hc.sigmaAt, conj_ofReal, c2]
  · rw [← hc.sigmaAt, conj_ofReal, c3, sigmaAt_add_period T.hc T.ha]

/-- On the real axis `σ₁`, `σ₃` have no zeros, and `σ₂` vanishes at `K + 2nK`. -/
theorem IsRect.sigmaAt_eq_zero (h : IsRect L K K') (x : ℝ) :
    sigmaAt L (hω₁ L) x ≠ 0 ∧ sigmaAt L (hω₃ L) x ≠ 0 ∧
      (sigmaAt L (hω₂ L) x = 0 ↔ ∃ n : ℤ, x = K + 2 * n * K) := by
  have T := triple L
  have odd : ∀ m : ℤ, K' ≠ 2 * m * K' := by
    intro m hm
    have h1 : (1 : ℝ) = 2 * m := mul_right_cancel₀ h.pos'.ne' (by linarith)
    have h2 : (1 : ℤ) = 2 * m := by exact_mod_cast h1
    omega
  refine ⟨fun h0 => ?_, fun h0 => ?_, ?_⟩
  · have h1 := T.ha.sigmaAt_eq_zero_iff.1 h0
    rw [h.one, mul_comm, h.mem_iff] at h1
    obtain ⟨m, -, h2, -⟩ := h1
    exact odd m h2
  · have h1 := T.hc.sigmaAt_eq_zero_iff.1 h0
    rw [show (x : ℂ) + hω₃ L = ((x - K : ℝ) + (-K' : ℝ) * I : ℂ) by
      rw [show hω₃ L = -(hω₁ L + hω₂ L) by linear_combination T.sum, h.one, h.two]
      push_cast; ring, h.mem_iff] at h1
    obtain ⟨m, -, h2, -⟩ := h1
    exact odd (-m) (by push_cast; linarith)
  · rw [T.hb.sigmaAt_eq_zero_iff, h.two, show (x : ℂ) + K = ((x + K : ℝ) + (0 : ℝ) * I : ℂ) by
      push_cast; ring, h.mem_iff]
    constructor
    · rintro ⟨-, n, -, h2⟩
      exact ⟨n - 1, by push_cast; linarith⟩
    · rintro ⟨n, h2⟩
      exact ⟨0, n + 1, by simp, by push_cast; linarith⟩

/-- `sn`, `cn`, `dn` have real values on the real axis. -/
theorem IsRect.real_values (h : IsRect L K K') (x : ℝ) :
    sn₁ L x = ((sn₁ L x).re : ℂ) ∧ cn₁ L x = ((cn₁ L x).re : ℂ) ∧
      dn₁ L x = ((dn₁ L x).re : ℂ) := by
  obtain ⟨h1, h2, h3⟩ := h.sigmaAt_real x
  have h4 : conj (weierstrassSigma L x) = weierstrassSigma L x := by
    rw [← h.isConj.sigma, conj_ofReal]
  refine ⟨(conj_eq_iff_re.1 ?_).symm, (conj_eq_iff_re.1 ?_).symm, (conj_eq_iff_re.1 ?_).symm⟩
  · rw [sn₁, snAt, map_div₀, h1, h4]
  · rw [cn₁, cnAt, map_div₀, h1, h2]
  · rw [dn₁, cnAt, map_div₀, h1, h3]

theorem IsRect.notPole (h : IsRect L K K') (x : ℝ) : (x : ℂ) + hω₁ L ∉ L.lattice :=
  fun h1 => (h.sigmaAt_eq_zero x).1 ((triple L).ha.sigmaAt_eq_zero_iff.2 h1)

/-- A continuous function with `f 0 > 0` and no zero on `[0, X)` is positive there. -/
theorem pos_of_ne_zero {f : ℝ → ℝ} (hf : Continuous f) (h0 : 0 < f 0) {X : ℝ}
    (hX : ∀ x ∈ Set.Ico 0 X, f x ≠ 0) {x : ℝ} (hx : x ∈ Set.Ico 0 X) : 0 < f x := by
  by_contra! hneg
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hx.1 hf.continuousOn ⟨hneg, h0.le⟩
  exact hX y ⟨hy.1, hy.2.trans_lt hx.2⟩ hy0

/-- The real functions `sn`, `cn`, `dn` and their derivatives. -/
theorem IsRect.hasDerivAt_real (h : IsRect L K K') (hL : IsLegendre L) (x : ℝ) :
    HasDerivAt (fun x : ℝ => (sn₁ L x).re) ((cn₁ L x).re * (dn₁ L x).re) x ∧
      ContinuousAt (fun x : ℝ => (cn₁ L x).re) x ∧
      ContinuousAt (fun x : ℝ => (dn₁ L x).re) x := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := p69_derivatives hL (h.notPole x)
  obtain ⟨-, r2, r3⟩ := h.real_values x
  have e : (cn₁ L x * dn₁ L x).re = (cn₁ L x).re * (dn₁ L x).re := by
    rw [r2, r3, ← ofReal_mul, ofReal_re, ofReal_re, ofReal_re]
  refine ⟨?_, h2.real_of_complex.continuousAt, h3.real_of_complex.continuousAt⟩
  rw [← e]
  exact h1.real_of_complex

/-- `k = k₁` is a positive real number. -/
theorem IsRect.k_pos (h : IsRect L K K') : ∃ k : ℝ, 0 < k ∧ k₁ L = k := by
  have T := triple L
  have c1 : conj (hω₁ L) = -hω₁ L := by rw [h.one]; simp
  have hc := h.isConj
  have s1 : conj (I * weierstrassSigma L (hω₁ L)) = I * weierstrassSigma L (hω₁ L) := by
    rw [map_mul, conj_I, ← hc.sigma, c1, weierstrassSigma_neg]; ring
  have z1 : conj (weierstrassZeta L (hω₁ L) * hω₁ L) = weierstrassZeta L (hω₁ L) * hω₁ L := by
    rw [map_mul, ← hc.zeta, c1, weierstrassZeta_neg]; ring
  have s2 := (conj_eq_iff_re.1 s1).symm
  have z2 := (conj_eq_iff_re.1 z1).symm
  set r := (I * weierstrassSigma L (hω₁ L)).re
  set E := (weierstrassZeta L (hω₁ L) * hω₁ L).re
  have hr : r ≠ 0 := by
    intro h0
    rw [h0, ofReal_zero] at s2
    exact mul_ne_zero I_ne_zero T.ha.sigma_ne_zero s2
  refine ⟨Real.exp E / r ^ 2, div_pos (Real.exp_pos _) (by positivity), ?_⟩
  push_cast
  rw [k₁, kAt, z2, ← s2, mul_pow, I_sq, neg_one_mul, neg_div, div_neg]

/-- For real `u`, in the normalised rectangular case: `sn K = 1`, `0 < k < 1`, and `sn`, `cn`,
`dn` are positive on `(0, K)`. -/
theorem IsRect.basic (h : IsRect L K K') (hL : IsLegendre L) :
    sn₁ L (hω₂ L) = 1 ∧ (∃ k : ℝ, 0 < k ∧ k < 1 ∧ k₁ L = k) ∧
      (∀ x ∈ Set.Ico 0 K, 0 < (cn₁ L x).re ∧ 0 < (dn₁ L x).re) ∧
      StrictMonoOn (fun x : ℝ => (sn₁ L x).re) (Set.Icc 0 K) := by
  have T := triple L
  have hd := fun x : ℝ => h.hasDerivAt_real hL x
  have hc0 : (cn₁ L (0 : ℝ)).re = 1 := by
    rw [ofReal_zero, (p71_cn₁_dn₁ L).2.2.1, one_re]
  have hd0 : (dn₁ L (0 : ℝ)).re = 1 := by
    rw [ofReal_zero, (p71_cn₁_dn₁ L).2.2.2.1, one_re]
  have hs0 : (sn₁ L (0 : ℝ)).re = 0 := by
    rw [ofReal_zero, show sn₁ L 0 = 0 from snAt_zero _, zero_re]
  have hcn : ∀ x : ℝ, (cn₁ L x).re = 0 ↔ sigmaAt L (hω₂ L) x = 0 := by
    intro x
    rw [← ofReal_eq_zero, ← (h.real_values x).2.1, cn₁, cnAt, div_eq_zero_iff]
    exact or_iff_left (h.sigmaAt_eq_zero x).1
  have hdn : ∀ x : ℝ, (dn₁ L x).re ≠ 0 := by
    intro x h0
    rw [← ofReal_eq_zero, ← (h.real_values x).2.2, dn₁, cnAt, div_eq_zero_iff] at h0
    exact h0.elim (h.sigmaAt_eq_zero x).2.1 (h.sigmaAt_eq_zero x).1
  have hpos : ∀ x ∈ Set.Ico 0 K, 0 < (cn₁ L x).re ∧ 0 < (dn₁ L x).re := by
    intro x hx
    refine ⟨pos_of_ne_zero (f := fun x : ℝ => (cn₁ L x).re)
      (continuous_iff_continuousAt.2 fun x => (hd x).2.1) (by simp only [hc0]; norm_num)
      (fun y hy h0 => ?_) hx, pos_of_ne_zero (f := fun x : ℝ => (dn₁ L x).re)
      (continuous_iff_continuousAt.2 fun x => (hd x).2.2) (by simp only [hd0]; norm_num)
      (fun y _ => hdn y) hx⟩
    obtain ⟨n, hn⟩ := (h.sigmaAt_eq_zero y).2.2.1 ((hcn y).1 h0)
    have hK := h.pos
    have h1 : (n : ℝ) < 0 := by
      by_contra! h2
      nlinarith [hy.2]
    have h2 : (n : ℝ) ≤ -1 := by
      have : n < 0 := by exact_mod_cast h1
      exact_mod_cast (show n ≤ -1 by omega)
    nlinarith [hy.1]
  have hmono : StrictMonoOn (fun x : ℝ => (sn₁ L x).re) (Set.Icc 0 K) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 K)
      (fun x _ => (hd x).1.continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hd x).1.deriv]
    obtain ⟨a1, a2⟩ := hpos x ⟨hx.1.le, hx.2⟩
    exact mul_pos a1 a2
  have hsK : sn₁ L (hω₂ L) = 1 := by
    have h1 := hmono ⟨le_rfl, h.pos.le⟩ ⟨h.pos.le, le_rfl⟩ h.pos
    simp only [hs0] at h1
    rcases mul_self_eq_one_iff.1 ((sq _).symm.trans (p67_values hL).1) with h2 | h2
    · exact h2
    · rw [← h.two, h2] at h1
      norm_num at h1
  refine ⟨hsK, ?_, hpos, hmono⟩
  obtain ⟨k, hk, hk1⟩ := h.k_pos
  refine ⟨k, hk, ?_, hk1⟩
  have h1 := ((p68_cn_dn hL).1 (K : ℂ) (h.notPole K)).2.1
  rw [← h.two, hsK, h.two, (h.real_values K).2.2, hk1] at h1
  have h2 : (dn₁ L (K : ℂ)).re ^ 2 = 1 - k ^ 2 := by
    have := congrArg re h1
    norm_num [← ofReal_pow] at this
    exact this
  have h3 : 0 < (dn₁ L (K : ℂ)).re ^ 2 := by have := hdn K; positivity
  nlinarith

/-- `K = ∫₀¹ dx/√((1 − x²)(1 − k²x²))` in the normalised rectangular case, by the change of
variable `x = sn u`. -/
theorem IsRect.integral (h : IsRect L K K') (hL : IsLegendre L) {k : ℝ} (hk : k₁ L = k) :
    ∫ x in (0 : ℝ)..1, 1 / √((1 - x ^ 2) * (1 - k ^ 2 * x ^ 2)) = K := by
  obtain ⟨hsK, -, hpos, hmono⟩ := h.basic hL
  set s : ℝ → ℝ := fun x => (sn₁ L x).re with hs
  have hd := fun x : ℝ => (h.hasDerivAt_real hL x).1
  have hs0 : s 0 = 0 := by
    simp only [hs, ofReal_zero, show sn₁ L 0 = 0 from snAt_zero _, zero_re]
  have hs1 : s K = 1 := by simp only [hs]; rw [← h.two, hsK, one_re]
  have himg : s '' Set.Ioo 0 K = Set.Ioo 0 1 := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : x ∈ Set.Icc 0 K := ⟨hx.1.le, hx.2.le⟩
      exact ⟨hs0 ▸ hmono ⟨le_rfl, h.pos.le⟩ hx' hx.1, hs1 ▸ hmono hx' ⟨h.pos.le, le_rfl⟩ hx.2⟩
    · have h1 := intermediate_value_Ioo (f := s) h.pos.le
        fun x _ => (hd x).continuousAt.continuousWithinAt
      rwa [hs0, hs1] at h1
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun x _ => (hd x).hasDerivWithinAt)
      (hmono.injOn.mono Set.Ioo_subset_Icc_self)]
  have hone : Set.EqOn (fun x : ℝ => |(cn₁ L x).re * (dn₁ L x).re| •
      (1 / √((1 - s x ^ 2) * (1 - k ^ 2 * s x ^ 2)))) (fun _ => (1 : ℝ)) (Set.Ioo 0 K) := by
    intro x hx
    obtain ⟨a1, a2⟩ := hpos x ⟨hx.1.le, hx.2⟩
    obtain ⟨r1, r2, r3⟩ := h.real_values x
    obtain ⟨b1, b2, -⟩ := (p68_cn_dn hL).1 (x : ℂ) (h.notPole x)
    rw [r1, r2] at b1
    rw [r1, r3, hk] at b2
    have c1 : (cn₁ L x).re ^ 2 = 1 - s x ^ 2 := by exact_mod_cast b1
    have c2 : (dn₁ L x).re ^ 2 = 1 - k ^ 2 * s x ^ 2 := by exact_mod_cast b2
    have h3 : 0 < (cn₁ L x).re * (dn₁ L x).re := mul_pos a1 a2
    simp only [smul_eq_mul]
    rw [← c1, ← c2, ← mul_pow, Real.sqrt_sq h3.le, abs_of_pos h3, mul_one_div,
      div_self h3.ne']
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hone]
  simp [h.pos.le]

/-- **Page 93**, « Périodes et valeurs remarquables »: when the lattice of `sn` (`e₂ − e₁ = 1`)
has `ω₂ = K` real and `ω₁ = iK'` purely imaginary, then `sn K = 1`, `0 < k < 1`,
`K = ∫₀¹ dx/√((1 − x²)(1 − k²x²))` and `K' = ∫₀¹ dx/√((1 − x²)(1 − k'²x²))`, `k'² = 1 − k²`. The
page starts from `k`; here one starts from the lattice (`Folder62Inversion.p93_exists_lattice`
starts from `k`). -/
@[montpellier "62, 93"]
theorem p93_periods (h : IsRect L K K') (hL : IsLegendre L) :
    sn₁ L K = 1 ∧ ∃ k : ℝ, 0 < k ∧ k < 1 ∧ k₁ L = k ∧
      K = ∫ x in (0 : ℝ)..1, 1 / √((1 - x ^ 2) * (1 - k ^ 2 * x ^ 2)) ∧
      K' = ∫ x in (0 : ℝ)..1, 1 / √((1 - x ^ 2) * (1 - (1 - k ^ 2) * x ^ 2)) := by
  obtain ⟨h1, ⟨k, k0, k1, hk⟩, -⟩ := h.basic hL
  refine ⟨by rw [← h.two]; exact h1, k, k0, k1, hk, (h.integral hL hk).symm, ?_⟩
  have hτ : 0 < (L.ω₁ / L.ω₂).im := by
    rw [show L.ω₁ / L.ω₂ = hω₁ L / hω₂ L by
      rw [hω₁, hω₂, div_div_div_cancel_right₀ two_ne_zero], h.one, h.two,
      show I * (K' : ℂ) / K = ((K' / K : ℝ) : ℂ) * I by push_cast; ring, im_ofReal_mul, I_im,
      mul_one]
    exact div_pos h.pos' h.pos
  obtain ⟨L', w1, w2, hL', hk', -⟩ := p94_imaginary hL h1 hτ
  have h' : IsRect L' K' K := ⟨by rw [w2, h.one]; linear_combination -(K' : ℂ) * I_sq,
    by rw [w1, h.two], h.pos', h.pos⟩
  obtain ⟨-, ⟨k', -, -, hk1⟩, -⟩ := h'.basic hL'
  have h3 := h'.integral hL' hk1
  have h4 : k' ^ 2 = 1 - k ^ 2 := by
    rw [hk1, hk] at hk'; exact_mod_cast hk'
  rw [h4] at h3
  exact h3.symm

/-- **Page 94**, the margin (« si `k < 1` »): for the lattice of p. 93 and `u` real, `sn`, `cn`,
`dn` have no poles; the zeros of `sn` are the `2mK`, those of `cn` the `K + 2mK`, and `dn` has
none; the values are real, and the periods `4K`, `4K`, `2K`. (The margin says that `sn` has no
zeros for `u` real; its column of zeros has `2mK`.) -/
@[montpellier "62, 94"]
theorem p94_real (h : IsRect L K K') (hL : IsLegendre L) (u : ℝ) :
    (DifferentiableAt ℂ (sn₁ L) u ∧ DifferentiableAt ℂ (cn₁ L) u ∧
      DifferentiableAt ℂ (dn₁ L) u) ∧
    ((sn₁ L u).im = 0 ∧ (cn₁ L u).im = 0 ∧ (dn₁ L u).im = 0) ∧
    ((sn₁ L u = 0 ↔ ∃ m : ℤ, u = 2 * m * K) ∧ (cn₁ L u = 0 ↔ ∃ m : ℤ, u = K + 2 * m * K) ∧
      dn₁ L u ≠ 0) ∧
    sn₁ L (u + 4 * K) = sn₁ L u ∧ cn₁ L (u + 4 * K) = cn₁ L u ∧ dn₁ L (u + 2 * K) = dn₁ L u := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := p69_derivatives hL (h.notPole u)
  obtain ⟨r1, r2, r3⟩ := h.real_values u
  obtain ⟨n1, n2, n3⟩ := h.sigmaAt_eq_zero u
  refine ⟨⟨h1.differentiableAt, h2.differentiableAt, h3.differentiableAt⟩,
    ⟨by rw [r1, ofReal_im], by rw [r2, ofReal_im], by rw [r3, ofReal_im]⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [sn₁, snAt, div_eq_zero_iff, or_iff_left n1, weierstrassSigma_eq_zero_iff,
      show (u : ℂ) = ((u : ℝ) + (0 : ℝ) * I : ℂ) by push_cast; ring, h.mem_iff]
    exact ⟨fun ⟨_, n, _, h2⟩ => ⟨n, h2⟩, fun ⟨n, h2⟩ => ⟨0, n, by simp, h2⟩⟩
  · rw [cn₁, cnAt, div_eq_zero_iff, or_iff_left n1, n3]
  · exact div_ne_zero n2 n1
  · rw [← h.two]
    exact ⟨(p70_table L u).2.2.2.1, (p71_table L u).1.2.2.2.2.2, (p71_table L u).2.2.2.2.1⟩

/-- **Page 94**, the margin, as written: « `sn u` n'a pas de zéros … pour `u` réel »; it fails at
`u = 0`, the column of the zeros on the same page has `2mK`, and the zeros are given in
`p94_real`. -/
@[montpellier "62, 94"]
theorem p94_margin_sn_fails (L : PeriodPair) : ¬ ∀ u : ℝ, sn₁ L u ≠ 0 :=
  fun h => h 0 (by rw [ofReal_zero]; exact snAt_zero _)

/-- **Page 95**: « Supposons `ω₁` réel, `ω₂` purement imaginaire (`Im ω₂ > 0`), alors les `eᵢ`
sont réels », `e₂ < e₃ < e₁`; with `M = √(e₁ − e₂)` real, `k = √((e₃ − e₂)/(e₁ − e₂))` lies in
`(0, 1)`, and `Mω₁ = K`, `Mω₂ = iK'` with the integrals `K`, `K'` of p. 93; the functions
`sn(u|k)`, … are those of the lattice `M·Λ`, given by the formulas of `p95_weierstrass_legendre`,
of which the first is repeated here. The page takes `ω₁ > 0` tacitly. -/
@[montpellier "62, 95"]
theorem p95_real (L : PeriodPair) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (h1 : hω₁ L = A)
    (h2 : hω₂ L = I * B) : ∃ (r₁ r₂ r₃ M k : ℝ) (L' : PeriodPair),
      (e₁ L = r₁ ∧ e₂ L = r₂ ∧ e₃ L = r₃) ∧ (r₂ < r₃ ∧ r₃ < r₁) ∧
      M = √(r₁ - r₂) ∧ k = √((r₃ - r₂) / (r₁ - r₂)) ∧ 0 < k ∧ k < 1 ∧
      IsLegendre L' ∧ k₁ L' = k ∧ IsScaled M L L' ∧
      (∀ u, sn₁ L' u = M * (weierstrassSigma L (u / M) / sigmaAt L (hω₂ L) (u / M)) ∧
        cn₁ L' u = sigmaAt L (hω₁ L) (u / M) / sigmaAt L (hω₂ L) (u / M) ∧
        dn₁ L' u = sigmaAt L (hω₃ L) (u / M) / sigmaAt L (hω₂ L) (u / M)) ∧
      M * A = ∫ x in (0 : ℝ)..1, 1 / √((1 - x ^ 2) * (1 - k ^ 2 * x ^ 2)) ∧
      M * B = ∫ x in (0 : ℝ)..1, 1 / √((1 - x ^ 2) * (1 - (1 - k ^ 2) * x ^ 2)) := by
  have T := triple L
  have T' : IsTriple L (hω₂ L) (hω₁ L) (hω₃ L) := T.rot.swap
  -- the pair with the periods exchanged
  let S : PeriodPair := swapPair L 1 1 (Or.inl rfl) one_ne_zero
  have hs : IsScaled 1 L S := isScaled_swap (Or.inl rfl) one_ne_zero rfl rfl
  have hS : IsRect S A B := by
    refine ⟨?_, ?_, hA, hB⟩
    · rw [← h1, hω₂, hω₁, show S.ω₂ = L.ω₁ from one_mul _]
    · rw [← h2, hω₂, hω₁, show S.ω₁ = L.ω₂ from one_mul _]
  -- `e₁ − e₂` is a positive real number
  have hsn : snAt L (hω₂ L) (hω₁ L) = sn₁ S A := by
    have := snAt_scale one_ne_zero hs (hω₂ L) (hω₁ L)
    simp only [one_mul] at this
    rw [← this, sn₁, hS.one, h1, h2]
  have hreal := (hS.real_values A).1
  set q := (sn₁ S A).re
  rw [← hsn] at hreal
  have hq : q ≠ 0 := by
    intro h0
    rw [h0, ofReal_zero] at hreal
    exact T'.snAt_ne_zero hreal
  have hdiff : e₁ L - e₂ L = ((1 / q ^ 2 : ℝ) : ℂ) := by
    have := T.hb.snAt_sq T.ha.notMem
    rw [hreal] at this
    push_cast
    rw [this, one_div_one_div, e₁, e₂]
  have hM0 : 0 < 1 / q ^ 2 := by positivity
  set M := √(1 / q ^ 2) with hM
  have hMpos : 0 < M := Real.sqrt_pos.2 hM0
  have hMsq : (M : ℂ) ^ 2 = e₁ L - e₂ L := by
    rw [hdiff, ← ofReal_pow, Real.sq_sqrt hM0.le]
  obtain ⟨L', w1, w2, -, hsc, hL', hk, hf, -, -, he⟩ := p95_weierstrass_legendre L hMsq
  have hR : IsRect L' (M * A) (M * B) := by
    refine ⟨by rw [w2, h1]; push_cast; ring, by rw [w1, h2]; push_cast; ring, by positivity,
      by positivity⟩
  obtain ⟨-, k, k0, k1, hk1, i1, i2⟩ := p93_periods hR hL'
  obtain ⟨e1, e2, e3⟩ := he _ rfl
  rw [hk1] at e1 e2 e3
  have hq2 : M ^ 2 = 1 / q ^ 2 := Real.sq_sqrt hM0.le
  have hM2 : 0 < M ^ 2 := by positivity
  have d1 : (1 + (1 - k ^ 2)) * M ^ 2 / 3 - (-2 + (1 - k ^ 2)) * M ^ 2 / 3 = M ^ 2 := by ring
  have d2 : (1 - 2 * (1 - k ^ 2)) * M ^ 2 / 3 - (-2 + (1 - k ^ 2)) * M ^ 2 / 3 =
    k ^ 2 * M ^ 2 := by ring
  refine ⟨(1 + (1 - k ^ 2)) * M ^ 2 / 3, (-2 + (1 - k ^ 2)) * M ^ 2 / 3,
    (1 - 2 * (1 - k ^ 2)) * M ^ 2 / 3, M, k, L', ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, k0, k1, hL', hk1,
    hsc, hf, i1, i2⟩
  · push_cast; linear_combination e1 / 3
  · push_cast; linear_combination e2 / 3
  · push_cast; linear_combination e3 / 3
  · have : 0 < k ^ 2 * M ^ 2 := by positivity
    linarith
  · have : 0 < (1 - k ^ 2) * M ^ 2 := mul_pos (by nlinarith) hM2
    linarith
  · rw [d1, Real.sqrt_sq hMpos.le]
  · rw [d1, d2, mul_div_cancel_right₀ _ hM2.ne', Real.sqrt_sq k0.le]

end Real

end Grothendieck.Folder62Jacobi
