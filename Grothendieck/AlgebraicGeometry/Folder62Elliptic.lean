/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.AlgebraicGeometry.Folder62Classical
public import Grothendieck.AlgebraicGeometry.Folder62Jacobi
public import Grothendieck.AlgebraicGeometry.Folder62ThetaComplements
public import Grothendieck.AlgebraicGeometry.Folder62Zeta
import Grothendieck.Attr

/-!
# Folder 62, pages 60, 62, 64, 74, 81 and 82: elliptic functions, Hermite's and Jacobi's formulas

An elliptic function for a lattice is `Folder62Classical.IsEllipticFn`: meromorphic on `ℂ` with the
two periods. Mathlib's `L.ωᵢ` is the page's `2ωᵢ`. Values of meromorphic functions at isolated
points are arbitrary, so equalities are off isolated points, or at points where the function is
continuous.

## Main results

* `p81_hermite`: Hermite's formula, (12) p. 81, for given poles and principal parts, and the sum of
  the residues is `0`; `p81_hermite_elliptic`: for every elliptic function, with the existence of
  the poles and principal parts.
* `p81_hermite_rhs_elliptic`: the second member of (12) is elliptic when `Σ A_{i,1} = 0`.
* `exists_zeroPoleSystem`: a finite fundamental system of zeros and poles.
* `p60_theorem_III_IV`: as many zeros as poles, and `Σ aᵢ − Σ bⱼ` is a period.
* `p60_value_count`: an elliptic function takes every value the same number of times.
* `p60_proportional`, `p60_same_principal_parts`, `p60_two_poles`: the other statements of p. 60.
* `p82_jacobi`: Jacobi's formula, (17); `p82_jacobi_elliptic`: the second member is elliptic.
* `p64_jacobi_shift`, `p64_jacobi`: the three forms of p. 64, the third with `−2(n₁η₁ + n₂η₂)z` in
  the exponent; `p64_jacobi_sign_iff`: with the sign of the page it holds only if
  `n₁η₁ + n₂η₂ = 0`; `p64_jacobi_exponent_fails`, `p64_jacobi_exponent_fails_simple`: examples where
  it fails.

No contour integral is used: the sum of the residues and Théorèmes III and IV come from the
quasi-periods of `ζ` and `σ` and Legendre's relation. Théorème V of p. 60 is in `Folder62Rational`.

## References

* A. Grothendieck, folder 62, pp. 60, 62, 64, 74, 81, 82; transcriptions
  `transcripts/62/batch-03.fr.tex`, `transcripts/62/batch-04.fr.tex`,
  `transcripts/62/batch-05.fr.tex`; modernised reading `transcripts/62/62.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder62Elliptic

open Complex PeriodPair Filter Folder62Zeta Folder62Classical Folder62Jacobi
open scoped Real Topology

variable {L : PeriodPair}

/-! ### Entire functions with additive quasi-periods -/

/-- A function which, near each point and off this point, is equal to an analytic function, is
equal off isolated points to an entire function. -/
theorem exists_entire {h : ℂ → ℂ} (hh : ∀ z, ∃ g, AnalyticAt ℂ g z ∧ h =ᶠ[𝓝[≠] z] g) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ z, h =ᶠ[𝓝[≠] z] H := by
  choose g hg hgh using hh
  have key : ∀ z, (fun w => g w w) =ᶠ[𝓝 z] g z := by
    intro z
    have h1 : ∀ᶠ w in 𝓝[≠] z, ∀ᶠ v in 𝓝 w, h v = g z v := by
      have := eventually_eventually_nhdsWithin.2 (hgh z)
      filter_upwards [this, self_mem_nhdsWithin] with w hw hwz
      rwa [isOpen_compl_singleton.nhdsWithin_eq hwz] at hw
    have h2 : ∀ᶠ w in 𝓝[≠] z, g w w = g z w := by
      filter_upwards [h1, nhdsWithin_le_nhds (hg z).eventually_analyticAt] with w hw hw2
      have h3 : g w =ᶠ[𝓝[≠] w] g z := (hgh w).symm.trans (hw.filter_mono nhdsWithin_le_nhds)
      exact tendsto_nhds_unique_of_eventuallyEq
        ((hg w).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (hw2.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h3
    exact eventually_nhdsWithin_iff.1 h2 |>.mono fun w hw => by
      by_cases hwz : w = z
      · rw [hwz]
      · exact hw hwz
  refine ⟨fun w => g w w, fun z => ((hg z).congr (key z).symm).differentiableAt, fun z => ?_⟩
  exact (hgh z).trans ((key z).symm.filter_mono nhdsWithin_le_nhds)

/-- Two continuous functions equal off a point near this point are equal at this point. -/
theorem eq_of_eventuallyEq_nhdsNE {f g : ℂ → ℂ} {z : ℂ} (hf : ContinuousAt f z)
    (hg : ContinuousAt g z) (h : f =ᶠ[𝓝[≠] z] g) : f z = g z :=
  tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.tendsto.mono_left nhdsWithin_le_nhds) h

/-- Translation of a property true near `z + w`, off `z + w`. -/
theorem eventually_add {p : ℂ → Prop} {z w : ℂ} (h : ∀ᶠ u in 𝓝[≠] (z + w), p u) :
    ∀ᶠ u in 𝓝[≠] z, p (u + w) := by
  have : Tendsto (fun u => u + w) (𝓝[≠] z) (𝓝[≠] (z + w)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_add_const w).tendsto z).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with u hu h using hu (add_right_cancel h)⟩
  exact this.eventually h

theorem analyticAt_sub {g : ℂ → ℂ} {z c : ℂ} (h : AnalyticAt ℂ g (z - c)) :
    AnalyticAt ℂ (fun w => g (w - c)) z :=
  AnalyticAt.comp_of_eq (g := g) (f := fun w => w - c) h (by fun_prop) rfl

/-- One of the pairs `(ω₁, ω₂)`, `(ω₂, ω₁)` is direct. -/
theorem exists_isDirect (L : PeriodPair) :
    IsDirect L (hω₁ L) (hω₂ L) ∨ IsDirect L (hω₂ L) (hω₁ L) := by
  have h0 := im_div_ne_zero L
  have e : ∀ x y : ℂ, x / 2 / (y / 2) = x / y := fun x y => by field_simp
  rcases lt_or_gt_of_ne h0 with h | h
  · refine Or.inr ⟨Or.inr ⟨rfl, rfl⟩, ?_⟩
    rw [hω₁, hω₂, e, ← inv_div, inv_im]
    exact div_pos (neg_pos.2 h) (normSq_pos.2 fun h1 => by rw [h1] at h; simp at h)
  · exact Or.inl ⟨Or.inl ⟨rfl, rfl⟩, by rwa [hω₁, hω₂, e]⟩

/-- Legendre's relation gives `q₁·2ω₂ − q₂·2ω₁ = ±2πi`, `qᵢ` the quasi-periods of `ζ`. -/
theorem legendre_pm (L : PeriodPair) : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧
    quasiPeriod L L.ω₁ * L.ω₂ - quasiPeriod L L.ω₂ * L.ω₁ = e * (2 * π * I) := by
  have hq1 := quasiPeriod_eq_two_mul L L.ω₁_mem_lattice L.ω₁_div_two_notMem_lattice
  have hq2 := quasiPeriod_eq_two_mul L L.ω₂_mem_lattice L.ω₂_div_two_notMem_lattice
  rcases exists_isDirect L with h | h
  · refine ⟨1, Or.inl rfl, ?_⟩
    have := h.legendre
    rw [hq1, hq2]
    rw [hω₁, hω₂] at this
    push_cast
    linear_combination 4 * this
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have := h.legendre
    rw [hq1, hq2]
    rw [hω₁, hω₂] at this
    push_cast
    linear_combination -4 * this

/-- An entire `H` with `H(z + 2ωᵢ) = H(z) + N·2ηᵢ`, `i = 1, 2`, is constant, and `N = 0`: `H'` is
constant by Theorem I, and Legendre's relation excludes `N ≠ 0`. -/
theorem const_of_quasi {H : ℂ → ℂ} (hH : Differentiable ℂ H) {N : ℂ}
    (h₁ : ∀ z, H (z + L.ω₁) = H z + N * quasiPeriod L L.ω₁)
    (h₂ : ∀ z, H (z + L.ω₂) = H z + N * quasiPeriod L L.ω₂) : N = 0 ∧ ∀ z, H z = H 0 := by
  have hd : ∀ {c d : ℂ}, (∀ z, H (z + c) = H z + d) → ∀ z, deriv H (z + c) = deriv H z := by
    intro c d h z
    rw [← deriv_comp_add_const, show (fun y => H (y + c)) = fun y => H y + d from funext h,
      deriv_add_const]
  have hc := p60_theorem_I L (deriv H) (hH.contDiff (n := 2)).differentiable_deriv_two
    (hd h₁) (hd h₂)
  have hlin : ∀ z, H z = deriv H 0 * z + H 0 := by
    intro z
    have hD : ∀ w, HasDerivAt (fun w => H w - deriv H 0 * w) 0 w := fun w => by
      have := (hH w).hasDerivAt.sub ((hasDerivAt_id w).const_mul (deriv H 0))
      rw [hc w 0, mul_one, sub_self] at this
      exact this
    have := is_const_of_deriv_eq_zero (fun w => (hD w).differentiableAt)
      (fun w => (hD w).deriv) z 0
    simp only [mul_zero, sub_zero] at this
    linear_combination this
  have e₁ := h₁ 0
  have e₂ := h₂ 0
  rw [zero_add, hlin] at e₁ e₂
  obtain ⟨e, he, hleg⟩ := legendre_pm L
  have hπ : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  have he0 : (e : ℂ) ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  have hN : N = 0 := by
    have h3 : N * (e * (2 * π * I)) = 0 := by
      rw [← hleg]; linear_combination L.ω₁ * e₂ - L.ω₂ * e₁
    exact (mul_eq_zero.1 h3).resolve_right (mul_ne_zero he0 hπ)
  refine ⟨hN, fun z => ?_⟩
  have hc0 : deriv H 0 = 0 := by
    have h3 : deriv H 0 * L.ω₁ = 0 := by rw [hN] at e₁; linear_combination e₁
    exact (mul_eq_zero.1 h3).resolve_right (ω₁_ne_zero L)
  rw [hlin, hc0, zero_mul, zero_add]

/-! ### Hermite's formula (12) (pages 62 and 81) -/

/-- The term of Hermite's formula of index `j ≥ 1`: `ζu` for `j = 1` and
`((−1)ʲ/(j − 1)!) ℘^{(j−2)}(u)` for `j ≥ 2`; its principal part at `0` is `1/uʲ`. -/
noncomputable def hermiteTerm (L : PeriodPair) (j : ℕ) (u : ℂ) : ℂ :=
  if j = 1 then weierstrassZeta L u
  else (-1) ^ j / (j - 1).factorial * iteratedDeriv (j - 2) ℘[L] u

theorem iteratedDeriv_analyticAt {g : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ g z) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n g) z := by
  rw [iteratedDeriv_eq_iterate]
  exact h.iterated_deriv n

theorem hasDerivAt_hermiteTerm {j : ℕ} (hj : 1 ≤ j) {u : ℂ} (hu : u ∉ L.lattice) :
    HasDerivAt (hermiteTerm L j) (-j * hermiteTerm L (j + 1) u) u := by
  have hj1 : j + 1 ≠ 1 := by omega
  rcases eq_or_ne j 1 with rfl | h1
  · have e : hermiteTerm L 1 = weierstrassZeta L := funext fun u => by simp [hermiteTerm]
    rw [e]
    refine (hasDerivAt_weierstrassZeta L hu).congr_deriv ?_
    simp [hermiteTerm]
  · obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
    have hA : AnalyticAt ℂ (iteratedDeriv n ℘[L]) u :=
      iteratedDeriv_analyticAt (L.analyticOnNhd_weierstrassP u hu) n
    have h2 := hA.differentiableAt.hasDerivAt.const_mul
      ((-1) ^ (n + 2) / ((n + 2 - 1).factorial : ℂ))
    have e : hermiteTerm L (n + 2) = fun u =>
        (-1) ^ (n + 2) / ((n + 2 - 1).factorial : ℂ) * iteratedDeriv n ℘[L] u :=
      funext fun u => by rw [hermiteTerm, ite_eq_right h1, Nat.add_sub_cancel]
    rw [e]
    refine h2.congr_deriv ?_
    rw [hermiteTerm, ite_eq_right hj1, ← iteratedDeriv_succ,
      show n + 2 + 1 - 2 = n + 1 by omega, show n + 2 + 1 - 1 = (n + 1) + 1 by omega,
      show n + 2 - 1 = n + 1 by omega, Nat.factorial_succ (n + 1)]
    have h3 : ((n + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h4 : (n : ℂ) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
    push_cast
    field_simp
    ring

theorem analyticAt_hermiteTerm {j : ℕ} (hj : 1 ≤ j) {u : ℂ} (hu : u ∉ L.lattice) :
    AnalyticAt ℂ (hermiteTerm L j) u := by
  refine DifferentiableOn.analyticAt (s := (L.lattice : Set ℂ)ᶜ) (fun v hv => ?_)
    ((isOpen_compl_lattice L).mem_nhds hu)
  exact (hasDerivAt_hermiteTerm hj hv).differentiableAt.differentiableWithinAt

/-- The principal part of `hermiteTerm L j` at `0` is `1/uʲ`. -/
theorem hermiteTerm_zero (L : PeriodPair) {j : ℕ} (hj : 1 ≤ j) :
    ∃ g, AnalyticAt ℂ g 0 ∧ hermiteTerm L j =ᶠ[𝓝[≠] 0] fun u => 1 / u ^ j + g u := by
  induction j, hj using Nat.le_induction with
  | base =>
    refine ⟨zetaExcept L, (differentiableOn_zetaExcept L).analyticAt
      (L.compl_lattice_sdiff_singleton_mem_nhds 0), .of_forall fun u => ?_⟩
    simp [hermiteTerm, weierstrassZeta]
  | succ j hj ih =>
    obtain ⟨g, hg, h⟩ := ih
    have hj0 : (j : ℂ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
    refine ⟨fun u => -(1 / j) * deriv g u, analyticAt_const.mul hg.deriv, ?_⟩
    have hL : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ∉ L.lattice := by
      filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
        self_mem_nhdsWithin] with u hu hu0 hl using hu ⟨hl, hu0⟩
    filter_upwards [h.nhdsNE_deriv, hL, self_mem_nhdsWithin,
      nhdsWithin_le_nhds hg.eventually_analyticAt] with u hu hul hu0 hga
    have hu0' : u ≠ 0 := hu0
    rw [(hasDerivAt_hermiteTerm hj hul).deriv] at hu
    have d : HasDerivAt (fun u : ℂ => 1 / u ^ j + g u) _ u :=
      ((hasDerivAt_const u (1 : ℂ)).div (hasDerivAt_pow j u) (pow_ne_zero _ hu0')).add
        hga.differentiableAt.hasDerivAt
    rw [d.deriv] at hu
    have e : hermiteTerm L (j + 1) u = -(1 / j) * (-j * hermiteTerm L (j + 1) u) := by
      field_simp
    rw [e, hu, mul_add]
    congr 1
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    field_simp
    ring

theorem iteratedDeriv_weierstrassP_add (n : ℕ) {l : ℂ} (hl : l ∈ L.lattice) (u : ℂ) :
    iteratedDeriv n ℘[L] (u + l) = iteratedDeriv n ℘[L] u := by
  have h := congrFun (iteratedDeriv_comp_add_const n ℘[L] l) u
  rw [← h]
  congr 1
  exact funext fun z => L.weierstrassP_add_coe z ⟨l, hl⟩

theorem hermiteTerm_add {j : ℕ} {l u : ℂ} (hl : l ∈ L.lattice) (hu : u ∉ L.lattice) :
    hermiteTerm L j (u + l) = hermiteTerm L j u + (if j = 1 then quasiPeriod L l else 0) := by
  rw [hermiteTerm, hermiteTerm]
  split_ifs with h
  · exact weierstrassZeta_add L hl hu
  · rw [iteratedDeriv_weierstrassP_add _ hl, add_zero]

/-- The principal part of `hermiteTerm L j` at a period `l` is `1/(u − l)ʲ`. -/
theorem hermiteTerm_lattice {j : ℕ} (hj : 1 ≤ j) {l : ℂ} (hl : l ∈ L.lattice) :
    ∃ g, AnalyticAt ℂ g l ∧ hermiteTerm L j =ᶠ[𝓝[≠] l] fun u => 1 / (u - l) ^ j + g u := by
  obtain ⟨g, hg, h⟩ := hermiteTerm_zero L hj
  have hg' : AnalyticAt ℂ (fun u => g (u - l)) l :=
    analyticAt_sub (by rwa [sub_self])
  refine ⟨fun u => g (u - l) + (if j = 1 then quasiPeriod L l else 0),
    hg'.add analyticAt_const, ?_⟩
  have h1 : ∀ᶠ u in 𝓝[≠] l, hermiteTerm L j (u + -l) = 1 / (u + -l) ^ j + g (u + -l) :=
    eventually_add (by rwa [add_neg_cancel])
  have hL : ∀ᶠ u in 𝓝[≠] l, u + -l ∉ L.lattice := eventually_add (p := fun u => u ∉ L.lattice) (by
    rw [add_neg_cancel]
    filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with u hu hu0 hl using hu ⟨hl, hu0⟩)
  filter_upwards [h1, hL] with u hu hul
  have := hermiteTerm_add (j := j) hl hul
  rw [neg_add_cancel_right] at this
  rw [this, hu, ← sub_eq_add_neg]
  ring

/-- Hermite's formula for a function given off isolated points. -/
theorem hermite_aux {ι : Type*} [Fintype ι] {f : ℂ → ℂ} (h₁ : f.Periodic L.ω₁)
    (h₂ : f.Periodic L.ω₂) {a : ι → ℂ} {k : ι → ℕ} (hk : ∀ i, 1 ≤ k i) {A : ι → ℕ → ℂ}
    (hdist : ∀ i i', a i - a i' ∈ L.lattice → i = i')
    (hpp : ∀ i, ∃ g, AnalyticAt ℂ g (a i) ∧
      f =ᶠ[𝓝[≠] a i] fun z => ∑ j ∈ Finset.Icc 1 (k i), A i j / (z - a i) ^ j + g z)
    (hhol : ∀ z, (∀ i, z - a i ∉ L.lattice) → ∃ g, AnalyticAt ℂ g z ∧ f =ᶠ[𝓝[≠] z] g) :
    (∑ i, A i 1 = 0) ∧ ∃ C, ∀ z, f =ᶠ[𝓝[≠] z] fun w =>
      C + ∑ i, ∑ j ∈ Finset.Icc 1 (k i), A i j * hermiteTerm L j (w - a i) := by
  set R : ℂ → ℂ := fun z => ∑ i, ∑ j ∈ Finset.Icc 1 (k i), A i j * hermiteTerm L j (z - a i)
    with hR
  have hterm : ∀ i j z, 1 ≤ j → z - a i ∉ L.lattice →
      AnalyticAt ℂ (fun z => A i j * hermiteTerm L j (z - a i)) z := fun i j z hj hz =>
    analyticAt_const.mul (analyticAt_sub (analyticAt_hermiteTerm hj hz))
  have hoff : ∀ z, (∀ i, z - a i ∉ L.lattice) → AnalyticAt ℂ R z := by
    intro z hz
    exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j hj =>
      hterm i j z (Finset.mem_Icc.1 hj).1 (hz i)
  classical
  have hloc : ∀ z, ∃ g, AnalyticAt ℂ g z ∧ (fun z => f z - R z) =ᶠ[𝓝[≠] z] g := by
    intro p
    by_cases hp : ∀ i, p - a i ∉ L.lattice
    · obtain ⟨g, hg, h⟩ := hhol p hp
      exact ⟨fun z => g z - R z, hg.sub (hoff p hp), h.mono fun w hw => by simp only [hw]⟩
    push Not at hp
    obtain ⟨i, hi⟩ := hp
    obtain ⟨g, hg, hfg⟩ := hpp i
    have hper : ∀ z, f (z - (p - a i)) = f z := by
      have := periodic_of_mem_lattice L h₁ h₂ hi
      exact this.sub_eq
    have hfp : ∀ᶠ z in 𝓝[≠] p, f z =
        ∑ j ∈ Finset.Icc 1 (k i), A i j / (z - p) ^ j + g (z - (p - a i)) := by
      have : ∀ᶠ z in 𝓝[≠] p, f (z + -(p - a i)) = ∑ j ∈ Finset.Icc 1 (k i),
          A i j / (z + -(p - a i) - a i) ^ j + g (z + -(p - a i)) :=
        eventually_add (by rwa [show p + -(p - a i) = a i by ring])
      filter_upwards [this] with z hz
      rw [← sub_eq_add_neg, hper] at hz
      rw [hz]
      simp only [show z - (p - a i) - a i = z - p by ring]
    have hg' : AnalyticAt ℂ (fun z => g (z - (p - a i))) p :=
      analyticAt_sub (by rwa [show p - (p - a i) = a i by ring])
    choose! G hG hGe using fun j (hj : 1 ≤ j) => hermiteTerm_lattice (L := L) hj hi
    have hG' : ∀ j, 1 ≤ j → AnalyticAt ℂ (fun z => G j (z - a i)) p := fun j hj =>
      analyticAt_sub (hG j hj)
    have hGe' : ∀ j ∈ Finset.Icc 1 (k i), ∀ᶠ z in 𝓝[≠] p,
        hermiteTerm L j (z - a i) = 1 / (z - p) ^ j + G j (z - a i) := by
      intro j hj
      have : ∀ᶠ z in 𝓝[≠] p, hermiteTerm L j (z + -a i) =
          1 / (z + -a i - (p - a i)) ^ j + G j (z + -a i) :=
        eventually_add (by rw [← sub_eq_add_neg]; exact hGe j (Finset.mem_Icc.1 hj).1)
      filter_upwards [this] with z hz
      rw [← sub_eq_add_neg, show z - a i - (p - a i) = z - p by ring] at hz
      exact hz
    refine ⟨fun z => g (z - (p - a i)) - ∑ j ∈ Finset.Icc 1 (k i), A i j * G j (z - a i) -
      ∑ i' ∈ Finset.univ.erase i, ∑ j ∈ Finset.Icc 1 (k i'), A i' j * hermiteTerm L j (z - a i'),
      ?_, ?_⟩
    · refine (hg'.sub ?_).sub ?_
      · exact Finset.analyticAt_fun_sum _ fun j hj =>
          analyticAt_const.mul (hG' j (Finset.mem_Icc.1 hj).1)
      · refine Finset.analyticAt_fun_sum _ fun i' hi' => Finset.analyticAt_fun_sum _ fun j hj =>
          hterm i' j p (Finset.mem_Icc.1 hj).1 fun h => (Finset.mem_erase.1 hi').1 ?_
        refine hdist i' i ?_
        have := sub_mem hi h
        rwa [show p - a i - (p - a i') = a i' - a i by ring] at this
    · filter_upwards [hfp, (Filter.eventually_all_finset _).2 hGe'] with z hz hzG
      rw [hz, hR]
      simp only
      have e : ∑ j ∈ Finset.Icc 1 (k i), A i j * hermiteTerm L j (z - a i) =
          ∑ j ∈ Finset.Icc 1 (k i), A i j / (z - p) ^ j +
            ∑ j ∈ Finset.Icc 1 (k i), A i j * G j (z - a i) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j hj => by rw [hzG j hj, mul_add, mul_one_div]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), e]
      ring
  obtain ⟨H, hH, hHe⟩ := exists_entire hloc
  -- the quasi-periods
  have hq : ∀ l ∈ L.lattice, ∀ z, H (z + l) = H z + -(∑ i, A i 1) * quasiPeriod L l := by
    intro l hl z
    refine eq_of_eventuallyEq_nhdsNE (f := fun z => H (z + l))
      (g := fun z => H z + -(∑ i, A i 1) * quasiPeriod L l)
      (hH.continuous.comp (continuous_add_const l)).continuousAt
      (hH.continuous.add continuous_const).continuousAt ?_
    have hL : ∀ᶠ u in 𝓝[≠] z, ∀ i, u - a i ∉ L.lattice := by
      refine eventually_all.2 fun i => ?_
      have := L.compl_lattice_sdiff_singleton_mem_nhds (z - a i)
      have h3 := ((continuous_sub_right (a i)).tendsto z).eventually this
      filter_upwards [nhdsWithin_le_nhds h3, self_mem_nhdsWithin] with u hu huz h
      exact hu ⟨h, fun h' => huz (sub_left_injective h')⟩
    filter_upwards [eventually_add (hHe (z + l)), hHe z, hL] with u hu1 hu2 huL
    rw [← hu1, ← hu2, periodic_of_mem_lattice L h₁ h₂ hl u, hR]
    simp only
    have : ∀ i, ∑ j ∈ Finset.Icc 1 (k i), A i j * hermiteTerm L j (u + l - a i) =
        ∑ j ∈ Finset.Icc 1 (k i), A i j * hermiteTerm L j (u - a i) +
          A i 1 * quasiPeriod L l := by
      intro i
      rw [Finset.sum_congr rfl fun j _ => by
        rw [show u + l - a i = u - a i + l by ring, hermiteTerm_add hl (huL i), mul_add],
        Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.2 ⟨le_rfl, hk i⟩)
        fun j _ hj => by rw [ite_eq_right hj, mul_zero]]
      simp
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  obtain ⟨hN, hconst⟩ := const_of_quasi hH (hq _ L.ω₁_mem_lattice) (hq _ L.ω₂_mem_lattice)
  refine ⟨neg_eq_zero.1 hN, H 0, fun z => ?_⟩
  filter_upwards [hHe z] with w hw
  rw [← hconst w, ← hw]
  ring

/-- **Hermite's formula**, (12) p. 81 and p. 62. Let `f` have the periods `2ω₁`, `2ω₂` (Mathlib's
`L.ω₁`, `L.ω₂`), with the poles `aᵢ`, distinct up to periods, of principal parts
`Σ_{1 ≤ j ≤ kᵢ} A_{i,j}/(z − aᵢ)ʲ`, and no other poles up to periods. Then
`f(z) = C + Σᵢ (A_{i,1}ζ(z − aᵢ) + A_{i,2}℘(z − aᵢ) + ⋯ + ((−1)^{kᵢ}/(kᵢ − 1)!) A_{i,kᵢ}
℘^{(kᵢ−2)}(z − aᵢ))` off the poles, and the sum of the residues `Σ A_{i,1}` is `0` (Théorème II,
p. 60; p. 74, a'')). On p. 81 the order of the last derivative is hard to read; p. 62 has `α − 2`.
The page integrates round a parallelogram; here `Σ A_{i,1} = 0` comes from Legendre's relation. -/
@[montpellier "62, 62", montpellier "62, 81", montpellier "62, 60",
  montpellier "62, 74"]
theorem p81_hermite {ι : Type*} [Fintype ι] {f : ℂ → ℂ} (h₁ : f.Periodic L.ω₁)
    (h₂ : f.Periodic L.ω₂) {a : ι → ℂ} {k : ι → ℕ} (hk : ∀ i, 1 ≤ k i) {A : ι → ℕ → ℂ}
    (hdist : ∀ i i', a i - a i' ∈ L.lattice → i = i')
    (hpp : ∀ i, ∃ g, AnalyticAt ℂ g (a i) ∧
      f =ᶠ[𝓝[≠] a i] fun z => ∑ j ∈ Finset.Icc 1 (k i), A i j / (z - a i) ^ j + g z)
    (hhol : ∀ z, (∀ i, z - a i ∉ L.lattice) → AnalyticAt ℂ f z) :
    (∑ i, A i 1 = 0) ∧ ∃ C, ∀ z, (∀ i, z - a i ∉ L.lattice) →
      f z = C + ∑ i, ∑ j ∈ Finset.Icc 1 (k i), A i j * hermiteTerm L j (z - a i) := by
  obtain ⟨h1, C, h2⟩ := hermite_aux h₁ h₂ hk hdist hpp fun z hz => ⟨f, hhol z hz, .rfl⟩
  refine ⟨h1, C, fun z hz => eq_of_eventuallyEq_nhdsNE (g := fun z => C + ∑ i,
    ∑ j ∈ Finset.Icc 1 (k i), A i j * hermiteTerm L j (z - a i)) (hhol z hz).continuousAt ?_ (h2 z)⟩
  exact (analyticAt_const.add (Finset.analyticAt_fun_sum _ fun i _ =>
    Finset.analyticAt_fun_sum _ fun j hj => analyticAt_const.mul
      (analyticAt_sub (analyticAt_hermiteTerm (Finset.mem_Icc.1 hj).1 (hz i))))).continuousAt

theorem meromorphicAt_hermiteTerm {j : ℕ} (hj : 1 ≤ j) (u : ℂ) :
    MeromorphicAt (hermiteTerm L j) u := by
  by_cases hu : u ∈ L.lattice
  · obtain ⟨g, hg, h⟩ := hermiteTerm_lattice hj hu
    refine MeromorphicAt.congr (?_ : MeromorphicAt (fun v => 1 / (v - u) ^ j + g v) u) h.symm
    exact ((MeromorphicAt.const 1 u).div (by fun_prop)).add hg.meromorphicAt
  · exact (analyticAt_hermiteTerm hj hu).meromorphicAt

/-- **Page 81** (« le deuxième membre est elliptique »): for any `aᵢ` and `A_{i,j}` with
`Σ A_{i,1} = 0`, the second member of (12) is elliptic. It is stated for the function equal to it
off the points homologous to the `aᵢ`, and to `0` at these points, where the values of `ζ` and `℘`
in Lean are arbitrary. -/
@[montpellier "62, 81"]
theorem p81_hermite_rhs_elliptic {ι : Type*} [Fintype ι] {a : ι → ℂ} {k : ι → ℕ}
    (hk : ∀ i, 1 ≤ k i) {A : ι → ℕ → ℂ} (hA : ∑ i, A i 1 = 0) (C : ℂ) :
    ∃ f, IsEllipticFn L f ∧ (∀ z, (∀ i, z - a i ∉ L.lattice) → AnalyticAt ℂ f z ∧
      f z = C + ∑ i, ∑ j ∈ Finset.Icc 1 (k i), A i j * hermiteTerm L j (z - a i)) ∧
      ∀ z, (∃ i, z - a i ∈ L.lattice) → f z = 0 := by
  classical
  set R : ℂ → ℂ := fun z =>
    C + ∑ i, ∑ j ∈ Finset.Icc 1 (k i), A i j * hermiteTerm L j (z - a i) with hR
  -- the set of the points off the poles is open
  have hop : ∀ z, (∀ i, z - a i ∉ L.lattice) → ∀ᶠ w in 𝓝 z, ∀ i, w - a i ∉ L.lattice := by
    intro z hz
    refine eventually_all.2 fun i => ?_
    exact (L.isClosed_lattice.isOpen_compl.preimage (continuous_sub_right (a i))).mem_nhds (hz i)
  have hoff : ∀ z, ∀ᶠ w in 𝓝[≠] z, ∀ i, w - a i ∉ L.lattice := by
    intro z
    refine eventually_all.2 fun i => ?_
    by_cases hi : z - a i ∈ L.lattice
    · have h0 : ∀ᶠ v in 𝓝[≠] (z + -z), v ∉ L.lattice := by
        rw [add_neg_cancel]
        filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
          self_mem_nhdsWithin] with u hu hu0 hl using hu ⟨hl, hu0⟩
      filter_upwards [eventually_add h0] with w hw h
      exact hw (by simpa [sub_eq_add_neg] using sub_mem h hi)
    · exact nhdsWithin_le_nhds
        ((L.isClosed_lattice.isOpen_compl.preimage (continuous_sub_right (a i))).mem_nhds hi)
  have hRa : ∀ z, (∀ i, z - a i ∉ L.lattice) → AnalyticAt ℂ R z := fun z hz =>
    analyticAt_const.add (Finset.analyticAt_fun_sum _ fun i _ =>
      Finset.analyticAt_fun_sum _ fun j hj => analyticAt_const.mul
        (analyticAt_sub (analyticAt_hermiteTerm (Finset.mem_Icc.1 hj).1 (hz i))))
  have hRm : Meromorphic R := fun z => by
    refine (MeromorphicAt.const C z).add (MeromorphicAt.fun_sum fun i _ =>
      MeromorphicAt.fun_sum fun j hj => (MeromorphicAt.const _ z).mul ?_)
    exact (meromorphicAt_hermiteTerm (Finset.mem_Icc.1 hj).1 (z - a i)).comp_analyticAt
      (f := hermiteTerm L j) (g := fun w => w - a i) (by fun_prop)
  have hRl : ∀ l ∈ L.lattice, ∀ z, (∀ i, z - a i ∉ L.lattice) → R (z + l) = R z := by
    intro l hl z hz
    have : ∀ i, ∑ j ∈ Finset.Icc 1 (k i), A i j * hermiteTerm L j (z + l - a i) =
        ∑ j ∈ Finset.Icc 1 (k i), A i j * hermiteTerm L j (z - a i) +
          A i 1 * quasiPeriod L l := by
      intro i
      rw [Finset.sum_congr rfl fun j _ => by
        rw [show z + l - a i = z - a i + l by ring, hermiteTerm_add hl (hz i), mul_add],
        Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_Icc.2 ⟨le_rfl, hk i⟩)
        fun j _ hj => by rw [ite_eq_right hj, mul_zero]]
      simp
    simp only [hR]
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, ← Finset.sum_mul, hA]
    ring
  set f : ℂ → ℂ := fun z => if ∀ i, z - a i ∉ L.lattice then R z else 0 with hf
  have hfR : ∀ z, (∀ i, z - a i ∉ L.lattice) → f z = R z := fun z hz => ite_eq_left hz
  have hper : ∀ l ∈ L.lattice, f.Periodic l := by
    intro l hl z
    have e : (∀ i, z + l - a i ∉ L.lattice) ↔ ∀ i, z - a i ∉ L.lattice :=
      forall_congr' fun i => not_congr
        ⟨fun h => by simpa [add_sub_right_comm] using sub_mem h hl,
          fun h => by simpa [add_sub_right_comm] using add_mem h hl⟩
    by_cases hz : ∀ i, z - a i ∉ L.lattice
    · rw [hfR _ (e.2 hz), hfR _ hz, hRl l hl z hz]
    · simp only [hf]
      rw [ite_eq_right hz, ite_eq_right fun h => hz (e.1 h)]
  refine ⟨f, ⟨fun z => (hRm z).congr ((hoff z).mono fun w hw => (hfR w hw).symm),
    hper _ L.ω₁_mem_lattice, hper _ L.ω₂_mem_lattice⟩, fun z hz => ⟨?_, hfR z hz⟩, ?_⟩
  · exact (hRa z hz).congr ((hop z hz).mono fun w hw => (hfR w hw).symm)
  · rintro z ⟨i, hi⟩
    exact ite_eq_right fun h => h i hi

/-! ### Theorems on zeros and poles (page 60), Jacobi's formula (pages 64 and 82) -/

/-- `(aᵢ)` and `(bⱼ)` are a fundamental system of zeros and of poles of `f` (p. 82), each counted
with its multiplicity: at each `z` the order of `f` is the number of `aᵢ` homologous to `z` minus
the number of `bⱼ` homologous to `z`. (An `aᵢ` homologous to a `bⱼ` cancels it.) -/
def IsZeroPoleSystem (L : PeriodPair) (f : ℂ → ℂ) {ι κ : Type*} (a : ι → ℂ) (b : κ → ℂ) : Prop :=
  ∀ z, meromorphicOrderAt f z =
    (((Nat.card {i // z - a i ∈ L.lattice} : ℤ) - Nat.card {j // z - b j ∈ L.lattice} : ℤ) :
      WithTop ℤ)

/-- The order of `σ(· − a)` at `z` is `1` if `z − a` is a period, and `0` otherwise. -/
theorem order_sigma_sub (a z : ℂ) [Decidable (z - a ∈ L.lattice)] :
    meromorphicOrderAt (fun w => weierstrassSigma L (w - a)) z =
      ((if z - a ∈ L.lattice then 1 else 0 : ℤ) : WithTop ℤ) := by
  have hA : AnalyticAt ℂ (fun w => weierstrassSigma L (w - a)) z :=
    analyticAt_sub ((differentiable_weierstrassSigma L).analyticAt _)
  rw [meromorphicOrderAt_eq_int_iff hA.meromorphicAt]
  split_ifs with h
  · have hd : Differentiable ℂ fun w => weierstrassSigma L (w - a) :=
      (differentiable_weierstrassSigma L).comp (differentiable_id.sub_const a)
    refine ⟨dslope (fun w => weierstrassSigma L (w - a)) z, ?_, ?_, ?_⟩
    · exact DifferentiableOn.analyticAt
        ((differentiableOn_dslope Filter.univ_mem).2 hd.differentiableOn) Filter.univ_mem
    · rw [dslope_same, deriv_comp_sub_const]
      exact Folder62ThetaComplements.p81_sigma_simple h
    · filter_upwards with w
      have := sub_smul_dslope (fun w => weierstrassSigma L (w - a)) z w
      rw [zpow_one, this, (weierstrassSigma_eq_zero_iff L).2 h, sub_zero]
  · exact ⟨_, hA, fun h' => h ((weierstrassSigma_eq_zero_iff L).1 h'), .of_forall fun w => by simp⟩

theorem order_prod_sigma {ι : Type*} [Fintype ι] (a : ι → ℂ) (z : ℂ) :
    MeromorphicAt (fun w => ∏ i, weierstrassSigma L (w - a i)) z ∧
    meromorphicOrderAt (fun w => ∏ i, weierstrassSigma L (w - a i)) z =
      ((Nat.card {i // z - a i ∈ L.lattice} : ℤ) : WithTop ℤ) := by
  classical
  have hm : ∀ i ∈ Finset.univ, MeromorphicAt (fun w => weierstrassSigma L (w - a i)) z :=
    fun i _ => (analyticAt_sub ((differentiable_weierstrassSigma L).analyticAt _)).meromorphicAt
  have e : (fun w => ∏ i, weierstrassSigma L (w - a i)) =
      ∏ i, fun w => weierstrassSigma L (w - a i) := by
    funext w; rw [Finset.prod_apply]
  rw [e]
  refine ⟨MeromorphicAt.prod hm, ?_⟩
  rw [meromorphicOrderAt_prod hm, Finset.sum_congr rfl fun i _ => order_sigma_sub (a i) z]
  rw [← WithTop.coe_sum, Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem prod_sigma_eventually_ne {ι : Type*} [Fintype ι] (c : ι → ℂ) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, ∏ i, weierstrassSigma L (w - c i) ≠ 0 := by
  obtain ⟨h1, h2⟩ := order_prod_sigma (L := L) c z
  exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero h1).1 (by
    rw [h2]; exact WithTop.coe_ne_top)

theorem continuous_prod_sigma {ι : Type*} [Fintype ι] (c : ι → ℂ) :
    Continuous fun w => ∏ i, weierstrassSigma L (w - c i) := by
  exact continuous_finsetProd _ fun i _ =>
    (differentiable_weierstrassSigma L).continuous.comp (continuous_sub_right (c i))

theorem prod_sigma_add {ι : Type*} [Fintype ι] (a : ι → ℂ) {w : ℂ} (hw : w ∈ L.lattice)
    (h2 : w / 2 ∉ L.lattice) (z : ℂ) :
    ∏ i, weierstrassSigma L (z + w - a i) = (-1) ^ Fintype.card ι *
      exp (quasiPeriod L w * (Fintype.card ι * (z + w / 2) - ∑ i, a i)) *
        ∏ i, weierstrassSigma L (z - a i) := by
  have h : ∀ i, weierstrassSigma L (z + w - a i) =
      -1 * exp (quasiPeriod L w * (z + w / 2 - a i)) * weierstrassSigma L (z - a i) := by
    intro i
    rw [show z + w - a i = z - a i + w by ring, weierstrassSigma_add L hw h2,
      show z - a i + w / 2 = z + w / 2 - a i by ring]
    ring
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, ← Complex.exp_sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- For an elliptic `f` with zeros `aᵢ` and poles `bⱼ`, the function `f Πσ(z − bⱼ)/Πσ(z − aᵢ)` is
an entire function `Q` without zeros. -/
theorem exists_quotient {ι κ : Type*} [Fintype ι] [Fintype κ] {f : ℂ → ℂ} (hf : IsEllipticFn L f)
    {a : ι → ℂ} {b : κ → ℂ} (hs : IsZeroPoleSystem L f a b) :
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧ (∀ z, Q z ≠ 0) ∧
      (∀ z, ∀ᶠ w in 𝓝[≠] z, f w = Q w * (∏ i, weierstrassSigma L (w - a i)) /
        ∏ j, weierstrassSigma L (w - b j)) ∧
      ∀ w ∈ L.lattice, w / 2 ∉ L.lattice → ∀ z, Q (z + w) = (-1) ^ Fintype.card κ *
        (-1) ^ Fintype.card ι * exp (quasiPeriod L w *
          (((Fintype.card κ : ℂ) - Fintype.card ι) * (z + w / 2) + (∑ i, a i - ∑ j, b j))) *
            Q z := by
  classical
  set A : ℂ → ℂ := fun w => ∏ i, weierstrassSigma L (w - a i) with hA
  set B : ℂ → ℂ := fun w => ∏ j, weierstrassSigma L (w - b j) with hB
  have hq : ∀ z, ∃ g, AnalyticAt ℂ g z ∧ g z ≠ 0 ∧
      (fun w => f w * B w / A w) =ᶠ[𝓝[≠] z] g := by
    intro z
    obtain ⟨ma, oa⟩ := order_prod_sigma (L := L) a z
    obtain ⟨mb, ob⟩ := order_prod_sigma (L := L) b z
    have mf : MeromorphicAt f z := hf.1 z
    have hm : MeromorphicAt (fun w => f w * B w / A w) z := (mf.mul mb).div ma
    have ho : meromorphicOrderAt (fun w => f w * B w / A w) z = ((0 : ℤ) : WithTop ℤ) := by
      have e1 := meromorphicOrderAt_div (mf.mul mb) ma
      rw [meromorphicOrderAt_mul mf mb, oa, ob, hs z] at e1
      refine Eq.trans e1 ?_
      have h0 : ∀ x y : ℤ, (((x - y : ℤ) : WithTop ℤ) + (y : WithTop ℤ) - (x : WithTop ℤ)) =
          ((0 : ℤ) : WithTop ℤ) := fun x y => by
        rw [← WithTop.coe_add, ← WithTop.LinearOrderedAddCommGroup.coe_sub]
        congr 1
        ring
      exact h0 _ _
    obtain ⟨g, hg, hg0, h⟩ := (meromorphicOrderAt_eq_int_iff hm).1 ho
    refine ⟨g, hg, hg0, h.mono fun w hw => ?_⟩
    simpa using hw
  obtain ⟨Q, hQ, hQe⟩ := exists_entire fun z => (hq z).imp fun g h => ⟨h.1, h.2.2⟩
  refine ⟨Q, hQ, fun z => ?_, fun z => ?_, fun w hw h2 z => ?_⟩
  · obtain ⟨g, hg, hg0, h⟩ := hq z
    rwa [eq_of_eventuallyEq_nhdsNE hQ.continuous.continuousAt hg.continuousAt
      ((hQe z).symm.trans h)]
  · filter_upwards [hQe z, prod_sigma_eventually_ne (L := L) a z,
      prod_sigma_eventually_ne (L := L) b z] with w hw ha hb
    rw [← hw]
    simp only [hA, hB]
    field_simp
  · refine eq_of_eventuallyEq_nhdsNE (f := fun z => Q (z + w)) (g := fun z =>
      (-1) ^ Fintype.card κ * (-1) ^ Fintype.card ι * exp (quasiPeriod L w *
        (((Fintype.card κ : ℂ) - Fintype.card ι) * (z + w / 2) + (∑ i, a i - ∑ j, b j))) * Q z)
      (hQ.continuous.comp (continuous_add_const w)).continuousAt
      (ContinuousAt.mul (by fun_prop) hQ.continuous.continuousAt) ?_
    filter_upwards [eventually_add (hQe (z + w)), hQe z,
      prod_sigma_eventually_ne (L := L) a z] with u hu1 hu2 ha
    rw [← hu1, ← hu2]
    simp only [hA, hB]
    rw [periodic_of_mem_lattice L hf.2.1 hf.2.2 hw u, prod_sigma_add a hw h2,
      prod_sigma_add b hw h2]
    have e1 : ((-1 : ℂ) ^ Fintype.card ι) * (-1) ^ Fintype.card ι = 1 := by
      rw [← mul_pow]; norm_num
    have h1 : ((-1 : ℂ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h3 := Complex.exp_ne_zero (quasiPeriod L w *
      (Fintype.card ι * (u + w / 2) - ∑ i, a i))
    rw [show quasiPeriod L w * (((Fintype.card κ : ℂ) - Fintype.card ι) * (u + w / 2) +
        (∑ i, a i - ∑ j, b j)) = quasiPeriod L w * (Fintype.card κ * (u + w / 2) - ∑ j, b j) -
          quasiPeriod L w * (Fintype.card ι * (u + w / 2) - ∑ i, a i) by ring, exp_sub]
    field_simp
    linear_combination -(f u * ∏ j, weierstrassSigma L (u - b j)) * e1

/-- **Page 60, Théorème III** (as many zeros as poles in a parallelogram of periods, with
multiplicities) and **Théorème IV** (the sum of the zeros is that of the poles « à une période
près »; also the first formula of p. 64): for a fundamental system of zeros `aᵢ` and of poles `bⱼ`
of an elliptic function. No condition on the sides of a parallelogram is needed, since the zeros and
poles are counted up to periods. The equality of the numbers of zeros and poles is also in p. 74,
a''). The last part of Théorème III, on the number of times a value is taken, is
`p60_value_count`. -/
@[montpellier "62, 60", montpellier "62, 64", montpellier "62, 74"]
theorem p60_theorem_III_IV {ι κ : Type*} [Fintype ι] [Fintype κ] {f : ℂ → ℂ}
    (hf : IsEllipticFn L f) {a : ι → ℂ} {b : κ → ℂ} (hs : IsZeroPoleSystem L f a b) :
    Fintype.card ι = Fintype.card κ ∧ ∑ i, a i - ∑ j, b j ∈ L.lattice := by
  obtain ⟨Q, hQ, hQ0, -, hQp⟩ := exists_quotient hf hs
  have p1 := hQp _ L.ω₁_mem_lattice L.ω₁_div_two_notMem_lattice
  have p2 := hQp _ L.ω₂_mem_lattice L.ω₂_div_two_notMem_lattice
  set N : ℂ := (Fintype.card κ : ℂ) - Fintype.card ι with hN
  set T : ℂ := ∑ i, a i - ∑ j, b j with hT
  set ε : ℂ := (-1) ^ Fintype.card κ * (-1) ^ Fintype.card ι with hε
  have hε0 : ε ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  have hG : Differentiable ℂ (fun z => deriv Q z / Q z) := fun z =>
    ((hQ.contDiff (n := 2)).differentiable_deriv_two z).div (hQ z) (hQ0 z)
  have step : ∀ w, (∀ z, Q (z + w) =
      ε * exp (quasiPeriod L w * (N * (z + w / 2) + T)) * Q z) →
      ∀ z, deriv Q (z + w) / Q (z + w) = deriv Q z / Q z + N * quasiPeriod L w := by
    intro w h z
    have dE : HasDerivAt (fun z => ε * exp (quasiPeriod L w * (N * (z + w / 2) + T)))
        (ε * (exp (quasiPeriod L w * (N * (z + w / 2) + T)) * (quasiPeriod L w * N))) z := by
      have := (((((hasDerivAt_id z).add_const (w / 2)).const_mul N).add_const T).const_mul
        (quasiPeriod L w)).cexp.const_mul ε
      simpa using this
    have d1 := dE.mul (hQ z).hasDerivAt
    have d2 : HasDerivAt (fun z => Q (z + w)) (deriv Q (z + w)) z :=
      (hQ (z + w)).hasDerivAt.comp_add_const z w
    have d3 := d2.unique (d1.congr_of_eventuallyEq (.of_forall h))
    rw [d3, h z]
    have := hQ0 z
    have := Complex.exp_ne_zero (quasiPeriod L w * (N * (z + w / 2) + T))
    field_simp
    ring
  obtain ⟨hN0, hconst⟩ := const_of_quasi hG (step _ p1) (step _ p2)
  have hcard : Fintype.card ι = Fintype.card κ := by
    have : (Fintype.card ι : ℂ) = Fintype.card κ := by linear_combination -hN0
    exact_mod_cast this
  refine ⟨hcard, ?_⟩
  have hε1 : ε = 1 := by rw [hε, hcard, ← mul_pow]; norm_num
  -- `Q = Q(0) e^{dz}`
  set d := deriv Q 0 / Q 0 with hd
  have hexp : ∀ z, Q z = Q 0 * exp (d * z) := by
    intro z
    have hD : ∀ w, HasDerivAt (fun w => Q w * exp (-(d * w))) 0 w := fun w => by
      have := (hQ w).hasDerivAt.mul (((hasDerivAt_id w).const_mul d).neg.cexp)
      refine this.congr_deriv ?_
      have h3 := hconst w
      rw [div_eq_iff (hQ0 w)] at h3
      rw [h3]
      ring
    have := is_const_of_deriv_eq_zero (fun w => (hD w).differentiableAt)
      (fun w => (hD w).deriv) z 0
    simp only [mul_zero, neg_zero, exp_zero, mul_one] at this
    rw [← this, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have key : ∀ w, (∀ z, Q (z + w) = ε * exp (quasiPeriod L w * (N * (z + w / 2) + T)) * Q z) →
      ∃ n : ℤ, d * w = quasiPeriod L w * T + n * (2 * π * I) := by
    intro w h
    have := h 0
    rw [zero_add, hε1, one_mul, hN0, zero_mul, zero_add, hexp w, mul_comm] at this
    exact Complex.exp_eq_exp_iff_exists_int.1 (mul_right_cancel₀ (hQ0 0) this)
  obtain ⟨m, hm⟩ := key _ p1
  obtain ⟨n, hn⟩ := key _ p2
  obtain ⟨e, he, hleg⟩ := legendre_pm L
  have hπ : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  have hTe : e * T = n * L.ω₁ - m * L.ω₂ := by
    apply mul_right_cancel₀ hπ
    linear_combination -T * hleg - L.ω₂ * hm + L.ω₁ * hn
  have he2 : (e : ℂ) * e = 1 := by rcases he with rfl | rfl <;> norm_num
  refine PeriodPair.mem_lattice.2 ⟨e * n, -(e * m), ?_⟩
  push_cast
  linear_combination -e * hTe + T * he2

theorem periods_div (L : PeriodPair) : L.ω₁ = 2 * hω₁ L ∧ L.ω₂ = 2 * hω₂ L := by
  constructor
  · rw [hω₁]; ring
  · rw [hω₂]; ring

theorem quasiPeriod_eq_η (L : PeriodPair) :
    quasiPeriod L L.ω₁ = 2 * η L (hω₁ L) ∧ quasiPeriod L L.ω₂ = 2 * η L (hω₂ L) :=
  ⟨quasiPeriod_eq_two_mul L L.ω₁_mem_lattice L.ω₁_div_two_notMem_lattice,
    quasiPeriod_eq_two_mul L L.ω₂_mem_lattice L.ω₂_div_two_notMem_lattice⟩

/-- For `Ω = 2n₁ω₁ + 2n₂ω₂` and a period `w = 2ω₁` or `2ω₂`: `2(n₁η₁ + n₂η₂)w − η(w)Ω ∈ 2πiℤ`. -/
theorem exp_jacobi (L : PeriodPair) (n₁ n₂ : ℤ) {w : ℂ} (hw : w = L.ω₁ ∨ w = L.ω₂) :
    exp (2 * (n₁ * η L (hω₁ L) + n₂ * η L (hω₂ L)) * w -
      quasiPeriod L w * (2 * n₁ * hω₁ L + 2 * n₂ * hω₂ L)) = 1 := by
  obtain ⟨e, -, h⟩ := legendre_pm L
  obtain ⟨p1, p2⟩ := periods_div L
  obtain ⟨q1, q2⟩ := quasiPeriod_eq_η L
  rcases hw with rfl | rfl
  · refine Complex.exp_eq_one_iff.2 ⟨-(n₂ * e), ?_⟩
    push_cast
    linear_combination -n₂ * h - n₁ * L.ω₁ * q1 - n₂ * L.ω₁ * q2 +
      quasiPeriod L L.ω₁ * n₁ * p1 + quasiPeriod L L.ω₁ * n₂ * p2
  · refine Complex.exp_eq_one_iff.2 ⟨n₁ * e, ?_⟩
    push_cast
    linear_combination n₁ * h - n₁ * L.ω₂ * q1 - n₂ * L.ω₂ * q2 +
      quasiPeriod L L.ω₂ * n₁ * p1 + quasiPeriod L L.ω₂ * n₂ * p2

/-- **Jacobi's formula**, p. 64, third form, with the sign of the exponent corrected: if `aᵢ`, `bⱼ`
are a fundamental system of zeros and of poles of the elliptic `f`, and
`Σ bⱼ = Σ aᵢ + Ω`, `Ω = 2n₁ω₁ + 2n₂ω₂`, then
`f(z) = C e^{−2(n₁η₁ + n₂η₂)z} Πσ(z − aᵢ)/Πσ(z − bⱼ)`, at every `z` off the `bⱼ` up to periods
where `f` is continuous (off its poles). The page has `e^{+2(n₁η₁ + n₂η₂)z}`
(`p64_jacobi_exponent_fails`). By `p60_theorem_III_IV` there are always such `n₁`, `n₂`. -/
@[montpellier "62, 64"]
theorem p64_jacobi {ι κ : Type*} [Fintype ι] [Fintype κ] {f : ℂ → ℂ} (hf : IsEllipticFn L f)
    {a : ι → ℂ} {b : κ → ℂ} (hs : IsZeroPoleSystem L f a b) {n₁ n₂ : ℤ}
    (hΩ : ∑ j, b j = ∑ i, a i + (2 * n₁ * hω₁ L + 2 * n₂ * hω₂ L)) :
    ∃ C, C ≠ 0 ∧ ∀ z, ContinuousAt f z → (∀ j, z - b j ∉ L.lattice) →
      f z = C * exp (-(2 * (n₁ * η L (hω₁ L) + n₂ * η L (hω₂ L)) * z)) *
        ((∏ i, weierstrassSigma L (z - a i)) / ∏ j, weierstrassSigma L (z - b j)) := by
  obtain ⟨Q, hQ, hQ0, hfQ, hQp⟩ := exists_quotient hf hs
  have hcard := (p60_theorem_III_IV hf hs).1
  set D : ℂ := 2 * (n₁ * η L (hω₁ L) + n₂ * η L (hω₂ L)) with hD
  have hper : ∀ w, w = L.ω₁ ∨ w = L.ω₂ → ∀ z,
      Q (z + w) * exp (D * (z + w)) = Q z * exp (D * z) := by
    intro w hw z
    have hwL : w ∈ L.lattice ∧ w / 2 ∉ L.lattice := by
      rcases hw with rfl | rfl
      exacts [⟨L.ω₁_mem_lattice, L.ω₁_div_two_notMem_lattice⟩,
        ⟨L.ω₂_mem_lattice, L.ω₂_div_two_notMem_lattice⟩]
    have h1 := exp_jacobi L n₁ n₂ hw
    rw [← hD] at h1
    have e1 : ((-1 : ℂ) ^ Fintype.card κ) * (-1) ^ Fintype.card κ = 1 := by
      rw [← mul_pow]; norm_num
    rw [hQp w hwL.1 hwL.2, hcard, e1, hΩ, one_mul,
      show quasiPeriod L w * (((Fintype.card κ : ℂ) - Fintype.card κ) * (z + w / 2) +
        (∑ i, a i - (∑ i, a i + (2 * n₁ * hω₁ L + 2 * n₂ * hω₂ L)))) =
          (D * w - quasiPeriod L w * (2 * n₁ * hω₁ L + 2 * n₂ * hω₂ L)) + -(D * w) by ring,
      exp_add, h1, one_mul, mul_add, exp_add, exp_neg]
    have := Complex.exp_ne_zero (D * w)
    field_simp
  have hcst := p60_theorem_I L (fun z => Q z * exp (D * z)) (by fun_prop)
    (hper _ (Or.inl rfl)) (hper _ (Or.inr rfl))
  refine ⟨Q 0, hQ0 0, fun z hz hb => ?_⟩
  have hB : ∏ j, weierstrassSigma L (z - b j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ h => hb j ((weierstrassSigma_eq_zero_iff L).1 h)
  have h1 := eq_of_eventuallyEq_nhdsNE (g := fun w => Q w *
    (∏ i, weierstrassSigma L (w - a i)) / ∏ j, weierstrassSigma L (w - b j)) hz
    (((hQ.continuous.mul (continuous_prod_sigma a)).continuousAt).div
      (continuous_prod_sigma b).continuousAt hB) (hfQ z)
  have h2 := hcst z 0
  simp only [mul_zero, exp_zero, mul_one] at h2
  have h3 : Q z = Q 0 * exp (-(D * z)) := by
    rw [← h2, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  rw [h1, h3, mul_div_assoc]

/-- **Jacobi's formula**, (17) p. 82: if `aᵢ`, `bⱼ` are a fundamental system of zeros and of poles
of the elliptic `f` with `Σ aᵢ = Σ bⱼ`, then `f(z) = C Πσ(z − aᵢ)/Πσ(z − bⱼ)`, at every `z` off the
`bⱼ` up to periods where `f` is continuous (off its poles). That there are as many zeros as poles
is proved, not supposed (`p60_theorem_III_IV`). -/
@[montpellier "62, 82"]
theorem p82_jacobi {ι κ : Type*} [Fintype ι] [Fintype κ] {f : ℂ → ℂ} (hf : IsEllipticFn L f)
    {a : ι → ℂ} {b : κ → ℂ} (hs : IsZeroPoleSystem L f a b) (hsum : ∑ i, a i = ∑ j, b j) :
    ∃ C, C ≠ 0 ∧ ∀ z, ContinuousAt f z → (∀ j, z - b j ∉ L.lattice) →
      f z = C * ((∏ i, weierstrassSigma L (z - a i)) / ∏ j, weierstrassSigma L (z - b j)) := by
  obtain ⟨C, hC, h⟩ := p64_jacobi hf hs (n₁ := 0) (n₂ := 0) (by rw [hsum]; push_cast; ring)
  refine ⟨C, hC, fun z hz hb => ?_⟩
  rw [h z hz hb]
  simp

/-- Homologous zeros and poles give again a fundamental system. -/
theorem IsZeroPoleSystem.homologous {ι κ : Type*} {f : ℂ → ℂ} {a a' : ι → ℂ} {b b' : κ → ℂ}
    (hs : IsZeroPoleSystem L f a b) (ha : ∀ i, a' i - a i ∈ L.lattice)
    (hb : ∀ j, b' j - b j ∈ L.lattice) : IsZeroPoleSystem L f a' b' := by
  have key : ∀ z x y : ℂ, y - x ∈ L.lattice → (z - y ∈ L.lattice ↔ z - x ∈ L.lattice) :=
    fun z x y h => ⟨fun h1 => by simpa using add_mem h1 h, fun h1 => by simpa using sub_mem h1 h⟩
  intro z
  rw [hs z]
  simp only [key z _ _ (ha _), key z _ _ (hb _)]

/-- **Page 64**, the first two forms of Jacobi's formula: if `Σ bⱼ = Σ aᵢ + Ω` with `Ω` a period,
the formula holds without exponential when `Ω` is added to one of the zeros, or subtracted from one
of the poles. -/
@[montpellier "62, 64"]
theorem p64_jacobi_shift {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {f : ℂ → ℂ} (hf : IsEllipticFn L f) {a : ι → ℂ} {b : κ → ℂ} (hs : IsZeroPoleSystem L f a b)
    {Ω : ℂ} (hΩL : Ω ∈ L.lattice) (hΩ : ∑ j, b j = ∑ i, a i + Ω) (i₀ : ι) (j₀ : κ) :
    (∃ C, C ≠ 0 ∧ ∀ z, ContinuousAt f z → (∀ j, z - b j ∉ L.lattice) →
      f z = C * ((∏ i, weierstrassSigma L (z - Function.update a i₀ (a i₀ + Ω) i)) /
        ∏ j, weierstrassSigma L (z - b j))) ∧
      ∃ C, C ≠ 0 ∧ ∀ z, ContinuousAt f z → (∀ j, z - b j ∉ L.lattice) →
        f z = C * ((∏ i, weierstrassSigma L (z - a i)) /
          ∏ j, weierstrassSigma L (z - Function.update b j₀ (b j₀ - Ω) j)) := by
  have h1 : ∀ i, Function.update a i₀ (a i₀ + Ω) i - a i ∈ L.lattice := fun i => by
    rcases eq_or_ne i i₀ with rfl | h
    · simpa using hΩL
    · simp [h]
  have h2 : ∀ j, Function.update b j₀ (b j₀ - Ω) j - b j ∈ L.lattice := fun j => by
    rcases eq_or_ne j j₀ with rfl | h
    · simpa using hΩL
    · simp [h]
  have s1 : ∑ i, Function.update a i₀ (a i₀ + Ω) i = ∑ i, a i + Ω := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ _),
      ← Finset.add_sum_erase _ a (Finset.mem_univ i₀), Finset.sdiff_singleton_eq_erase]
    ring
  have s2 : ∑ j, Function.update b j₀ (b j₀ - Ω) j = ∑ j, b j - Ω := by
    rw [Finset.sum_update_of_mem (Finset.mem_univ _),
      ← Finset.add_sum_erase _ b (Finset.mem_univ j₀), Finset.sdiff_singleton_eq_erase]
    ring
  refine ⟨p82_jacobi hf (hs.homologous (b' := b) h1 fun j => by simp) (by rw [s1, hΩ]), ?_⟩
  obtain ⟨C, hC, h⟩ := p82_jacobi hf (hs.homologous (a' := a) (fun i => by simp) h2)
    (by rw [s2, hΩ]; ring)
  refine ⟨C, hC, fun z hz hb => h z hz fun j hj => hb j ?_⟩
  simpa using add_mem hj (h2 j)

/-- **Page 82** (« le deuxième membre sera en effet elliptique ») and p. 64: for as many `aᵢ` as
`bⱼ` with `Σ bⱼ = Σ aᵢ + 2n₁ω₁ + 2n₂ω₂`, the second member is elliptic and has the `aᵢ`, `bⱼ` as
zeros and poles. -/
@[montpellier "62, 82", montpellier "62, 64"]
theorem p82_jacobi_elliptic {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → ℂ} {b : κ → ℂ}
    (hcard : Fintype.card ι = Fintype.card κ) {n₁ n₂ : ℤ}
    (hΩ : ∑ j, b j = ∑ i, a i + (2 * n₁ * hω₁ L + 2 * n₂ * hω₂ L)) :
    IsEllipticFn L (fun z => exp (-(2 * (n₁ * η L (hω₁ L) + n₂ * η L (hω₂ L)) * z)) *
        ((∏ i, weierstrassSigma L (z - a i)) / ∏ j, weierstrassSigma L (z - b j))) ∧
      IsZeroPoleSystem L (fun z => exp (-(2 * (n₁ * η L (hω₁ L) + n₂ * η L (hω₂ L)) * z)) *
        ((∏ i, weierstrassSigma L (z - a i)) / ∏ j, weierstrassSigma L (z - b j))) a b := by
  set D : ℂ := 2 * (n₁ * η L (hω₁ L) + n₂ * η L (hω₂ L)) with hD
  have hE : ∀ z, AnalyticAt ℂ (fun z => exp (-(D * z))) z := fun z => by fun_prop
  have hper : ∀ w, w = L.ω₁ ∨ w = L.ω₂ → Function.Periodic (fun z => exp (-(D * z)) *
      ((∏ i, weierstrassSigma L (z - a i)) / ∏ j, weierstrassSigma L (z - b j))) w := by
    intro w hw z
    have hwL : w ∈ L.lattice ∧ w / 2 ∉ L.lattice := by
      rcases hw with rfl | rfl
      exacts [⟨L.ω₁_mem_lattice, L.ω₁_div_two_notMem_lattice⟩,
        ⟨L.ω₂_mem_lattice, L.ω₂_div_two_notMem_lattice⟩]
    have h1 := exp_jacobi L n₁ n₂ hw
    rw [← hD] at h1
    simp only
    rw [prod_sigma_add a hwL.1 hwL.2, prod_sigma_add b hwL.1 hwL.2, hcard, hΩ,
      show quasiPeriod L w * (Fintype.card κ * (z + w / 2) - ∑ i, a i) =
        quasiPeriod L w * (Fintype.card κ * (z + w / 2) -
          (∑ i, a i + (2 * n₁ * hω₁ L + 2 * n₂ * hω₂ L))) + D * w -
            (D * w - quasiPeriod L w * (2 * n₁ * hω₁ L + 2 * n₂ * hω₂ L)) by ring,
      exp_sub, h1, div_one, exp_add,
      show -(D * (z + w)) = -(D * z) + -(D * w) by ring, exp_add, exp_neg (D * w)]
    have h2 := Complex.exp_ne_zero (D * w)
    have h3 := Complex.exp_ne_zero (quasiPeriod L w * (Fintype.card κ * (z + w / 2) -
      (∑ i, a i + (2 * n₁ * hω₁ L + 2 * n₂ * hω₂ L))))
    have h4 : ((-1 : ℂ) ^ Fintype.card κ) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [mul_div_mul_comm, ← mul_assoc, ← mul_assoc (_ ^ _), mul_div_assoc]
    field_simp
  have hm : ∀ z, MeromorphicAt (fun z => (∏ i, weierstrassSigma L (z - a i)) /
      ∏ j, weierstrassSigma L (z - b j)) z := fun z =>
    (order_prod_sigma a z).1.div (order_prod_sigma b z).1
  refine ⟨⟨fun z => (hE z).meromorphicAt.mul (hm z), hper _ (Or.inl rfl), hper _ (Or.inr rfl)⟩,
    fun z => ?_⟩
  have o1 : meromorphicOrderAt (fun z => exp (-(D * z))) z = 0 := by
    rw [(hE z).meromorphicOrderAt_eq, (hE z).analyticOrderAt_eq_zero.2 (Complex.exp_ne_zero _)]
    rfl
  refine (meromorphicOrderAt_mul (hE z).meromorphicAt (hm z)).trans ?_
  rw [o1, zero_add]
  refine (meromorphicOrderAt_div (order_prod_sigma a z).1 (order_prod_sigma b z).1).trans ?_
  rw [(order_prod_sigma a z).2, (order_prod_sigma b z).2]
  rfl

/-- By Legendre's relation `η₁`, `η₂` are not both zero. -/
theorem exists_eta_ne_zero (L : PeriodPair) :
    ∃ m₁ m₂ : ℤ, (m₁ * η L (hω₁ L) + m₂ * η L (hω₂ L) : ℂ) ≠ 0 := by
  by_contra! h
  have h1 := h 1 0
  have h2 := h 0 1
  obtain ⟨e, he, hleg⟩ := legendre_pm L
  obtain ⟨q1, q2⟩ := quasiPeriod_eq_η L
  have he0 : (e : ℂ) ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  refine mul_ne_zero he0 two_pi_I_ne_zero ?_
  push_cast at h1 h2
  rw [← hleg, q1, q2]
  linear_combination 2 * L.ω₂ * h1 - 2 * L.ω₁ * h2

/-- **Page 64**: the third form of Jacobi's formula fails with the exponent `+2(n₁η₁ + n₂η₂)z` of
the page, for every lattice; with the opposite sign it holds (`p64_jacobi`). The function is
`e^{2ηz} σ(z − ω)²/σ(z)²`, a multiple of `℘ − ℘ω`, `ω` one of `ω₁`, `ω₂` with `ζω ≠ 0`. -/
@[montpellier "62, 64"]
theorem p64_jacobi_exponent_fails (L : PeriodPair) :
    ∃ (f : ℂ → ℂ) (a b : Fin 2 → ℂ) (n₁ n₂ : ℤ), IsEllipticFn L f ∧ IsZeroPoleSystem L f a b ∧
      ∑ j, b j = ∑ i, a i + (2 * n₁ * hω₁ L + 2 * n₂ * hω₂ L) ∧
      ¬ ∃ C, ∀ z, ContinuousAt f z → (∀ j, z - b j ∉ L.lattice) →
        f z = C * exp (2 * (n₁ * η L (hω₁ L) + n₂ * η L (hω₂ L)) * z) *
          ((∏ i, weierstrassSigma L (z - a i)) / ∏ j, weierstrassSigma L (z - b j)) := by
  -- `(m₁, m₂) = (1, 0)` or `(0, 1)` with `m₁η₁ + m₂η₂ ≠ 0`
  obtain ⟨m₁, m₂, hm⟩ := exists_eta_ne_zero L
  set D : ℂ := m₁ * η L (hω₁ L) + m₂ * η L (hω₂ L) with hD
  let a : Fin 2 → ℂ := fun _ => m₁ * hω₁ L + m₂ * hω₂ L
  let b : Fin 2 → ℂ := fun _ => 0
  have hΩ : ∑ j, b j = ∑ i, a i +
      (2 * ((-m₁ : ℤ) : ℂ) * hω₁ L + 2 * ((-m₂ : ℤ) : ℂ) * hω₂ L) := by
    simp only [a, b, Fin.sum_univ_two]; push_cast; ring
  obtain ⟨h1, h2⟩ := p82_jacobi_elliptic (L := L) (a := a) (b := b) rfl hΩ
  refine ⟨_, a, b, -m₁, -m₂, h1, h2, hΩ, ?_⟩
  rintro ⟨C, hC⟩
  -- on a dense set `e^{2Dz} = C e^{−2Dz}`
  have key : ∀ z, exp (2 * D * z) = C * exp (-(2 * D * z)) := by
    intro z
    refine eq_of_eventuallyEq_nhdsNE (f := fun z => exp (2 * D * z))
      (g := fun z => C * exp (-(2 * D * z))) (by fun_prop) (by fun_prop) ?_
    have hne : ∀ c : Fin 2 → ℂ, ∀ᶠ w in 𝓝[≠] z, ∏ i, weierstrassSigma L (w - c i) ≠ 0 :=
      fun c => prod_sigma_eventually_ne c z
    filter_upwards [hne a, hne b] with w ha hb
    have hb' : ∀ j, w - b j ∉ L.lattice := fun j h =>
      Finset.prod_ne_zero_iff.1 hb j (Finset.mem_univ j) ((weierstrassSigma_eq_zero_iff L).2 h)
    have hcont : ContinuousAt (fun z => exp (-(2 * (((-m₁ : ℤ) : ℂ) * η L (hω₁ L) +
        ((-m₂ : ℤ) : ℂ) * η L (hω₂ L)) * z)) * ((∏ i, weierstrassSigma L (z - a i)) /
          ∏ j, weierstrassSigma L (z - b j))) w :=
      ContinuousAt.mul (by fun_prop) ((continuous_prod_sigma a).continuousAt.div
        (continuous_prod_sigma b).continuousAt hb)
    have h3 := hC w hcont hb'
    have h4 := mul_right_cancel₀ (div_ne_zero ha hb) h3
    rw [show 2 * D * w = -(2 * (((-m₁ : ℤ) : ℂ) * η L (hω₁ L) +
        ((-m₂ : ℤ) : ℂ) * η L (hω₂ L)) * w) by rw [hD]; push_cast; ring, h4]
    congr 2
    ring
  have k0 := key 0
  rw [mul_zero, neg_zero, exp_zero, mul_one] at k0
  have k1 := key (1 / (4 * D))
  rw [← k0, one_mul, show 2 * D * (1 / (4 * D)) = ((1 / 2 : ℝ) : ℂ) by
    push_cast; field_simp; norm_num, ← ofReal_neg, ← ofReal_exp, ← ofReal_exp, ofReal_inj,
    Real.exp_eq_exp] at k1
  norm_num at k1

/-- **Page 64**: under the hypotheses of `p64_jacobi`, the third form of Jacobi's formula with the
exponent `+2(n₁η₁ + n₂η₂)z` of the page holds if and only if `n₁η₁ + n₂η₂ = 0`; the quotient of the
two forms is `e^{4(n₁η₁ + n₂η₂)z}`, up to a constant. -/
@[montpellier "62, 64"]
theorem p64_jacobi_sign_iff {ι κ : Type*} [Fintype ι] [Fintype κ] {f : ℂ → ℂ}
    (hf : IsEllipticFn L f) {a : ι → ℂ} {b : κ → ℂ} (hs : IsZeroPoleSystem L f a b) {n₁ n₂ : ℤ}
    (hΩ : ∑ j, b j = ∑ i, a i + (2 * n₁ * hω₁ L + 2 * n₂ * hω₂ L)) :
    (∃ C, ∀ z, ContinuousAt f z → (∀ j, z - b j ∉ L.lattice) →
      f z = C * exp (2 * (n₁ * η L (hω₁ L) + n₂ * η L (hω₂ L)) * z) *
        ((∏ i, weierstrassSigma L (z - a i)) / ∏ j, weierstrassSigma L (z - b j))) ↔
      n₁ * η L (hω₁ L) + n₂ * η L (hω₂ L) = 0 := by
  obtain ⟨C₀, hC₀, h₀⟩ := p64_jacobi hf hs hΩ
  set D : ℂ := n₁ * η L (hω₁ L) + n₂ * η L (hω₂ L) with hD
  constructor
  · rintro ⟨C, hC⟩
    by_contra hD0
    have key : ∀ z, C₀ * exp (-(2 * D * z)) = C * exp (2 * D * z) := by
      intro z
      refine eq_of_eventuallyEq_nhdsNE (f := fun z => C₀ * exp (-(2 * D * z)))
        (g := fun z => C * exp (2 * D * z)) (by fun_prop) (by fun_prop) ?_
      filter_upwards [prod_sigma_eventually_ne (L := L) a z, prod_sigma_eventually_ne (L := L) b z,
        (hf.1 z).eventually_analyticAt] with w ha hb hw
      have hb' : ∀ j, w - b j ∉ L.lattice := fun j h =>
        Finset.prod_ne_zero_iff.1 hb j (Finset.mem_univ j) ((weierstrassSigma_eq_zero_iff L).2 h)
      exact mul_right_cancel₀ (div_ne_zero ha hb)
        ((h₀ w hw.continuousAt hb').symm.trans (hC w hw.continuousAt hb'))
    have k0 := key 0
    simp only [mul_zero, neg_zero, exp_zero, mul_one] at k0
    have k1 := key (1 / (2 * D))
    rw [← k0, show 2 * D * (1 / (2 * D)) = ((1 : ℝ) : ℂ) by push_cast; field_simp] at k1
    have k2 := mul_left_cancel₀ hC₀ k1
    rw [← ofReal_neg, ← ofReal_exp, ← ofReal_exp, ofReal_inj, Real.exp_eq_exp] at k2
    norm_num at k2
  · intro h
    refine ⟨C₀, fun z hz hb => ?_⟩
    rw [h₀ z hz hb, h]
    simp

/-- **Page 64**: `p64_jacobi_exponent_fails` with zeros and poles simple and distinct up to periods,
as the page supposes. The poles are `±2ω₁/3`, the zeros `2ω₂/3` and `−2ω₂/3 − Ω`. -/
@[montpellier "62, 64"]
theorem p64_jacobi_exponent_fails_simple (L : PeriodPair) :
    ∃ (f : ℂ → ℂ) (a b : Fin 2 → ℂ) (n₁ n₂ : ℤ), IsEllipticFn L f ∧ IsZeroPoleSystem L f a b ∧
      (∀ i i', a i - a i' ∈ L.lattice → i = i') ∧ (∀ j j', b j - b j' ∈ L.lattice → j = j') ∧
      (∀ i j, a i - b j ∉ L.lattice) ∧
      ∑ j, b j = ∑ i, a i + (2 * n₁ * hω₁ L + 2 * n₂ * hω₂ L) ∧
      ¬ ∃ C, ∀ z, ContinuousAt f z → (∀ j, z - b j ∉ L.lattice) →
        f z = C * exp (2 * (n₁ * η L (hω₁ L) + n₂ * η L (hω₂ L)) * z) *
          ((∏ i, weierstrassSigma L (z - a i)) / ∏ j, weierstrassSigma L (z - b j)) := by
  obtain ⟨m₁, m₂, hm⟩ := exists_eta_ne_zero L
  have hW : 2 * m₁ * hω₁ L + 2 * m₂ * hω₂ L ∈ L.lattice := by
    rw [PeriodPair.mem_lattice]
    exact ⟨m₁, m₂, by rw [hω₁, hω₂]; ring⟩
  -- `αω₁ + βω₂` (Mathlib's periods) is a period only if `α`, `β` are integers
  have hq : ∀ (α β : ℚ) (x : ℂ), x = α * L.ω₁ + β * L.ω₂ → ¬ (α.den = 1 ∧ β.den = 1) →
      x ∉ L.lattice := fun α β x hx h hl => h (L.mul_ω₁_add_mul_ω₂_mem_lattice.1 (hx ▸ hl))
  let a : Fin 2 → ℂ := ![L.ω₂ / 3, -(L.ω₂ / 3) - (2 * m₁ * hω₁ L + 2 * m₂ * hω₂ L)]
  let b : Fin 2 → ℂ := ![L.ω₁ / 3, -(L.ω₁ / 3)]
  have hΩ : ∑ j, b j = ∑ i, a i + (2 * m₁ * hω₁ L + 2 * m₂ * hω₂ L) := by
    simp only [a, b, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have n1 : 2 * L.ω₂ / 3 ∉ L.lattice :=
    hq 0 (2 / 3) _ (by push_cast; ring) (by decide +kernel)
  have n2 : 2 * L.ω₁ / 3 ∉ L.lattice :=
    hq (2 / 3) 0 _ (by push_cast; ring) (by decide +kernel)
  have n3 : L.ω₂ / 3 - L.ω₁ / 3 ∉ L.lattice :=
    hq (-1 / 3) (1 / 3) _ (by push_cast; ring) (by decide +kernel)
  have n4 : L.ω₂ / 3 + L.ω₁ / 3 ∉ L.lattice :=
    hq (1 / 3) (1 / 3) _ (by push_cast; ring) (by decide +kernel)
  obtain ⟨h1, h2⟩ := p82_jacobi_elliptic (L := L) (a := a) (b := b) rfl hΩ
  refine ⟨_, a, b, m₁, m₂, h1, h2, ?_, ?_, ?_, hΩ,
    fun h => hm ((p64_jacobi_sign_iff h1 h2 hΩ).1 h)⟩
  · intro i i' h
    fin_cases i <;> fin_cases i' <;> first | rfl | exfalso
    · refine n1 (?_ : _ ∈ L.lattice)
      have := sub_mem h hW
      simp only [a, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at this
      convert this using 1; ring
    · refine n1 (?_ : _ ∈ L.lattice)
      have := neg_mem (add_mem h hW)
      simp only [a, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at this
      convert this using 1; ring
  · intro i i' h
    fin_cases i <;> fin_cases i' <;> first | rfl | exfalso
    · refine n2 (?_ : _ ∈ L.lattice)
      simp only [b, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      convert h using 1; ring
    · refine n2 (?_ : _ ∈ L.lattice)
      have := neg_mem h
      simp only [b, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at this
      convert this using 1; ring
  · intro i j h
    fin_cases i <;> fin_cases j
    · exact n3 h
    · refine n4 (?_ : _ ∈ L.lattice)
      simp only [a, b, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      convert h using 1; ring
    · refine n4 (?_ : _ ∈ L.lattice)
      have := neg_mem (add_mem h hW)
      simp only [a, b, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at this
      convert this using 1; ring
    · refine n3 (?_ : _ ∈ L.lattice)
      have := neg_mem (add_mem h hW)
      simp only [a, b, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] at this
      convert this using 1; ring

/-- **Page 60**, theorem whose number is under a blot, first part: two elliptic functions with the
same periods, the same zeros and the same poles, with multiplicities, are equal « à un facteur
constant près ». The functions are supposed not identically zero (`h0`: the order of `g` is finite),
and the equality is off isolated points, as for meromorphic functions. -/
@[montpellier "62, 60"]
theorem p60_proportional {f g : ℂ → ℂ} (hf : IsEllipticFn L f) (hg : IsEllipticFn L g)
    (h0 : ∀ z, meromorphicOrderAt g z ≠ ⊤)
    (h : ∀ z, meromorphicOrderAt f z = meromorphicOrderAt g z) :
    ∃ C, C ≠ 0 ∧ ∀ z, f =ᶠ[𝓝[≠] z] fun w => C * g w := by
  have hq : ∀ z, ∃ q, AnalyticAt ℂ q z ∧ q z ≠ 0 ∧ (fun w => f w / g w) =ᶠ[𝓝[≠] z] q := by
    intro z
    have hm : MeromorphicAt (fun w => f w / g w) z := (hf.1 z).div (hg.1 z)
    have ho : meromorphicOrderAt (fun w => f w / g w) z = ((0 : ℤ) : WithTop ℤ) := by
      refine (meromorphicOrderAt_div (hf.1 z) (hg.1 z)).trans ?_
      rw [h z]
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (h0 z)
      rw [← hn, ← WithTop.LinearOrderedAddCommGroup.coe_sub, sub_self]
    obtain ⟨q, hq, hq0, h⟩ := (meromorphicOrderAt_eq_int_iff hm).1 ho
    exact ⟨q, hq, hq0, h.mono fun w hw => by simpa using hw⟩
  obtain ⟨Q, hQ, hQe⟩ := exists_entire fun z => (hq z).imp fun g h => ⟨h.1, h.2.2⟩
  have hper : ∀ w, f.Periodic w → g.Periodic w → ∀ z, Q (z + w) = Q z := by
    intro w h1 h2 z
    refine eq_of_eventuallyEq_nhdsNE (f := fun z => Q (z + w))
      (hQ.continuous.comp (continuous_add_const w)).continuousAt hQ.continuous.continuousAt ?_
    filter_upwards [eventually_add (hQe (z + w)), hQe z] with u hu1 hu2
    rw [← hu1, ← hu2, h1 u, h2 u]
  have hc := p60_theorem_I L Q hQ (hper _ hf.2.1 hg.2.1) (hper _ hf.2.2 hg.2.2)
  refine ⟨Q 0, ?_, fun z => ?_⟩
  · obtain ⟨q, hqa, hq0, h⟩ := hq 0
    rwa [eq_of_eventuallyEq_nhdsNE hQ.continuous.continuousAt hqa.continuousAt
      ((hQe 0).symm.trans h)]
  · have hne := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (hg.1 z)).1 (h0 z)
    filter_upwards [hQe z, hne] with w hw hw0
    rw [hc 0 w, ← hw]
    field_simp

/-- **Page 60**, same theorem, second part: with the same periods, poles and principal parts, they
are equal « à une constante additive près ». The hypothesis is that `f − g` is, near each point,
equal off this point to a holomorphic function. -/
@[montpellier "62, 60"]
theorem p60_same_principal_parts {f g : ℂ → ℂ} (hf : IsEllipticFn L f) (hg : IsEllipticFn L g)
    (h : ∀ z, ∃ q, AnalyticAt ℂ q z ∧ (fun w => f w - g w) =ᶠ[𝓝[≠] z] q) :
    ∃ C, ∀ z, f =ᶠ[𝓝[≠] z] fun w => g w + C := by
  obtain ⟨Q, hQ, hQe⟩ := exists_entire h
  have hper : ∀ w, f.Periodic w → g.Periodic w → ∀ z, Q (z + w) = Q z := by
    intro w h1 h2 z
    refine eq_of_eventuallyEq_nhdsNE (f := fun z => Q (z + w))
      (hQ.continuous.comp (continuous_add_const w)).continuousAt hQ.continuous.continuousAt ?_
    filter_upwards [eventually_add (hQe (z + w)), hQe z] with u hu1 hu2
    rw [← hu1, ← hu2, h1 u, h2 u]
  have hc := p60_theorem_I L Q hQ (hper _ hf.2.1 hg.2.1) (hper _ hf.2.2 hg.2.2)
  refine ⟨Q 0, fun z => ?_⟩
  filter_upwards [hQe z] with w hw
  rw [hc 0 w, ← hw]
  ring

/-! ### Existence of the fundamental systems -/

theorem exists_representative (L : PeriodPair) (z : ℂ) :
    ∃ w ∈ ZSpan.fundamentalDomain L.basis, z - w ∈ L.lattice := by
  refine ⟨ZSpan.fract L.basis z, ZSpan.fract_mem_fundamentalDomain _ z, ?_⟩
  rw [ZSpan.fract_apply, sub_sub_cancel, L.lattice_eq_span_range_basis]
  exact (ZSpan.floor L.basis z).property

theorem eq_of_mem_fundamentalDomain {u v : ℂ} (hu : u ∈ ZSpan.fundamentalDomain L.basis)
    (hv : v ∈ ZSpan.fundamentalDomain L.basis) (h : u - v ∈ L.lattice) : u = v := by
  rw [← ZSpan.fract_eq_self.2 hu, ← ZSpan.fract_eq_self.2 hv, ZSpan.fract_eq_fract]
  rw [L.lattice_eq_span_range_basis] at h
  have := neg_mem h
  rwa [neg_sub, sub_eq_neg_add] at this

/-- The order of an elliptic function is the same at homologous points. -/
theorem order_homologous {f : ℂ → ℂ} (hf : IsEllipticFn L f) {z w : ℂ} (h : z - w ∈ L.lattice) :
    meromorphicOrderAt f z = meromorphicOrderAt f w := by
  have h1 := meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (f := f) (x := w) (c := z - w)
  rw [show (f ∘ fun x => x + (z - w)) = f from
    funext (periodic_of_mem_lattice L hf.2.1 hf.2.2 h), add_sub_cancel] at h1
  exact h1.symm

/-- An elliptic function has finitely many zeros and poles in the half-open parallelogram. -/
theorem finite_zeros_poles {f : ℂ → ℂ} (hf : Meromorphic f) :
    {z ∈ ZSpan.fundamentalDomain L.basis | (meromorphicOrderAt f z).untop₀ ≠ 0}.Finite := by
  have hK : IsCompact (closure (ZSpan.fundamentalDomain L.basis)) :=
    (ZSpan.fundamentalDomain_isBounded L.basis).isCompact_closure
  refine ((MeromorphicOn.divisor f (closure (ZSpan.fundamentalDomain L.basis))).finiteSupport
    hK).subset fun z hz => ?_
  rw [Function.mem_support, MeromorphicOn.divisor_apply (fun w _ => hf w) (subset_closure hz.1)]
  exact hz.2

/-- **Page 60** (as many zeros as poles are counted in a parallelogram), p. 82 (« système
fondamental de zéros et de pôles »): an elliptic function not identically zero has a finite
fundamental system of zeros and poles, in the half-open parallelogram. So Théorèmes III and IV
(`p60_theorem_III_IV`) and Jacobi's formula (`p64_jacobi`) apply to every such function. -/
@[montpellier "62, 60", montpellier "62, 82"]
theorem exists_zeroPoleSystem {f : ℂ → ℂ} (hf : IsEllipticFn L f)
    (h0 : ∃ z, meromorphicOrderAt f z ≠ ⊤) :
    ∃ (n m : ℕ) (a : Fin n → ℂ) (b : Fin m → ℂ), IsZeroPoleSystem L f a b ∧
      (∀ i, a i ∈ ZSpan.fundamentalDomain L.basis ∧ 0 < meromorphicOrderAt f (a i)) ∧
      ∀ j, b j ∈ ZSpan.fundamentalDomain L.basis ∧ meromorphicOrderAt f (b j) < 0 := by
  classical
  have hT : ∀ z, meromorphicOrderAt f z ≠ ⊤ := by
    have := (MeromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall_mem
      (f := f) (U := Set.univ) (fun z _ => hf.1 z) isConnected_univ).1
        (h0.imp fun z hz => ⟨Set.mem_univ z, hz⟩)
    exact fun z => this z (Set.mem_univ z)
  set D : ℂ → ℤ := fun z => (meromorphicOrderAt f z).untop₀ with hD
  have hDe : ∀ z, meromorphicOrderAt f z = (D z : WithTop ℤ) := fun z =>
    (WithTop.coe_untop₀_of_ne_top (hT z)).symm
  set P : Finset ℂ := (finite_zeros_poles (L := L) hf.1).toFinset with hP
  have hPm : ∀ z, z ∈ P ↔ z ∈ ZSpan.fundamentalDomain L.basis ∧ D z ≠ 0 := fun z => by
    rw [hP, Set.Finite.mem_toFinset]; rfl
  -- a point `p` of `P` is counted `(N p).toNat` times
  have hcount : ∀ N : ℂ → ℤ, (∀ z ∈ ZSpan.fundamentalDomain L.basis, z ∉ P → N z = 0) →
      ∀ z, ∀ w ∈ ZSpan.fundamentalDomain L.basis, z - w ∈ L.lattice →
        Nat.card {x : Σ p : P, Fin (N p).toNat // z - (x.1 : ℂ) ∈ L.lattice} = (N w).toNat := by
    intro N hN z w hw hzw
    have hiff : ∀ p : P, z - (p : ℂ) ∈ L.lattice ↔ (p : ℂ) = w := by
      intro p
      refine ⟨fun h => ?_, fun h => h ▸ hzw⟩
      refine eq_of_mem_fundamentalDomain ((hPm p).1 p.property).1 hw ?_
      have := sub_mem hzw h
      rwa [show z - w - (z - p) = p - w by ring] at this
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_sigma]
    by_cases hwP : w ∈ P
    · rw [Finset.sum_eq_single_of_mem ⟨w, hwP⟩ (Finset.mem_univ _) fun p _ hp => ?_]
      · simp [hzw]
      · refine Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hp ?_
        exact Subtype.ext ((hiff p).1 h)
    · rw [hN w hw hwP]
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun i _ => ite_eq_right fun h => ?_
      exact hwP ((hiff p).1 h ▸ p.property)
  let α := Σ p : P, Fin (D p).toNat
  let β := Σ p : P, Fin (-D p).toNat
  let eα := Fintype.equivFin α
  let eβ := Fintype.equivFin β
  refine ⟨_, _, fun i => ((eα.symm i).1 : ℂ), fun j => ((eβ.symm j).1 : ℂ), fun z => ?_,
    fun i => ⟨((hPm _).1 (eα.symm i).1.property).1, ?_⟩,
    fun j => ⟨((hPm _).1 (eβ.symm j).1.property).1, ?_⟩⟩
  · obtain ⟨w, hw, hzw⟩ := exists_representative L z
    have hDP : ∀ z ∈ ZSpan.fundamentalDomain L.basis, z ∉ P → D z = 0 := fun z hz h => by
      by_contra h'
      exact h ((hPm z).2 ⟨hz, h'⟩)
    have c1 := hcount D hDP z w hw hzw
    have c2 := hcount (fun z => -D z) (fun z hz h => by rw [hDP z hz h, neg_zero]) z w hw hzw
    have t1 : Nat.card {i // z - ((eα.symm i).1 : ℂ) ∈ L.lattice} = (D w).toNat := by
      rw [← c1]
      exact Nat.card_congr (eα.symm.subtypeEquiv fun i => Iff.rfl)
    have t2 : Nat.card {j // z - ((eβ.symm j).1 : ℂ) ∈ L.lattice} = (-D w).toNat := by
      rw [← c2]
      exact Nat.card_congr (eβ.symm.subtypeEquiv fun i => Iff.rfl)
    rw [t1, t2, order_homologous hf hzw, hDe w]
    congr 1
    omega
  · rw [hDe]
    have := (eα.symm i).2.isLt
    exact_mod_cast (by omega : 0 < D (eα.symm i).1)
  · rw [hDe]
    have := (eβ.symm j).2.isLt
    exact_mod_cast (by omega : D (eβ.symm j).1 < 0)

/-- The principal part of `g/(z − p)ᵏ`, `g` analytic at `p`. -/
theorem exists_principalPart {p : ℂ} (k : ℕ) : ∀ g : ℂ → ℂ, AnalyticAt ℂ g p →
    ∃ (A : ℕ → ℂ) (h : ℂ → ℂ), AnalyticAt ℂ h p ∧ (k ≠ 0 → A k = g p) ∧
      ∀ᶠ z in 𝓝[≠] p, g z / (z - p) ^ k = ∑ j ∈ Finset.Icc 1 k, A j / (z - p) ^ j + h z := by
  induction k with
  | zero => exact fun g hg => ⟨0, g, hg, fun h => absurd rfl h, .of_forall fun z => by simp⟩
  | succ k ih =>
    intro g hg
    obtain ⟨A, h, hh, -, hA⟩ := ih (dslope g p) (hg.dslope p)
    refine ⟨Function.update A (k + 1) (g p), h, hh, fun _ => by simp, ?_⟩
    filter_upwards [hA, self_mem_nhdsWithin] with z hz hzp
    have hzp' : z - p ≠ 0 := sub_ne_zero.2 hzp
    have h1 := sub_smul_dslope g p z
    rw [smul_eq_mul] at h1
    rw [Finset.sum_Icc_succ_top (by omega), Function.update_self,
      Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (by have := (Finset.mem_Icc.1 hj).2; omega)],
      add_right_comm, ← hz, show g z = g p + (z - p) * dslope g p z by rw [h1]; ring]
    field_simp
    ring

/-- **Pages 62 and 81**, Hermite's formula for an arbitrary elliptic function: the poles in the
half-open parallelogram are finite in number, each has a principal part
`Σ_{1 ≤ j ≤ kᵢ} A_{i,j}/(z − aᵢ)ʲ` with `A_{i,kᵢ} ≠ 0`, and the formula holds, with
`Σ A_{i,1} = 0` (Théorème II, p. 60; p. 74, a'')). The `aᵢ` are distinct and every pole is
homologous to one of them. The equality is off isolated points, as for meromorphic functions. -/
@[montpellier "62, 62", montpellier "62, 81", montpellier "62, 60", montpellier "62, 74"]
theorem p81_hermite_elliptic {f : ℂ → ℂ} (hf : IsEllipticFn L f) :
    ∃ (n : ℕ) (a : Fin n → ℂ) (k : Fin n → ℕ) (A : Fin n → ℕ → ℂ) (C : ℂ),
      Function.Injective a ∧ (∀ z, meromorphicOrderAt f z < 0 → ∃ i, z - a i ∈ L.lattice) ∧
      (∀ i, a i ∈ ZSpan.fundamentalDomain L.basis ∧ 1 ≤ k i ∧ A i (k i) ≠ 0 ∧
        meromorphicOrderAt f (a i) = ((-(k i : ℤ) : ℤ) : WithTop ℤ)) ∧
      (∀ i, ∃ g, AnalyticAt ℂ g (a i) ∧
        f =ᶠ[𝓝[≠] a i] fun z => ∑ j ∈ Finset.Icc 1 (k i), A i j / (z - a i) ^ j + g z) ∧
      (∑ i, A i 1 = 0) ∧ ∀ z, f =ᶠ[𝓝[≠] z] fun w =>
        C + ∑ i, ∑ j ∈ Finset.Icc 1 (k i), A i j * hermiteTerm L j (w - a i) := by
  classical
  have hfin : {z ∈ ZSpan.fundamentalDomain L.basis | meromorphicOrderAt f z < 0}.Finite := by
    refine (finite_zeros_poles (L := L) hf.1).subset fun z hz => ⟨hz.1, fun h => ?_⟩
    have h1 := hz.2
    rw [← WithTop.coe_untop₀_of_ne_top (ne_top_of_lt h1), h] at h1
    exact lt_irrefl _ h1
  set P : Finset ℂ := hfin.toFinset with hP
  have hPm : ∀ z, z ∈ P ↔ z ∈ ZSpan.fundamentalDomain L.basis ∧ meromorphicOrderAt f z < 0 :=
    fun z => by rw [hP, Set.Finite.mem_toFinset]; rfl
  let e := P.equivFin
  let a : Fin P.card → ℂ := fun i => (e.symm i : ℂ)
  have ha : ∀ i, a i ∈ ZSpan.fundamentalDomain L.basis ∧ meromorphicOrderAt f (a i) < 0 :=
    fun i => (hPm _).1 (e.symm i).property
  have hloc : ∀ i, ∃ (k : ℕ) (A : ℕ → ℂ), 1 ≤ k ∧ A k ≠ 0 ∧
      meromorphicOrderAt f (a i) = ((-(k : ℤ) : ℤ) : WithTop ℤ) ∧
      ∃ g, AnalyticAt ℂ g (a i) ∧
        f =ᶠ[𝓝[≠] a i] fun z => ∑ j ∈ Finset.Icc 1 k, A j / (z - a i) ^ j + g z := by
    intro i
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt (ha i).2)
    have hn0 : n < 0 := by
      have := (ha i).2
      rw [← hn] at this
      exact_mod_cast this
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨n.natAbs, by omega⟩
    obtain ⟨g, hg, hg0, hfg⟩ := (meromorphicOrderAt_eq_int_iff (hf.1 _)).1 hn.symm
    obtain ⟨A, h, hh, hAk, hA⟩ := exists_principalPart k g hg
    refine ⟨k, A, by omega, by rwa [hAk (by omega)], hn.symm, h, hh, ?_⟩
    filter_upwards [hfg, hA] with z h1 h2
    rw [h1, ← h2, zpow_neg, zpow_natCast, smul_eq_mul, inv_mul_eq_div]
  choose k A hk hA0 hord hpp using hloc
  have hpoles : ∀ z, meromorphicOrderAt f z < 0 → ∃ i, z - a i ∈ L.lattice := by
    intro z hlt
    obtain ⟨w, hw, hzw⟩ := exists_representative L z
    rw [order_homologous hf hzw] at hlt
    exact ⟨e ⟨w, (hPm w).2 ⟨hw, hlt⟩⟩, by simpa [a] using hzw⟩
  obtain ⟨h1, C, h2⟩ := hermite_aux hf.2.1 hf.2.2 hk (a := a) (A := A) (fun i i' h => by
    have := eq_of_mem_fundamentalDomain (ha i).1 (ha i').1 h
    exact e.symm.injective (Subtype.ext this)) hpp fun z hz => by
      have hz0 : 0 ≤ meromorphicOrderAt f z := by
        by_contra! hlt
        exact (hpoles z hlt).elim hz
      by_cases ht : meromorphicOrderAt f z = ⊤
      · exact ⟨0, analyticAt_const, meromorphicOrderAt_eq_top_iff.1 ht⟩
      · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 ht
        have hn0 : 0 ≤ n := by rw [← hn] at hz0; exact_mod_cast hz0
        obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
        obtain ⟨g, hg, -, hfg⟩ := (meromorphicOrderAt_eq_int_iff (hf.1 _)).1 hn.symm
        refine ⟨fun w => (w - z) ^ n * g w, by fun_prop, hfg.mono fun w hw => ?_⟩
        rw [hw, zpow_natCast, smul_eq_mul]
  exact ⟨P.card, a, k, A, C, fun i i' h => e.symm.injective (Subtype.ext h), hpoles,
    fun i => ⟨(ha i).1, hk i, hA0 i, hord i⟩, hpp, h1, h2⟩

/-- **Page 60**, after Théorème II, and p. 74, a''): an elliptic function has « au moins deux
pôles » in a parallelogram of periods, with multiplicities. The function is supposed not constant
(`hne`), and `aᵢ`, `bⱼ` is a fundamental system of zeros and poles with no `aᵢ` homologous to a
`bⱼ`; there is one by `exists_zeroPoleSystem`. -/
@[montpellier "62, 60", montpellier "62, 74"]
theorem p60_two_poles {ι κ : Type*} [Finite ι] [Fintype κ] {f : ℂ → ℂ} (hf : IsEllipticFn L f)
    {a : ι → ℂ} {b : κ → ℂ} (hs : IsZeroPoleSystem L f a b) (hab : ∀ i j, a i - b j ∉ L.lattice)
    (hne : ¬ ∃ C, ∀ z, f =ᶠ[𝓝[≠] z] fun _ => C) : 2 ≤ Fintype.card κ := by
  have := Fintype.ofFinite ι
  obtain ⟨hcard, hsum⟩ := p60_theorem_III_IV hf hs
  by_contra! hlt
  rcases (by omega : Fintype.card κ = 0 ∨ Fintype.card κ = 1) with h | h
  · -- no poles, no zeros: proportional to `1`
    have i1 : IsEmpty ι := Fintype.card_eq_zero_iff.1 (hcard.trans h)
    have i2 : IsEmpty κ := Fintype.card_eq_zero_iff.1 h
    have o1 : ∀ z, meromorphicOrderAt (fun _ : ℂ => (1 : ℂ)) z = 0 := fun z => by
      have hA : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z := analyticAt_const
      rw [hA.meromorphicOrderAt_eq, hA.analyticOrderAt_eq_zero.2 one_ne_zero]
      rfl
    obtain ⟨C, -, hC⟩ := p60_proportional (L := L) hf
      (g := fun _ => 1) ⟨fun z => MeromorphicAt.const 1 z, fun _ => rfl, fun _ => rfl⟩
      (fun z => by rw [o1]; exact WithTop.zero_ne_top) fun z => by
        rw [hs z, o1]
        simp
    exact hne ⟨C, fun z => (hC z).trans (.of_forall fun w => by simp)⟩
  · obtain ⟨j, hj⟩ := Fintype.card_eq_one_iff.1 h
    obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.1 (hcard.trans h)
    refine hab i j ?_
    rwa [Fintype.sum_eq_single i fun x hx => absurd (hi x) hx,
      Fintype.sum_eq_single j fun x hx => absurd (hj x) hx] at hsum

/-- Families of points with, up to periods, the same points with the same multiplicities have the
same number of elements. -/
theorem card_eq_of_homologous {κ κ' : Type*} [Finite κ] [Finite κ'] {b : κ → ℂ} {b' : κ' → ℂ}
    (h : ∀ z, Nat.card {j // z - b j ∈ L.lattice} = Nat.card {j // z - b' j ∈ L.lattice}) :
    Nat.card κ = Nat.card κ' := by
  let p : ℂ → ℂ ⧸ L.lattice := Submodule.Quotient.mk
  have hp : ∀ x y, p y = p x ↔ x - y ∈ L.lattice := fun x y =>
    eq_comm.trans (Submodule.Quotient.eq L.lattice)
  have hq : ∀ q, Nonempty ({j // p (b j) = q} ≃ {j // p (b' j) = q}) := by
    intro q
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective L.lattice q
    refine ⟨(Equiv.subtypeEquivRight fun j => hp z (b j)).trans ((Finite.card_eq.1 (h z)).some.trans
      (Equiv.subtypeEquivRight fun j => (hp z (b' j)).symm))⟩
  exact Nat.card_congr ((Equiv.sigmaFiberEquiv fun j => p (b j)).symm.trans
    ((Equiv.sigmaCongrRight fun q => (hq q).some).trans (Equiv.sigmaFiberEquiv fun j => p (b' j))))

/-- In a fundamental system without a zero homologous to a pole, the number of poles homologous to
`z` is the multiplicity of `z` as a pole. -/
theorem card_poles_eq {ι κ : Type*} [Finite ι] [Finite κ] {f : ℂ → ℂ} {a : ι → ℂ} {b : κ → ℂ}
    (hs : IsZeroPoleSystem L f a b) (hab : ∀ i j, a i - b j ∉ L.lattice) (z : ℂ) :
    Nat.card {j // z - b j ∈ L.lattice} = (-(meromorphicOrderAt f z).untop₀).toNat := by
  rw [hs z, WithTop.untop₀_coe]
  have : Nat.card {i // z - a i ∈ L.lattice} = 0 ∨ Nat.card {j // z - b j ∈ L.lattice} = 0 := by
    by_contra! h
    obtain ⟨⟨i, hi⟩⟩ := (Nat.card_ne_zero.1 h.1).1
    obtain ⟨⟨j, hj⟩⟩ := (Nat.card_ne_zero.1 h.2).1
    exact hab i j (by simpa using sub_mem hj hi)
  omega

/-- **Page 60**, end of Théorème III: an elliptic function takes every value the same number of
times. If `aᵢ`, `bⱼ` is a fundamental system of zeros and poles of `f`, and `a'ᵢ`, `b'ⱼ` one of
`f − c`, both without a zero homologous to a pole, then there are as many `a'ᵢ`, points where `f`
takes the value `c` with multiplicities, as `aᵢ`, and as poles of `f`. For `f` not equal to `c`
there is such a system of `f − c` (`exists_zeroPoleSystem`). -/
@[montpellier "62, 60"]
theorem p60_value_count {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Finite κ']
    {f : ℂ → ℂ} (hf : IsEllipticFn L f) {a : ι → ℂ} {b : κ → ℂ} (hs : IsZeroPoleSystem L f a b)
    (hab : ∀ i j, a i - b j ∉ L.lattice) {c : ℂ} {a' : ι' → ℂ} {b' : κ' → ℂ}
    (hs' : IsZeroPoleSystem L (fun z => f z - c) a' b') (hab' : ∀ i j, a' i - b' j ∉ L.lattice) :
    Fintype.card ι' = Fintype.card κ ∧ Fintype.card ι' = Fintype.card ι := by
  have hc : IsEllipticFn L (fun z => f z - c) :=
    ⟨fun z => (hf.1 z).sub (MeromorphicAt.const c z),
      fun z => by simp only [hf.2.1 z], fun z => by simp only [hf.2.2 z]⟩
  -- the orders of `f` and `f − c` have the same negative part
  have ho : ∀ z (g : ℂ → ℂ) (d : ℂ), MeromorphicAt g z → meromorphicOrderAt g z < 0 →
      meromorphicOrderAt (fun w => g w + d) z = meromorphicOrderAt g z := by
    intro z g d hg hlt
    refine meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const d z) (hlt.trans_le ?_)
    exact (analyticAt_const (v := d)).meromorphicOrderAt_nonneg
  have hneg : ∀ z, (-(meromorphicOrderAt f z).untop₀).toNat =
      (-(meromorphicOrderAt (fun z => f z - c) z).untop₀).toNat := by
    intro z
    by_cases h1 : meromorphicOrderAt f z < 0
    · have := ho z f (-c) (hf.1 z) h1
      simp only [← sub_eq_add_neg] at this
      rw [this]
    · by_cases h2 : meromorphicOrderAt (fun z => f z - c) z < 0
      · have := ho z _ c (hc.1 z) h2
        simp only [sub_add_cancel] at this
        rw [this]
      · have h3 := WithTop.untop₀_nonneg.2 (not_lt.1 h1)
        have h4 := WithTop.untop₀_nonneg.2 (not_lt.1 h2)
        omega
  have hκ : Nat.card κ = Nat.card κ' := card_eq_of_homologous fun z => by
    rw [card_poles_eq hs hab, card_poles_eq hs' hab', hneg z]
  have := Fintype.ofFinite κ'
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hκ
  have h1 := (p60_theorem_III_IV hf hs).1
  have h2 := (p60_theorem_III_IV hc hs').1
  omega

end Grothendieck.Folder62Elliptic
