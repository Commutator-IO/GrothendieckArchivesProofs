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
# Folder 62, pages 60, 62, 64, 81 and 82: elliptic functions, Hermite's and Jacobi's formulas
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

/-- **Hermite's formula**, (12) p. 81 and p. 62. Let `f` have the periods `2ω₁`, `2ω₂` (Mathlib's
`L.ω₁`, `L.ω₂`), with the poles `aᵢ`, distinct up to periods, of principal parts
`Σ_{1 ≤ j ≤ kᵢ} A_{i,j}/(z − aᵢ)ʲ`, and no other poles up to periods. Then
`f(z) = C + Σᵢ (A_{i,1}ζ(z − aᵢ) + A_{i,2}℘(z − aᵢ) + ⋯ + ((−1)^{kᵢ}/(kᵢ − 1)!) A_{i,kᵢ}
℘^{(kᵢ−2)}(z − aᵢ))` off the poles, and the sum of the residues `Σ A_{i,1}` is `0` (Théorème II,
p. 60). On p. 81 the order of the last derivative is hard to read; p. 62 has `α − 2`. The page
integrates round a parallelogram; here `Σ A_{i,1} = 0` comes from Legendre's relation. -/
@[montpellier "62, 62", montpellier "62, 81", montpellier "62, 60"]
theorem p81_hermite {ι : Type*} [Fintype ι] {f : ℂ → ℂ} (h₁ : f.Periodic L.ω₁)
    (h₂ : f.Periodic L.ω₂) {a : ι → ℂ} {k : ι → ℕ} (hk : ∀ i, 1 ≤ k i) {A : ι → ℕ → ℂ}
    (hdist : ∀ i i', a i - a i' ∈ L.lattice → i = i')
    (hpp : ∀ i, ∃ g, AnalyticAt ℂ g (a i) ∧
      f =ᶠ[𝓝[≠] a i] fun z => ∑ j ∈ Finset.Icc 1 (k i), A i j / (z - a i) ^ j + g z)
    (hhol : ∀ z, (∀ i, z - a i ∉ L.lattice) → AnalyticAt ℂ f z) :
    (∑ i, A i 1 = 0) ∧ ∃ C, ∀ z, (∀ i, z - a i ∉ L.lattice) →
      f z = C + ∑ i, ∑ j ∈ Finset.Icc 1 (k i), A i j * hermiteTerm L j (z - a i) := by
  set R : ℂ → ℂ := fun z => ∑ i, ∑ j ∈ Finset.Icc 1 (k i), A i j * hermiteTerm L j (z - a i)
    with hR
  have hterm : ∀ i j z, 1 ≤ j → z - a i ∉ L.lattice →
      AnalyticAt ℂ (fun z => A i j * hermiteTerm L j (z - a i)) z := fun i j z hj hz =>
    analyticAt_const.mul (analyticAt_sub (analyticAt_hermiteTerm hj hz))
  have hoff : ∀ z, (∀ i, z - a i ∉ L.lattice) → AnalyticAt ℂ (fun z => f z - R z) z := by
    intro z hz
    refine (hhol z hz).sub ?_
    exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j hj =>
      hterm i j z (Finset.mem_Icc.1 hj).1 (hz i)
  classical
  have hloc : ∀ z, ∃ g, AnalyticAt ℂ g z ∧ (fun z => f z - R z) =ᶠ[𝓝[≠] z] g := by
    intro p
    by_cases hp : ∀ i, p - a i ∉ L.lattice
    · exact ⟨_, hoff p hp, .rfl⟩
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
  refine ⟨neg_eq_zero.1 hN, H 0, fun z hz => ?_⟩
  have := eq_of_eventuallyEq_nhdsNE (hoff z hz).continuousAt hH.continuous.continuousAt (hHe z)
  rw [hconst z] at this
  linear_combination this

end Grothendieck.Folder62Elliptic
