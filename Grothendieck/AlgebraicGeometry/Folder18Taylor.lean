/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.AlgebraicGeometry.Folder62Classical
public import Grothendieck.AlgebraicGeometry.Folder62Zeta

/-!
# Functions with algebraic Taylor coefficients, and the Laurent series of `℘` and `ζ`

Tools for `Folder18Splitting` (folder 18, page 12).

* `AlgTaylor F`: `F` is analytic at `0` and its derivatives there are algebraic numbers; stable
  under sums, products, derivatives and `z ↦ az` with `a` algebraic.
* `AlgTaylor.descent`: a `ℚ̄`-linear map `ℂ → ℚ̄` can be applied to the coefficients of a linear
  relation between such functions.
* `algTaylor_weierstrassPExcept`, `algTaylor_zetaExcept`: for a lattice with algebraic `g₂`, `g₃`
  the functions `℘ - 1/z²` and `ζ - 1/z` have this property, by the differential equation
  `℘'' = 6℘² - g₂/2`.
-/

@[expose] public section

namespace Grothendieck.Folder18

open Complex Filter Folder62Classical
open scoped Topology ComplexConjugate

/-! ### Functions whose Taylor coefficients at `0` are algebraic -/

/-- The field of the algebraic numbers in `ℂ`. -/
noncomputable abbrev QBar : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

/-- `F` is analytic at `0` and its derivatives at `0` are algebraic numbers. -/
def AlgTaylor (F : ℂ → ℂ) : Prop := AnalyticAt ℂ F 0 ∧ ∀ n, iteratedDeriv n F 0 ∈ QBar

theorem natCast_mem_QBar (n : ℕ) : (n : ℂ) ∈ QBar := natCast_mem _ n

namespace AlgTaylor

variable {F G : ℂ → ℂ}

theorem congr (hF : AlgTaylor F) (h : F =ᶠ[𝓝 0] G) : AlgTaylor G :=
  ⟨hF.1.congr h, fun n => (h.iteratedDeriv_eq n) ▸ hF.2 n⟩

theorem const {c : ℂ} (hc : c ∈ QBar) : AlgTaylor fun _ => c :=
  ⟨analyticAt_const, fun n => by
    rw [iteratedDeriv_const]; split_ifs; exacts [hc, zero_mem _]⟩

theorem add (hF : AlgTaylor F) (hG : AlgTaylor G) : AlgTaylor fun z => F z + G z :=
  ⟨hF.1.add hG.1, fun n => by
    rw [iteratedDeriv_fun_add hF.1.contDiffAt hG.1.contDiffAt]
    exact add_mem (hF.2 n) (hG.2 n)⟩

theorem mul (hF : AlgTaylor F) (hG : AlgTaylor G) : AlgTaylor fun z => F z * G z :=
  ⟨hF.1.mul hG.1, fun n => by
    rw [iteratedDeriv_fun_mul hF.1.contDiffAt hG.1.contDiffAt]
    exact sum_mem fun i _ => mul_mem (mul_mem (natCast_mem_QBar _) (hF.2 _)) (hG.2 _)⟩

theorem pow (hF : AlgTaylor F) (n : ℕ) : AlgTaylor fun z => F z ^ n := by
  induction n with
  | zero => simpa using const (one_mem QBar)
  | succ n ih => simpa only [pow_succ] using ih.mul hF

theorem deriv (hF : AlgTaylor F) : AlgTaylor (deriv F) :=
  ⟨hF.1.deriv, fun n => by rw [← iteratedDeriv_succ']; exact hF.2 _⟩

theorem id : AlgTaylor fun z => z := by
  refine ⟨analyticAt_id, fun n => ?_⟩
  rcases n with _ | n
  · simp
  · rw [iteratedDeriv_succ', show _root_.deriv (fun z : ℂ => z) = fun _ => 1 from
      funext fun z => deriv_id z]
    exact (const (one_mem QBar)).2 n

theorem comp_mul {a : ℂ} (ha : a ∈ QBar) (hF : AlgTaylor F) : AlgTaylor fun z => F (a * z) := by
  have hz : Tendsto (fun z : ℂ => a * z) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_const_mul a).tendsto (0 : ℂ)
  have hA : AnalyticAt ℂ (fun z => F (a * z)) 0 :=
    AnalyticAt.comp (g := F) (f := fun z => a * z) (by simpa using hF.1) (by fun_prop)
  refine ⟨hA, fun n => ?_⟩
  have key : ∀ n, iteratedDeriv n (fun z => F (a * z)) =
      fun z => a ^ n * iteratedDeriv n F (a * z) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      funext z
      rw [iteratedDeriv_succ, ih, deriv_const_mul_field, deriv_comp_mul_left, iteratedDeriv_succ,
        smul_eq_mul, pow_succ, mul_assoc]
  rw [key]
  simp only [mul_zero]
  exact mul_mem (pow_mem ha n) (hF.2 n)

/-- An analytic function whose derivatives at `0` are all zero is zero near `0`. -/
theorem _root_.Grothendieck.Folder18.eventually_eq_zero_of_iteratedDeriv {F : ℂ → ℂ}
    (hF : AnalyticAt ℂ F 0) (h : ∀ n, iteratedDeriv n F 0 = 0) : ∀ᶠ z in 𝓝 0, F z = 0 := by
  have h1 := hF.hasFPowerSeriesAt
  have h2 : (FormalMultilinearSeries.ofScalars ℂ
      fun n => iteratedDeriv n F 0 / (n.factorial : ℂ)) = 0 := by
    ext n
    simp [FormalMultilinearSeries.ofScalars, h]
  rw [h2] at h1
  exact h1.eventually_eq_zero

/-- **The descent**: a `ℚ̄`-linear map can be applied to the coefficients of a linear relation
between functions with algebraic Taylor coefficients. -/
theorem descent {ι : Type*} [Fintype ι] {F : ι → ℂ → ℂ} (hF : ∀ i, AlgTaylor (F i)) {c : ι → ℂ}
    (h : ∀ᶠ z in 𝓝 0, ∑ i, c i * F i z = 0) (φ : ℂ →ₗ[QBar] QBar) :
    ∀ᶠ z in 𝓝 0, ∑ i, (φ (c i) : ℂ) * F i z = 0 := by
  have hd : ∀ (b : ι → ℂ) (n : ℕ), iteratedDeriv n (fun z => ∑ i, b i * F i z) 0 =
      ∑ i, b i * iteratedDeriv n (F i) 0 := by
    intro b n
    rw [iteratedDeriv_fun_sum (f := fun i z => b i * F i z)
      fun i _ => (analyticAt_const.mul (hF i).1).contDiffAt]
    exact Finset.sum_congr rfl fun i _ => iteratedDeriv_const_mul_field _ _
  refine eventually_eq_zero_of_iteratedDeriv
    (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hF i).1) fun n => ?_
  rw [hd]
  have h0 : ∑ i, c i * iteratedDeriv n (F i) 0 = 0 := by
    rw [← hd, EventuallyEq.iteratedDeriv_eq (g := fun _ => 0) n h, iteratedDeriv_const]
    simp
  have h1 := congrArg (fun x => (φ x : ℂ)) h0
  simp only [map_sum, map_zero, ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum] at h1
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
  have e : c i * iteratedDeriv n (F i) 0 = (⟨_, (hF i).2 n⟩ : QBar) • c i := mul_comm _ _
  rw [e, map_smul, smul_eq_mul, mul_comm]
  rfl

end AlgTaylor

/-- The derivatives at `0` of `z F(z)`. -/
theorem iteratedDeriv_id_mul {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (n : ℕ) :
    iteratedDeriv n (fun z => z * F z) 0 = n * iteratedDeriv (n - 1) F 0 := by
  have key : ∀ n : ℕ, iteratedDeriv n (fun z => z * F z) =ᶠ[𝓝 0]
      fun z => z * iteratedDeriv n F z + n * iteratedDeriv (n - 1) F z := by
    intro n
    induction n with
    | zero => exact .of_forall fun z => by simp
    | succ n ih =>
      have ha : ∀ m, ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ (iteratedDeriv m F) z := fun m =>
        (hF.iterated_deriv m).eventually_analyticAt.mono fun z hz => by
          rw [iteratedDeriv_eq_iterate]; exact hz.differentiableAt
      filter_upwards [ih.eventuallyEq_nhds, ha n, ha (n - 1)] with z h1 h2 h3
      rw [iteratedDeriv_succ, h1.deriv_eq, deriv_fun_add (by fun_prop) (by fun_prop),
        deriv_fun_mul (by fun_prop) h2, deriv_const_mul_field, deriv_id'', ← iteratedDeriv_succ,
        ← iteratedDeriv_succ]
      rcases n with _ | n
      · simp; ring
      · simp only [Nat.add_sub_cancel]
        push_cast
        ring
  rw [(key n).eq_of_nhds, zero_mul, zero_add]

/-! ### The Laurent series of `℘` and of `ζ` -/

variable {L : PeriodPair}

theorem weierstrassPExcept_ode (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    z ^ 2 * deriv (deriv (L.weierstrassPExcept 0)) z = 12 * L.weierstrassPExcept 0 z +
      6 * (z ^ 2 * (L.weierstrassPExcept 0 z * L.weierstrassPExcept 0 z)) - L.g₂ / 2 * z ^ 2 := by
  have hz0 : z ≠ 0 := fun h => hz (h ▸ zero_mem _)
  have hzU : z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ := fun h => hz h.1
  have hev : deriv (L.weierstrassPExcept 0) =ᶠ[𝓝 z] L.derivWeierstrassPExcept 0 := by
    filter_upwards [L.isOpen_compl_lattice_sdiff.mem_nhds hzU] with w hw
    exact L.eqOn_deriv_weierstrassPExcept_derivWeierstrassPExcept 0 hw
  have hdef : L.derivWeierstrassPExcept 0 = fun w => L.derivWeierstrassP w + 2 / w ^ 3 := by
    funext w
    have := L.derivWeierstrassPExcept_def ⟨0, zero_mem _⟩ w
    simpa using this
  have hP' : HasDerivAt L.derivWeierstrassP (6 * L.weierstrassP z ^ 2 - L.g₂ / 2) z := by
    rw [← p61_second_derivative L hz]
    exact ((L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt).hasDerivAt
  have hinv : HasDerivAt (fun w : ℂ => 2 / w ^ 3) (-6 / z ^ 4) z := by
    have := ((hasDerivAt_pow 3 z).inv (pow_ne_zero 3 hz0)).const_mul 2
    convert this using 1
    · funext w; simp only [div_eq_mul_inv, Pi.inv_apply]
    · field_simp
      ring
  have h2 : deriv (fun w => L.derivWeierstrassP w + 2 / w ^ 3) z =
      6 * L.weierstrassP z ^ 2 - L.g₂ / 2 + -6 / z ^ 4 := (hP'.add hinv).deriv
  have hP : L.weierstrassP z = L.weierstrassPExcept 0 z + 1 / z ^ 2 := by
    rw [← weierstrassP_sub_inv_sq L z]; ring
  rw [hev.deriv_eq, hdef, h2, hP]
  field_simp
  ring

/-- `℘ - 1/z²` has algebraic Taylor coefficients at `0` when `g₂`, `g₃` are algebraic. -/
theorem algTaylor_weierstrassPExcept (h₂ : L.g₂ ∈ QBar) (h₃ : L.g₃ ∈ QBar) :
    AlgTaylor (L.weierstrassPExcept 0) := by
  set F := L.weierstrassPExcept 0 with hF
  have hA : AnalyticAt ℂ F 0 := L.analyticAt_weierstrassPExcept 0
  have hF0 : F 0 = 0 := L.weierstrassPExcept_zero 0
  have h4 : iteratedDeriv 4 F 0 ∈ QBar := by
    have := L.iteratedDeriv_weierstrassPExcept_self 0 (n := 4)
    rw [L.sumInvPow_zero] at this
    rw [hF, this]
    have e : ((if (4 : ℕ) = 0 then L.weierstrassPExcept 0 0
        else ((4 + 1).factorial : ℂ) * L.G (4 + 2)) : ℂ) = ((6 / 7 : ℚ) : ℂ) * L.g₃ := by
      simp only [PeriodPair.g₃, Nat.factorial]
      push_cast
      norm_num
      ring
    exact e ▸ mul_mem (algebraMap_mem QBar (6 / 7 : ℚ)) h₃
  have hev : (fun z => z * (z * deriv (deriv F) z)) =ᶠ[𝓝 0] fun z =>
      12 * F z + (6 * (z * (z * (F z * F z))) + -(L.g₂ / 2) * (z * (z * 1))) := by
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz
    by_cases h0 : z = 0
    · subst h0; simp [hF0]
    · have := weierstrassPExcept_ode L (z := z) fun h => hz ⟨h, h0⟩
      linear_combination this
  have rec1 : ∀ n : ℕ, (n : ℂ) * ((n - 1 : ℕ) * iteratedDeriv (n - 1 - 1) (deriv (deriv F)) 0) =
      12 * iteratedDeriv n F 0 +
        (6 * (n * ((n - 1 : ℕ) * iteratedDeriv (n - 1 - 1) (fun z => F z * F z) 0)) +
        -(L.g₂ / 2) * (n * ((n - 1 : ℕ) *
          iteratedDeriv (n - 1 - 1) (fun _ : ℂ => (1 : ℂ)) 0))) := by
    intro n
    have hAA := hA.deriv.deriv
    have h1 : AnalyticAt ℂ (fun z => z * (z * (F z * F z))) 0 := by fun_prop
    have h2 : AnalyticAt ℂ (fun z : ℂ => z * (z * 1)) 0 := by fun_prop
    have h := hev.iteratedDeriv_eq n
    rw [iteratedDeriv_id_mul (F := fun z => z * deriv (deriv F) z) (by fun_prop),
      iteratedDeriv_id_mul hAA,
      iteratedDeriv_fun_add (f := fun z => 12 * F z)
        (g := fun z => 6 * (z * (z * (F z * F z))) + -(L.g₂ / 2) * (z * (z * 1)))
        (analyticAt_const.mul hA).contDiffAt
        ((analyticAt_const.mul h1).add (analyticAt_const.mul h2)).contDiffAt,
      iteratedDeriv_fun_add (f := fun z => 6 * (z * (z * (F z * F z))))
        (g := fun z => -(L.g₂ / 2) * (z * (z * 1)))
        (analyticAt_const.mul h1).contDiffAt (analyticAt_const.mul h2).contDiffAt,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_id_mul (F := fun z => z * (F z * F z)) (by fun_prop),
      iteratedDeriv_id_mul (F := fun z => F z * F z) (by fun_prop),
      iteratedDeriv_id_mul (F := fun z : ℂ => z * 1) (by fun_prop),
      iteratedDeriv_id_mul (F := fun _ : ℂ => (1 : ℂ)) (by fun_prop)] at h
    exact h
  have hrat : ∀ q : ℚ, (q : ℂ) ∈ QBar := fun q => algebraMap_mem QBar q
  refine ⟨hA, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · rw [iteratedDeriv_zero, hF0]; exact zero_mem _
    · have := rec1 1
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero] at this
      rw [(mul_eq_zero.1 this.symm).resolve_left (by norm_num)]
      exact zero_mem _
    · by_cases hn : n = 2
      · subst hn; exact h4
      have h := rec1 (n + 2)
      simp only [show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega] at h
      rw [← iteratedDeriv_succ', ← iteratedDeriv_succ'] at h
      have hsq : iteratedDeriv n (fun z => F z * F z) 0 ∈ QBar := by
        rw [iteratedDeriv_fun_mul hA.contDiffAt hA.contDiffAt]
        exact sum_mem fun i hi => mul_mem (mul_mem (natCast_mem_QBar _)
          (ih _ (by have := Finset.mem_range.1 hi; omega))) (ih _ (by omega))
      have h1 : iteratedDeriv n (fun _ : ℂ => (1 : ℂ)) 0 ∈ QBar :=
        (AlgTaylor.const (one_mem QBar)).2 n
      have hne : ((n : ℂ) + 2) * (n + 1) - 12 ≠ 0 := by
        intro h0
        have : (n + 2) * (n + 1) = 12 := by exact_mod_cast sub_eq_zero.1 h0
        have : n ≤ 2 := by nlinarith
        interval_cases n <;> simp_all
      have key : iteratedDeriv (n + 2) F 0 = (((n + 2) * (n + 1) - 12 : ℚ) : ℂ)⁻¹ *
          (((6 * ((n + 2) * (n + 1)) : ℚ) : ℂ) * iteratedDeriv n (fun z => F z * F z) 0 +
          ((-(1 / 2) * ((n + 2) * (n + 1)) : ℚ) : ℂ) * L.g₂ *
            iteratedDeriv n (fun _ : ℂ => (1 : ℂ)) 0) := by
        push_cast at h ⊢
        rw [eq_inv_mul_iff_mul_eq₀ hne]
        linear_combination h
      rw [key]
      exact mul_mem (inv_mem (hrat _)) (add_mem (mul_mem (hrat _) hsq)
        (mul_mem (mul_mem (hrat _) h₂) h1))

/-- `ζ - 1/z` has algebraic Taylor coefficients at `0` when `g₂`, `g₃` are algebraic. -/
theorem algTaylor_zetaExcept (h₂ : L.g₂ ∈ QBar) (h₃ : L.g₃ ∈ QBar) :
    AlgTaylor (Folder62Zeta.zetaExcept L) := by
  refine ⟨(Folder62Zeta.differentiableOn_zetaExcept L).analyticAt
    (L.compl_lattice_sdiff_singleton_mem_nhds 0), fun n => ?_⟩
  rcases n with _ | n
  · rw [iteratedDeriv_zero, Folder62Zeta.zetaExcept_zero]; exact zero_mem _
  · have hev : deriv (Folder62Zeta.zetaExcept L) =ᶠ[𝓝 0] fun z => -L.weierstrassPExcept 0 z := by
      filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz
      exact Folder62Zeta.eqOn_deriv_zetaExcept L hz
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq n, iteratedDeriv_fun_neg]
    exact neg_mem ((algTaylor_weierstrassPExcept h₂ h₃).2 n)

end Grothendieck.Folder18
