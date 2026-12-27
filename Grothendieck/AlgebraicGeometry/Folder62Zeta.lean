/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
import Grothendieck.Attr

/-!
# Folder 62, pages 61–63 and 80–82: the Weierstrass `ζ` and `σ` functions, the quasi-periods

Mathlib has `℘` but not `ζ`. Here `ζ(z) = 1/z + Σ'_{w ≠ 0} (1/(z − w) + 1/w + z/w²)`, with the
series locally uniformly convergent (terms `O(|w|⁻³)`, as for `℘` in Mathlib), and

* `ζ' = −℘` off the lattice, `ζ` odd, simple poles of residue `1` at the periods; the
  quasi-periodicity `ζ(z + 2ω) − ζz = 2η`, `η = ζω` (`p61_zeta`, p. 61);
* `η₁ + η₂ + η₃ = 0` (`p62_eta_sum`, p. 62);
* the Laurent series `ζu = u⁻¹ − (c₁/3)u³ − ⋯` (`p80_zeta`, p. 80);
* folder 63, p. 68: the quasi-period as the absolutely convergent lattice sum
  `−3/ω + ω² Σ'_{a ≠ 0, ω} a⁻²(a − ω)⁻¹` (`p68_eta`).
* `σ(z) = z ∏' (1 − z/w) e^{z/w + z²/2w²}`, entire, zero exactly at the periods, `σ'/σ = ζ`,
  odd, and `σ(z + 2ω) = −e^{2η(z + ω)} σz` (`p63_sigma`, `p81_sigma`, p. 63 and 81); the page's
  « `σz` est une fonction paire » is false (`p63_sigma_even_false`), and (16) of p. 82 as written,
  with `+ 2iπ`, loses the sign (`p82_sigma_page_false`, `p82_sigma_corrected`).

The periods of Mathlib's `PeriodPair` are the page's `2ω₁`, `2ω₂`: the page's `ηᵢ = ζωᵢ` is
`ζ(L.ωᵢ/2)`. Legendre's relation `ω₂η₁ − ω₁η₂ = πi/2` is in `Folder62Jacobi`
(`p62_legendre`).

* A. Grothendieck, folder 62, pp. 61–63, 80–82; folder 63, p. 68; transcriptions
  `transcripts/62/batch-04.fr.tex`, `transcripts/63/batch-04.fr.tex`
-/
@[expose] public section

namespace Grothendieck.Folder62Zeta

open Complex PeriodPair Filter
open scoped Real Topology

variable (L : PeriodPair)

/-- The summand of `ζ − 1/z`: `1/(z − l) + 1/l + z/l²` for `l ≠ 0`. -/
noncomputable def zetaSummand (l : L.lattice) : ℂ → ℂ :=
  if l.val = 0 then 0 else fun z => 1 / (z - l) + 1 / l + z / l ^ 2

/-- `ζ(z) − 1/z = Σ' (1/(z − w) + 1/w + z/w²)`. -/
noncomputable def zetaExcept (z : ℂ) : ℂ := ∑' l : L.lattice, zetaSummand L l z

/-- The Weierstrass `ζ` function. -/
noncomputable def weierstrassZeta (z : ℂ) : ℂ := 1 / z + zetaExcept L z

theorem zeta_bound (r : ℝ) (hr : 0 < r) (s : ℂ) (hs : ‖s‖ < r) (l : ℂ) (h : 2 * r ≤ ‖l‖) :
    ‖1 / (s - l) + 1 / l + s / l ^ 2‖ ≤ 2 * r ^ 2 * ‖l‖ ^ (-3 : ℝ) := by
  have hl : 0 < ‖l‖ := by linarith
  have hl0 : l ≠ 0 := norm_pos_iff.1 hl
  have hsl' : ‖l‖ / 2 ≤ ‖s - l‖ := by
    rw [norm_sub_rev]; linarith [norm_sub_norm_le l s]
  have hsl : s - l ≠ 0 := fun h0 => by
    rw [h0, norm_zero] at hsl'; linarith
  have e : 1 / (s - l) + 1 / l + s / l ^ 2 = s ^ 2 / (l ^ 2 * (s - l)) := by
    field_simp
    ring
  rw [e, norm_div, norm_mul, norm_pow, norm_pow, Real.rpow_neg hl.le,
    show ‖l‖ ^ (3 : ℝ) = ‖l‖ ^ (3 : ℕ) by norm_cast]
  calc ‖s‖ ^ 2 / (‖l‖ ^ 2 * ‖s - l‖) ≤ r ^ 2 / (‖l‖ ^ 2 * (‖l‖ / 2)) := by
        gcongr
    _ = 2 * r ^ 2 * (‖l‖ ^ 3)⁻¹ := by field_simp

theorem hasSumLocallyUniformly_zetaExcept :
    HasSumLocallyUniformly (zetaSummand L) (zetaExcept L) := by
  refine L.hasSumLocallyUniformly_aux (f := zetaSummand L)
    (u := fun r l => 2 * r ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ))
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
  rintro _ h s hs l rfl
  simp only [zetaSummand]
  split_ifs
  · simp only [Pi.zero_apply, norm_zero]; positivity
  · exact zeta_bound r hr s hs l h

theorem differentiableOn_zetaExcept :
    DifferentiableOn ℂ (zetaExcept L) (L.lattice \ {0})ᶜ := by
  refine (hasSumLocallyUniformly_zetaExcept L).hasSumLocallyUniformlyOn.differentiableOn
    (.of_forall fun s ↦ .fun_sum fun i hi ↦ ?_) L.isOpen_compl_lattice_sdiff
  simp only [zetaSummand]
  split_ifs
  · simp
  · exact .add (.add (.div (by fun_prop) (by fun_prop) (by aesop (add simp sub_eq_zero)))
      (by fun_prop)) (by fun_prop)

/-- The termwise derivatives: `1/l² − 1/(z − l)²`. -/
noncomputable def zetaDerivSummand (l : L.lattice) : ℂ → ℂ :=
  if l.val = 0 then 0 else fun z => 1 / l ^ 2 - 1 / (z - l) ^ 2

theorem hasSumLocallyUniformly_zetaDerivSummand :
    HasSumLocallyUniformly (zetaDerivSummand L) (∑' j, zetaDerivSummand L j ·) := by
  refine L.hasSumLocallyUniformly_aux (f := zetaDerivSummand L) (u := (10 * · * ‖·‖ ^ (-3 : ℝ)))
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * r, ?_⟩
  rintro _ h s hs l rfl
  simp only [zetaDerivSummand]
  split_ifs
  · simpa using! show 0 ≤ 10 * r * (‖↑l‖ ^ 3)⁻¹ by positivity
  · rw [norm_sub_rev]; exact PeriodPair.weierstrassP_bound r hr s hs l h

theorem tsum_zetaDerivSummand (z : ℂ) :
    ∑' j, zetaDerivSummand L j z = -L.weierstrassPExcept 0 z := by
  rw [weierstrassPExcept, ← tsum_neg]
  congr 1 with l
  simp only [zetaDerivSummand]
  split_ifs
  · simp
  · beta_reduce; ring

theorem eqOn_deriv_zetaExcept :
    Set.EqOn (deriv (zetaExcept L)) (fun z => -L.weierstrassPExcept 0 z) (L.lattice \ {0})ᶜ := by
  suffices H : Set.EqOn (deriv (zetaExcept L)) (∑' j, zetaDerivSummand L j ·)
      (L.lattice \ {0})ᶜ by
    intro z hz
    exact (H hz).trans (tsum_zetaDerivSummand L z)
  refine ((hasSumLocallyUniformly_zetaExcept L).tendstoLocallyUniformlyOn.deriv
    (.of_forall fun s ↦ ?_) L.isOpen_compl_lattice_sdiff).unique ?_
  · refine .fun_sum fun i hi ↦ ?_
    simp only [zetaSummand]
    split_ifs
    · simp
    refine .add (.add (.div (by fun_prop) (by fun_prop) fun x hx ↦ ?_) (by fun_prop))
      (by fun_prop)
    have : x ≠ i := by rintro rfl; simp_all
    simpa [sub_eq_zero]
  · refine (hasSumLocallyUniformly_zetaDerivSummand L).tendstoLocallyUniformlyOn.congr ?_
    intro s x hx
    simp only [Function.comp_apply]
    rw [deriv_fun_sum]
    · congr with l
      simp only [zetaSummand, zetaDerivSummand]
      split_ifs with hl₁
      · simp
      have hl₁ : x - l ≠ 0 := fun e ↦ hl₁ (by
        obtain rfl := sub_eq_zero.mp e
        simpa using hx)
      have h1 : HasDerivAt (fun y : ℂ => 1 / (y - l)) (-1 / (x - l) ^ 2) x := by
        have := (hasDerivAt_const x (1 : ℂ)).div ((hasDerivAt_id x).sub_const (l : ℂ)) hl₁
        exact this.congr_deriv (by simp)
      have h2 : HasDerivAt (fun y : ℂ => 1 / (y - l) + 1 / l + y / l ^ 2)
          (-1 / (x - l) ^ 2 + 0 + 1 / l ^ 2) x :=
        (h1.add_const _).add ((hasDerivAt_id x).div_const _) |>.congr_deriv (by simp)
      rw [h2.deriv]
      ring
    · intro l _
      simp only [zetaSummand]
      split_ifs with hl₁
      · simp
      have hl₁ : x - l ≠ 0 := fun e ↦ hl₁ (by
        obtain rfl := sub_eq_zero.mp e
        simpa using hx)
      exact .add (.add (.div (by fun_prop) (by fun_prop) hl₁) (by fun_prop)) (by fun_prop)

theorem zetaExcept_neg (z : ℂ) : zetaExcept L (-z) = -zetaExcept L z := by
  simp only [zetaExcept]
  rw [← (Equiv.neg L.lattice).tsum_eq, ← tsum_neg]
  congr 1 with l
  simp only [zetaSummand, Equiv.neg_apply, NegMemClass.coe_neg, neg_eq_zero]
  split_ifs
  · simp
  · beta_reduce
    rw [show -z - -(l : ℂ) = -(z - l) by ring]
    field_simp
    ring

/-- `ζ` is odd. -/
theorem weierstrassZeta_neg (z : ℂ) : weierstrassZeta L (-z) = -weierstrassZeta L z := by
  simp only [weierstrassZeta, zetaExcept_neg]
  ring

theorem weierstrassPExcept_zero_eq {z : ℂ} :
    L.weierstrassPExcept 0 z = ℘[L] z - 1 / z ^ 2 := by
  have := L.weierstrassPExcept_def 0 z
  simp only [ZeroMemClass.coe_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    div_zero, sub_zero, zero_sub] at this
  rw [this]
  ring

/-- `ζ' = −℘` off the lattice. -/
theorem hasDerivAt_weierstrassZeta {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (weierstrassZeta L) (-℘[L] z) z := by
  have hz0 : z ≠ 0 := fun h => hz (h ▸ zero_mem _)
  have hU : (L.lattice \ {0} : Set ℂ)ᶜ ∈ 𝓝 z :=
    L.isOpen_compl_lattice_sdiff.mem_nhds fun h => hz h.1
  have hE : HasDerivAt (zetaExcept L) (-L.weierstrassPExcept 0 z) z := by
    have e := eqOn_deriv_zetaExcept L (x := z) (fun h => hz h.1)
    simp only at e
    rw [← e]
    exact ((differentiableOn_zetaExcept L).differentiableAt hU).hasDerivAt
  have hI : HasDerivAt (fun w : ℂ => 1 / w) (-1 / z ^ 2) z := by
    have := (hasDerivAt_const z (1 : ℂ)).div (hasDerivAt_id z) hz0
    exact this.congr_deriv (by simp)
  have := hI.add hE
  rw [weierstrassPExcept_zero_eq] at this
  exact this.congr_deriv (by ring)

theorem differentiableOn_weierstrassZeta :
    DifferentiableOn ℂ (weierstrassZeta L) (L.lattice : Set ℂ)ᶜ := fun _ hz =>
  (hasDerivAt_weierstrassZeta L hz).differentiableAt.differentiableWithinAt

theorem isPreconnected_compl_lattice : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
    (countable_of_Lindelof_of_discrete (X := L.lattice))).2

/-- The quasi-period attached to `l`: `ζ(z + l) − ζ(z)` (constant, `weierstrassZeta_add`). -/
noncomputable def quasiPeriod (l : ℂ) : ℂ :=
  weierstrassZeta L (L.ω₁ / 2 + l) - weierstrassZeta L (L.ω₁ / 2)

/-- `ζ(z + l) − ζ(z)` does not depend on `z`. -/
theorem weierstrassZeta_add {l : ℂ} (hl : l ∈ L.lattice) {z : ℂ} (hz : z ∉ L.lattice) :
    weierstrassZeta L (z + l) = weierstrassZeta L z + quasiPeriod L l := by
  have hs : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hshift : ∀ w ∉ L.lattice, w + l ∉ L.lattice := fun w hw h =>
    hw (by simpa using sub_mem h hl)
  have hd : ∀ w ∉ L.lattice,
      HasDerivAt (fun w => weierstrassZeta L (w + l) - weierstrassZeta L w) 0 w := by
    intro w hw
    have h1 := (hasDerivAt_weierstrassZeta L (hshift w hw)).comp_add_const w l
    have := h1.sub (hasDerivAt_weierstrassZeta L hw)
    refine this.congr_deriv ?_
    rw [PeriodPair.weierstrassP_add_coe L w ⟨l, hl⟩]
    ring
  have hc := hs.is_const_of_deriv_eq_zero (isPreconnected_compl_lattice L)
    (f := fun w => weierstrassZeta L (w + l) - weierstrassZeta L w)
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv) hz (x := z) (y := L.ω₁ / 2)
    L.ω₁_div_two_notMem_lattice
  rw [quasiPeriod, ← hc, add_sub_cancel]

theorem quasiPeriod_add {l l' : ℂ} (hl : l ∈ L.lattice) (hl' : l' ∈ L.lattice) :
    quasiPeriod L (l + l') = quasiPeriod L l + quasiPeriod L l' := by
  have h0 := L.ω₁_div_two_notMem_lattice
  have h1 : L.ω₁ / 2 + l ∉ L.lattice := fun h => h0 (by simpa using sub_mem h hl)
  have e := weierstrassZeta_add L hl' h1
  rw [quasiPeriod, ← add_assoc, e, quasiPeriod, quasiPeriod]
  ring

/-- `η(l) = 2ζ(l/2)` when `l/2` is a half-period (`l/2 ∉ L`). -/
theorem quasiPeriod_eq_two_mul {l : ℂ} (hl : l ∈ L.lattice) (h2 : l / 2 ∉ L.lattice) :
    quasiPeriod L l = 2 * weierstrassZeta L (l / 2) := by
  have h' : -(l / 2) ∉ L.lattice := fun h => h2 (by simpa using neg_mem h)
  have e := weierstrassZeta_add L hl h'
  rw [show -(l / 2) + l = l / 2 by ring, weierstrassZeta_neg] at e
  linear_combination -e

theorem zetaExcept_zero : zetaExcept L 0 = 0 := by
  have := zetaExcept_neg L 0
  rw [neg_zero] at this
  exact CharZero.eq_neg_self_iff.1 this

theorem continuousAt_zetaExcept_zero : ContinuousAt (zetaExcept L) 0 :=
  ((differentiableOn_zetaExcept L).differentiableAt
    (L.compl_lattice_sdiff_singleton_mem_nhds 0)).continuousAt

/-- `ζ` has a simple pole of residue `1` at `0`. -/
theorem tendsto_mul_weierstrassZeta :
    Tendsto (fun z => z * weierstrassZeta L z) (𝓝[≠] 0) (𝓝 1) := by
  have h : Tendsto (fun z => 1 + z * zetaExcept L z) (𝓝 0) (𝓝 (1 + 0 * zetaExcept L 0)) :=
    tendsto_const_nhds.add (tendsto_id.mul (continuousAt_zetaExcept_zero L))
  rw [zero_mul, add_zero] at h
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [weierstrassZeta, mul_add]
  rw [mul_one_div_cancel hz]

theorem half_sum_notMem : (L.ω₁ + L.ω₂) / 2 ∉ L.lattice := by
  intro h
  have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice (L := L) (α := 1 / 2) (β := 1 / 2)).1
    (by convert h using 1; push_cast; ring)
  norm_num at this

/-- `η₁ + η₂ + η₃ = 0` for the half-periods `ω₁/2`, `ω₂/2`, `ω₃/2 = −(ω₁ + ω₂)/2`. -/
theorem eta_sum :
    weierstrassZeta L (L.ω₁ / 2) + weierstrassZeta L (L.ω₂ / 2) +
      weierstrassZeta L (-(L.ω₁ + L.ω₂) / 2) = 0 := by
  have h1 := quasiPeriod_eq_two_mul L L.ω₁_mem_lattice L.ω₁_div_two_notMem_lattice
  have h2 := quasiPeriod_eq_two_mul L L.ω₂_mem_lattice L.ω₂_div_two_notMem_lattice
  have h3 := quasiPeriod_eq_two_mul L (add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice)
    (half_sum_notMem L)
  have ha := quasiPeriod_add L L.ω₁_mem_lattice L.ω₂_mem_lattice
  rw [show -(L.ω₁ + L.ω₂) / 2 = -((L.ω₁ + L.ω₂) / 2) by ring, weierstrassZeta_neg]
  linear_combination (h3 - ha - h1 - h2) / 2

/-- The Taylor coefficients of `ζ − 1/z` at `0`: `−(n + 1)! G_{n+2}` for the derivative of order
`n + 1`, `n ≥ 1`. -/
theorem iteratedDeriv_zetaExcept_zero {n : ℕ} (hn : n ≠ 0) :
    iteratedDeriv (n + 1) (zetaExcept L) 0 = -((n + 1).factorial * L.G (n + 2)) := by
  have hev : deriv (zetaExcept L) =ᶠ[𝓝 0] fun z => -L.weierstrassPExcept 0 z := by
    filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds 0] with z hz
    exact eqOn_deriv_zetaExcept L hz
  rw [iteratedDeriv_succ', (hev.iteratedDeriv n).eq_of_nhds, iteratedDeriv_fun_neg,
    L.iteratedDeriv_weierstrassPExcept_self 0, L.sumInvPow_zero]
  simp [hn]

theorem differentiableAt_zetaSummand (l : L.lattice) {x : ℂ} (hx : l.val = 0 ∨ x ≠ l) :
    DifferentiableAt ℂ (zetaSummand L l) x := by
  simp only [zetaSummand]
  split_ifs with h
  · exact differentiableAt_const _
  · have hx' : x - l ≠ 0 := sub_ne_zero.2 (hx.resolve_left h)
    exact .add (.add (.div (by fun_prop) (by fun_prop) hx') (by fun_prop)) (by fun_prop)

theorem zetaSummand_zero (l : L.lattice) : zetaSummand L l 0 = 0 := by
  simp only [zetaSummand]
  split_ifs with h
  · rfl
  · beta_reduce
    rw [zero_sub, one_div_neg_eq_neg_one_div]
    ring

/-- The summand of `ζ(z + ω) − ζ(z)` with the term `l = ω` removed. -/
noncomputable def qpSummand (ω : ℂ) (l : L.lattice) : ℂ → ℂ :=
  if l.val = ω then 0 else fun z => zetaSummand L l (z + ω) - zetaSummand L l z

theorem hasSumLocallyUniformly_qpSummand (ω : ℂ) :
    HasSumLocallyUniformly (qpSummand L ω) (∑' j, qpSummand L ω j ·) := by
  refine L.hasSumLocallyUniformly_aux (f := qpSummand L ω)
    (u := fun r l => 4 * (r + ‖ω‖) ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ))
    (fun _ _ ↦ (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _) fun r hr ↦
    Filter.eventually_atTop.mpr ⟨2 * (r + ‖ω‖), ?_⟩
  rintro _ h s hs l rfl
  have hr' : 0 < r + ‖ω‖ := by positivity
  have hu : 0 ≤ ‖(l : ℂ)‖ ^ (-3 : ℝ) := by positivity
  have b1 : ‖zetaSummand L l (s + ω)‖ ≤ 2 * (r + ‖ω‖) ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ) := by
    simp only [zetaSummand]
    split_ifs
    · simp only [Pi.zero_apply, norm_zero]; positivity
    · exact zeta_bound _ hr' _ (by linarith [norm_add_le s ω]) _ h
  have b2 : ‖zetaSummand L l s‖ ≤ 2 * (r + ‖ω‖) ^ 2 * ‖(l : ℂ)‖ ^ (-3 : ℝ) := by
    simp only [zetaSummand]
    split_ifs
    · simp only [Pi.zero_apply, norm_zero]; positivity
    · exact zeta_bound _ hr' _ (by linarith [norm_nonneg ω]) _ h
  simp only [qpSummand]
  split_ifs
  · simp only [Pi.zero_apply, norm_zero]; positivity
  · calc _ ≤ ‖zetaSummand L l (s + ω)‖ + ‖zetaSummand L l s‖ := norm_sub_le _ _
      _ ≤ _ := by linarith

theorem continuousAt_tsum_qpSummand {ω : ℂ} (hω : ω ∈ L.lattice) :
    ContinuousAt (∑' j, qpSummand L ω j ·) 0 := by
  refine ((hasSumLocallyUniformly_qpSummand L ω).hasSumLocallyUniformlyOn.differentiableOn
    (.of_forall fun s ↦ .fun_sum fun i hi ↦ ?_) L.isOpen_compl_lattice_sdiff
    |>.differentiableAt (L.compl_lattice_sdiff_singleton_mem_nhds 0)).continuousAt
  intro x hx
  simp only [qpSummand]
  split_ifs with h
  · exact differentiableWithinAt_const _
  · refine DifferentiableAt.differentiableWithinAt (.sub ?_ ?_)
    · refine (differentiableAt_zetaSummand L i (x := x + ω) ?_).comp x (by fun_prop)
      by_cases hi : i.val = 0
      · exact .inl hi
      · refine .inr fun e => hx ⟨?_, ?_⟩
        · have : x = i - ω := by rw [← e]; ring
          rw [this]; exact sub_mem i.property hω
        · intro hx0
          rw [Set.mem_singleton_iff] at hx0
          rw [hx0, zero_add] at e
          exact h e.symm
    · by_cases hi : i.val = 0
      · exact differentiableAt_zetaSummand L i (.inl hi)
      · refine differentiableAt_zetaSummand L i (.inr fun e => hx ⟨?_, ?_⟩)
        · rw [e]; exact i.property
        · rw [e]; exact hi

theorem weierstrassZeta_add_sub {ω : ℂ} (hω : ω ∈ L.lattice) (hω0 : ω ≠ 0) {z : ℂ}
    (hz : z ∉ L.lattice) :
    weierstrassZeta L (z + ω) - weierstrassZeta L z =
      1 / (z + ω) + 1 / ω - 1 / (z - ω) + ∑' j, qpSummand L ω j z := by
  have hz0 : z ≠ 0 := fun h => hz (h ▸ zero_mem _)
  have hzω : z - ω ≠ 0 := fun h => hz (by rw [sub_eq_zero.1 h]; exact hω)
  have s1 := ((hasSumLocallyUniformly_zetaExcept L).hasSum (x := z + ω)).summable
  have s2 := ((hasSumLocallyUniformly_zetaExcept L).hasSum (x := z)).summable
  have hsub : zetaExcept L (z + ω) - zetaExcept L z =
      ∑' l, (zetaSummand L l (z + ω) - zetaSummand L l z) := by
    rw [zetaExcept, zetaExcept, ← s1.tsum_sub s2]
  have hs := s1.sub s2
  rw [hs.tsum_eq_add_tsum_ite ⟨ω, hω⟩] at hsub
  have hq : (∑' l, if l = (⟨ω, hω⟩ : L.lattice) then 0
      else zetaSummand L l (z + ω) - zetaSummand L l z) = ∑' j, qpSummand L ω j z := by
    congr 1 with l
    simp only [qpSummand, Subtype.ext_iff]
    split_ifs <;> rfl
  rw [hq] at hsub
  have hω' : zetaSummand L ⟨ω, hω⟩ (z + ω) - zetaSummand L ⟨ω, hω⟩ z =
      1 / z + 1 / ω - 1 / (z - ω) := by
    simp only [zetaSummand, hω0, ↓reduceIte]
    rw [add_sub_cancel_right]
    field_simp
    ring
  rw [hω'] at hsub
  simp only [weierstrassZeta]
  linear_combination hsub

/-- The quasi-period as an absolutely convergent lattice sum (folder 63, p. 68):
`ζ(z + ω) − ζ(z) = 3/ω − ω² Σ'_{a ≠ 0, ω} a⁻²(a − ω)⁻¹`. -/
theorem quasiPeriod_eq_tsum {ω : ℂ} (hω : ω ∈ L.lattice) (hω0 : ω ≠ 0) :
    quasiPeriod L ω = 3 / ω - ω ^ 2 * ∑' l : L.lattice,
      if l.val = 0 ∨ l.val = ω then 0 else 1 / ((l : ℂ) ^ 2 * (l - ω)) := by
  have hev : ∀ᶠ z in 𝓝[≠] (0 : ℂ), quasiPeriod L ω =
      1 / (z + ω) + 1 / ω - 1 / (z - ω) + ∑' j, qpSummand L ω j z := by
    filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with z hz hz0
    have hz' : z ∉ L.lattice := fun h => hz ⟨h, hz0⟩
    rw [← weierstrassZeta_add_sub L hω hω0 hz', weierstrassZeta_add L hω hz']
    ring
  have hc : ContinuousAt (fun z => 1 / (z + ω) + 1 / ω - 1 / (z - ω) +
      ∑' j, qpSummand L ω j z) 0 := by
    have h1 : (0 : ℂ) + ω ≠ 0 := by simpa using hω0
    have h2 : (0 : ℂ) - ω ≠ 0 := by simpa using hω0
    exact ((continuousAt_const.div (continuousAt_id.add continuousAt_const) h1).add
      continuousAt_const |>.sub (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      h2)).add (continuousAt_tsum_qpSummand L hω)
  have hlim := (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' (hev.mono fun _ h => h.symm)
  have := tendsto_nhds_unique tendsto_const_nhds hlim
  rw [this, zero_add, zero_sub, ← tsum_mul_left]
  have hterm : ∀ l : L.lattice, qpSummand L ω l 0 = -(ω ^ 2 *
      if l.val = 0 ∨ l.val = ω then 0 else 1 / ((l : ℂ) ^ 2 * (l - ω))) := by
    intro l
    simp only [qpSummand]
    by_cases h1 : l.val = ω
    · simp [h1]
    · simp only [h1, ↓reduceIte, zero_add, zetaSummand_zero, sub_zero, or_false]
      simp only [zetaSummand]
      by_cases h0 : l.val = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        have hl : (l : ℂ) - ω ≠ 0 := sub_ne_zero.2 h1
        have hω' : ω - l ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
        field_simp
        ring
  simp only [hterm, tsum_neg]
  field_simp
  ring

/-- `ζ` has a simple pole of residue `1` at every lattice point. -/
theorem tendsto_sub_mul_weierstrassZeta {w : ℂ} (hw : w ∈ L.lattice) :
    Tendsto (fun z => (z - w) * weierstrassZeta L z) (𝓝[≠] w) (𝓝 1) := by
  have hT : Tendsto (fun z => z - w) (𝓝[≠] w) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun z => z - w) (𝓝 w) (𝓝 (w - w)) := tendsto_id.sub tendsto_const_nhds
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact sub_ne_zero.2 hz
  have h1 := (tendsto_mul_weierstrassZeta L).comp hT
  have h2 : Tendsto (fun z => (z - w) * quasiPeriod L w) (𝓝[≠] w) (𝓝 0) := by
    have : Tendsto (fun z => (z - w) * quasiPeriod L w) (𝓝 w) (𝓝 ((w - w) * quasiPeriod L w)) :=
      (tendsto_id.sub tendsto_const_nhds).mul tendsto_const_nhds
    rw [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h := h1.add h2
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds w),
    self_mem_nhdsWithin] with z hz hzw
  have hz' : z - w ∉ L.lattice := fun h => hz ⟨by simpa using add_mem h hw, hzw⟩
  have e := weierstrassZeta_add L hw hz'
  rw [sub_add_cancel] at e
  simp only [Function.comp_apply, e]
  ring

/-- **Page 61** (« fonction `ζz` »): `ζ' = −℘`, `ζ` is odd, with simple poles of residue `1` at
the periods, and `ζ(z + 2ω₁) − ζz = 2ζω₁ = 2η₁` (here the periods are `L.ω₁ = 2ω₁`,
`L.ω₂ = 2ω₂`, so the page's `ζω₁` is `ζ(L.ω₁/2)`). -/
@[montpellier "62, 61"]
theorem p61_zeta :
    (∀ z ∉ L.lattice, HasDerivAt (weierstrassZeta L) (-℘[L] z) z) ∧
      (∀ z, weierstrassZeta L (-z) = -weierstrassZeta L z) ∧
      (∀ w ∈ L.lattice, Tendsto (fun z => (z - w) * weierstrassZeta L z) (𝓝[≠] w) (𝓝 1)) ∧
      (∀ z ∉ L.lattice, weierstrassZeta L (z + L.ω₁) =
        weierstrassZeta L z + 2 * weierstrassZeta L (L.ω₁ / 2)) ∧
      (∀ z ∉ L.lattice, weierstrassZeta L (z + L.ω₂) =
        weierstrassZeta L z + 2 * weierstrassZeta L (L.ω₂ / 2)) := by
  refine ⟨fun z hz => hasDerivAt_weierstrassZeta L hz, weierstrassZeta_neg L,
    fun w hw => tendsto_sub_mul_weierstrassZeta L hw, fun z hz => ?_, fun z hz => ?_⟩
  · rw [weierstrassZeta_add L L.ω₁_mem_lattice hz,
      quasiPeriod_eq_two_mul L L.ω₁_mem_lattice L.ω₁_div_two_notMem_lattice]
  · rw [weierstrassZeta_add L L.ω₂_mem_lattice hz,
      quasiPeriod_eq_two_mul L L.ω₂_mem_lattice L.ω₂_div_two_notMem_lattice]

/-- **Page 62** (« d'ailleurs `η₁ + η₂ + η₃ = 0` »): with `ω₁ + ω₂ + ω₃ = 0` and `ηᵢ = ζωᵢ`
(half-periods `L.ω₁/2`, `L.ω₂/2`, `−(L.ω₁ + L.ω₂)/2`). Legendre's relation
`ω₂η₁ − ω₁η₂ = πi/2`, on the same line, is `Folder62Jacobi.p62_legendre`. -/
@[montpellier "62, 62"]
theorem p62_eta_sum :
    weierstrassZeta L (L.ω₁ / 2) + weierstrassZeta L (L.ω₂ / 2) +
      weierstrassZeta L (-(L.ω₁ + L.ω₂) / 2) = 0 :=
  eta_sum L

/-- **Page 80, 3), (7)–(10)**: `ζ' = −℘`; `ζ − 1/u` is holomorphic at `0`, odd, vanishing at `0`,
with Taylor coefficient `−G_{2k+2} = −c_k/(2k + 1)` at `u^{2k+1}` (`c_k = (2k + 1)G_{2k+2}`), so
`ζu = u⁻¹ − (c₁/3)u³ − (c₂/5)u⁵ − ⋯` (the page's « `c₂/3` » is `c₁/3`); and
`ζ(z + 2ω) − ζz = 2η`, `η = ζω`, at each period `2ω` with `ω` not a period. -/
@[montpellier "62, 80"]
theorem p80_zeta :
    (∀ z ∉ L.lattice, HasDerivAt (weierstrassZeta L) (-℘[L] z) z) ∧
      AnalyticAt ℂ (fun u => weierstrassZeta L u - 1 / u) 0 ∧
      (fun u => weierstrassZeta L u - 1 / u) 0 = 0 ∧
      (∀ k : ℕ, k ≠ 0 → iteratedDeriv (2 * k + 1) (fun u => weierstrassZeta L u - 1 / u) 0 /
        (2 * k + 1).factorial = -L.G (2 * k + 2)) ∧
      (∀ w ∈ L.lattice, w / 2 ∉ L.lattice → ∀ z ∉ L.lattice,
        weierstrassZeta L (z + w) = weierstrassZeta L z + 2 * weierstrassZeta L (w / 2)) := by
  have hf : (fun u => weierstrassZeta L u - 1 / u) = zetaExcept L := by
    funext u; simp only [weierstrassZeta]; ring
  rw [hf]
  refine ⟨fun z hz => hasDerivAt_weierstrassZeta L hz, ?_, zetaExcept_zero L, ?_, ?_⟩
  · exact (differentiableOn_zetaExcept L).analyticAt (L.compl_lattice_sdiff_singleton_mem_nhds 0)
  · intro k hk
    rw [iteratedDeriv_zetaExcept_zero L (n := 2 * k) (by omega)]
    have : ((2 * k + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp
  · intro w hw h2 z hz
    rw [weierstrassZeta_add L hw hz, quasiPeriod_eq_two_mul L hw h2]

/-- **Folder 63, page 68**: the quasi-period `η = ∫_u^{u+ω} ℘ = [−ζ]_u^{u+ω}` of a nonzero period
`ω` (`ω₁` or `ω₂`) is `−3/ω + ω² Σ'_{a ≠ 0, ω} a⁻²(a − ω)⁻¹`, by termwise integration and
`u → 0`. -/
@[montpellier "63, 68"]
theorem p68_eta {ω : ℂ} (hω : ω ∈ L.lattice) (hω0 : ω ≠ 0) {u : ℂ} (hu : u ∉ L.lattice) :
    -(weierstrassZeta L (u + ω) - weierstrassZeta L u) = -3 / ω + ω ^ 2 * ∑' a : L.lattice,
      if a.val = 0 ∨ a.val = ω then 0 else 1 / ((a : ℂ) ^ 2 * (a - ω)) := by
  rw [weierstrassZeta_add L hω hu, quasiPeriod_eq_tsum L hω hω0]
  ring

/-! ### The Weierstrass `σ` function -/

/-- `|(1 − u)e^{u + u²/2} − 1| ≤ 2|u|³` for `|u| ≤ 1/2`. -/
theorem norm_elem_sub_one_le {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    ‖(1 - u) * exp (u + u ^ 2 / 2) - 1‖ ≤ 2 * ‖u‖ ^ 3 := by
  have hu1 : ‖-u‖ < 1 := by rw [norm_neg]; linarith
  have hne : (1 : ℂ) + -u ≠ 0 := by
    intro h
    have : (1 : ℂ) = u := by linear_combination h
    rw [← this, norm_one] at hu; norm_num at hu
  set w := log (1 + -u) - logTaylor (2 + 1) (-u) with hw
  have hT : logTaylor (2 + 1) (-u) = -u - u ^ 2 / 2 := by
    simp [logTaylor, Finset.sum_range_succ]
    ring
  have hwb := norm_log_sub_logTaylor_le 2 hu1
  rw [norm_neg] at hwb
  have hw' : ‖w‖ ≤ 2 / 3 * ‖u‖ ^ 3 := by
    refine hwb.trans ?_
    have h1 : (1 - ‖u‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have := pow_nonneg (norm_nonneg u) 3
    push_cast
    calc ‖u‖ ^ (2 + 1) * (1 - ‖u‖)⁻¹ / (2 + 1) ≤ ‖u‖ ^ 3 * 2 / 3 := by
          rw [show (2 : ℝ) + 1 = 3 by norm_num, show 2 + 1 = 3 by rfl]; gcongr
      _ = _ := by ring
  have he : (1 - u) * exp (u + u ^ 2 / 2) = exp w := by
    rw [hw, hT, Complex.exp_sub, Complex.exp_log hne]
    rw [show -u - u ^ 2 / 2 = -(u + u ^ 2 / 2) by ring, Complex.exp_neg]
    rw [sub_eq_add_neg 1 u]
    field_simp [Complex.exp_ne_zero]
  rw [he]
  have hu3 : ‖u‖ ^ 3 ≤ 1 / 8 := by
    calc ‖u‖ ^ 3 ≤ (1 / 2) ^ 3 := by gcongr
      _ = 1 / 8 := by norm_num
  calc ‖exp w - 1‖ ≤ 2 * ‖w‖ := norm_exp_sub_one_le (by linarith)
    _ ≤ 2 * ‖u‖ ^ 3 := by nlinarith [norm_nonneg w]


/-- The Weierstrass factor `(1 − z/l) e^{z/l + z²/2l²}`, and `1` for `l = 0`. -/
noncomputable def sigmaFactor (l : L.lattice) : ℂ → ℂ :=
  if l.val = 0 then 1 else fun z => (1 - z / l) * exp (z / l + (z / l) ^ 2 / 2)

/-- The Weierstrass `σ` function, `z ∏' (1 − z/l) e^{z/l + z²/2l²}`. -/
noncomputable def weierstrassSigma (z : ℂ) : ℂ := z * ∏' l : L.lattice, sigmaFactor L l z

theorem sigmaFactor_bound {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ r) (l : L.lattice)
    (hl : 2 * r ≤ ‖(l : ℂ)‖) : ‖sigmaFactor L l z - 1‖ ≤ 2 * r ^ 3 * ‖(l : ℂ)‖ ^ (-3 : ℝ) := by
  have hl0 : 0 < ‖(l : ℂ)‖ := by linarith
  simp only [sigmaFactor]
  split_ifs with h
  · simp only [Pi.one_apply, sub_self, norm_zero]; positivity
  · have hu : ‖z / l‖ ≤ 1 / 2 := by
      rw [norm_div, div_le_iff₀ hl0]; linarith
    refine (norm_elem_sub_one_le hu).trans ?_
    rw [norm_div, Real.rpow_neg hl0.le, show ‖(l : ℂ)‖ ^ (3 : ℝ) = ‖(l : ℂ)‖ ^ (3 : ℕ) by
      norm_cast, div_pow]
    have : ‖z‖ ^ 3 ≤ r ^ 3 := by gcongr
    rw [div_eq_mul_inv]
    have hi : 0 ≤ (‖(l : ℂ)‖ ^ 3)⁻¹ := by positivity
    nlinarith

theorem eventually_cofinite_norm_ge (R : ℝ) : ∀ᶠ l : L.lattice in cofinite, R ≤ ‖(l : ℂ)‖ := by
  refine (isCompact_iff_finite.mp (isCompact_closedBall (0 : L.lattice) R)).subset ?_
  intro l hl
  have : ‖(l : ℂ)‖ < R := lt_of_not_ge fun h => hl h
  simp only [Metric.mem_closedBall, dist_zero_right]
  exact this.le

theorem summable_sigma_bound (r : ℝ) :
    Summable fun l : L.lattice => 2 * r ^ 3 * ‖(l : ℂ)‖ ^ (-3 : ℝ) :=
  (ZLattice.summable_norm_rpow _ _ (by simp; norm_num)).mul_left _

theorem continuous_sigmaFactor (l : L.lattice) : Continuous (sigmaFactor L l) := by
  simp only [sigmaFactor]
  split_ifs
  · exact continuous_const
  · fun_prop

theorem hasProdLocallyUniformlyOn_sigmaFactor :
    HasProdLocallyUniformlyOn (sigmaFactor L) (fun z => ∏' l, sigmaFactor L l z) Set.univ := by
  refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK => ?_
  obtain ⟨r, hr, hKr⟩ := hK.isBounded.exists_pos_norm_le
  have := Summable.hasProdUniformlyOn_one_add (f := fun l z => sigmaFactor L l z - 1) hK
    (summable_sigma_bound L r)
    (by filter_upwards [eventually_cofinite_norm_ge L (2 * r)] with l hl z hz
        using sigmaFactor_bound L hr (hKr z hz) l hl)
    (fun l => ((continuous_sigmaFactor L l).sub continuous_const).continuousOn)
  simpa only [add_sub_cancel] using this

/-- The product `∏' (1 − z/l) e^{z/l + z²/2l²}`. -/
noncomputable def sigmaProd (z : ℂ) : ℂ := ∏' l : L.lattice, sigmaFactor L l z

theorem differentiable_sigmaFactor (l : L.lattice) : Differentiable ℂ (sigmaFactor L l) := by
  simp only [sigmaFactor]
  split_ifs
  · exact differentiable_const _
  · fun_prop

theorem differentiable_sigmaProd : Differentiable ℂ (sigmaProd L) := by
  have h := (hasProdLocallyUniformlyOn_sigmaFactor L)
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at h
  have := h.differentiableOn (.of_forall fun s => ?_) isOpen_univ
  · exact fun z => (this z (Set.mem_univ z)).differentiableAt (univ_mem)
  · exact (Differentiable.fun_finsetProd fun i _ => differentiable_sigmaFactor L i).differentiableOn

theorem differentiable_weierstrassSigma : Differentiable ℂ (weierstrassSigma L) :=
  differentiable_id.mul (differentiable_sigmaProd L)

theorem sigmaFactor_ne_zero {l : L.lattice} {z : ℂ} (hz : z ∉ L.lattice) :
    sigmaFactor L l z ≠ 0 := by
  simp only [sigmaFactor]
  split_ifs with h
  · exact one_ne_zero
  · refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    intro e
    apply hz
    have : z = l := by
      field_simp at e
      linear_combination -e
    rw [this]; exact l.property

theorem sigmaProd_ne_zero {z : ℂ} (hz : z ∉ L.lattice) : sigmaProd L z ≠ 0 := by
  have := tprod_one_add_ne_zero_of_summable (f := fun l => sigmaFactor L l z - 1)
    (fun l => by simpa using sigmaFactor_ne_zero L (l := l) hz) ?_
  · simpa only [add_sub_cancel, sigmaProd] using this
  · obtain ⟨r, hr, hzr⟩ : ∃ r > 0, ‖z‖ ≤ r := ⟨‖z‖ + 1, by positivity, by linarith⟩
    refine Summable.of_norm_bounded_eventually (summable_sigma_bound L r) ?_
    filter_upwards [eventually_cofinite_norm_ge L (2 * r)] with l hl
    rw [norm_norm]
    exact sigmaFactor_bound L hr hzr l hl

theorem weierstrassSigma_ne_zero {z : ℂ} (hz : z ∉ L.lattice) : weierstrassSigma L z ≠ 0 :=
  mul_ne_zero (fun h => hz (h ▸ zero_mem _)) (sigmaProd_ne_zero L hz)

theorem weierstrassSigma_coe (l : L.lattice) : weierstrassSigma L l = 0 := by
  by_cases h : l.val = 0
  · simp [weierstrassSigma, h]
  · simp only [weierstrassSigma]
    rw [tprod_of_exists_eq_zero ⟨l, by simp [sigmaFactor, h]⟩, mul_zero]

/-- `σ(w) = 0` exactly at the periods. -/
theorem weierstrassSigma_eq_zero_iff {w : ℂ} : weierstrassSigma L w = 0 ↔ w ∈ L.lattice :=
  ⟨fun h => by_contra fun hw => weierstrassSigma_ne_zero L hw h,
    fun h => weierstrassSigma_coe L ⟨w, h⟩⟩

/-- `σ` is odd. -/
theorem weierstrassSigma_neg (z : ℂ) : weierstrassSigma L (-z) = -weierstrassSigma L z := by
  simp only [weierstrassSigma]
  have : ∏' l : L.lattice, sigmaFactor L l (-z) = ∏' l : L.lattice, sigmaFactor L l z := by
    rw [← (Equiv.neg L.lattice).tprod_eq]
    congr 1 with l
    simp only [sigmaFactor, Equiv.neg_apply, NegMemClass.coe_neg, neg_eq_zero]
    split_ifs
    · rfl
    · beta_reduce
      rw [neg_div_neg_eq]
  rw [this]
  ring

theorem logDeriv_sigmaFactor (l : L.lattice) {z : ℂ} (hz : z ∉ L.lattice) :
    logDeriv (sigmaFactor L l) z = zetaSummand L l z := by
  simp only [sigmaFactor, zetaSummand]
  split_ifs with h
  · simp [logDeriv_apply]
  · have hl : (l : ℂ) ≠ 0 := h
    have hzl : z - l ≠ 0 := fun e => hz (by rw [sub_eq_zero.1 e]; exact l.property)
    have hg : HasDerivAt (fun z : ℂ => z / l + (z / l) ^ 2 / 2) (1 / l + z / l ^ 2) z := by
      have := ((hasDerivAt_id z).div_const (l : ℂ)).add
        ((((hasDerivAt_id z).div_const (l : ℂ)).pow 2).div_const 2)
      refine this.congr_deriv ?_
      simp only [id]
      push_cast
      field_simp
    have hf := ((hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).div_const (l : ℂ))).mul
      hg.cexp
    have hf' : HasDerivAt (fun z : ℂ => (1 - z / l) * exp (z / l + (z / l) ^ 2 / 2)) _ z := hf
    rw [logDeriv_apply, hf'.deriv]
    simp only [id, Pi.sub_apply]
    have hlz : (l : ℂ) - z ≠ 0 := fun e => hzl (by linear_combination -e)
    have he := Complex.exp_ne_zero (z / l + (z / l) ^ 2 / 2)
    have h1 : 1 - z / l ≠ 0 := by
      rw [one_sub_div hl]; exact div_ne_zero (by rwa [ne_eq, sub_eq_zero, eq_comm,
        ← sub_eq_zero]) hl
    field_simp
    ring

theorem hasDerivAt_sigmaProd {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (sigmaProd L) (zetaExcept L z * sigmaProd L z) z := by
  have hs : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hl := logDeriv_tprod_eq_tsum hs hz (f := sigmaFactor L)
    (fun i => sigmaFactor_ne_zero L hz) (fun i => (differentiable_sigmaFactor L i).differentiableOn)
    ?_ ((hasProdLocallyUniformlyOn_sigmaFactor L).mono (Set.subset_univ _)
      |>.multipliableLocallyUniformlyOn) (sigmaProd_ne_zero L hz)
  · have e : logDeriv (sigmaProd L) z = zetaExcept L z := by
      rw [show sigmaProd L = fun z => ∏' i, sigmaFactor L i z from rfl, hl, zetaExcept]
      exact tsum_congr fun l => logDeriv_sigmaFactor L l hz
    rw [logDeriv_apply, div_eq_iff (sigmaProd_ne_zero L hz)] at e
    rw [← e]
    exact (differentiable_sigmaProd L z).hasDerivAt
  · have := ((hasSumLocallyUniformly_zetaExcept L).hasSum (x := z)).summable
    exact this.congr fun l => (logDeriv_sigmaFactor L l hz).symm

/-- `σ'/σ = ζ`. -/
theorem hasDerivAt_weierstrassSigma {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt (weierstrassSigma L) (weierstrassZeta L z * weierstrassSigma L z) z := by
  have hz0 : z ≠ 0 := fun h => hz (h ▸ zero_mem _)
  have := (hasDerivAt_id z).mul (hasDerivAt_sigmaProd L hz)
  refine this.congr_deriv ?_
  simp only [id, weierstrassZeta, weierstrassSigma, sigmaProd]
  field_simp

/-- Quasi-periodicity: `σ(z + ω) = −e^{η(z + ω/2)} σ(z)` with `η = ζ(z + ω) − ζ(z)`, for a period
`ω` with `ω/2` not a period. -/
theorem weierstrassSigma_add {ω : ℂ} (hω : ω ∈ L.lattice) (h2 : ω / 2 ∉ L.lattice) (z : ℂ) :
    weierstrassSigma L (z + ω) =
      -exp (quasiPeriod L ω * (z + ω / 2)) * weierstrassSigma L z := by
  set η := quasiPeriod L ω with hη
  by_cases hz : z ∈ L.lattice
  · rw [(weierstrassSigma_eq_zero_iff L).2 hz, (weierstrassSigma_eq_zero_iff L).2 (add_mem hz hω),
      mul_zero]
  have hs : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  have hshift : ∀ w ∉ L.lattice, w + ω ∉ L.lattice := fun w hw h =>
    hw (by simpa using sub_mem h hω)
  set k : ℂ → ℂ := fun w =>
    weierstrassSigma L (w + ω) * exp (-(η * w)) / weierstrassSigma L w with hk
  have hd : ∀ w ∉ L.lattice, HasDerivAt k 0 w := by
    intro w hw
    have hA := (hasDerivAt_weierstrassSigma L (hshift w hw)).comp_add_const w ω
    have hB := ((hasDerivAt_id w).const_mul η).neg.cexp
    have hC := hasDerivAt_weierstrassSigma L hw
    have := (hA.mul hB).div hC (weierstrassSigma_ne_zero L hw)
    refine this.congr_deriv ?_
    have e := weierstrassZeta_add L hω hw
    rw [← hη] at e
    simp only [id, mul_one, Pi.mul_apply, Pi.neg_apply]
    rw [e]
    have := weierstrassSigma_ne_zero L hw
    field_simp
    ring
  have hc := hs.is_const_of_deriv_eq_zero (isPreconnected_compl_lattice L) (f := k)
    (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hd w hw).deriv) hz (x := z) (y := -(ω / 2))
    (fun h => h2 (by simpa using neg_mem h))
  have hσ2 := weierstrassSigma_ne_zero L h2
  have hσz := weierstrassSigma_ne_zero L hz
  simp only [hk, show -(ω / 2) + ω = ω / 2 by ring, weierstrassSigma_neg] at hc
  rw [div_eq_div_iff hσz (neg_ne_zero.2 hσ2)] at hc
  have hE : exp (-(η * z)) * exp (η * (z + ω / 2)) = exp (η * (ω / 2)) := by
    rw [← Complex.exp_add]; ring_nf
  have hE' : exp (-(η * -(ω / 2))) = exp (η * (ω / 2)) := by ring_nf
  rw [hE'] at hc
  have hne := Complex.exp_ne_zero (-(η * z))
  apply mul_left_cancel₀ (mul_ne_zero hσ2 hne)
  linear_combination (-1 : ℂ) * hc + weierstrassSigma L (ω / 2) * weierstrassSigma L z * hE

theorem weierstrassSigma_add_ω₁ (z : ℂ) : weierstrassSigma L (z + L.ω₁) =
    -exp (2 * weierstrassZeta L (L.ω₁ / 2) * (z + L.ω₁ / 2)) * weierstrassSigma L z := by
  rw [weierstrassSigma_add L L.ω₁_mem_lattice L.ω₁_div_two_notMem_lattice,
    quasiPeriod_eq_two_mul L L.ω₁_mem_lattice L.ω₁_div_two_notMem_lattice]

theorem weierstrassSigma_add_ω₂ (z : ℂ) : weierstrassSigma L (z + L.ω₂) =
    -exp (2 * weierstrassZeta L (L.ω₂ / 2) * (z + L.ω₂ / 2)) * weierstrassSigma L z := by
  rw [weierstrassSigma_add L L.ω₂_mem_lattice L.ω₂_div_two_notMem_lattice,
    quasiPeriod_eq_two_mul L L.ω₂_mem_lattice L.ω₂_div_two_notMem_lattice]

/-- **Page 63** (« fonction `σz` »): `σ` is entire, vanishes exactly at the periods, `σ'/σ = ζ`,
and `σ(z + 2ω₁) = −e^{2η₁(z + ω₁)} σz`, `σ(z + 2ω₂) = −e^{2η₂(z + ω₂)} σz` (Mathlib's periods
`L.ωᵢ` are the page's `2ωᵢ`, and `ηᵢ = ζωᵢ`). -/
@[montpellier "62, 63"]
theorem p63_sigma :
    Differentiable ℂ (weierstrassSigma L) ∧
      (∀ w, weierstrassSigma L w = 0 ↔ w ∈ L.lattice) ∧
      (∀ z ∉ L.lattice,
        HasDerivAt (weierstrassSigma L) (weierstrassZeta L z * weierstrassSigma L z) z) ∧
      (∀ z, weierstrassSigma L (z + L.ω₁) =
        -exp (2 * weierstrassZeta L (L.ω₁ / 2) * (z + L.ω₁ / 2)) * weierstrassSigma L z) ∧
      (∀ z, weierstrassSigma L (z + L.ω₂) =
        -exp (2 * weierstrassZeta L (L.ω₂ / 2) * (z + L.ω₂ / 2)) * weierstrassSigma L z) :=
  ⟨differentiable_weierstrassSigma L, fun _ => weierstrassSigma_eq_zero_iff L,
    fun _ hz => hasDerivAt_weierstrassSigma L hz, weierstrassSigma_add_ω₁ L,
    weierstrassSigma_add_ω₂ L⟩

/-- **Page 63** (« `σz` est une fonction paire »): false as written; `σ` is odd
(`weierstrassSigma_neg`, as p. 81 says) and does not vanish at `ω₁`. -/
@[montpellier "62, 63"]
theorem p63_sigma_even_false : ¬ ∀ z, weierstrassSigma L (-z) = weierstrassSigma L z := by
  intro h
  have h1 := h (L.ω₁ / 2)
  rw [weierstrassSigma_neg] at h1
  exact weierstrassSigma_ne_zero L L.ω₁_div_two_notMem_lattice
    (CharZero.neg_eq_self_iff.1 h1)

/-- **Page 81, (13)–(14)**: `σu = u ∏' (1 − u/w) e^{u/w + u²/2w²}`, `σ'/σ = ζ`, `σ` odd, zero
exactly at the periods. The expansion `σu = u − (c₁/12)u⁵ − (c₂/30)u⁷` (15) is
`Folder62ThetaComplements.p81_sigma_expansion`. -/
@[montpellier "62, 81"]
theorem p81_sigma :
    (∀ u, weierstrassSigma L u = u * ∏' w : L.lattice, sigmaFactor L w u) ∧
      (∀ u ∉ L.lattice,
        HasDerivAt (weierstrassSigma L) (weierstrassZeta L u * weierstrassSigma L u) u) ∧
      (∀ u, weierstrassSigma L (-u) = -weierstrassSigma L u) ∧
      (∀ w, weierstrassSigma L w = 0 ↔ w ∈ L.lattice) :=
  ⟨fun _ => rfl, fun _ hu => hasDerivAt_weierstrassSigma L hu, weierstrassSigma_neg L,
    fun _ => weierstrassSigma_eq_zero_iff L⟩

/-- **Page 82, (16)**, corrected: `σ(u + 2ωᵢ) = σu e^{2ηᵢ(u + ωᵢ) + iπ}`. -/
@[montpellier "62, 82"]
theorem p82_sigma_corrected (u : ℂ) :
    weierstrassSigma L (u + L.ω₁) = weierstrassSigma L u *
        exp (2 * weierstrassZeta L (L.ω₁ / 2) * (u + L.ω₁ / 2) + π * I) ∧
      weierstrassSigma L (u + L.ω₂) = weierstrassSigma L u *
        exp (2 * weierstrassZeta L (L.ω₂ / 2) * (u + L.ω₂ / 2) + π * I) := by
  rw [weierstrassSigma_add_ω₁, weierstrassSigma_add_ω₂, Complex.exp_add, Complex.exp_add,
    Complex.exp_pi_mul_I]
  constructor <;> ring

/-- **Page 82, (16)** as written, with `+ 2iπ` in the exponent: false, since `e^{2iπ} = 1` loses
the sign of the quasi-periodicity (`p82_sigma_corrected`); it fails at `u = ω₁`. -/
@[montpellier "62, 82"]
theorem p82_sigma_page_false : ¬ ∀ u, weierstrassSigma L (u + L.ω₁) = weierstrassSigma L u *
    exp (2 * weierstrassZeta L (L.ω₁ / 2) * (u + L.ω₁ / 2) + 2 * π * I) := by
  intro h
  have h1 := h (L.ω₁ / 2)
  rw [weierstrassSigma_add_ω₁, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one] at h1
  have hs := weierstrassSigma_ne_zero L L.ω₁_div_two_notMem_lattice
  have he := Complex.exp_ne_zero (2 * weierstrassZeta L (L.ω₁ / 2) * (L.ω₁ / 2 + L.ω₁ / 2))
  have : 2 * (exp (2 * weierstrassZeta L (L.ω₁ / 2) * (L.ω₁ / 2 + L.ω₁ / 2)) *
      weierstrassSigma L (L.ω₁ / 2)) = 0 := by linear_combination -h1
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at this
  exact this.elim he hs

end Grothendieck.Folder62Zeta
