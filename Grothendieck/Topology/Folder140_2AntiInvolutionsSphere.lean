/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Grothendieck.Attr

/-!
# The antiholomorphic involutions of the plane and of the sphere (folder 140-2, pages 438–439)

* `lemme_plane`, `fixed_plane`: the « Lemme » of page 439 for `ℂ`, when the involution is
  antiholomorphic. The lemma of the page is topological; see `Folder140_2AntiInvolutionsDisc`.
* `anti_involutions_sphere`: an antiholomorphic involution of the Riemann sphere is conjugate, by a
  homography, to `z ↦ z̄` or to `z ↦ -1/z̄`; `not_conjugate`: these two are not conjugate.

The last two statements are ours. Page 438 classifies the pairs `(X, σ)` of a compact oriented
surface and an anti-involution up to homeomorphism. Its corollary counts `g + 1` classes, and its
margins say that this is the count of the `σ` for which `X/σ` is not orientable, the doublings of
the orientable surfaces with boundary being left out. In genus `0` this gives one class, that of
`z ↦ -1/z̄`, whose quotient is the projective plane; the doubling of the disc is `z ↦ z̄`. The two
classes found here are these two, for the conformal structures. We do not identify the quotients.

The proof. An entire function `f` with an entire inverse is `z ↦ az + b`: the inverse has at most a
pole at infinity, so `|f z| = O(|z|)`, and Liouville's theorem applies to `(f z - f 0)/z`. If the
involution fixes `∞`, this describes it on `ℂ`. If not, let `q = σ ∞`: then `1/(conj (σ z) - q̄)`
is entire with an entire inverse, so `σ (q + t) = q + r/t̄`, with `r` real because `σ² = 1`. The
two classes are the two signs of `r`.

## References

* A. Grothendieck, folder 140-2 (*La Longue Marche à travers la théorie de Galois*),
  pp. 438, 439, facsimile
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_2AntiInvolutions

open Complex Metric Set Filter Bornology OnePoint
open scoped ComplexConjugate Topology Matrix

/-! ### Entire functions with an entire inverse -/

theorem tendsto_of_inverse {f g : ℂ → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hgf : ∀ z, g (f z) = z) (hfg : ∀ z, f (g z) = z) :
    Tendsto f (cobounded ℂ) (cobounded ℂ) := by
  rw [cobounded_eq_cocompact]
  exact (⟨⟨f, g, hgf, hfg⟩, hf, hg⟩ : ℂ ≃ₜ ℂ).isClosedEmbedding.tendsto_cocompact

/-- If `g` is entire with a continuous inverse, then `|u| = O(|g u|)` at infinity: `1/g(1/v)` is
holomorphic at `0`, by the theorem on removable singularities. -/
theorem exists_growth {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (h : Tendsto g (cobounded ℂ) (cobounded ℂ)) :
    ∃ K : ℝ, ∀ᶠ u in cobounded ℂ, ‖u‖ ≤ K * ‖g u‖ := by
  set ψ : ℂ → ℂ := Function.update (fun v => (g v⁻¹)⁻¹) 0 0 with hψ
  have h1 : Tendsto (fun v : ℂ => g v⁻¹) (𝓝[≠] 0) (cobounded ℂ) :=
    h.comp tendsto_inv₀_nhdsNE_zero
  have hc : ContinuousAt ψ 0 :=
    continuousAt_update_same.2 (tendsto_inv₀_cobounded.comp h1)
  have hd : ∀ᶠ v in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ ψ v := by
    filter_upwards [h1.eventually (eventually_ne_cobounded 0), self_mem_nhdsWithin] with v hv hv0
    have h2 : DifferentiableAt ℂ (fun v => (g v⁻¹)⁻¹) v :=
      ((hg _).comp v (differentiableAt_inv hv0)).inv hv
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hv0] with w hw
    exact Function.update_of_ne hw _ _
  have ha := analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd hc
  obtain ⟨K, hK⟩ := ha.differentiableAt.isBigO_sub.bound
  refine ⟨K, ?_⟩
  have h3 := (tendsto_inv₀_cobounded (α := ℂ)).eventually hK
  filter_upwards [h3, h.eventually (eventually_ne_cobounded 0), eventually_ne_cobounded 0]
    with u hu hgu hu0
  have h0 : ψ 0 = 0 := Function.update_self _ _ _
  have h4 : ψ u⁻¹ = (g u)⁻¹ := by
    rw [hψ, Function.update_of_ne (inv_ne_zero hu0), inv_inv]
  rw [h0, h4, sub_zero, sub_zero, norm_inv, norm_inv] at hu
  have h5 : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have h6 : 0 < ‖g u‖ := norm_pos_iff.2 hgu
  rwa [← div_eq_mul_inv, le_div_iff₀ h5, inv_mul_le_iff₀ h6, mul_comm] at hu

/-- An entire function with an entire inverse is `z ↦ az + b`. (Tau Ceti proves it for the
injective entire functions, with a longer list of imports.) -/
theorem affine_of_entire {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hgf : ∀ z, g (f z) = z) (hfg : ∀ z, f (g z) = z) :
    ∃ a b, a ≠ 0 ∧ ∀ z, f z = a * z + b := by
  obtain ⟨K, hK⟩ := exists_growth hg (tendsto_of_inverse hg.continuous hf.continuous hfg hgf)
  have h1 := (tendsto_of_inverse hf.continuous hg.continuous hgf hfg).eventually hK
  simp only [hgf] at h1
  have hD : Differentiable ℂ (dslope f 0) :=
    differentiableOn_univ.1 ((differentiableOn_dslope univ_mem).2 hf.differentiableOn)
  have h2 : ∀ᶠ z in cobounded ℂ, dslope f 0 z ∈ closedBall (0 : ℂ) (K + ‖f 0‖) := by
    filter_upwards [h1, tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)]
      with z hz hz1'
    have hz0 : 0 < ‖z‖ := by linarith
    have h3 := sub_smul_dslope f 0 z
    rw [sub_zero, smul_eq_mul] at h3
    have h4 : ‖z‖ * ‖dslope f 0 z‖ ≤ ‖z‖ * (K + ‖f 0‖) := by
      rw [← norm_mul, h3]
      refine (norm_sub_le _ _).trans ?_
      nlinarith [norm_nonneg (f 0)]
    simpa using le_of_mul_le_mul_left h4 hz0
  have hb : IsBounded (range (dslope f 0)) := by
    have h3 : IsBounded {z | dslope f 0 z ∈ closedBall (0 : ℂ) (K + ‖f 0‖)}ᶜ :=
      isBounded_def.2 (by rwa [compl_compl])
    refine ((h3.isCompact_closure.image hD.continuous).isBounded.union
      (isBounded_closedBall (x := (0 : ℂ)) (r := K + ‖f 0‖))).subset ?_
    rintro _ ⟨z, rfl⟩
    by_cases hz : dslope f 0 z ∈ closedBall (0 : ℂ) (K + ‖f 0‖)
    · exact Or.inr hz
    · exact Or.inl ⟨z, subset_closure hz, rfl⟩
  have h3 : ∀ z, f z = dslope f 0 0 * z + f 0 := fun z => by
    have h4 := sub_smul_dslope f 0 z
    rw [hD.apply_eq_apply_of_bounded hb z 0, sub_zero, smul_eq_mul] at h4
    linear_combination -h4
  refine ⟨dslope f 0 0, f 0, fun h => ?_, h3⟩
  have h4 := h3 1
  rw [h, zero_mul, zero_add] at h4
  exact one_ne_zero ((hgf 1).symm.trans ((congrArg g h4).trans (hgf 0)))

/-! ### The plane -/

/-- **Page 439**, « Lemme », for `ℂ` and antiholomorphic involutions: the involution is conjugate
to `z ↦ z̄`, by a map `z ↦ az + b`. -/
@[montpellier "140-2, 439"]
theorem lemme_plane {σ : ℂ → ℂ} (h : ∀ z, σ (σ z) = z)
    (ha : Differentiable ℂ fun z => conj (σ z)) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ z, σ (a * z + b) = a * conj z + b := by
  have hg : Differentiable ℂ fun z => σ (conj z) := fun z => by
    have h1 := (ha (conj z)).conj_conj
    rw [conj_conj] at h1
    exact h1.congr_of_eventuallyEq (.of_forall fun w => by simp)
  obtain ⟨α, β, -, h1⟩ := affine_of_entire ha hg (fun z => by simp [h]) fun z => by simp [h]
  have h2 : ∀ z, σ z = conj α * conj z + conj β := fun z => by
    rw [← map_mul, ← map_add, ← h1, conj_conj]
  have h3 : ∀ z, conj α * (α * z + β) + conj β = z := fun z => by
    have h4 := h z
    rwa [h2, h2, map_add, map_mul, conj_conj, conj_conj, conj_conj] at h4
  have h4 : conj α * β + conj β = 0 := by linear_combination h3 0
  have h5 : conj α * α = 1 := by linear_combination h3 1 - h3 0
  obtain ⟨a, ha2⟩ := IsAlgClosed.exists_pow_nat_eq (conj α) (n := 2) two_pos
  have h6 : a ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at ha2
    rw [← ha2, zero_mul] at h5
    exact zero_ne_one h5
  have h7 : a * conj a = 1 := by
    have h8 : (normSq a) ^ 2 = 1 := by
      have h9 : ((normSq a : ℝ) : ℂ) ^ 2 = 1 := by
        rw [← mul_conj, mul_pow, ← map_pow, ha2, conj_conj, h5]
      exact_mod_cast h9
    rw [mul_conj, (pow_eq_one_iff_of_nonneg (normSq_nonneg a) two_ne_zero).1 h8, ofReal_one]
  refine ⟨a, conj β / 2, h6, fun z => ?_⟩
  rw [h2, map_add, map_mul, map_div₀, conj_conj, map_ofNat, ← ha2]
  have h8 : a ^ 2 * β + conj β = 0 := by rw [ha2, h4]
  linear_combination a * conj z * h7 + h8 / 2

/-- The homeomorphism `z ↦ az + b` of `ℂ`. -/
def affineHomeo {a : ℂ} (ha : a ≠ 0) (b : ℂ) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b)

/-- **Page 439**, end of the « Lemme », for `ℂ` and antiholomorphic involutions: the space of the
fixed points is homeomorphic to `ℝ`. -/
@[montpellier "140-2, 439"]
theorem fixed_plane {σ : ℂ → ℂ} (h : ∀ z, σ (σ z) = z)
    (ha : Differentiable ℂ fun z => conj (σ z)) : Nonempty ({z // σ z = z} ≃ₜ ℝ) := by
  obtain ⟨a, b, ha0, hab⟩ := lemme_plane h ha
  have e1 : {z : ℂ // conj z = z} ≃ₜ {z // σ z = z} :=
    (affineHomeo ha0 b).subtype fun x => by
      change _ ↔ σ (a * x + b) = a * x + b
      rw [hab, add_left_inj, mul_right_inj' ha0]
  exact ⟨e1.symm.trans
    { toFun := fun z => z.val.re
      invFun := fun x => ⟨x, conj_ofReal x⟩
      left_inv := fun z => Subtype.ext (conj_eq_iff_re.1 z.property)
      right_inv := fun x => ofReal_re x
      continuous_toFun := continuous_re.comp continuous_subtypeVal
      continuous_invFun := continuous_ofReal.subtype_mk _ }⟩

/-! ### The Riemann sphere -/

/-- The conjugation `z ↦ z̄` of the sphere `ℂ ∪ {∞}`. -/
def conjS (z : OnePoint ℂ) : OnePoint ℂ := z.map conj

/-- The map `z ↦ -1/z̄` of the sphere `ℂ ∪ {∞}`. -/
def antipode (z : OnePoint ℂ) : OnePoint ℂ :=
  (Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -1; 1, 0] (by simp) : GL (Fin 2) ℂ) • conjS z

@[simp] theorem conjS_infty : conjS ∞ = ∞ := rfl
@[simp] theorem conjS_coe (z : ℂ) : conjS z = ((conj z : ℂ) : OnePoint ℂ) := rfl
theorem antipode_infty : antipode ∞ = ((0 : ℂ) : OnePoint ℂ) := by
  simp [antipode, smul_infty_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]
theorem antipode_zero : antipode ((0 : ℂ) : OnePoint ℂ) = ∞ := by
  simp [antipode, smul_some_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]
theorem antipode_coe {z : ℂ} (hz : z ≠ 0) :
    antipode z = ((-1 / conj z : ℂ) : OnePoint ℂ) := by
  have h : conj z ≠ 0 := (map_ne_zero _).2 hz
  simp [antipode, smul_some_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero, h]

/-- `z ↦ -1/z̄` has no fixed point. -/
theorem antipode_ne (z : OnePoint ℂ) : antipode z ≠ z := by
  induction z using OnePoint.rec with
  | infty => rw [antipode_infty]; exact coe_ne_infty _
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · rw [antipode_zero]; exact infty_ne_coe _
    · rw [antipode_coe hz, Ne, OnePoint.coe_eq_coe, div_eq_iff ((map_ne_zero _).2 hz), mul_conj]
      intro h
      have h1 : (-1 : ℝ) = normSq z := by exact_mod_cast h
      linarith [normSq_nonneg z]

/-- A map of the sphere in itself is antiholomorphic at the points `z ∈ ℂ` where it is finite. A
continuous one is then antiholomorphic everywhere, by the theorem on removable singularities. -/
def IsAntiholS (σ : OnePoint ℂ → OnePoint ℂ) : Prop :=
  ∃ f : ℂ → ℂ, ∀ z : ℂ, σ z ≠ ∞ → σ z = f z ∧ DifferentiableAt ℂ (fun w => conj (f w)) z

/-- `[ε/z̄]` for `ε = ±1`. -/
def invM (ε : ℂ) (h : ε ≠ 0) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, ε; 1, 0] (by simpa using h)

theorem invM_smul_infty (ε : ℂ) (h : ε ≠ 0) : invM ε h • (∞ : OnePoint ℂ) = (0 : ℂ) := by
  simp [invM, smul_infty_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem invM_smul_zero (ε : ℂ) (h : ε ≠ 0) : invM ε h • ((0 : ℂ) : OnePoint ℂ) = ∞ := by
  simp [invM, smul_some_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem invM_smul_coe (ε : ℂ) (h : ε ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    invM ε h • (z : OnePoint ℂ) = ((ε / z : ℂ) : OnePoint ℂ) := by
  simp [invM, smul_some_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero, hz]

/-- The matrix of `z ↦ az + b`. -/
def affM (a b : ℂ) (h : a ≠ 0) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; 0, 1] (by simpa using h)

theorem affM_smul_infty (a b : ℂ) (h : a ≠ 0) : affM a b h • (∞ : OnePoint ℂ) = ∞ := by
  simp [affM, smul_infty_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]

theorem affM_smul_coe (a b : ℂ) (h : a ≠ 0) (z : ℂ) :
    affM a b h • (z : OnePoint ℂ) = ((a * z + b : ℂ) : OnePoint ℂ) := by
  simp [affM, smul_some_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]

/-- `z ↦ 1/z̄` is conjugate to `z ↦ z̄`, by `z ↦ (z - i)/(z + i)`. -/
theorem exists_cayley : ∃ C : GL (Fin 2) ℂ, ∀ z,
    invM 1 one_ne_zero • conjS (C • z) = C • conjS z := by
  have hd : (!![1, -I; 1, I] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
    rw [Matrix.det_fin_two_of, one_mul, mul_one, sub_neg_eq_add, ← two_mul]
    exact mul_ne_zero two_ne_zero I_ne_zero
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd, fun z => ?_⟩
  rw [conjS, OnePoint.map_smul, smul_smul]
  refine congrArg (· • conjS z) (Units.ext ?_)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [invM, Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two]

/-- The involution of the sphere is conjugate to `z ↦ z̄` if it fixes `∞`. -/
theorem sphere_fixed {σ : OnePoint ℂ → OnePoint ℂ} (h : ∀ z, σ (σ z) = z) (ha : IsAntiholS σ)
    (h0 : σ ∞ = ∞) : ∃ g : GL (Fin 2) ℂ, ∀ z, σ (g • z) = g • conjS z := by
  obtain ⟨f, hf⟩ := ha
  have h1 : ∀ z : ℂ, σ z ≠ ∞ := fun z hz => coe_ne_infty z (by rw [← h z, hz, h0])
  have h2 : ∀ z, f (f z) = z := fun z => OnePoint.coe_injective (by
    rw [← (hf _ (h1 _)).1, ← (hf _ (h1 _)).1, h])
  obtain ⟨a, b, ha0, hab⟩ := lemme_plane h2 fun z => (hf z (h1 z)).2
  refine ⟨affM a b ha0, fun z => ?_⟩
  induction z using OnePoint.rec with
  | infty => rw [conjS_infty, affM_smul_infty, h0]
  | coe z => rw [conjS_coe, affM_smul_coe, affM_smul_coe, (hf _ (h1 _)).1, hab]

/-- If `σ ∞ = q` is finite, then `σ (q + t) = q + r/t̄` with `r` real, `r ≠ 0`. -/
theorem sphere_formula {σ : OnePoint ℂ → OnePoint ℂ} (hc : Continuous σ) (h : ∀ z, σ (σ z) = z)
    (ha : IsAntiholS σ) {q : ℂ} (h0 : σ ∞ = q) :
    ∃ r : ℝ, r ≠ 0 ∧ ∀ t : ℂ, t ≠ 0 → σ ((q + t : ℂ) : OnePoint ℂ) = ((q + r / conj t : ℂ)) := by
  obtain ⟨f, hf⟩ := ha
  have hq : σ q = ∞ := by rw [← h0, h]
  have h1 : ∀ z : ℂ, z ≠ q → σ z ≠ ∞ := fun z hz hz' =>
    hz (OnePoint.coe_injective (by rw [← h z, hz', h0]))
  have h2 : ∀ z : ℂ, z ≠ q → f z ≠ q := fun z hz hz' =>
    coe_ne_infty z (by rw [← h z, (hf z (h1 z hz)).1, hz', hq])
  have h3 : ∀ z : ℂ, z ≠ q → f (f z) = z := fun z hz => OnePoint.coe_injective (by
    rw [← (hf _ (h1 _ (h2 z hz))).1, ← (hf _ (h1 z hz)).1, h])
  set F : ℂ → ℂ := Function.update (fun z => (conj (f z) - conj q)⁻¹) q 0 with hF
  set G : ℂ → ℂ := Function.update (fun w => f (q + conj w⁻¹)) 0 q with hG
  have hF1 : ∀ z, z ≠ q → F z = (conj (f z) - conj q)⁻¹ := fun z hz => Function.update_of_ne hz _ _
  have hF0 : F q = 0 := Function.update_self _ _ _
  have hG1 : ∀ w, w ≠ 0 → G w = f (q + conj w⁻¹) := fun z hz => Function.update_of_ne hz _ _
  have hG0 : G 0 = q := Function.update_self _ _ _
  have h4 : ∀ w : ℂ, w ≠ 0 → q + conj w⁻¹ ≠ q := fun w hw => by
    rw [Ne, add_eq_left, map_eq_zero, inv_eq_zero]; exact hw
  have h5 : ∀ z, z ≠ q → conj (f z) - conj q ≠ 0 := fun z hz => by
    rw [← map_sub, Ne, map_eq_zero, sub_eq_zero]; exact h2 z hz
  have dF : Differentiable ℂ F := by
    refine differentiableOn_univ.1
      ((differentiableOn_compl_singleton_and_continuousAt_iff (c := q) univ_mem).1 ⟨?_, ?_⟩)
    · intro z hz
      have hz' : z ≠ q := hz.2
      refine (((((hf z (h1 z hz')).2.sub_const (conj q)).inv
        (h5 z hz')).congr_of_eventuallyEq ?_)).differentiableWithinAt
      filter_upwards [isOpen_ne.mem_nhds hz'] with w hw
      exact hF1 w hw
    · refine continuousAt_update_same.2 (tendsto_inv₀_cobounded.comp ?_)
      have h6 : Tendsto (fun z : ℂ => σ z) (𝓝[≠] q) (𝓝 ∞) := by
        rw [← hq]
        exact (hc.comp continuous_coe).continuousAt.mono_left nhdsWithin_le_nhds
      have h7 : Tendsto f (𝓝[≠] q) (cobounded ℂ) := by
        rw [cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact, ← comap_coe_nhds_infty,
          tendsto_comap_iff]
        refine h6.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact (hf w (h1 w hw)).1
      rw [← tendsto_norm_atTop_iff_cobounded] at h7 ⊢
      refine tendsto_atTop_mono (fun z => ?_) (tendsto_atTop_add_const_right _ (-‖q‖) h7)
      rw [← map_sub, norm_conj]
      linarith [norm_sub_norm_le (f z) q]
  have dG : Differentiable ℂ G := by
    refine differentiableOn_univ.1
      ((differentiableOn_compl_singleton_and_continuousAt_iff (c := (0 : ℂ)) univ_mem).1 ⟨?_, ?_⟩)
    · intro w hw
      have hw' : w ≠ 0 := hw.2
      have h6 := ((hf _ (h1 _ (h4 w hw'))).2).conj_conj
      rw [map_add, conj_conj] at h6
      have h7 := h6.comp w ((differentiableAt_const (conj q)).add (differentiableAt_inv hw'))
      refine (h7.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [isOpen_ne.mem_nhds hw'] with v hv
      rw [hG1 v hv]
      simp
    · refine continuousAt_update_same.2 ?_
      have h6 : Tendsto (fun w : ℂ => ((q + conj w⁻¹ : ℂ) : OnePoint ℂ)) (𝓝[≠] 0) (𝓝 ∞) := by
        refine tendsto_coe_infty.comp ?_
        rw [coclosedCompact_eq_cocompact, ← cobounded_eq_cocompact,
          ← tendsto_norm_atTop_iff_cobounded]
        have h7 := tendsto_norm_atTop_iff_cobounded.2 (tendsto_inv₀_nhdsNE_zero (α := ℂ))
        refine tendsto_atTop_mono (fun w => ?_) (tendsto_atTop_add_const_right _ (-‖q‖) h7)
        have h8 := norm_sub_le (q + conj w⁻¹) q
        rw [add_sub_cancel_left, norm_conj] at h8
        linarith
      have h7 := (hc.tendsto ∞).comp h6
      rw [h0] at h7
      refine (isOpenEmbedding_coe.isEmbedding.tendsto_nhds_iff).2 (h7.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact (hf _ (h1 _ (h4 w hw))).1
  have hGF : ∀ z, G (F z) = z := fun z => by
    rcases eq_or_ne z q with rfl | hz
    · rw [hF0, hG0]
    · rw [hG1 _ (by rw [hF1 z hz]; exact inv_ne_zero (h5 z hz)), hF1 z hz, inv_inv, map_sub,
        conj_conj, conj_conj, add_sub_cancel, h3 z hz]
  have hFG : ∀ w, F (G w) = w := fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · rw [hG0, hF0]
    · rw [hG1 w hw, hF1 _ (h2 _ (h4 w hw)), h3 _ (h4 w hw), map_add, conj_conj,
        add_sub_cancel_left, inv_inv]
  obtain ⟨a, b, ha0, hab⟩ := affine_of_entire dF dG hGF hFG
  have h6 : ∀ t : ℂ, t ≠ 0 → f (q + t) = q + (conj a)⁻¹ / conj t := fun t ht => by
    have h7 : q + t ≠ q := by rwa [Ne, add_eq_left]
    have h8 : conj (f (q + t)) - conj q = (a * t)⁻¹ := by
      rw [← inv_inv (conj (f (q + t)) - conj q), ← hF1 _ h7, hab]
      have h9 := hab q
      rw [hF0] at h9
      congr 1
      linear_combination -h9
    have h9 := congrArg conj h8
    rw [map_sub, conj_conj, conj_conj, map_inv₀, map_mul, mul_inv] at h9
    rw [div_eq_mul_inv, ← h9, add_sub_cancel]
  have hca : conj a ≠ 0 := (map_ne_zero _).2 ha0
  have h7 : conj a = a := by
    have h8 := h3 (q + 1) (by rw [Ne, add_eq_left]; exact one_ne_zero)
    rw [h6 1 one_ne_zero, map_one, div_one, h6 _ (inv_ne_zero hca), map_inv₀, conj_conj,
      add_right_inj, div_inv_eq_mul, inv_mul_eq_one₀ hca] at h8
    exact h8
  have h8 := conj_eq_iff_re.1 h7
  refine ⟨a.re⁻¹, inv_ne_zero fun h => ha0 (by rw [← h8, h, ofReal_zero]), fun t ht => ?_⟩
  rw [(hf _ (h1 _ (by rwa [Ne, add_eq_left]))).1, h6 t ht, ofReal_inv, h8, h7]

/-- The antiholomorphic involutions of the Riemann sphere are, up to conjugation by a homography,
`z ↦ z̄` and `z ↦ -1/z̄`. (Ours; page 438 has the topological classification in every genus.) -/
theorem anti_involutions_sphere {σ : OnePoint ℂ → OnePoint ℂ} (hc : Continuous σ)
    (h : ∀ z, σ (σ z) = z) (ha : IsAntiholS σ) :
    ∃ g : GL (Fin 2) ℂ, (∀ z, σ (g • z) = g • conjS z) ∨ ∀ z, σ (g • z) = g • antipode z := by
  cases h0 : σ ∞ using OnePoint.rec with
  | infty => exact (sphere_fixed h ha h0).imp fun g hg => Or.inl hg
  | coe q =>
    obtain ⟨r, hr, hσ⟩ := sphere_formula hc h ha h0
    have key : ∀ (ε s : ℝ) (hε : (ε : ℂ) ≠ 0) (hs : (s : ℂ) ≠ 0), s * s * ε = r → ∀ z,
        σ (affM s q hs • z) = affM s q hs • (invM ε hε • conjS z) := by
      intro ε s hε hs hr z
      induction z using OnePoint.rec with
      | infty => rw [affM_smul_infty, conjS_infty, invM_smul_infty, affM_smul_coe, h0, mul_zero,
          zero_add]
      | coe z =>
        rcases eq_or_ne z 0 with rfl | hz
        · rw [affM_smul_coe, conjS_coe, map_zero, invM_smul_zero, affM_smul_infty, mul_zero,
            zero_add, ← h0, h]
        · have hz' : conj z ≠ 0 := (map_ne_zero _).2 hz
          rw [affM_smul_coe, conjS_coe, invM_smul_coe _ _ hz', affM_smul_coe, add_comm,
            hσ _ (mul_ne_zero hs hz), ← hr, add_comm, map_mul, conj_ofReal]
          congr 2
          push_cast
          field_simp
    have hs : ((√|r| : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (abs_pos.2 hr)).ne'
    have hs2 : √|r| * √|r| = |r| := Real.mul_self_sqrt (abs_nonneg r)
    rcases lt_or_gt_of_ne hr with h1 | h1
    · refine ⟨affM _ q hs, Or.inr fun z => ?_⟩
      rw [key (-1) _ (by simp) hs (by rw [hs2, abs_of_neg h1]; ring)]
      refine congrArg (affM _ q hs • ·) (congrArg (· • conjS z) (Units.ext ?_))
      ext i j
      fin_cases i <;> fin_cases j <;> simp [invM, Matrix.GeneralLinearGroup.mkOfDetNeZero]
    · obtain ⟨C, hC⟩ := exists_cayley
      refine ⟨affM _ q hs * C, Or.inl fun z => ?_⟩
      rw [mul_smul, key 1 _ (by simp) hs (by rw [hs2, abs_of_pos h1, mul_one]), mul_smul, ← hC]
      refine congrArg (affM _ q hs • ·) (congrArg (· • conjS (C • z)) (Units.ext ?_))
      ext i j
      fin_cases i <;> fin_cases j <;> simp [invM, Matrix.GeneralLinearGroup.mkOfDetNeZero]

/-- The two classes are distinct: no bijection of the sphere conjugates `z ↦ z̄`, which has fixed
points, and `z ↦ -1/z̄`, which has none. -/
theorem not_conjugate (φ : OnePoint ℂ ≃ OnePoint ℂ) : ¬ ∀ z, φ (conjS z) = antipode (φ z) :=
  fun h => antipode_ne (φ ∞) (by rw [← h, conjS_infty])

end Grothendieck.Folder140_2AntiInvolutions
