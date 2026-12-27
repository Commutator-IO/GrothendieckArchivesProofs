/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.AlgebraicGeometry.Folder62Modular
public import Grothendieck.AlgebraicGeometry.Folder62PeriodGroup
import Grothendieck.Attr

/-!
# The holomorphic maps between complex tori `ℂ/𝔓`

The complex torus `ℂ/𝔓` is `Folder62PeriodGroup.Torus L`, where `L` is a basis of `𝔓`. These
statements are ours; `Folder140_2Teichmuller` uses them for the type `(1, 1)` of folder 140-2.

* `contMDiff_proj`: the projection `ℂ → ℂ/𝔓` is holomorphic.
* `exists_affine`, `affine_unique`: a holomorphic map `ℂ/𝔓 → ℂ/𝔓'` is of the form `z ↦ az + b` with
  `a𝔓 ⊆ 𝔓'`; `a` and the class of `b` are unique.
* `diffeo_affine`, `nonempty_diffeo_iff`: the isomorphisms are the `z ↦ az + b` with `a ≠ 0` and
  `a𝔓 = 𝔓'`; so `ℂ/𝔓` and `ℂ/𝔓'` are isomorphic if and only if `𝔓` and `𝔓'` are homothetic.

The lift `F : ℂ → ℂ` of a holomorphic map is entire, `F(z + p) - F(z)` is constant for `p ∈ 𝔓`, so
that `F'` is entire and elliptic, hence constant (`Folder62Classical.p60_theorem_I`).
-/

@[expose] public section

namespace Grothendieck.Folder140_2Tori

open Complex PeriodPair Filter Folder62Classical Folder62Jacobi Folder62Inversion Folder62Modular
  Folder62PeriodGroup
open scoped Topology Manifold ContDiff MatrixGroups

variable {L L' L'' : PeriodPair}

/-! ### The projection `ℂ → ℂ/𝔓` -/

theorem proj_add (z w : ℂ) : proj L (z + w) = proj L z + proj L w := rfl

theorem proj_zero : proj L 0 = 0 := rfl

theorem proj_eq_zero_iff {z : ℂ} : proj L z = 0 ↔ z ∈ L.lattice := by
  rw [← proj_zero, proj_eq_iff, sub_zero]

theorem proj_add_period {z x : ℂ} (hx : x ∈ L.lattice) : proj L (z + x) = proj L z :=
  proj_eq_iff.2 (by simpa using hx)

theorem isCoveringMap_proj (L : PeriodPair) : IsCoveringMap (proj L) :=
  (AddSubgroup.isAddQuotientCoveringMap_of_comm L.lattice.toAddSubgroup
    ⟨inferInstanceAs (DiscreteTopology L.lattice)⟩).isCoveringMap

theorem continuous_proj (L : PeriodPair) : Continuous (proj L) := (isCoveringMap_proj L).continuous

theorem proj_chartAt {x y : Torus L} (hy : y ∈ (chartAt ℂ x).source) :
    proj L (chartAt ℂ x y) = y := by
  rw [← chart_symm (chart_mem_atlas ℂ x)]
  exact (chartAt ℂ x).left_inv hy

/-- The projection is holomorphic. -/
theorem contMDiff_proj (L : PeriodPair) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (proj L) := by
  intro z
  let e := chartAt ℂ (proj L z)
  have he : proj L (e (proj L z)) = proj L z := proj_chartAt (mem_chart_source ℂ _)
  let x := e (proj L z) - z
  have hx : x ∈ L.lattice := proj_eq_iff.1 he
  have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω e.symm (z + x) := by
    refine (contMDiffOn_chart_symm (x := proj L z)).contMDiffAt (e.open_target.mem_nhds ?_)
    rw [add_sub_cancel]
    exact mem_chart_target ℂ _
  have h2 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (fun w : ℂ => w + x) z :=
    (contDiff_id.add contDiff_const).contMDiff.contMDiffAt
  have h3 := h1.comp z h2
  have h4 : (e.symm ∘ fun w : ℂ => w + x) = proj L := by
    rw [chart_symm (chart_mem_atlas ℂ _)]
    exact funext fun w => proj_add_period hx
  rwa [h4] at h3

/-- A map from `ℂ/𝔓` is holomorphic as soon as it is after composition with the projection. -/
theorem contMDiff_of_comp_proj {f : Torus L → Torus L'}
    (h : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (f ∘ proj L)) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f := by
  intro x
  have h1 : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (chartAt ℂ x) x :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source ℂ x)
  refine ((h _).comp x h1).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
  exact congrArg f (proj_chartAt hy).symm

/-! ### The maps `z ↦ az + b` -/

/-- A holomorphic map `ℂ/𝔓 → ℂ/𝔓'` is of the form `z ↦ az + b`, where `a𝔓 ⊆ 𝔓'`. -/
theorem exists_affine {f : Torus L → Torus L'} (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) 1 f) :
    ∃ a b : ℂ, (∀ z, f (proj L z) = proj L' (a * z + b)) ∧ ∀ x ∈ L.lattice, a * x ∈ L'.lattice := by
  obtain ⟨b, hb⟩ := proj_surjective (L := L') (f (proj L 0))
  obtain ⟨F, ⟨-, hF⟩, -⟩ := (isCoveringMap_proj L').existsUnique_continuousMap_lifts
    ⟨f ∘ proj L, hf.continuous.comp (continuous_proj L)⟩ 0 b hb
  replace hF : ∀ z, proj L' (F z) = f (proj L z) := congrFun hF
  have hdisc : ∀ {G : ℂ → ℂ}, Continuous G → (∀ z, G z ∈ L'.lattice) → ∀ z w, G z = G w := by
    intro G hG hL z w
    have h1 : Continuous fun z => (⟨G z, hL z⟩ : L'.lattice) := hG.subtype_mk hL
    exact congrArg Subtype.val (h1.isConst_of_preconnectedSpace z w)
  have hdiff : Differentiable ℂ F := by
    intro z
    let e := chartAt ℂ (f (proj L z))
    have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (e ∘ f ∘ proj L) z :=
      ((contMDiffAt_of_mem_maximalAtlas (n := 1) (IsManifold.chart_mem_maximalAtlas _)
        (mem_chart_source ℂ _)).comp z ((hf _).comp z
          ((contMDiff_proj L).of_le (by simp) z))).mdifferentiableAt one_ne_zero
    have h2 : DifferentiableAt ℂ (e ∘ f ∘ proj L) z := h1.differentiableAt
    have hs : ∀ᶠ w in 𝓝 z, f (proj L w) ∈ e.source :=
      (hf.continuous.comp (continuous_proj L)).continuousAt.eventually_mem
        (e.open_source.mem_nhds (mem_chart_source ℂ _))
    have h3 : ∀ᶠ w in 𝓝 z, F w - e (f (proj L w)) ∈ L'.lattice := by
      filter_upwards [hs] with w hw
      rw [← proj_eq_iff, hF, proj_chartAt hw]
    have h4 : ContinuousAt (fun w => F w - e (f (proj L w))) z :=
      F.continuous.continuousAt.sub h2.continuousAt
    have h5 : ∀ᶠ w in 𝓝 z, F w - e (f (proj L w)) = F z - e (f (proj L z)) := by
      have := h4.eventually_mem (L'.compl_lattice_sdiff_singleton_mem_nhds
        (F z - e (f (proj L z))))
      filter_upwards [this, h3] with w h5 h6
      by_contra h7
      exact h5 ⟨h6, h7⟩
    refine (h2.add_const (F z - e (f (proj L z)))).congr_of_eventuallyEq ?_
    filter_upwards [h5] with w hw
    exact (sub_eq_iff_eq_add'.1 hw).trans rfl
  have hper : ∀ x ∈ L.lattice, ∃ c ∈ L'.lattice, ∀ z, F (z + x) = F z + c := by
    intro x hx
    have h1 : ∀ z, F (z + x) - F z ∈ L'.lattice := fun z => by
      rw [← proj_eq_iff, hF, hF, proj_add_period hx]
    refine ⟨F (0 + x) - F 0, h1 0, fun z => ?_⟩
    have := hdisc (G := fun z => F (z + x) - F z) (by fun_prop) h1 z 0
    rw [← this, add_sub_cancel]
  have hderiv : ∀ x ∈ L.lattice, (deriv F).Periodic x := by
    intro x hx z
    obtain ⟨c, -, hc⟩ := hper x hx
    rw [← deriv_comp_add_const, funext hc, deriv_add_const]
  have ha' := p60_theorem_I L _ hdiff.deriv (hderiv _ L.ω₁_mem_lattice)
    (hderiv _ L.ω₂_mem_lattice)
  obtain ⟨a, ha⟩ : ∃ a, ∀ z, deriv F z = a := ⟨_, fun z => ha' z 0⟩
  have hF' : ∀ z, F z = a * z + F 0 := by
    intro z
    have hd : Differentiable ℂ fun z => F z - a * z := hdiff.sub (by fun_prop)
    have := is_const_of_deriv_eq_zero hd (fun w => by
      rw [deriv_fun_sub (hdiff w) (by fun_prop), ha, deriv_const_mul_field]; simp) z 0
    linear_combination this
  refine ⟨a, F 0, fun z => by rw [← hF', hF], fun x hx => ?_⟩
  obtain ⟨c, hc, h⟩ := hper x hx
  have := h 0
  rw [hF' (0 + x), hF' 0] at this
  rwa [show a * x = c by linear_combination this]

/-- `a` and the class of `b` are determined by the map `z ↦ az + b` of `ℂ/𝔓` in `ℂ/𝔓'`. -/
theorem affine_unique {a b a' b' : ℂ}
    (h : ∀ z, proj L' (a * z + b) = proj L' (a' * z + b')) : a = a' ∧ proj L' b = proj L' b' := by
  refine ⟨?_, by simpa using h 0⟩
  by_contra hne
  have h1 : ∀ z, z ∈ L'.lattice := fun z => by
    have := proj_eq_iff.1 (h ((z - (b - b')) / (a - a')))
    rwa [show a * ((z - (b - b')) / (a - a')) + b - (a' * ((z - (b - b')) / (a - a')) + b') = z by
      field_simp [sub_ne_zero.2 hne]; ring] at this
  exact L'.ω₁_div_two_notMem_lattice (h1 _)

/-- The map `ℂ/𝔓 → ℂ/𝔓'` deduced from `z ↦ az`, if `a𝔓 ⊆ 𝔓'`. -/
def mulMap (a : ℂ) (h : ∀ x ∈ L.lattice, a * x ∈ L'.lattice) : Torus L →+ Torus L' :=
  QuotientAddGroup.map _ _ (AddMonoidHom.mulLeft a) h

theorem mulMap_proj (a : ℂ) (h : ∀ x ∈ L.lattice, a * x ∈ L'.lattice) (z : ℂ) :
    mulMap a h (proj L z) = proj L' (a * z) := rfl

theorem contMDiff_mulMap (a : ℂ) (h : ∀ x ∈ L.lattice, a * x ∈ L'.lattice) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (mulMap (L := L) (L' := L') a h) :=
  contMDiff_of_comp_proj
    ((contMDiff_proj L').comp (contDiff_const.mul contDiff_id).contMDiff)

/-- The isomorphism `ℂ/𝔓 ≃ ℂ/𝔓'` deduced from `z ↦ az`, if `a𝔓 = 𝔓'`. -/
noncomputable def mulDiffeo {a : ℂ} (ha : a ≠ 0) (h : IsScaled a L L') :
    Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (Torus L) (Torus L') ω where
  toFun := mulMap a fun x hx => (h x).2 hx
  invFun := mulMap a⁻¹ fun x hx => (h _).1 (by rwa [mul_inv_cancel_left₀ ha])
  left_inv := by
    intro x
    obtain ⟨z, rfl⟩ := proj_surjective x
    rw [mulMap_proj, mulMap_proj, inv_mul_cancel_left₀ ha]
  right_inv := by
    intro x
    obtain ⟨z, rfl⟩ := proj_surjective x
    rw [mulMap_proj, mulMap_proj, mul_inv_cancel_left₀ ha]
  contMDiff_toFun := contMDiff_mulMap a fun x hx => (h x).2 hx
  contMDiff_invFun := contMDiff_mulMap a⁻¹ fun x hx =>
    (h _).1 (by rwa [mul_inv_cancel_left₀ ha])

theorem mulDiffeo_proj {a : ℂ} (ha : a ≠ 0) (h : IsScaled a L L') (z : ℂ) :
    mulDiffeo ha h (proj L z) = proj L' (a * z) := rfl

/-- An isomorphism `ℂ/𝔓 ≃ ℂ/𝔓'` is of the form `z ↦ az + b`, where `a ≠ 0` and `a𝔓 = 𝔓'`. -/
theorem diffeo_affine (f : Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (Torus L) (Torus L') ω) :
    ∃ a b : ℂ, a ≠ 0 ∧ IsScaled a L L' ∧ ∀ z, f (proj L z) = proj L' (a * z + b) := by
  obtain ⟨a, b, h1, h2⟩ := exists_affine (f.contMDiff_toFun.of_le (by simp))
  obtain ⟨a', b', h3, h4⟩ := exists_affine (f.contMDiff_invFun.of_le (by simp))
  have h : a' * a = 1 := by
    refine (affine_unique (L' := L) (b := a' * b + b') (b' := 0) fun z => ?_).1
    have h5 : f.symm (f (proj L z)) = proj L z := f.symm_apply_apply _
    have h6 : f (proj L z) = proj L' (a * z + b) := h1 z
    have h7 : f.symm (proj L' (a * z + b)) = proj L (a' * (a * z + b) + b') := h3 _
    rw [h6, h7] at h5
    rw [show a' * a * z + (a' * b + b') = a' * (a * z + b) + b' by ring, h5]
    simp
  refine ⟨a, b, right_ne_zero_of_mul_eq_one h, fun x => ⟨fun hx => ?_, h2 x⟩, h1⟩
  have := h4 _ hx
  rwa [← mul_assoc, h, one_mul] at this

/-- Two complex tori `ℂ/𝔓`, `ℂ/𝔓'` are isomorphic if and only if `𝔓`, `𝔓'` are homothetic. -/
theorem nonempty_diffeo_iff : Nonempty (Diffeomorph 𝓘(ℂ) 𝓘(ℂ) (Torus L) (Torus L') ω) ↔
    ∃ a : ℂ, a ≠ 0 ∧ IsScaled a L L' := by
  refine ⟨fun ⟨f⟩ => ?_, fun ⟨a, ha, h⟩ => ⟨mulDiffeo ha h⟩⟩
  obtain ⟨a, b, ha, h, -⟩ := diffeo_affine f
  exact ⟨a, ha, h⟩

end Grothendieck.Folder140_2Tori
