/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib
public import Grothendieck.AlgebraicGeometry.Folder62Classical
public import Grothendieck.AlgebraicGeometry.Folder62Elliptic
public import Grothendieck.AlgebraicGeometry.Folder62Rational
import Grothendieck.Attr

/-!
# Folder 62, page 74: the group of the periods, and the functions on `ℂ/𝔓`

« 1) généralités ». Meromorphic functions are considered off isolated points
(`Folder62Rational.EqOff`), so a period of `f` is a `p` with `f(z + p) = f(z)` off isolated points.

## Main results

* `p74_period_group`: if `f` is meromorphic, not constant, with two periods independent over `ℝ`,
  the group `𝔓` of its periods is closed, discrete, of rank `2`, and has a basis over `ℤ`, which
  is a basis of `ℂ` over `ℝ`. `discreteTopology_periodGroup`: it is discrete for every non constant
  meromorphic `f`.
* `p74_elliptic`: a function with the periods of `L` is, off isolated points, an elliptic function
  in the sense of `Folder62Classical.IsEllipticFn`.
* `p74_period_group_wp`: every lattice is the group of the periods of some function, `℘`.
* `p74_basis_change`: a basis of `𝔓` is defined up to an integral substitution of determinant `±1`.
* `Torus L`: the quotient `ℂ/𝔓`, a complex analytic manifold (`isManifold_torus`), homeomorphic to a
  product of two circles (`p74_torus`).
* `p74_field`: the field `E` of elliptic functions is the field of the meromorphic functions on
  `ℂ/𝔓`.

The meromorphic functions on `ℂ/𝔓` are defined here through the charts (`IsMeromorphicTorus`):
Mathlib has no meromorphic functions on a Riemann surface. That `E` is of finite degree over `ℂ(f)`
is `Folder62Rational.p74_finite`.

## References

* A. Grothendieck, folder 62, p. 74; transcription `transcripts/62/batch-04.fr.tex`; modernised
  reading `transcripts/62/62.modern.tex`
-/

@[expose] public section

namespace Grothendieck.Folder62PeriodGroup

open Complex PeriodPair Filter Folder62Classical Folder62Elliptic Folder62Rational
open scoped Real Topology Manifold ContDiff

variable {L : PeriodPair}

/-! ### The group of the periods -/

theorem tendsto_add_nhdsNE (z p : ℂ) : Tendsto (fun w => w + p) (𝓝[≠] z) (𝓝[≠] (z + p)) := by
  have h : ContinuousAt (fun w => w + p) z := by fun_prop
  refine tendsto_nhdsWithin_iff.2 ⟨h.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw h
  exact hw (add_right_cancel (b := p) h)

theorem eqOff_shift {f g : ℂ → ℂ} (h : EqOff f g) (p : ℂ) :
    EqOff (fun z => f (z + p)) fun z => g (z + p) :=
  fun z => (tendsto_add_nhdsNE z p).eventually (h (z + p))

/-- The group of the periods of a function `f`, taken off isolated points. -/
def periodGroup (f : ℂ → ℂ) : AddSubgroup ℂ where
  carrier := {p | EqOff (fun z => f (z + p)) f}
  zero_mem' := fun z => .of_forall fun w => congrArg f (add_zero w)
  add_mem' {p q} hp hq := by
    have h := (eqOff_shift hq p).trans hp
    simpa only [add_assoc, Set.mem_ofPred_eq] using h
  neg_mem' {p} hp := by
    have h := (eqOff_shift hp (-p)).symm
    simpa only [neg_add_cancel_right, Set.mem_ofPred_eq] using h

theorem mem_periodGroup {f : ℂ → ℂ} {p : ℂ} : p ∈ periodGroup f ↔ EqOff (fun z => f (z + p)) f :=
  Iff.rfl

theorem periodic_mem {f : ℂ → ℂ} {p : ℂ} (h : f.Periodic p) : p ∈ periodGroup f :=
  fun _ => .of_forall h

/-- A non constant meromorphic function has no small period but `0`. -/
theorem eventually_notMem_periodGroup {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ C, EqOff f fun _ => C) : ∀ᶠ p in 𝓝[≠] (0 : ℂ), p ∉ periodGroup f := by
  obtain ⟨z₀, hz₀⟩ := (hf 0).eventually_analyticAt.exists
  have hg : AnalyticAt ℂ (fun z => f z - f z₀) z₀ := hz₀.sub analyticAt_const
  have ht : Tendsto (fun p : ℂ => p + z₀) (𝓝[≠] 0) (𝓝[≠] z₀) := by
    simpa only [zero_add] using tendsto_add_nhdsNE 0 z₀
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with h | h
  · refine absurd ⟨f z₀, ?_⟩ hne
    have hm : Meromorphic fun z => f z - f z₀ := fun z => (hf z).sub (MeromorphicAt.const _ z)
    have h0 : EqOff (fun z => f z - f z₀) 0 := by
      by_contra h0
      exact order_ne_top hm h0 z₀
        (meromorphicOrderAt_eq_top_iff.2 (h.filter_mono nhdsWithin_le_nhds))
    exact fun z => (h0 z).mono fun w hw => sub_eq_zero.1 hw
  · filter_upwards [ht.eventually h,
      ht.eventually (hz₀.eventually_analyticAt.filter_mono nhdsWithin_le_nhds)] with p h1 h2 hp
    refine h1 (sub_eq_zero.2 ?_)
    have h3 : ContinuousAt (fun z => f (z + p)) z₀ := by
      have h4 : ContinuousAt f (z₀ + p) := by rw [add_comm]; exact h2.continuousAt
      exact ContinuousAt.comp (g := f) (f := fun z => z + p) h4 (by fun_prop)
    rw [add_comm]
    exact eq_of_eventuallyEq_nhdsNE h3 hz₀.continuousAt (hp z₀)

/-- The group of the periods of a non constant meromorphic function is discrete. -/
theorem discreteTopology_periodGroup {f : ℂ → ℂ} (hf : Meromorphic f)
    (hne : ¬ ∃ C, EqOff f fun _ => C) : DiscreteTopology (periodGroup f) := by
  obtain ⟨U, hU, h0, hsub⟩ := mem_nhdsWithin.1 (eventually_notMem_periodGroup hf hne)
  refine discreteTopology_of_isOpen_singleton_zero ?_
  have h : ({0} : Set (periodGroup f)) = Subtype.val ⁻¹' U := by
    ext p
    refine ⟨fun h => ?_, fun hp => ?_⟩
    · obtain rfl : p = 0 := h
      exact h0
    · by_contra hp0
      exact hsub ⟨hp, fun h => hp0 (Subtype.ext h)⟩ p.property
  rw [h]
  exact hU.preimage continuous_subtypeVal

/-- **Page 74**: if an elliptic function (meromorphic on `ℂ`, with two periods `a`, `b` independent
over `ℝ`) is not constant, the group `𝔓` of its periods, a closed subgroup of `ℂ = ℝ²`, is discrete
and of rank `2`; it has a basis over `ℤ` (the page's `2ω₁`, `2ω₂`), which is a `PeriodPair`:
independent over `ℝ`. -/
@[montpellier "62, 74"]
theorem p74_period_group {f : ℂ → ℂ} (hf : Meromorphic f) (hne : ¬ ∃ C, EqOff f fun _ => C)
    {a b : ℂ} (hab : LinearIndependent ℝ ![a, b]) (ha : a ∈ periodGroup f)
    (hb : b ∈ periodGroup f) :
    IsClosed (periodGroup f : Set ℂ) ∧ DiscreteTopology (periodGroup f) ∧
      Module.finrank ℤ (periodGroup f) = 2 ∧
      ∃ L : PeriodPair, L.lattice.toAddSubgroup = periodGroup f := by
  have hd := discreteTopology_periodGroup hf hne
  set Λ : Submodule ℤ ℂ := (periodGroup f).toIntSubmodule with hΛ
  have : DiscreteTopology Λ := hd
  have : IsZLattice ℝ Λ := ⟨by
    rw [eq_top_iff, ← (PeriodPair.mk a b hab).basis.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span ?_
    fin_cases i
    · rw [Fin.zero_eta, basis_zero]
      exact ha
    · rw [Fin.mk_one, basis_one]
      exact hb⟩
  have hr : Module.finrank ℤ Λ = 2 := by rw [ZLattice.rank ℝ Λ, Complex.finrank_real_complex]
  have : Module.Free ℤ Λ := ZLattice.module_free ℝ Λ
  have : Module.Finite ℤ Λ := ZLattice.module_finite ℝ Λ
  let e : Module.Basis (Fin 2) ℤ Λ := Module.finBasisOfFinrankEq ℤ Λ hr
  let e' : Module.Basis (Fin 2) ℝ ℂ := e.ofZLatticeBasis ℝ Λ
  have he : ⇑e' = ![e' 0, e' 1] := by
    funext i
    fin_cases i <;> rfl
  refine ⟨AddSubgroup.isClosed_of_discreteTopology, hd, hr,
    ⟨e' 0, e' 1, he ▸ e'.linearIndependent⟩, ?_⟩
  have h : Submodule.span ℤ {e' 0, e' 1} = Λ := by
    rw [← e.ofZLatticeBasis_span ℝ Λ]
    congr 1
    change _ = Set.range e'
    rw [he, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.insert_eq]
    rfl
  change (Submodule.span ℤ {e' 0, e' 1}).toAddSubgroup = _
  rw [h]
  rfl

/-- **Page 74**: a function with the periods `2ω₁`, `2ω₂` off isolated points is equal, off isolated
points, to a function with (1), `f(z + 2ω₁) = f(z + 2ω₂) = f(z)`, for every `z`. -/
@[montpellier "62, 74"]
theorem p74_elliptic {f : ℂ → ℂ} (hf : Meromorphic f)
    (hL : L.lattice.toAddSubgroup ≤ periodGroup f) : ∃ g, IsEllipticFn L g ∧ EqOff f g := by
  -- the value of `g` at `z` is the limit of `f` at `z`, if there is one
  let g : ℂ → ℂ := fun z => lim (map f (𝓝[≠] z))
  have hfg : EqOff f g := fun z => by
    filter_upwards [(hf z).eventually_analyticAt] with w hw
    exact (lim_eq (hw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).symm
  have hper : ∀ p ∈ L.lattice, g.Periodic p := by
    intro p hp z
    have h1 : map (fun w => w + p) (𝓝[≠] z) = 𝓝[≠] (z + p) := by
      have := (Homeomorph.addRight p).isOpenEmbedding.map_nhdsWithin_eq {z}ᶜ z
      rw [Set.image_compl_eq (Homeomorph.addRight p).bijective, Set.image_singleton] at this
      exact this
    change lim (map f (𝓝[≠] (z + p))) = lim (map f (𝓝[≠] z))
    rw [← h1, map_map]
    exact congrArg lim (map_congr (hL hp z))
  exact ⟨g, ⟨fun z => (hf z).congr (hfg z), hper _ L.ω₁_mem_lattice, hper _ L.ω₂_mem_lattice⟩, hfg⟩

/-- **Page 74**: every lattice `𝔓` of `ℂ` is the group of the periods of an elliptic function: that
of `℘` is exactly `𝔓`. -/
@[montpellier "62, 74"]
theorem p74_period_group_wp (L : PeriodPair) :
    periodGroup ℘[L] = L.lattice.toAddSubgroup := by
  refine le_antisymm (fun p hp => ?_) fun p hp =>
    periodic_mem (periodic_of_mem_lattice L (isElliptic_wp L).2.1 (isElliptic_wp L).2.2 hp)
  by_contra hpL
  have h1 := meromorphicOrderAt_congr (hp 0)
  have h2 := meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (f := ℘[L]) (x := 0) (c := p)
  rw [zero_add] at h2
  have h3 := (L.analyticOnNhd_weierstrassP p hpL).meromorphicOrderAt_nonneg
  rw [← h2] at h3
  have h4 : (0 : WithTop ℤ) ≤ -2 := by
    rw [← L.order_weierstrassP 0 (zero_mem _), ← h1]
    exact h3
  exact absurd h4 (by decide)

/-- **Page 74**: a basis of `𝔓` over `ℤ` is « définie à une substitution entière de déterminant `±1`
près ». -/
@[montpellier "62, 74"]
theorem p74_basis_change (L L' : PeriodPair) : L'.lattice = L.lattice ↔
    ∃ a b c d : ℤ, (a * d - b * c = 1 ∨ a * d - b * c = -1) ∧
      L'.ω₁ = a * L.ω₁ + b * L.ω₂ ∧ L'.ω₂ = c * L.ω₁ + d * L.ω₂ := by
  have key : ∀ (M : PeriodPair) {x y : ℤ}, (x : ℂ) * M.ω₁ + y * M.ω₂ = 0 → x = 0 ∧ y = 0 := by
    intro M x y h
    have h1 := LinearIndependent.pair_iff.1 M.indep x y (by simpa using h)
    exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
  constructor
  · intro h
    obtain ⟨a, b, h1⟩ := mem_lattice.1 (h ▸ L'.ω₁_mem_lattice)
    obtain ⟨c, d, h2⟩ := mem_lattice.1 (h ▸ L'.ω₂_mem_lattice)
    obtain ⟨a', b', h3⟩ := mem_lattice.1 (h.symm ▸ L.ω₁_mem_lattice)
    obtain ⟨c', d', h4⟩ := mem_lattice.1 (h.symm ▸ L.ω₂_mem_lattice)
    refine ⟨a, b, c, d, ?_, h1.symm, h2.symm⟩
    obtain ⟨e1, e2⟩ := key L (x := a' * a + b' * c - 1) (y := a' * b + b' * d) (by
      push_cast
      linear_combination h3 + a' * h1 + b' * h2)
    obtain ⟨e3, e4⟩ := key L (x := c' * a + d' * c) (y := c' * b + d' * d - 1) (by
      push_cast
      linear_combination h4 + c' * h1 + d' * h2)
    refine Int.isUnit_iff.1 (IsUnit.of_mul_eq_one (a' * d' - b' * c') ?_)
    linear_combination (c' * b + d' * d) * e1 + e4 - (c' * a + d' * c) * e2
  · rintro ⟨a, b, c, d, hdet, h1, h2⟩
    refine le_antisymm ?_ ?_
    · rw [PeriodPair.lattice, Submodule.span_le]
      rintro _ (rfl | rfl)
      · exact mem_lattice.2 ⟨a, b, h1.symm⟩
      · exact mem_lattice.2 ⟨c, d, h2.symm⟩
    · rw [PeriodPair.lattice, Submodule.span_le]
      obtain ⟨e, he⟩ : ∃ e : ℤ, e * (a * d - b * c) = 1 := by
        rcases hdet with h | h <;> rw [h]
        exacts [⟨1, rfl⟩, ⟨-1, rfl⟩]
      have he' : (e : ℂ) * (a * d - b * c) = 1 := by exact_mod_cast he
      rintro _ (rfl | rfl)
      · refine mem_lattice.2 ⟨e * d, -(e * b), ?_⟩
        rw [h1, h2]
        push_cast
        linear_combination L.ω₁ * he'
      · refine mem_lattice.2 ⟨-(e * c), e * a, ?_⟩
        rw [h1, h2]
        push_cast
        linear_combination L.ω₂ * he'

/-! ### The manifold `ℂ/𝔓` -/

/-- The quotient `ℂ/𝔓`. -/
abbrev Torus (L : PeriodPair) : Type := ℂ ⧸ L.lattice.toAddSubgroup

/-- The projection `ℂ → ℂ/𝔓`. -/
def proj (L : PeriodPair) (z : ℂ) : Torus L := QuotientAddGroup.mk z

theorem proj_eq_iff {z w : ℂ} : proj L z = proj L w ↔ z - w ∈ L.lattice := by
  rw [proj, proj, eq_comm, QuotientAddGroup.eq, neg_add_eq_sub]
  rfl

theorem proj_surjective : Function.Surjective (proj L) := QuotientAddGroup.mk_surjective

theorem isLocalHomeomorph_proj (L : PeriodPair) : IsLocalHomeomorph (proj L) :=
  (AddSubgroup.isAddQuotientCoveringMap_of_comm L.lattice.toAddSubgroup
    ⟨inferInstanceAs (DiscreteTopology L.lattice)⟩).isLocalHomeomorph

/-- The charts of `ℂ/𝔓` are the local inverses of the projection. -/
noncomputable instance (L : PeriodPair) : ChartedSpace ℂ (Torus L) :=
  (isLocalHomeomorph_proj L).chartedSpace proj_surjective

theorem chart_symm {e : OpenPartialHomeomorph (Torus L) ℂ} (he : e ∈ atlas ℂ (Torus L)) :
    ⇑e.symm = proj L := by
  obtain ⟨q, rfl⟩ := he
  funext z
  simp

/-- The complex structure: the changes of charts are locally translations by periods. -/
instance isManifold_torus (L : PeriodPair) : IsManifold 𝓘(ℂ) ω (Torus L) := by
  refine isManifold_of_contDiffOn 𝓘(ℂ) ω (Torus L) fun e e' he he' z hz => ?_
  have hz' : z ∈ (e.symm ≫ₕ e').source := by simpa using hz
  have hcont : ContinuousAt (fun w => e' (proj L w)) z := by
    have := (e.symm ≫ₕ e').continuousAt hz'
    rwa [OpenPartialHomeomorph.coe_trans, chart_symm he] at this
  have hmem : ∀ w ∈ (e.symm ≫ₕ e').source, e' (proj L w) - w ∈ L.lattice := by
    intro w hw
    rw [OpenPartialHomeomorph.trans_source] at hw
    have h1 : e.symm w ∈ e'.source := hw.2
    rw [chart_symm he] at h1
    have h2 := e'.left_inv h1
    rw [chart_symm he'] at h2
    exact proj_eq_iff.1 h2
  have hd : ContinuousAt (fun w => e' (proj L w) - w) z := hcont.sub continuousAt_id
  have h1 : ∀ᶠ w in 𝓝 z, e' (proj L w) = w + (e' (proj L z) - z) := by
    filter_upwards [(e.symm ≫ₕ e').open_source.mem_nhds hz',
      hd (L.compl_lattice_sdiff_singleton_mem_nhds (e' (proj L z) - z))] with w hw h
    by_contra hne
    refine h ⟨hmem w hw, fun h' => hne ?_⟩
    have h2 : e' (proj L w) - w = e' (proj L z) - z := h'
    linear_combination h2
  refine ContDiffAt.contDiffWithinAt ?_
  refine ContDiffAt.congr_of_eventuallyEq (f := fun w => w + (e' (proj L z) - z)) (by fun_prop) ?_
  filter_upwards [h1] with w hw
  simpa [chart_symm he] using hw

/-- **Page 74**: `ℂ/𝔓` « est topologiquement isomorphe au tore », the product of two circles. -/
@[montpellier "62, 74"]
theorem p74_torus (L : PeriodPair) : Nonempty (Torus L ≃ₜ UnitAddCircle × UnitAddCircle) := by
  let c : ℂ ≃ₜ ℝ × ℝ := L.basis.equivFunL.toHomeomorph.trans Homeomorph.finTwoArrow
  let φ : ℂ → UnitAddCircle × UnitAddCircle := Prod.map (↑) (↑) ∘ c
  have hc : ∀ z, z = (c z).1 * L.ω₁ + (c z).2 * L.ω₂ := by
    intro z
    have := L.basis.sum_repr z
    rw [Fin.sum_univ_two, basis_zero, basis_one, real_smul, real_smul] at this
    exact this.symm
  have hcont : Continuous φ :=
    ((AddCircle.continuous_mk' 1).prodMap (AddCircle.continuous_mk' 1)).comp c.continuous
  have hopen : IsOpenMap φ :=
    (QuotientAddGroup.isOpenMap_coe.prodMap QuotientAddGroup.isOpenMap_coe).comp c.isOpenMap
  have hsurj : Function.Surjective φ :=
    (QuotientAddGroup.mk_surjective.prodMap QuotientAddGroup.mk_surjective).comp c.surjective
  have hcoe : ∀ x y : ℝ, (x : UnitAddCircle) = y ↔ ∃ n : ℤ, x - y = n := by
    intro x y
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    simp only [zsmul_eq_mul, mul_one, eq_comm]
  have hker : ∀ z w, φ z = φ w ↔ proj L z = proj L w := by
    intro z w
    rw [proj_eq_iff, mem_lattice, Prod.ext_iff]
    refine (and_congr (hcoe _ _) (hcoe _ _)).trans ⟨?_, ?_⟩
    · rintro ⟨⟨m, hm⟩, n, hn⟩
      refine ⟨m, n, ?_⟩
      have hm' : ((c z).1 : ℂ) - (c w).1 = m := by exact_mod_cast congrArg ((↑) : ℝ → ℂ) hm
      have hn' : ((c z).2 : ℂ) - (c w).2 = n := by exact_mod_cast congrArg ((↑) : ℝ → ℂ) hn
      linear_combination -hm' * L.ω₁ - hn' * L.ω₂ - hc z + hc w
    · rintro ⟨m, n, h⟩
      have h1 := LinearIndependent.pair_iff.1 L.indep ((c z).1 - (c w).1 - m)
        ((c z).2 - (c w).2 - n) (by
          simp only [real_smul]
          push_cast
          linear_combination -h - hc z + hc w)
      exact ⟨⟨m, sub_eq_zero.1 h1.1⟩, n, sub_eq_zero.1 h1.2⟩
  let ψ : Torus L → UnitAddCircle × UnitAddCircle := fun x => φ (Quotient.out x)
  have hψ : ψ ∘ proj L = φ := funext fun z => (hker _ _).2 (Quotient.out_eq (proj L z))
  have hq : Topology.IsQuotientMap (proj L) := QuotientAddGroup.isQuotientMap_mk _
  have hbij : Function.Bijective ψ := by
    constructor
    · intro x y h
      obtain ⟨z, rfl⟩ := proj_surjective x
      obtain ⟨w, rfl⟩ := proj_surjective y
      exact (hker z w).1 ((congrFun hψ z).symm.trans (h.trans (congrFun hψ w)))
    · intro y
      obtain ⟨z, rfl⟩ := hsurj y
      exact ⟨proj L z, congrFun hψ z⟩
  refine ⟨(Equiv.ofBijective ψ hbij).toHomeomorphOfContinuousOpen ?_ fun U hU => ?_⟩
  · exact hq.continuous_iff.2 (hψ ▸ hcont)
  · have h1 : ψ '' U = φ '' (proj L ⁻¹' U) := by
      rw [← hψ, Set.image_comp, Set.image_preimage_eq _ proj_surjective]
    change IsOpen (ψ '' U)
    rw [h1]
    exact hopen _ (hU.preimage hq.continuous)

/-! ### Meromorphic functions on `ℂ/𝔓` -/

/-- `F` is meromorphic on the complex manifold `ℂ/𝔓`: it is so in every chart. -/
def IsMeromorphicTorus (F : Torus L → ℂ) : Prop :=
  ∀ e ∈ atlas ℂ (Torus L), ∀ y ∈ e.target, MeromorphicAt (F ∘ e.symm) y

/-- `F` is meromorphic on `ℂ/𝔓` if and only if `F(π(z))` is an elliptic function of `z`. -/
theorem isMeromorphicTorus_iff {F : Torus L → ℂ} :
    IsMeromorphicTorus F ↔ IsEllipticFn L (F ∘ proj L) := by
  have hper : ∀ p ∈ L.lattice, (F ∘ proj L).Periodic p := fun p hp z =>
    congrArg F (proj_eq_iff.2 (by simpa using hp))
  refine ⟨fun h => ⟨fun z => ?_, hper _ L.ω₁_mem_lattice, hper _ L.ω₂_mem_lattice⟩,
    fun h e he y _ => ?_⟩
  · set e := chartAt ℂ (proj L z)
    have he : e ∈ atlas ℂ (Torus L) := chart_mem_atlas ℂ _
    have hs : proj L z ∈ e.source := mem_chart_source ℂ _
    have h1 := h e he _ (e.map_source hs)
    rw [chart_symm he] at h1
    have h2 := e.left_inv hs
    rw [chart_symm he, proj_eq_iff] at h2
    have h3 : MeromorphicAt (F ∘ proj L) (z + (e (proj L z) - z)) := by
      rwa [add_sub_cancel]
    have h4 := h3.comp_analyticAt (g := fun w => w + (e (proj L z) - z)) (by fun_prop)
    rwa [show (F ∘ proj L) ∘ (fun w => w + (e (proj L z) - z)) = F ∘ proj L from
      funext (hper _ h2)] at h4
  · rw [chart_symm he]
    exact h.1 y

/-- The meromorphic functions on `ℂ/𝔓`, as an algebra of functions. -/
def torusAlgebra (L : PeriodPair) : Subalgebra ℂ (Torus L → ℂ) where
  carrier := {F | IsMeromorphicTorus F}
  mul_mem' hF hG := fun e he y hy => (hF e he y hy).mul (hG e he y hy)
  add_mem' hF hG := fun e he y hy => (hF e he y hy).add (hG e he y hy)
  algebraMap_mem' c := fun _ _ y _ => MeromorphicAt.const c y

/-- `F ↦ F ∘ π`. -/
def pullback (L : PeriodPair) : torusAlgebra L →ₐ[ℂ] ellipticAlgebra L where
  toFun F := ⟨(F : Torus L → ℂ) ∘ proj L, isMeromorphicTorus_iff.1 F.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem pullback_bijective : Function.Bijective (pullback L) := by
  constructor
  · intro F G h
    refine Subtype.ext (funext fun x => ?_)
    obtain ⟨z, rfl⟩ := proj_surjective x
    exact congrFun (congrArg Subtype.val h) z
  · rintro ⟨f, hf⟩
    have h : (fun x : Torus L => f (Quotient.out x)) ∘ proj L = f := funext fun z => by
      have h1 : proj L (Quotient.out (proj L z)) = proj L z := Quotient.out_eq (proj L z)
      have h2 := periodic_of_mem_lattice L hf.2.1 hf.2.2 (proj_eq_iff.1 h1) z
      rwa [add_sub_cancel] at h2
    exact ⟨⟨fun x => f (Quotient.out x), isMeromorphicTorus_iff.2 (h.symm ▸ hf)⟩,
      Subtype.ext h⟩

theorem tendsto_proj (z : ℂ) : Tendsto (proj L) (𝓝[≠] z) (𝓝[≠] (proj L z)) := by
  refine tendsto_nhdsWithin_iff.2
    ⟨((isLocalHomeomorph_proj L).continuous.tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩
  have h := (isLocalHomeomorph_proj L).injOn_localInverseAt_target (x := z)
  have hU := ((isLocalHomeomorph_proj L).localInverseAt z).open_target.mem_nhds
    (isLocalHomeomorph_proj L).self_mem_localInverseAt_target
  filter_upwards [nhdsWithin_le_nhds hU, self_mem_nhdsWithin] with w hw hwz h'
  exact hwz (h hw (mem_of_mem_nhds hU) h')

theorem eqOff_proj {F G : Torus L → ℂ} :
    EqOff (F ∘ proj L) (G ∘ proj L) ↔ ∀ x, F =ᶠ[𝓝[≠] x] G := by
  constructor
  · intro h x
    obtain ⟨z, rfl⟩ := proj_surjective x
    have h1 := eventually_nhdsWithin_iff.1 (h z)
    refine eventually_nhdsWithin_iff.2 ?_
    have h2 := image_mem_map (m := proj L) h1
    rw [(isLocalHomeomorph_proj L).map_nhds_eq z] at h2
    filter_upwards [h2]
    rintro _ ⟨w, hw, rfl⟩ hne
    exact hw fun h => hne (congrArg (proj L) h)
  · exact fun h z => (tendsto_proj z).eventually (h (proj L z))

/-- The meromorphic functions on `ℂ/𝔓` equal to `0` off isolated points. -/
def torusNull (L : PeriodPair) : Ideal (torusAlgebra L) :=
  (nullIdeal L).comap (pullback L).toRingHom

theorem mem_torusNull {F : torusAlgebra L} :
    F ∈ torusNull L ↔ ∀ x, (F : Torus L → ℂ) =ᶠ[𝓝[≠] x] 0 :=
  eqOff_proj (G := 0)

instance (L : PeriodPair) : (torusNull L).IsMaximal :=
  Ideal.comap_isMaximal_of_surjective (K := nullIdeal L) (pullback L).toRingHom
    (pullback_bijective (L := L)).2

/-- The field of the meromorphic functions on `ℂ/𝔓`: two of them are identified if they are equal
off isolated points (`mem_torusNull`). -/
def TorusField (L : PeriodPair) : Type := torusAlgebra L ⧸ torusNull L

noncomputable instance (L : PeriodPair) : Field (TorusField L) :=
  fast_instance% Ideal.Quotient.field (torusNull L)

noncomputable instance (L : PeriodPair) : Algebra ℂ (TorusField L) :=
  inferInstanceAs (Algebra ℂ (torusAlgebra L ⧸ torusNull L))

/-- The class of a meromorphic function on `ℂ/𝔓` in the field of these functions. -/
noncomputable def toTorusField (L : PeriodPair) : torusAlgebra L →ₐ[ℂ] TorusField L :=
  Ideal.Quotient.mkₐ ℂ (torusNull L)

/-- **Page 74**: the field `E` of the elliptic functions is identified with the field of the
meromorphic functions on the complex manifold `ℂ/𝔓`: `F ↦ F ∘ π`, `π : ℂ → ℂ/𝔓`, is an isomorphism
of the second on the first, over `ℂ`. -/
@[montpellier "62, 74"]
theorem p74_field (L : PeriodPair) : ∃ Φ : TorusField L ≃ₐ[ℂ] EllipticField L,
    ∀ F : torusAlgebra L, Φ (toTorusField L F) = toFieldHom L (pullback L F) := by
  let Φ : TorusField L →ₐ[ℂ] EllipticField L :=
    Ideal.Quotient.liftₐ (torusNull L) ((toFieldHom L).comp (pullback L)) fun F hF =>
      Ideal.Quotient.eq_zero_iff_mem.2 hF
  have hΦ : ∀ F, Φ (toTorusField L F) = toFieldHom L (pullback L F) := fun F => rfl
  have hsurj : Function.Surjective Φ := by
    intro x
    obtain ⟨f, hf, rfl⟩ := toField_surjective x
    obtain ⟨F, hF⟩ := pullback_bijective.2 ⟨f, hf⟩
    exact ⟨toTorusField L F, by rw [hΦ, hF]; rfl⟩
  exact ⟨AlgEquiv.ofBijective Φ ⟨Φ.toRingHom.injective, hsurj⟩, hΦ⟩

end Grothendieck.Folder62PeriodGroup
