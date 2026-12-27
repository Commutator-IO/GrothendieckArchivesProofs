/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Topology.Folder140_4GermSectors
import Grothendieck.Attr

/-!
# Folder 140-4, pages 252 to 255 and 260: the differentiable germs of arcs and their half-tangents

Let `x` be a point of a surface `X` with a differentiable structure near `x`. Page 252 considers the
germs of arcs which start at `x`, are differentiable, and have an injective tangent map at the
origin, (73). They form a full subcategory `Commdiff(X, x)` of the groupoid of the germs of arcs,
(76). Pages 254 and 255 define an equivalence of `Commdiff(X, x)` with the fundamental groupoid of
the circle of the half-lines of the tangent plane, (79), which sends an arc to its half-tangent;
page 260 obtains it from the equivalence `Θ` of (81).

Here the differentiable structure is that of a chart: `X` is a topological surface, and the arcs are
those which are differentiable in the chart `chartAt ℂ x`. The tangent plane is `ℂ`, and the circle
of the half-lines is the unit circle.

## Main results

* `HasHalfTangent`, `halfTangent_unique`: a germ of arc in `ℂ` which is differentiable, with the
  derivative `v ≠ 0` at the origin; `v` is determined by the germ;
* `exists_sectorLift`: (91), page 260: such a germ of arc factors through the germ of the sector of
  its half-tangent;
* `CommDiff`: (76), page 254;
* `halfTangentIso`: (92), page 260;
* `tangent`, `tangent_isEquivalence`, `tangent_obj`: the equivalence (79), page 254, and its value
  on the objects;
* `tangentTheta`: the compatibility of (79) with `Θ`, (80), page 255, and page 260.

Not formalised: the case of a surface with a differentiable structure of Mathlib, and its tangent
plane; the independence of the chart.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, folder 140-4 (*La Longue Marche à travers la théorie de Galois*), pp. 252–255,
  260, facsimile; `docs/review/folder-140-inventory.md`
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_4Germs

open CategoryTheory Topology Filter Set
open Folder140_4RealCovering (cov)
open Folder140_4Lifts (cov_surjective)
open Folder140_4Arcs

/-! ## The half-tangent -/

/-- (73), pages 252 and 253: the germ of arc `γ` in `ℂ`, which starts at `0`, is defined by a
differentiable map with the derivative `v ≠ 0` at the origin. Its half-tangent is the half-line of
`v`. -/
@[montpellier "140-4, 252", montpellier "140-4, 253"]
def HasHalfTangent (γ : GermArc ℂ 0) (v : ℂ) : Prop :=
  v ≠ 0 ∧ ∃ c : ArcMap ℂ 0, c.germ = γ ∧ DifferentiableOn ℝ c.φ (Icc 0 c.ε) ∧
    HasDerivWithinAt c.φ v (Icc 0 c.ε) 0

/-- The derivative at the origin is determined by the germ of arc. -/
lemma halfTangent_unique {γ : GermArc ℂ 0} {v v' : ℂ} (h : HasHalfTangent γ v)
    (h' : HasHalfTangent γ v') : v = v' := by
  obtain ⟨-, c, hc, -, h⟩ := h
  obtain ⟨-, c', hc', -, h'⟩ := h'
  obtain ⟨δ, hδ, e⟩ := (c.germ_eq_iff c').1 (hc.trans hc'.symm)
  let ε := min δ (min c.ε c'.ε)
  have hε : 0 < ε := lt_min hδ (lt_min c.ε_pos c'.ε_pos)
  have h1 : HasDerivWithinAt c.φ v (Icc 0 ε) 0 := h.mono
    (Icc_subset_Icc_right ((min_le_right _ _).trans (min_le_left _ _)))
  have h2 : HasDerivWithinAt c'.φ v' (Icc 0 ε) 0 := h'.mono
    (Icc_subset_Icc_right ((min_le_right _ _).trans (min_le_right _ _)))
  have h3 : HasDerivWithinAt c.φ v' (Icc 0 ε) 0 := h2.congr
    (fun t ht => e t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩) (e 0 ⟨le_rfl, hδ.le⟩)
  exact (uniqueDiffOn_Icc hε 0 ⟨le_rfl, hε.le⟩).eq_deriv _ h1 h3

lemma pt_val (r : ℝ) : (pt r).val = {cov r} := by
  change cov '' Icc r r = _
  rw [Icc_self, image_singleton]

/-- The directions of the points of an arc tend to that of its derivative at the origin. -/
lemma eventually_dir (c : ArcMap ℂ 0) {v : ℂ} (hv : v ≠ 0)
    (h : HasDerivWithinAt c.φ v (Icc 0 c.ε) 0) {N : Set Circle} (hN : N ∈ 𝓝 (dir ⟨v, hv⟩)) :
    {t | ∃ h : t ∈ c.rep.dom, dir (c.rep.toFun ⟨t, h⟩) ∈ N} ∈ arcGerm.filter := by
  obtain ⟨N', hN', hN⟩ := (mem_nhds_induced _ _ _).1 hN
  have h1 : ContinuousAt (fun z : ℂ => z / (‖z‖ : ℂ)) v := continuousAt_id.div
    (Complex.continuous_ofReal.comp continuous_norm).continuousAt
    (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv))
  have h2 := (hasDerivWithinAt_iff_tendsto_slope.1 h) (h1 hN')
  obtain ⟨δ, hδ, h2⟩ := Metric.mem_nhdsWithin_iff.1 h2
  refine (mem_arcGerm _).2 ⟨min δ c.ε, lt_min hδ c.ε_pos, fun t ht => ?_⟩
  have h3 := arc_pos t
  have h4 : t.val.val ≤ c.ε := (ht.trans_le (min_le_right _ _)).le
  have h5 := h2 (a := t.val.val) ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos h3]
    exact ht.trans_le (min_le_left _ _), ⟨h3.le, h4⟩, h3.ne'⟩
  refine ⟨h4, hN ?_⟩
  have h6 : slope c.φ 0 t.val.val = ((t.val.val)⁻¹ : ℝ) * c.φ t.val.val := by
    rw [slope_def_module, c.map_zero, sub_zero, sub_zero, Complex.real_smul]
  rw [mem_preimage, mem_preimage, h6, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (inv_pos.2 h3).le, Complex.ofReal_mul, mul_div_mul_left _ _
      (Complex.ofReal_ne_zero.2 (inv_pos.2 h3).ne')] at h5
  exact h5

/-- (91), page 260: a differentiable germ of arc factors through the germ of the sector of its
half-tangent. -/
@[montpellier "140-4, 260"]
theorem exists_sectorLift {γ : GermArc ℂ 0} {v : ℂ} (h : HasHalfTangent γ v) {r : ℝ}
    (hr : cov r = dir ⟨v, h.1⟩) :
    ∃ k : arcGerm ⟶ (sectors.obj (pt r)).left, k ≫ (sectors.obj (pt r)).hom = γ := by
  have hv := h.1
  have hr' : cov r = dir ⟨v, hv⟩ := hr
  clear hr
  obtain ⟨-, c, rfl, -, h⟩ := h
  let k : SpaceGerm.Rep arcGerm (sector (pt r)) :=
    { dom := c.rep.dom
      toFun := c.rep.toFun
      continuous_toFun := c.rep.continuous_toFun
      preimage_mem := fun V hV => by
        obtain ⟨U₁, hU₁, U₂, ⟨N, hN, hU₂⟩, hU⟩ := mem_inf_iff_superset.1 hV
        rw [pt_val, nhdsSet_singleton, hr'] at hN
        refine mem_of_superset (inter_mem (c.rep.preimage_mem _ hU₁) (eventually_dir c hv h hN)) ?_
        rintro t ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨h1, hU ⟨h2, hU₂ h4⟩⟩ }
  exact ⟨k.hom, (SpaceGerm.Rep.hom_eq_iff (f := k.comp (SpaceGerm.Rep.ofMap (𝒮 := sector (pt r))
    (𝒯 := Cov.punctured) id continuous_id (tendsto_id.mono_left inf_le_left)))).2
      ⟨_, c.rep.dom_mem, fun t ht => ⟨⟨ht, mem_univ _⟩, ht, rfl⟩⟩⟩

lemma hasHalfTangent_ray : HasHalfTangent Cov.rayGerm 1 := by
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := fun t =>
    Complex.ofRealCLM.hasDerivAt
  exact ⟨one_ne_zero, _, rfl, fun t _ => (h1 t).differentiableAt.differentiableWithinAt,
    (h1 0).hasDerivWithinAt⟩

/-! ## Functors through an equivalence -/

section Through

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {𝒜 : Type u₁} [Category.{v₁} 𝒜] {ℬ : Type u₂} [Category.{v₂} ℬ] {𝒢 : Type u₃}
  [Category.{v₃} 𝒢] (K : 𝒜 ⥤ 𝒢) (Φ : ℬ ⥤ 𝒢) [Φ.Full] [Φ.Faithful] (o : 𝒜 → ℬ)
  (c : ∀ a, K.obj a ≅ Φ.obj (o a))

/-- For a fully faithful functor `Φ`, the functor with given values `o(a)` and given isomorphisms
`K(a) ≃ Φ(o(a))`. -/
def through : 𝒜 ⥤ ℬ where
  obj := o
  map {a b} f := Φ.preimage ((c a).inv ≫ K.map f ≫ (c b).hom)
  map_id a := Φ.map_injective (by simp)
  map_comp f g := Φ.map_injective (by simp)

/-- The composite of `through` with `Φ` is `K`. -/
def throughIso : through K Φ o c ⋙ Φ ≅ K :=
  NatIso.ofComponents (fun a => (c a).symm) fun {a b} f => by simp [through]

lemma through_isEquivalence [K.IsEquivalence] [Φ.IsEquivalence] :
    (through K Φ o c).IsEquivalence := by
  have := Functor.isEquivalence_of_iso (throughIso K Φ o c).symm
  exact Functor.isEquivalence_of_comp_right (through K Φ o c) Φ

end Through

/-! ## The equivalence (79) -/

section Surface

variable (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] (x : X)

/-- The germs of arcs which are differentiable in the chart at `x`, with a nonzero derivative at the
origin. -/
def IsDiff : ObjectProperty (Cov.Comm X x) := fun γ =>
  ∃ v, HasHalfTangent ((γ : GermArc X x) ≫ (Cov.surfaceIso X x).hom) v

/-- (76), page 254: the full subcategory of the groupoid of the germs of arcs formed by the
differentiable ones. -/
@[montpellier "140-4, 254"]
abbrev CommDiff : Type := (IsDiff X x).FullSubcategory

/-- The functor which sends a differentiable germ of arc `γ` to the universal covering `D~_γ`. -/
def commDiffCov : CommDiff X x ⥤ Cov.RevUniv (SpaceGerm.residual X {x}) :=
  (IsDiff X x).ι ⋙ inducedFunctor fun γ : GermArc X x => (Cov.arcMarked X x γ).cov

theorem commDiffCov_isEquivalence : (commDiffCov X x).IsEquivalence := by
  have h1 := Cov.comm_isEquivalence X x
  have h2 : (commDiffCov X x).Full := Functor.Full.comp _ _
  have h3 : (commDiffCov X x).Faithful := Functor.Faithful.comp _ _
  have h4 : (Cov.rayGerm ≫ (Cov.surfaceIso X x).inv) ≫ (Cov.surfaceIso X x).hom = Cov.rayGerm := by
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let γ : CommDiff X x := ⟨Cov.rayGerm ≫ (Cov.surfaceIso X x).inv, 1, by
    rw [h4]
    exact hasHalfTangent_ray⟩
  have h5 : (commDiffCov X x).EssSurj := ⟨fun D => ⟨γ, by
    obtain ⟨f⟩ := ((commDiffCov X x).obj γ).property.nonempty_hom D.property
    exact ⟨(Groupoid.isoEquivHom _ _).symm (ObjectProperty.homMk f)⟩⟩⟩
  exact {}

variable {X x}

/-- The derivative at the origin of a differentiable germ of arc, in the chart at `x`. -/
def vel (γ : CommDiff X x) : ℂ := γ.property.choose

lemma vel_spec (γ : CommDiff X x) :
    HasHalfTangent ((γ.obj : GermArc X x) ≫ (Cov.surfaceIso X x).hom) (vel γ) :=
  γ.property.choose_spec

/-- A real number over the half-tangent. -/
def velAngle (γ : CommDiff X x) : ℝ := (cov_surjective (dir ⟨vel γ, (vel_spec γ).1⟩)).choose

lemma cov_velAngle (γ : CommDiff X x) : cov (velAngle γ) = dir ⟨vel γ, (vel_spec γ).1⟩ :=
  (cov_surjective _).choose_spec

/-- The morphism of a differentiable germ of arc to the sector of its half-tangent, over `D_x*`. -/
lemma nonempty_toSector (γ : CommDiff X x) : Nonempty (Cov.arcOver X x γ.obj ⟶
    (sectorsOver (Cov.surfaceIso X x).symm).obj (pt (velAngle γ))) := by
  obtain ⟨k, hk⟩ := exists_sectorLift (vel_spec γ) (cov_velAngle γ)
  refine ⟨Over.homMk k ?_⟩
  change k ≫ (sectors.obj _).hom ≫ (Cov.surfaceIso X x).inv = γ.obj
  rw [← Category.assoc, hk, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable (D : ∀ A, Cov.Marked ((sectorsOver (Cov.surfaceIso X x).symm).obj A))

/-- (92), page 260: the isomorphism of the universal covering `D~_γ` defined by a differentiable
germ of arc `γ` with the one defined by the sector of its half-tangent. -/
@[montpellier "140-4, 260"]
def halfTangentIso (γ : CommDiff X x) : (commDiffCov X x).obj γ ≅
    (FreeGroupoid.lift (psi (Cov.surfaceIso X x).symm D)).obj (vx (velAngle γ)) :=
  (Groupoid.isoEquivHom _ _).symm (Cov.Marked.map (T := Cov.arcOver X x γ.obj)
    oneConnected_arcGerm (nonempty_toSector γ).some (Cov.arcMarked X x γ.obj) (D _))

/-- The restriction of the equivalence `theta_surface` to the points of the circle. -/
abbrev thetaPt : IsPoint.FullSubcategory ⥤ Cov.RevUniv (SpaceGerm.residual X {x}) :=
  IsPoint.ι ⋙ FreeGroupoid.lift (psi (Cov.surfaceIso X x).symm D)

theorem thetaPt_isEquivalence : (thetaPt D).IsEquivalence := by
  have h1 : IsPoint.ι.EssSurj :=
    ⟨fun y => ⟨⟨vx 0, 0, rfl⟩, ⟨(Groupoid.isoEquivHom _ _).symm (connected _ y).some⟩⟩⟩
  have h2 : IsPoint.ι.IsEquivalence := { }
  have h3 := theta_surface X x D
  infer_instance

/-- The functor from the differentiable germs of arcs to the points of the circle, as a full
subcategory of `Gr(𝒜)`. -/
def tangentPt : CommDiff X x ⥤ IsPoint.FullSubcategory :=
  have := thetaPt_isEquivalence D
  through (commDiffCov X x) (thetaPt D) (fun γ => ⟨vx (velAngle γ), _, rfl⟩) (halfTangentIso D)

/-- (79), page 254: the functor from the groupoid of the differentiable germs of arcs to the
fundamental groupoid of the circle of the half-lines. -/
@[montpellier "140-4, 254"]
def tangent : CommDiff X x ⥤ FundamentalGroupoid Circle :=
  tangentPt D ⋙ IsPoint.ι ⋙ FreeGroupoid.lift circleFunctor

/-- (79), page 254, and (80), page 255: the functor (79) is an equivalence. -/
@[montpellier "140-4, 254", montpellier "140-4, 255", montpellier "140-4, 260"]
theorem tangent_isEquivalence : (tangent D).IsEquivalence := by
  have h1 := thetaPt_isEquivalence D
  have h2 := commDiffCov_isEquivalence X x
  have h3 : (tangentPt D).IsEquivalence := through_isEquivalence _ _ _ _
  have h4 := points_isEquivalence
  exact inferInstanceAs (tangentPt D ⋙ IsPoint.ι ⋙ FreeGroupoid.lift circleFunctor).IsEquivalence

/-- Page 254: on the objects, the functor (79) sends a differentiable germ of arc to its
half-tangent. -/
@[montpellier "140-4, 254"]
theorem tangent_obj (γ : CommDiff X x) {v : ℂ}
    (hv : HasHalfTangent ((γ.obj : GermArc X x) ≫ (Cov.surfaceIso X x).hom) v) :
    (tangent D).obj γ = ⟨dir ⟨v, hv.1⟩⟩ := by
  have h1 : v = vel γ := halfTangent_unique hv (vel_spec γ)
  subst h1
  exact (points_obj (velAngle γ)).trans (congrArg FundamentalGroupoid.mk (cov_velAngle γ))

/-- Page 260: the functor (79), followed by the equivalence `Θ` of (81), is isomorphic to the
functor which sends a differentiable germ of arc `γ` to the universal covering `D~_γ`. -/
@[montpellier "140-4, 255", montpellier "140-4, 260"]
def tangentTheta : tangent D ⋙ theta (Cov.surfaceIso X x).symm D ≅ commDiffCov X x :=
  have := circleFunctor_isEquivalence
  have := thetaPt_isEquivalence D
  Functor.isoWhiskerLeft (tangentPt D ⋙ IsPoint.ι) (Functor.isoWhiskerRight
    (FreeGroupoid.lift circleFunctor).asEquivalence.unitIso.symm
    (FreeGroupoid.lift (psi (Cov.surfaceIso X x).symm D))) ≪≫
      throughIso (commDiffCov X x) (thetaPt D) (fun γ => ⟨vx (velAngle γ), _, rfl⟩)
        (halfTangentIso D)

end Surface

end Grothendieck.Folder140_4Germs
