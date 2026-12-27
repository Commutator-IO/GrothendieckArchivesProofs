/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Topology.Folder140_4ArcsCircle
public import Grothendieck.Topology.Folder140_4GermArcs
import Grothendieck.Attr

/-!
# Folder 140-4, pages 255 to 259: the germs of sectors

Let `X` be a surface and `x` one of its points, `D_x*` the residual germ of `X` at `x`. Page 259
attaches to a closed arc `A` of the circle of the half-lines of the tangent plane, which may be a
point but not the whole circle, a `1`-connected germ over `D_x*`: with the help of a local
isomorphism of the tangent plane with `X`, it is the germ of the sector of directions in `A`. This
is functorial in `A`, (88), and gives by (89) a functor from the ordered set `𝒜` of the arcs to the
groupoid of the universal coverings of `D_x*`, (87). Page 259 concludes that the functor on the
groupoid `Gr(𝒜)` is an equivalence; it is (81).

This file proves it for the germ of `ℂ` at `0`, and for any germ isomorphic to it.

## Main results

* `sector`, `oneConnected_sector`: the germ of the sector of an arc is `1`-connected;
* `sectors`: the functor (88) from the ordered set of the arcs to the germs over the punctured germ;
* `sectorMarked`: the universal covering of the punctured germ given by the exponential, with the
  lift of a sector given by a branch of the logarithm;
* `sectorIso`: the functor (87) is isomorphic to the functor which sends an inclusion of arcs to the
  translation by a multiple of `2πi`; the integer is the degree of `Folder140_4Arcs`;
* `theta_isEquivalence`: (81), for a germ isomorphic to the punctured germ of `ℂ` at `0`;
* `theta_surface`: (81) for a point of a topological surface.

On page 258 the local isomorphism has the identity for tangent map. For a topological surface there
is no tangent plane, and we take a chart. For another choice of the lifts the functor (87) is
isomorphic to the same one, by `Cov.tildeIso`.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, folder 140-4 (*La Longue Marche à travers la théorie de Galois*), pp. 255–259,
  facsimile; `docs/review/folder-140-inventory.md`
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_4Germs

open CategoryTheory Topology Filter Set
open Folder140_4RealCovering (cov isCoveringMap_cov continuous_cov cov_eq_exp)
open Folder140_4Lifts (cov_surjective cov_eq_iff cov_add_intCast)
open Folder140_4Arcs

universe u

/-! ## The angle -/

/-- The direction of a nonzero complex number. -/
def dir (z : ↥({0}ᶜ : Set ℂ)) : Circle :=
  ⟨z.val / ‖z.val‖, mem_sphere_zero_iff_norm.2 <| by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 z.property)]⟩

lemma continuous_dir : Continuous dir :=
  Continuous.subtype_mk (continuous_subtypeVal.div
    (Complex.continuous_ofReal.comp continuous_subtypeVal.norm) fun z =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.property)) _

/-- The exponential, with values in the nonzero complex numbers. -/
def ex (w : ℂ) : ↥({0}ᶜ : Set ℂ) := ⟨Complex.exp w, Complex.exp_ne_zero w⟩

/-- The imaginary part, divided by `2π`. -/
def turn (w : ℂ) : ℝ := (2 * Real.pi)⁻¹ * w.im

lemma continuous_turn : Continuous turn := continuous_const.mul Complex.continuous_im

lemma two_pi_mul_turn (w : ℂ) : 2 * Real.pi * turn w = w.im :=
  mul_inv_cancel_left₀ Real.two_pi_pos.ne' _

lemma dir_ex (w : ℂ) : dir (ex w) = cov (turn w) := by
  refine Circle.ext ?_
  rw [cov_eq_exp, two_pi_mul_turn, Circle.coe_exp]
  change Complex.exp w / (‖Complex.exp w‖ : ℂ) = _
  rw [Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_sub]
  congr 1
  apply Complex.ext <;> simp

/-- The determination of the angle in `[c - 1/2, c + 1/2]`, in turns. -/
def ang (c : ℝ) (u : Circle) : ℝ :=
  (cov_surjective u).choose - round ((cov_surjective u).choose - c)

lemma cov_ang (c : ℝ) (u : Circle) : cov (ang c u) = u := by
  have h := cov_add_intCast (cov_surjective u).choose
    (-round ((cov_surjective u).choose - c))
  rw [Int.cast_neg, ← sub_eq_add_neg] at h
  exact h.trans (cov_surjective u).choose_spec

lemma ang_cov {c t : ℝ} (ht : t ∈ Ioo (c - 1 / 2) (c + 1 / 2)) : ang c (cov t) = t := by
  obtain ⟨n, hn⟩ := (cov_eq_iff _ _).1 (cov_surjective (cov t)).choose_spec
  have h1 : round (t - c) = 0 := round_eq_zero_iff.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2 : t + n - c = t - c + n := by ring
  rw [ang, hn, h2, round_add_intCast, h1, zero_add, add_sub_cancel_right]

/-- A property which holds near `t` on the line holds near `cov t` on the circle. -/
lemma eventually_cov {t : ℝ} {P : Circle → Prop} (h : ∀ᶠ s in 𝓝 t, P (cov s)) :
    ∀ᶠ u in 𝓝 (cov t), P u := isCoveringMap_cov.isOpenMap.nhds_le t h

lemma continuousAt_ang {c t : ℝ} (ht : t ∈ Ioo (c - 1 / 2) (c + 1 / 2)) :
    ContinuousAt (ang c) (cov t) := by
  intro U hU
  rw [ang_cov ht] at hU
  refine eventually_cov (P := fun u => ang c u ∈ U) ?_
  filter_upwards [hU, isOpen_Ioo.mem_nhds ht] with s hs hs'
  rwa [ang_cov hs']

/-- The branch of the logarithm with the imaginary part near `2πc`. -/
def br (c : ℝ) (z : ↥({0}ᶜ : Set ℂ)) : ℂ := ⟨Real.log ‖z.val‖, 2 * Real.pi * ang c (dir z)⟩

lemma turn_br (c : ℝ) (z : ↥({0}ᶜ : Set ℂ)) : turn (br c z) = ang c (dir z) :=
  inv_mul_cancel_left₀ Real.two_pi_pos.ne' _

lemma ex_br (c : ℝ) (z : ↥({0}ᶜ : Set ℂ)) : ex (br c z) = z := by
  have h1 : dir (ex (br c z)) = dir z := by rw [dir_ex, turn_br, cov_ang]
  have h2 : ‖(ex (br c z)).val‖ = ‖z.val‖ :=
    (Complex.norm_exp _).trans (Real.exp_log (norm_pos_iff.2 z.property))
  have h3 := congrArg (Subtype.val : Circle → ℂ) h1
  change (ex (br c z)).val / (‖(ex (br c z)).val‖ : ℂ) = z.val / (‖z.val‖ : ℂ) at h3
  rw [h2] at h3
  exact Subtype.ext ((div_left_inj₀ (Complex.ofReal_ne_zero.2
    (norm_ne_zero_iff.2 z.property))).1 h3)

lemma br_ex {c : ℝ} {w : ℂ} (hw : turn w ∈ Ioo (c - 1 / 2) (c + 1 / 2)) : br c (ex w) = w := by
  refine Complex.ext ?_ ?_
  · change Real.log ‖Complex.exp w‖ = w.re
    rw [Complex.norm_exp, Real.log_exp]
  · change 2 * Real.pi * ang c (dir (ex w)) = w.im
    rw [dir_ex, ang_cov hw, two_pi_mul_turn]

lemma continuousOn_br (c : ℝ) :
    ContinuousOn (br c) (dir ⁻¹' (cov '' Ioo (c - 1 / 2) (c + 1 / 2))) := by
  rintro z ⟨t, ht, hz⟩
  have h1 : ContinuousAt (fun z => ang c (dir z)) z := by
    have h := continuousAt_ang ht
    rw [hz] at h
    exact h.comp continuous_dir.continuousAt
  have h2 : ContinuousAt (fun z : ↥({0}ᶜ : Set ℂ) => Real.log ‖z.val‖) z :=
    (continuous_subtypeVal.norm.continuousAt).log (norm_ne_zero_iff.2 z.property)
  have h3 : br c = fun z => (Complex.equivRealProdCLM.symm
      (Real.log ‖z.val‖, 2 * Real.pi * ang c (dir z))) := funext fun z => Complex.ext rfl rfl
  rw [h3]
  exact (Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
    (h2.prodMk (continuousAt_const.mul h1))).continuousWithinAt

/-! ## The sectors -/

/-- The middle of the chosen interval over an arc. -/
def mid (A : Arc) : ℝ := (A.lo + A.hi) / 2

lemma mem_mid {A : Arc} {t : ℝ} (ht : t ∈ Icc A.lo A.hi) :
    t ∈ Ioo (mid A - 1 / 2) (mid A + 1 / 2) := by
  have h1 := A.hi_lt
  obtain ⟨h2, h3⟩ := ht
  constructor <;> rw [mid] <;> linarith

lemma val_eq (A : Arc) : A.val = cov '' Icc A.lo A.hi :=
  (congrArg Subtype.val A.arc_lo_hi).symm

/-- A property which holds near the points of the interval over an arc holds near the arc. -/
lemma eventually_arc {A : Arc} {P : Circle → Prop}
    (h : ∀ t ∈ Icc A.lo A.hi, ∀ᶠ s in 𝓝 t, P (cov s)) : ∀ᶠ u in 𝓝ˢ A.val, P u := by
  refine mem_nhdsSet_iff_forall.2 fun u hu => ?_
  rw [val_eq] at hu
  obtain ⟨t, ht, rfl⟩ := hu
  exact eventually_cov (h t ht)

/-- Page 259: the germ of the sector of the directions in the arc `A`, for the germ of `ℂ` at `0`.
Its filter is generated by the traces `V ∩ (C′ ∖ 0)` of the neighbourhoods `V` of `0` on the cones
`C′` which are neighbourhoods of the cone of `A`. -/
@[montpellier "140-4, 259"]
def sector (A : Arc) : SpaceGerm.{0} :=
  ⟨↥({0}ᶜ : Set ℂ), comap Subtype.val (𝓝ˢ {0}) ⊓ comap dir (𝓝ˢ A.val)⟩

/-- The logarithm of a sector: the plane, with the filter of the strip over the arc, near `-∞`. -/
def strip (A : Arc) : SpaceGerm.{0} :=
  ⟨ℂ, comap Complex.re atBot ⊓ comap turn (𝓝ˢ (Icc A.lo A.hi))⟩

lemma oneConnected_strip (A : Arc) : Cov.OneConnected (strip A) := by
  have : LocallyPathConnectedSpace (strip A) := inferInstanceAs (LocallyPathConnectedSpace ℂ)
  refine oneConnected_of_basis fun U hU => ?_
  obtain ⟨U₁, ⟨V₁, hV₁, h₁⟩, U₂, ⟨V₂, hV₂, h₂⟩, h⟩ := mem_inf_iff_superset.1 hU
  obtain ⟨a, ha⟩ := mem_atBot_sets.1 hV₁
  obtain ⟨W, hW, hAW, hWV⟩ := mem_nhdsSet_iff_exists.1 hV₂
  obtain ⟨δ, hδ, hδ'⟩ := isCompact_Icc.exists_thickening_subset_open hW hAW
  let S : Set ℝ := Metric.thickening δ (Icc A.lo A.hi)
  let l : ℂ →ₗ[ℝ] ℝ := (2 * Real.pi)⁻¹ • Complex.imLm
  let V : Set ℂ := {z | z.re < a} ∩ turn ⁻¹' S
  have hV : Convex ℝ V :=
    (convex_halfSpace_re_lt a).inter (((convex_Icc _ _).thickening δ).linear_preimage l)
  have hS : S ∈ 𝓝ˢ (Icc A.lo A.hi) :=
    mem_nhdsSet_iff_exists.2 ⟨S, Metric.isOpen_thickening, Metric.self_subset_thickening hδ _,
      Subset.rfl⟩
  refine ⟨V, inter_mem_inf (preimage_mem_comap (Iio_mem_atBot a)) (preimage_mem_comap hS),
    fun z hz => h ⟨h₁ (ha _ (le_of_lt hz.1)), h₂ (hWV (hδ' hz.2))⟩,
    (isOpen_lt Complex.continuous_re continuous_const).inter
      (Metric.isOpen_thickening.preimage continuous_turn), hV.contractibleSpace ?_⟩
  refine ⟨⟨a - 1, 2 * Real.pi * A.lo⟩, sub_one_lt a, ?_⟩
  have h3 : turn ⟨a - 1, 2 * Real.pi * A.lo⟩ = A.lo := inv_mul_cancel_left₀ Real.two_pi_pos.ne' _
  rw [mem_preimage, h3]
  exact Metric.self_subset_thickening hδ _ ⟨le_rfl, A.lo_le_hi⟩

/-- A map continuous on an element of the filter and compatible with the filters. -/
def SpaceGerm.Rep.ofOn {𝒮 𝒯 : SpaceGerm.{u}} (W : Set 𝒮) (hW : W ∈ 𝒮.filter) (f : 𝒮 → 𝒯)
    (hf : ContinuousOn f W) (h : Tendsto f 𝒮.filter 𝒯.filter) : SpaceGerm.Rep 𝒮 𝒯 where
  dom := W
  toFun x := f x
  continuous_toFun := hf.comp_continuous continuous_subtypeVal fun x => x.property
  preimage_mem _ hV := mem_of_superset (inter_mem hW (h hV)) fun _ hx => ⟨hx.1, hx.2⟩

lemma tendsto_ex (A : Arc) : Tendsto ex (strip A).filter (sector A).filter := by
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_comap_iff.2 ?_⟩
  · rw [nhdsSet_singleton]
    refine Tendsto.mono_left ?_ inf_le_left
    exact (Complex.comap_exp_nhds_zero ▸ tendsto_comap :)
  · have h1 : dir ∘ ex = cov ∘ turn := funext dir_ex
    rw [h1]
    refine Tendsto.mono_left ?_ inf_le_right
    exact Tendsto.comp (continuous_cov.tendsto_nhdsSet fun t ht => val_eq A ▸ ⟨t, ht, rfl⟩)
      tendsto_comap

lemma dom_mem (A : Arc) :
    dir ⁻¹' (cov '' Ioo (mid A - 1 / 2) (mid A + 1 / 2)) ∈ (sector A).filter := by
  refine mem_inf_of_right (preimage_mem_comap (eventually_arc (A := A)
    (P := fun u => u ∈ cov '' Ioo (mid A - 1 / 2) (mid A + 1 / 2)) fun t ht => ?_))
  filter_upwards [isOpen_Ioo.mem_nhds (mem_mid ht)] with s hs
  exact ⟨s, hs, rfl⟩

lemma tendsto_br (A : Arc) : Tendsto (br (mid A)) (sector A).filter (strip A).filter := by
  refine tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_, tendsto_comap_iff.2 ?_⟩
  · refine Tendsto.mono_left ?_ inf_le_left
    change Tendsto (fun z : ↥({0}ᶜ : Set ℂ) => Real.log ‖z.val‖) _ _
    refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · rw [nhdsSet_singleton]
      have h1 : Tendsto (fun z : ℂ => ‖z‖) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_norm (E := ℂ)).tendsto 0
      exact h1.comp tendsto_comap
    · exact Eventually.of_forall fun z => norm_pos_iff.2 z.property
  · have h1 : turn ∘ br (mid A) = ang (mid A) ∘ dir := funext (turn_br _)
    rw [h1]
    refine Tendsto.mono_left ?_ inf_le_right
    refine Tendsto.comp (fun U hU => ?_) tendsto_comap
    refine eventually_arc (P := fun u => ang (mid A) u ∈ U) fun t ht => ?_
    filter_upwards [isOpen_Ioo.mem_nhds (mem_mid ht), mem_nhdsSet_iff_forall.1 hU t ht] with s hs h
    rwa [ang_cov hs]

/-- The exponential, from the strip to the sector. -/
def stripIso (A : Arc) : sector A ≅ strip A where
  hom := (SpaceGerm.Rep.ofOn (𝒮 := sector A) (𝒯 := strip A) _ (dom_mem A) (br (mid A))
    (continuousOn_br _) (tendsto_br A)).hom
  inv := (SpaceGerm.Rep.ofMap (𝒮 := strip A) (𝒯 := sector A) ex
    (Continuous.subtype_mk Complex.continuous_exp _) (tendsto_ex A)).hom
  hom_inv_id := (SpaceGerm.Rep.hom_eq_iff (f := (SpaceGerm.Rep.ofOn (𝒮 := sector A)
    (𝒯 := strip A) _ (dom_mem A) (br (mid A)) (continuousOn_br _) (tendsto_br A)).comp
      (SpaceGerm.Rep.ofMap (𝒮 := strip A) (𝒯 := sector A) ex _ (tendsto_ex A)))
        (g := .id _)).2 ⟨_, dom_mem A, fun z hz => ⟨⟨hz, mem_univ _⟩, mem_univ _, ex_br _ z⟩⟩
  inv_hom_id := (SpaceGerm.Rep.hom_eq_iff (f := (SpaceGerm.Rep.ofMap (𝒮 := strip A)
    (𝒯 := sector A) ex (Continuous.subtype_mk Complex.continuous_exp _) (tendsto_ex A)).comp
      (SpaceGerm.Rep.ofOn (𝒮 := sector A) (𝒯 := strip A) _ (dom_mem A) (br (mid A))
        (continuousOn_br _) (tendsto_br A))) (g := .id _)).2 <| by
      refine ⟨turn ⁻¹' Ioo (mid A - 1 / 2) (mid A + 1 / 2), mem_inf_of_right (preimage_mem_comap
        (isOpen_Ioo.mem_nhdsSet.2 fun t ht => mem_mid ht)), fun w hw => ?_⟩
      exact ⟨⟨mem_univ _, turn w, hw, (dir_ex w).symm⟩, mem_univ _, br_ex hw⟩

/-- Page 259: the germ of a sector is `1`-connected. -/
@[montpellier "140-4, 259"]
theorem oneConnected_sector (A : Arc) : Cov.OneConnected (sector A) :=
  Cov.oneConnected_of_iso (stripIso A) (oneConnected_strip A)

/-- The inclusion of a sector in another, or in the punctured germ. -/
def sectorIn {A B : Arc} (h : A ≤ B) : sector A ⟶ sector B :=
  (SpaceGerm.Rep.ofMap (𝒮 := sector A) (𝒯 := sector B) id continuous_id
    (tendsto_id.mono_left (inf_le_inf le_rfl (comap_mono (nhdsSet_mono h))))).hom

/-- The germ of a sector, over the punctured germ of `ℂ` at `0`. -/
def sectorOver (A : Arc) : Over Cov.punctured :=
  Over.mk (Y := sector A) (SpaceGerm.Rep.ofMap (𝒮 := sector A) (𝒯 := Cov.punctured) id
    continuous_id (tendsto_id.mono_left inf_le_left)).hom

/-- (88), pages 257 and 259: the functor from the ordered set `𝒜` of the arcs to the `1`-connected
germs over the punctured germ. -/
@[montpellier "140-4, 257", montpellier "140-4, 259"]
def sectors : Arc ⥤ Over Cov.punctured where
  obj := sectorOver
  map {A B} f := Over.homMk (sectorIn (leOfHom f)) <|
    SpaceGerm.Rep.ofMap_comp (𝒮 := sector A) (𝒯 := sector B) (𝒰 := Cov.punctured) _ _ _ _
  map_id _ := Over.OverMorphism.ext rfl
  map_comp {A B C} f g := Over.OverMorphism.ext <| by
    have h : sectorIn (leOfHom f) ≫ sectorIn (leOfHom g) = sectorIn (leOfHom (f ≫ g)) :=
      SpaceGerm.Rep.ofMap_comp (𝒮 := sector A) (𝒯 := sector B) (𝒰 := sector C) _ _ _ _
    exact h.symm

/-! ## The lifts given by the branches of the logarithm -/

lemma tendsto_br_exp (A : Arc) :
    Tendsto (br (mid A)) (sector A).filter Cov.expCov.germ.filter := by
  intro U hU
  obtain ⟨r, hr⟩ := (Cov.mem_expCov U).1 hU
  exact mem_of_superset (tendsto_br A (mem_inf_of_left (preimage_mem_comap (Iio_mem_atBot r))))
    fun z hz => hr hz

/-- The branch of the logarithm on a sector, as a germ of maps. -/
def brRep (A : Arc) : SpaceGerm.Rep (sector A) Cov.expCov.germ :=
  .ofOn (𝒮 := sector A) (𝒯 := Cov.expCov.germ) _ (dom_mem A) (br (mid A)) (continuousOn_br _)
    (tendsto_br_exp A)

/-- The exponential, as a universal covering of the punctured germ. -/
def expUniv : Cov.RevUniv Cov.punctured := ⟨Cov.expCov, Cov.isUniversal_expCov⟩

/-- The lift of a sector to the exponential given by a branch of the logarithm. -/
def sectorMarked (A : Arc) : Cov.Marked (sectors.obj A) where
  cov := expUniv
  lift := Over.homMk (brRep A).hom <| (SpaceGerm.Rep.hom_eq_iff
    (f := (brRep A).comp (SpaceGerm.Rep.ofMap (𝒮 := Cov.expCov.germ) (𝒯 := Cov.punctured)
      Cov.expCov.proj Cov.expCov.continuous_proj tendsto_comap))
    (g := SpaceGerm.Rep.ofMap (𝒮 := sector A) (𝒯 := Cov.punctured) id
      continuous_id (tendsto_id.mono_left inf_le_left))).2
    ⟨_, dom_mem A, fun z hz => ⟨⟨hz, mem_univ _⟩, mem_univ _, ex_br _ z⟩⟩

lemma dom_mem' {A B : Arc} (h : A ≤ B) :
    dir ⁻¹' (cov '' Ioo (mid B - 1 / 2) (mid B + 1 / 2)) ∈ (sector A).filter :=
  (inf_le_inf le_rfl (comap_mono (nhdsSet_mono h)) : (sector A).filter ≤ (sector B).filter)
    (dom_mem B)

/-- For an inclusion `A ⊆ B` of arcs of degree `n`, the branch of the logarithm on the sector of `B`
is on that of `A` the translate by `2πin` of the branch for `A`. -/
lemma sectorMarked_map {A B : Arc} (h : A ≤ B) :
    (sectorMarked A).lift ≫ Cov.toOver.map (Cov.shiftRep (Folder140_4Arcs.shift h)).hom =
      sectors.map (homOfLE h) ≫ (sectorMarked B).lift := by
  refine Over.OverMorphism.ext ?_
  let n := Folder140_4Arcs.shift h
  obtain ⟨h1, h2⟩ := shift_spec h
  have h3 : dir ⁻¹' {u | ang (mid B) u = ang (mid A) u + n} ∈ (sector A).filter := by
    refine mem_inf_of_right (preimage_mem_comap (eventually_arc (A := A)
      (P := fun u => ang (mid B) u = ang (mid A) u + n) fun t ht => ?_))
    have h4 : t + n ∈ Icc B.lo B.hi := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h5 : Tendsto (fun s : ℝ => s + n) (𝓝 t) (𝓝 (t + n)) :=
      (continuous_id.add continuous_const).tendsto t
    filter_upwards [isOpen_Ioo.mem_nhds (mem_mid ht), h5 (isOpen_Ioo.mem_nhds (mem_mid h4))]
      with s hs hs'
    have h6 : ang (mid B) (cov (s + n)) = s + n := ang_cov hs'
    rw [ang_cov hs, ← h6, cov_add_intCast]
  refine (SpaceGerm.Rep.hom_eq_iff (f := (brRep A).comp (Cov.shiftRep n).toRep)
    (g := (SpaceGerm.Rep.ofMap (𝒮 := sector A) (𝒯 := sector B) id continuous_id
      (tendsto_id.mono_left (inf_le_inf le_rfl (comap_mono (nhdsSet_mono h))))).comp (brRep B))).2
    ⟨_, inter_mem h3 (inter_mem (dom_mem A) (dom_mem' h)), fun z hz =>
      ⟨⟨hz.2.1, mem_univ _⟩, ⟨mem_univ _, hz.2.2⟩, ?_⟩⟩
  change Cov.tr n (br (mid A) z) = br (mid B) z
  have h6 : ang (mid B) (dir z) = ang (mid A) (dir z) + n := hz.1
  refine Complex.ext ?_ ?_
  · simp [Cov.tr, br]
  · simp only [Cov.tr, br, h6]
    simp
    ring

/-- The functor from the group `ℤ` to the groupoid of the universal coverings of the punctured germ,
by the translations of the exponential. -/
def shiftFunctor : SingleObj (Multiplicative ℤ) ⥤ Cov.RevUniv Cov.punctured where
  obj _ := expUniv
  map m := ObjectProperty.homMk (Cov.shiftRep (-(m : Multiplicative ℤ).toAdd)).hom
  map_id _ := by
    ext1
    change (Cov.shiftRep (-(1 : Multiplicative ℤ).toAdd)).hom = 𝟙 Cov.expCov
    rw [toAdd_one, neg_zero, Cov.shiftRep_zero]
  map_comp m n := by
    let m' : Multiplicative ℤ := m
    let n' : Multiplicative ℤ := n
    ext1
    change (Cov.shiftRep (-(n' * m').toAdd)).hom =
      (Cov.shiftRep (-m'.toAdd)).hom ≫ (Cov.shiftRep (-n'.toAdd)).hom
    rw [Cov.shiftRep_comp, toAdd_mul, neg_add_rev]

theorem shiftFunctor_isEquivalence : shiftFunctor.IsEquivalence where
  faithful := ⟨fun {_ _} m n h => Multiplicative.toAdd.injective
    (neg_injective (Cov.shiftRep_injective (congrArg (fun k : expUniv ⟶ expUniv => k.hom) h)))⟩
  full := ⟨fun {_ _} f => by
    obtain ⟨n, hn⟩ := Cov.exists_shiftRep f.hom
    refine ⟨(Multiplicative.ofAdd (-n) : Multiplicative ℤ), ?_⟩
    ext1
    change (Cov.shiftRep (-(-n))).hom = f.hom
    rw [neg_neg, hn]⟩
  essSurj := ⟨fun D => ⟨SingleObj.star _, by
    obtain ⟨f⟩ := Cov.isUniversal_expCov.nonempty_hom D.property
    exact ⟨(Groupoid.isoEquivHom _ _).symm (ObjectProperty.homMk f)⟩⟩⟩

/-- (87), page 257, computed: for any choice of the lifts, the functor from the arcs to the
universal coverings is isomorphic to the degree, followed by the translations of the exponential. -/
@[montpellier "140-4, 257"]
def sectorIso (D : ∀ A, Cov.Marked (sectors.obj A)) :
    Cov.tilde sectors oneConnected_sector D ≅ deg ⋙ shiftFunctor :=
  Cov.tildeIso _ _ _ _ (fun A => (sectorMarked A).lift) fun {A B} f => by
    have h1 : ((deg ⋙ shiftFunctor).map f).hom =
        (Cov.shiftRep (Folder140_4Arcs.shift (leOfHom f))).hom := by
      change (Cov.shiftRep (-(-Folder140_4Arcs.shift (leOfHom f)))).hom = _
      rw [neg_neg]
    rw [h1]
    exact sectorMarked_map (leOfHom f)

/-! ## The equivalence (81) -/

/-- The degree is an equivalence of `Gr(𝒜)` with the group `ℤ`. -/
theorem degGr_isEquivalence : degGr.IsEquivalence := by
  let e : (deg.obj (pt 0) ⟶ deg.obj (pt 0)) ≃* Multiplicative ℤ :=
    MulEquiv.mk' (Equiv.refl _) fun a b => mul_comm (G := Multiplicative ℤ) b a
  refine (lift_isEquivalence_iff 0 (1 / 2) (by norm_num) (by norm_num) deg).2
    ⟨fun _ _ => ⟨(1 : Multiplicative ℤ)⟩, ⟨e⟩, (Subgroup.eq_top_iff' _).2 fun f => ?_⟩
  refine ⟨(e f).toAdd, e.injective ?_⟩
  have h1 : e (loopArc deg 0 (1 / 2) (by norm_num) (by norm_num)) = .ofAdd 1 := by
    rw [← map_loopArc]
    exact congrArg Multiplicative.ofAdd (dg_loopArc 0 (1 / 2) (by norm_num) (by norm_num))
  change e (loopArc deg 0 (1 / 2) _ _ ^ (e f).toAdd) = e f
  rw [map_zpow, h1, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]

variable {𝒮 : SpaceGerm.{0}} (i : Cov.punctured ≅ 𝒮)

/-- The transport of the universal coverings by an isomorphism of germs. -/
def transport : Cov.RevUniv Cov.punctured ⥤ Cov.RevUniv 𝒮 :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ Cov.pullback i.inv)
    fun D => Cov.isUniversal_pb D.property

theorem transport_isEquivalence : (transport i).IsEquivalence := by
  have h1 := Cov.pullback_isEquivalence i.inv
  have h2 : (ObjectProperty.ι (Cov.IsUniversal (𝒮 := Cov.punctured)) ⋙
    Cov.pullback i.inv).Full := inferInstance
  have h3 : (ObjectProperty.ι (Cov.IsUniversal (𝒮 := Cov.punctured)) ⋙
    Cov.pullback i.inv).Faithful := inferInstance
  exact
    { faithful := ⟨fun h => h3.map_injective (congrArg (fun k => k.hom) h)⟩
      full := ⟨fun f => by
        obtain ⟨g, hg⟩ := h2.map_surjective f.hom
        exact ⟨g, by ext1; exact hg⟩⟩
      essSurj := ⟨fun D => ⟨expUniv, by
        obtain ⟨f⟩ := ((transport i).obj expUniv).property.nonempty_hom D.property
        exact ⟨(Groupoid.isoEquivHom _ _).symm (ObjectProperty.homMk f)⟩⟩⟩ }

/-- The functor (88) for a germ `𝒮` with an isomorphism `i` of the punctured germ of `ℂ` at `0` with
`𝒮`. On page 258, `i` comes from a local isomorphism of the tangent plane at `x` with `X`. -/
@[montpellier "140-4, 258"]
def sectorsOver : Arc ⥤ Over 𝒮 := sectors ⋙ Over.map i.hom

lemma oneConnected_sectorsOver (A : Arc) : Cov.OneConnected ((sectorsOver i).obj A).left :=
  oneConnected_sector A

/-- The functor (87), page 257, from the ordered set of the arcs to the universal coverings of `𝒮`,
for a choice `D` of a universal covering of `𝒮` with a lift of each sector. -/
@[montpellier "140-4, 257"]
abbrev psi (D : ∀ A, Cov.Marked ((sectorsOver i).obj A)) : Arc ⥤ Cov.RevUniv 𝒮 :=
  Cov.tilde (sectorsOver i) (oneConnected_sectorsOver i) D

/-- The image of a sector of `𝒮` by the inverse of `i`. -/
def sectorBack (A : Arc) : (Over.map i.inv).obj ((sectorsOver i).obj A) ⟶ sectors.obj A :=
  Over.homMk (𝟙 _) <| by
    change 𝟙 _ ≫ (sectors.obj A).hom = ((sectors.obj A).hom ≫ i.hom) ≫ i.inv
    rw [Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]

lemma sectorBack_naturality {A B : Arc} (f : A ⟶ B) :
    (Over.map i.inv).map ((sectorsOver i).map f) ≫ sectorBack i B =
      sectorBack i A ≫ sectors.map f :=
  Over.OverMorphism.ext ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The lift of a sector of `𝒮` defined by a lift of the sector of `ℂ`. -/
def backLift {A : Arc} (l : sectors.obj A ⟶ Cov.toOver.obj Cov.expCov) :
    (sectorsOver i).obj A ⟶ Cov.toOver.obj (Cov.pb i.inv Cov.expCov) :=
  (Cov.homEquivPb i.inv Cov.expCov _).symm (sectorBack i A ≫ l)

lemma backLift_comp {A B : Arc} (f : A ⟶ B) (g : Cov.expCov ⟶ Cov.expCov)
    (l : sectors.obj A ⟶ Cov.toOver.obj Cov.expCov)
    (l' : sectors.obj B ⟶ Cov.toOver.obj Cov.expCov)
    (h : l ≫ Cov.toOver.map g = sectors.map f ≫ l') :
    backLift i l ≫ Cov.toOver.map (Cov.pbHom i.inv g) = (sectorsOver i).map f ≫ backLift i l' := by
  apply (Cov.homEquivPb i.inv Cov.expCov _).injective
  have h1 := (Cov.homEquivPb i.inv Cov.expCov _).apply_symm_apply (sectorBack i A ≫ l)
  have h2 := (Cov.homEquivPb i.inv Cov.expCov _).apply_symm_apply (sectorBack i B ≫ l')
  rw [Cov.homEquivPb_naturality, backLift, h1, Category.assoc, h, ← Category.assoc,
    ← sectorBack_naturality, Category.assoc, ← h2, Cov.homEquivPb_apply, Cov.homEquivPb_apply,
    Functor.map_comp, Category.assoc]
  rfl

/-- The functor (87) is isomorphic to the degree, followed by the translations of the
exponential and the transport by `i`. -/
def psiIso (D : ∀ A, Cov.Marked ((sectorsOver i).obj A)) :
    psi i D ≅ (deg ⋙ shiftFunctor) ⋙ transport i :=
  Cov.tildeIso _ _ _ _ (fun A => backLift i (sectorMarked A).lift) fun {A B} f => by
    have h1 : ((deg ⋙ shiftFunctor).map f).hom =
        (Cov.shiftRep (Folder140_4Arcs.shift (leOfHom f))).hom := by
      change (Cov.shiftRep (-(-Folder140_4Arcs.shift (leOfHom f)))).hom = _
      rw [neg_neg]
    refine (congrArg (fun k => backLift i (sectorMarked A).lift ≫
      Cov.toOver.map (Cov.pbHom i.inv k)) h1).trans ?_
    exact backLift_comp i f _ _ _ (sectorMarked_map (leOfHom f))

/-- (81), pages 255 and 259, on `Gr(𝒜)`: the functor from the groupoid of the arcs to that of the
universal coverings of `𝒮`, defined by (87), is an equivalence. Here `𝒮` is a germ with an
isomorphism of the punctured germ of `ℂ` at `0` with it. -/
@[montpellier "140-4, 255", montpellier "140-4, 259"]
theorem theta_isEquivalence (D : ∀ A, Cov.Marked ((sectorsOver i).obj A)) :
    (FreeGroupoid.lift (psi i D)).IsEquivalence := by
  have h1 := degGr_isEquivalence
  have h2 := shiftFunctor_isEquivalence
  have h3 := transport_isEquivalence i
  have h4 : (FreeGroupoid.lift (deg ⋙ shiftFunctor)).IsEquivalence := by
    rw [FreeGroupoid.lift_comp]
    exact inferInstanceAs (degGr ⋙ shiftFunctor).IsEquivalence
  have h5 : (FreeGroupoid.lift ((deg ⋙ shiftFunctor) ⋙ transport i)).IsEquivalence := by
    rw [FreeGroupoid.lift_comp]
    infer_instance
  exact Functor.isEquivalence_of_iso (FreeGroupoid.liftNatIso _ _
    (eqToIso (FreeGroupoid.lift_spec _) ≪≫ psiIso i D ≪≫
      eqToIso (FreeGroupoid.lift_spec _).symm)).symm

/-- (81) for a point `x` of a topological surface: a chart defines sectors at `x`, and the functor
from the groupoid of the arcs to that of the universal coverings of `D_x*` is an equivalence. -/
@[montpellier "140-4, 255", montpellier "140-4, 259"]
theorem theta_surface (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] (x : X)
    (D : ∀ A, Cov.Marked ((sectorsOver (Cov.surfaceIso X x).symm).obj A)) :
    (FreeGroupoid.lift (psi (Cov.surfaceIso X x).symm D)).IsEquivalence :=
  theta_isEquivalence _ D

/-- The equivalence (81), on the fundamental groupoid of the circle: page 255 writes it `Θ`. The
fundamental groupoid is identified with `Gr(𝒜)` by (84) and (85), page 256. -/
@[montpellier "140-4, 255"]
def theta (D : ∀ A, Cov.Marked ((sectorsOver i).obj A)) :
    FundamentalGroupoid Circle ⥤ Cov.RevUniv 𝒮 :=
  have := circleFunctor_isEquivalence
  (FreeGroupoid.lift circleFunctor).inv ⋙ FreeGroupoid.lift (psi i D)

/-- (81), page 255: `Θ` is an equivalence. -/
@[montpellier "140-4, 255", montpellier "140-4, 259"]
theorem theta_isEquivalence' (D : ∀ A, Cov.Marked ((sectorsOver i).obj A)) :
    (theta i D).IsEquivalence := by
  have h1 := circleFunctor_isEquivalence
  have h2 := theta_isEquivalence i D
  exact inferInstanceAs ((FreeGroupoid.lift circleFunctor).inv ⋙
    FreeGroupoid.lift (psi i D)).IsEquivalence

end Grothendieck.Folder140_4Germs
