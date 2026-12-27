/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder88Cells
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Grothendieck.Attr

/-!
# Folder 88, pages 12 to 14: the types `(1, 2)` and `(2, 1)`

The spherical list (a) of page 14 contains the types `(1, 2)` and `(2, 1)`. For them there is no
triangle, and they are not in `Folder88Geodesic`. Here they are realised on the sphere: `(1, 2)` by
an arc of a great circle with its two ends, `(2, 1)` by a great circle with one point.

## Main results

* `arc_isCellularMap`, `circle_isCellularMap`: these are cellular maps on the sphere.
* `arcAct_faithful`, `circleAct_faithful`: `Γ_{1,2}` and `Γ_{2,1}` act faithfully on the sphere by
  two orthogonal reflections, and preserve the map.
* `p13_similarity_fails`: b) of page 13 is false for `(1, 2)`.

## Where the page differs

Read on the facsimile, pages 12 to 14. The spherical list (a) of page 14 is written `p = 2` with
`1 ≤ q < +∞`, `q = 2` with `1 ≤ p < +∞`, and five more types; so it contains `(1, 2)`. By b) of page
13 two geodesic maps of the same type on normalised surfaces would be isometric. For `(1, 2)` they
are not: the arc may have any length between `0` and `2π`, and two arcs of different lengths are not
isometric. This is the only spherical type for which the length of the edges is not determined.

## References

* A. Grothendieck, folder 88, pages 12 to 14, facsimile; transcription
  `transcripts/88/batch-01.fr.tex`

The proofs were produced by an AI and are checked by Lean; no person has reviewed them. No claim of
novelty is made.
-/

@[expose] public section

namespace Grothendieck.Folder88.Maps

open Real

/-! ### The arc and the circle -/

/-- The arc of great circle `y = 0`, `z ≥ c` of the sphere. -/
def arc (c : ℝ) : Set Sphere.S2 := {x | x.val 1 = 0 ∧ c ≤ x.val 2}

/-- The ends of the arc. -/
def arcEnds (c : ℝ) : Set Sphere.S2 := {x | x.val 1 = 0 ∧ x.val 2 = c}

theorem sq_add_sq_add_sq (x : Sphere.S2) : x.val 0 ^ 2 + x.val 1 ^ 2 + x.val 2 ^ 2 = 1 := by
  have h := Sphere.inner_self x
  rw [PiLp.inner_apply, Fin.sum_univ_three] at h
  simp only [RCLike.inner_apply, conj_trivial] at h
  linarith

/-- A point of the sphere given by its coordinates. -/
def spherePoint (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) : Sphere.S2 :=
  ⟨!₂[x, y, z], by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, one_pow, ← h]
    simp⟩

theorem ext_coord {x y : Sphere.S2} (h0 : x.val 0 = y.val 0) (h1 : x.val 1 = y.val 1)
    (h2 : x.val 2 = y.val 2) : x = y :=
  Subtype.ext (PiLp.ext fun i => by fin_cases i <;> assumption)

/-- A map to the sphere with continuous coordinates is continuous. -/
theorem continuous_spherePoint {E : Type*} [TopologicalSpace E] {f g k : E → ℝ}
    (h : ∀ v, f v ^ 2 + g v ^ 2 + k v ^ 2 = 1) (hf : Continuous f) (hg : Continuous g)
    (hk : Continuous k) : Continuous fun v => spherePoint (f v) (g v) (k v) (h v) :=
  (continuous_vec hf hg hk).subtype_mk _

/-- The slit plane is homeomorphic to the plane. -/
theorem exists_homeomorph_slit :
    Nonempty ({v : ℝ × ℝ | 0 < v.1 ∨ v.2 ≠ 0} ≃ₜ ℂ) := by
  obtain ⟨e⟩ := exists_homeomorph_of_convex (C := Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π)
    ((convex_Ioi 0).prod (convex_Ioo _ _)) (isOpen_Ioi.prod isOpen_Ioo)
    ⟨(1, 0), ⟨one_pos, neg_lt_zero.2 pi_pos, pi_pos⟩⟩
  exact ⟨((Homeomorph.setCongr (by ext v; simp [polarCoord_source])).trans
    polarCoord.toHomeomorphSourceTarget).trans
      ((Homeomorph.setCongr polarCoord_target).trans
        (e.trans Complex.equivRealProdCLM.symm.toHomeomorph))⟩

section Arc

variable {c r : ℝ} (hr : 0 < r) (hr2 : r ^ 2 = 1 - c ^ 2)

theorem mem_compl_arc (x : Sphere.S2) : x ∈ (arc c)ᶜ ↔ x.val 2 < c ∨ x.val 1 ≠ 0 := by
  rw [arc, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le, or_comm]

/-- The stereographic projection from the end `(r, 0, c)` of the arc. -/
noncomputable def arcChart (c r : ℝ) (x : Sphere.S2) : ℝ × ℝ :=
  ((c - x.val 2) / (1 - (r * x.val 0 + c * x.val 2)),
    x.val 1 / (1 - (r * x.val 0 + c * x.val 2)))

theorem arc_denom_pos (c r : ℝ) (v : ℝ × ℝ) : 0 < ((v.1 - c) / r) ^ 2 + v.2 ^ 2 + 1 := by
  positivity

include hr2 in
theorem chart_denom_pos (x : Sphere.S2) (hx : x ∈ (arc c)ᶜ) :
    0 < 1 - (r * x.val 0 + c * x.val 2) := by
  have h1 := sq_add_sq_add_sq x
  have h2 : (r * x.val 0 + c * x.val 2) ^ 2 + (c * x.val 0 - r * x.val 2) ^ 2 +
      x.val 1 ^ 2 = 1 := by
    linear_combination h1 + (x.val 0 ^ 2 + x.val 2 ^ 2) * hr2
  by_contra! h3
  have h4 : x.val 1 ^ 2 = 0 := by nlinarith [sq_nonneg (c * x.val 0 - r * x.val 2)]
  have h5 : (c * x.val 0 - r * x.val 2) ^ 2 = 0 := by
    nlinarith [sq_nonneg (c * x.val 0 - r * x.val 2), sq_nonneg (x.val 1)]
  have h4' := pow_eq_zero_iff two_ne_zero |>.1 h4
  have h5' := pow_eq_zero_iff two_ne_zero |>.1 h5
  have h6 : (r * x.val 0 + c * x.val 2) = 1 := by nlinarith
  have h7 : x.val 2 = c := by linear_combination c * h6 - r * h5' - x.val 2 * hr2
  rcases (mem_compl_arc x).1 hx with h8 | h8
  exacts [h8.ne h7, h8 h4']

/-- The inverse of the stereographic projection. -/
noncomputable def arcPoint (hr2 : r ^ 2 = 1 - c ^ 2) (v : ℝ × ℝ) : Sphere.S2 :=
  spherePoint
    (((((v.1 - c) / r) ^ 2 + v.2 ^ 2 - 1) * r + 2 * ((v.1 - c) / r) * c) /
      (((v.1 - c) / r) ^ 2 + v.2 ^ 2 + 1))
    (2 * v.2 / (((v.1 - c) / r) ^ 2 + v.2 ^ 2 + 1))
    (((((v.1 - c) / r) ^ 2 + v.2 ^ 2 - 1) * c - 2 * ((v.1 - c) / r) * r) /
      (((v.1 - c) / r) ^ 2 + v.2 ^ 2 + 1)) (by
      have := arc_denom_pos c r v
      generalize (v.1 - c) / r = u at *
      rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, div_eq_one_iff_eq (by positivity)]
      linear_combination ((u ^ 2 + v.2 ^ 2 - 1) ^ 2 + 4 * u ^ 2) * hr2)

theorem arcPoint_zero (v : ℝ × ℝ) : (arcPoint hr2 v).val 0 =
    ((((v.1 - c) / r) ^ 2 + v.2 ^ 2 - 1) * r + 2 * ((v.1 - c) / r) * c) /
      (((v.1 - c) / r) ^ 2 + v.2 ^ 2 + 1) := rfl

theorem arcPoint_one (v : ℝ × ℝ) : (arcPoint hr2 v).val 1 =
    2 * v.2 / (((v.1 - c) / r) ^ 2 + v.2 ^ 2 + 1) := rfl

theorem arcPoint_two (v : ℝ × ℝ) : (arcPoint hr2 v).val 2 =
    ((((v.1 - c) / r) ^ 2 + v.2 ^ 2 - 1) * c - 2 * ((v.1 - c) / r) * r) /
      (((v.1 - c) / r) ^ 2 + v.2 ^ 2 + 1) := rfl

theorem arcPoint_denom (v : ℝ × ℝ) :
    1 - (r * (arcPoint hr2 v).val 0 + c * (arcPoint hr2 v).val 2) =
      2 / (((v.1 - c) / r) ^ 2 + v.2 ^ 2 + 1) := by
  have := arc_denom_pos c r v
  rw [arcPoint_zero, arcPoint_two]
  generalize (v.1 - c) / r = u at *
  rw [mul_div_assoc', mul_div_assoc', ← add_div, one_sub_div this.ne', div_left_inj₀ this.ne']
  linear_combination -(u ^ 2 + v.2 ^ 2 - 1) * hr2

include hr in
theorem sub_arcPoint_two (v : ℝ × ℝ) : c - (arcPoint hr2 v).val 2 =
    2 * v.1 / (((v.1 - c) / r) ^ 2 + v.2 ^ 2 + 1) := by
  have := arc_denom_pos c r v
  have h1 : (v.1 - c) / r * r = v.1 - c := div_mul_cancel₀ _ hr.ne'
  rw [arcPoint_two]
  generalize (v.1 - c) / r = u at *
  rw [eq_div_iff this.ne', sub_mul, div_mul_cancel₀ _ this.ne']
  linear_combination 2 * h1

include hr in
theorem arcChart_arcPoint (v : ℝ × ℝ) : arcChart c r (arcPoint hr2 v) = v := by
  have := arc_denom_pos c r v
  refine Prod.ext ?_ ?_
  · change (c - (arcPoint hr2 v).val 2) / _ = _
    rw [arcPoint_denom, sub_arcPoint_two hr]
    field_simp
  · change (arcPoint hr2 v).val 1 / _ = _
    rw [arcPoint_denom, arcPoint_one]
    field_simp

include hr in
theorem arcPoint_arcChart (x : Sphere.S2) (hx : x ∈ (arc c)ᶜ) :
    arcPoint hr2 (arcChart c r x) = x := by
  have h1 := sq_add_sq_add_sq x
  have h2 := chart_denom_pos hr2 x hx
  have hv : ((arcChart c r x).1 - c) / r = (c * x.val 0 - r * x.val 2) /
      (1 - (r * x.val 0 + c * x.val 2)) := by
    change ((c - x.val 2) / (1 - (r * x.val 0 + c * x.val 2)) - c) / r = _
    rw [div_sub' h2.ne', div_div, div_eq_div_iff (mul_pos h2 hr).ne' h2.ne']
    linear_combination (1 - (r * x.val 0 + c * x.val 2)) * x.val 2 * hr2
  have hu : (arcChart c r x).2 = x.val 1 / (1 - (r * x.val 0 + c * x.val 2)) := rfl
  have hNx : (((arcChart c r x).1 - c) / r) ^ 2 + (arcChart c r x).2 ^ 2 + 1 =
      2 / (1 - (r * x.val 0 + c * x.val 2)) := by
    rw [hv, hu, div_pow, div_pow, ← add_div, div_add_one (pow_pos h2 2).ne',
      div_eq_div_iff (pow_pos h2 2).ne' h2.ne']
    linear_combination (1 - (r * x.val 0 + c * x.val 2)) *
      (h1 + (x.val 0 ^ 2 + x.val 2 ^ 2) * hr2)
  have hNx' : (((arcChart c r x).1 - c) / r) ^ 2 + (arcChart c r x).2 ^ 2 - 1 =
      2 / (1 - (r * x.val 0 + c * x.val 2)) - 2 := by linarith
  clear hx h1
  have he := mul_inv_cancel₀ h2.ne'
  refine ext_coord ?_ ?_ ?_
  · rw [arcPoint_zero, hNx, hNx', hv, div_eq_iff (by positivity), div_eq_mul_inv, div_eq_mul_inv]
    linear_combination 2 * (1 - (r * x.val 0 + c * x.val 2))⁻¹ * x.val 0 * hr2 + 2 * r * he
  · rw [arcPoint_one, hNx, hu, mul_div_assoc', div_div_div_cancel_right₀ h2.ne',
      mul_div_cancel_left₀ _ two_ne_zero]
  · rw [arcPoint_two, hNx, hNx', hv, div_eq_iff (by positivity), div_eq_mul_inv, div_eq_mul_inv]
    linear_combination 2 * (1 - (r * x.val 0 + c * x.val 2))⁻¹ * x.val 2 * hr2 + 2 * c * he

include hr2 in
theorem continuousOn_arcChart : ContinuousOn (arcChart c r) (arc c)ᶜ := by
  have h0 := continuous_coord 0
  have h1 := continuous_coord 1
  have h2 := continuous_coord 2
  refine ContinuousOn.prodMk ?_ ?_ <;>
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => (chart_denom_pos hr2 x hx).ne'

theorem continuous_arcPoint : Continuous (arcPoint hr2) := by
  refine continuous_spherePoint _ ?_ ?_ ?_ <;>
    refine Continuous.div (by fun_prop) (by fun_prop) fun v => (arc_denom_pos c r v).ne'

include hr2 in
theorem arcChart_mem (x : Sphere.S2) (hx : x ∈ (arc c)ᶜ) :
    arcChart c r x ∈ {v : ℝ × ℝ | 0 < v.1 ∨ v.2 ≠ 0} := by
  have hd := chart_denom_pos hr2 x hx
  rcases (mem_compl_arc x).1 hx with h | h
  · exact Or.inl (div_pos (sub_pos.2 h) hd)
  · exact Or.inr (div_ne_zero h hd.ne')

include hr in
theorem arcPoint_mem (v : ℝ × ℝ) (hv : 0 < v.1 ∨ v.2 ≠ 0) : arcPoint hr2 v ∈ (arc c)ᶜ := by
  refine (mem_compl_arc _).2 ?_
  have := arc_denom_pos c r v
  rcases hv with h | h
  · left
    rw [← sub_pos, sub_arcPoint_two hr]
    exact div_pos (mul_pos two_pos h) this
  · right
    rw [arcPoint_one]
    exact div_ne_zero (mul_ne_zero two_ne_zero h) this.ne'

/-- The complement of the arc and the slit plane. -/
noncomputable def arcHomeomorph : ↥(arc c)ᶜ ≃ₜ {v : ℝ × ℝ | 0 < v.1 ∨ v.2 ≠ 0} where
  toFun x := ⟨arcChart c r x.val, arcChart_mem hr2 x.val x.property⟩
  invFun v := ⟨arcPoint hr2 v.val, arcPoint_mem hr hr2 v.val v.property⟩
  left_inv x := Subtype.ext (arcPoint_arcChart hr hr2 x.val x.property)
  right_inv v := Subtype.ext (arcChart_arcPoint hr hr2 v.val)
  continuous_toFun :=
    (continuousOn_iff_continuous_domRestrict.1 (continuousOn_arcChart hr2)).subtype_mk _
  continuous_invFun := ((continuous_arcPoint hr2).comp continuous_subtypeVal).subtype_mk _

include hr hr2 in
/-- The complement of the arc is a cell. -/
theorem exists_homeomorph_compl_arc : Nonempty (↥(arc c)ᶜ ≃ₜ ℂ) :=
  exists_homeomorph_slit.map (arcHomeomorph hr hr2).trans

end Arc

/-- Two sets exchanged by two inverse continuous maps are homeomorphic. -/
theorem nonempty_homeomorph {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {F : Set X}
    {C : Set E} (a : X → E) (b : E → X) (ha : ContinuousOn a F) (hb : ContinuousOn b C)
    (h1 : ∀ x ∈ F, a x ∈ C) (h2 : ∀ v ∈ C, b v ∈ F) (h3 : ∀ x ∈ F, b (a x) = x)
    (h4 : ∀ v ∈ C, a (b v) = v) : Nonempty (F ≃ₜ C) :=
  ⟨{  toFun := fun x => ⟨a x.val, h1 x.val x.property⟩
      invFun := fun v => ⟨b v.val, h2 v.val v.property⟩
      left_inv := fun x => Subtype.ext (h3 x.val x.property)
      right_inv := fun v => Subtype.ext (h4 v.val v.property)
      continuous_toFun := (continuousOn_iff_continuous_domRestrict.1 ha).subtype_mk _
      continuous_invFun := (continuousOn_iff_continuous_domRestrict.1 hb).subtype_mk _ }⟩

/-- The point of the great circle `y = 0` with stereographic coordinate `t`. -/
noncomputable def edgePoint (t : ℝ) : Sphere.S2 :=
  spherePoint (2 * t / (1 + t ^ 2)) 0 ((1 - t ^ 2) / (1 + t ^ 2)) (by
    have : (1 + t ^ 2) ≠ 0 := by positivity
    field_simp
    ring)

theorem edgePoint_zero (t : ℝ) : (edgePoint t).val 0 = 2 * t / (1 + t ^ 2) := rfl

theorem edgePoint_two (t : ℝ) : (edgePoint t).val 2 = (1 - t ^ 2) / (1 + t ^ 2) := rfl

theorem continuous_edgePoint : Continuous edgePoint := by
  refine continuous_spherePoint _ ?_ continuous_const ?_ <;>
    refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_ <;> positivity

theorem edgePoint_eq {x : Sphere.S2} (hx1 : x.val 1 = 0) (hp : 0 < 1 + x.val 2) :
    edgePoint (x.val 0 / (1 + x.val 2)) = x := by
  have h := sq_add_sq_add_sq x
  rw [hx1] at h
  have h3 : 1 + (x.val 0 / (1 + x.val 2)) ^ 2 = 2 / (1 + x.val 2) := by
    field_simp
    linarith
  have h4 : 1 - (x.val 0 / (1 + x.val 2)) ^ 2 = 2 - 2 / (1 + x.val 2) := by linarith
  refine ext_coord ?_ hx1.symm ?_
  · rw [edgePoint_zero, h3]
    field_simp
  · rw [edgePoint_two, h3, h4]
    field_simp
    ring

/-- The edge of the arc, or the circle without its point, is a cell: stereographic projection from
the point `(0, 0, -1)`. -/
theorem exists_homeomorph_edge {c : ℝ} (hc : -1 ≤ c) (hc1 : c < 1) :
    Nonempty ({x : Sphere.S2 | x.val 1 = 0 ∧ c < x.val 2} ≃ₜ ℝ) := by
  have hconv : Convex ℝ {t : ℝ | (1 + c) * t ^ 2 < 1 - c} := by
    have h := ((even_two.convexOn_pow (𝕜 := ℝ)).smul (by linarith : 0 ≤ 1 + c)).convex_lt (1 - c)
    simpa using h
  obtain ⟨e⟩ := exists_homeomorph_of_convex hconv
    (isOpen_lt (by fun_prop) continuous_const) ⟨0, by simpa using hc1⟩
  have hN : ∀ t : ℝ, 0 < 1 + t ^ 2 := fun t => by positivity
  have h0 := continuous_coord 0
  have h2 := continuous_coord 2
  have key : Nonempty ({x : Sphere.S2 | x.val 1 = 0 ∧ c < x.val 2} ≃ₜ
      {t : ℝ | (1 + c) * t ^ 2 < 1 - c}) := by
    refine nonempty_homeomorph (fun x => x.val 0 / (1 + x.val 2)) edgePoint
      (h0.continuousOn.div (continuous_const.add h2).continuousOn ?_)
      continuous_edgePoint.continuousOn ?_ ?_ ?_ ?_
    · rintro x ⟨-, hx⟩
      linarith
    · rintro x ⟨hx1, hx⟩
      have h := sq_add_sq_add_sq x
      have hp : 0 < 1 + x.val 2 := by linarith
      rw [hx1] at h
      change (1 + c) * (x.val 0 / (1 + x.val 2)) ^ 2 < 1 - c
      rw [div_pow, mul_div_assoc', div_lt_iff₀ (pow_pos hp 2)]
      have h5 : x.val 0 ^ 2 = (1 + x.val 2) * (1 - x.val 2) := by linarith
      rw [h5]
      nlinarith [mul_pos hp (sub_pos.2 hx)]
    · intro t ht
      change (1 + c) * t ^ 2 < 1 - c at ht
      refine ⟨rfl, ?_⟩
      rw [edgePoint_two, lt_div_iff₀ (hN t)]
      linarith
    · rintro x ⟨hx1, hx⟩
      exact edgePoint_eq hx1 (by linarith)
    · intro t _
      have := (hN t).ne'
      change (edgePoint t).val 0 / (1 + (edgePoint t).val 2) = t
      rw [edgePoint_zero, edgePoint_two]
      field_simp
      ring
  exact key.map fun k => k.trans e

theorem arc_diff_arcEnds (c : ℝ) :
    arc c \ arcEnds c = {x : Sphere.S2 | x.val 1 = 0 ∧ c < x.val 2} := by
  ext x
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, lt_of_le_of_ne h2 fun h => h3 ⟨h1, h.symm⟩⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, h2.le⟩, fun h => h2.ne' h.2⟩

theorem arcEnds_finite (c : ℝ) : (arcEnds c).Finite := by
  have h : ∀ x ∈ arcEnds c, x.val 0 = √(1 - c ^ 2) ∨ x.val 0 = -√(1 - c ^ 2) := by
    rintro x ⟨h1, h2⟩
    have h := sq_add_sq_add_sq x
    rw [h1, h2] at h
    rw [← sq_eq_sq_iff_eq_or_eq_neg, sq_sqrt (by nlinarith [sq_nonneg (x.val 0)])]
    linarith
  refine Set.Finite.of_finite_image (f := fun x : Sphere.S2 => x.val 0)
    (((Set.finite_singleton (-√(1 - c ^ 2))).insert (√(1 - c ^ 2))).subset
      (Set.image_subset_iff.2 h)) ?_
  rintro x ⟨h1, h2⟩ y ⟨h3, h4⟩ hxy
  exact ext_coord hxy (h1.trans h3.symm) (h2.trans h4.symm)

theorem isPreconnected_of_homeomorph {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [PreconnectedSpace E] {F : Set X} (e : F ≃ₜ E) : IsPreconnected F :=
  isPreconnected_iff_preconnectedSpace.2 
    (e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous)

theorem arc_cellular_of_face {c : ℝ} (hc : -1 ≤ c) (hc1 : c < 1)
    (hf : ∀ x ∈ (arc c)ᶜ, Nonempty (connectedComponentIn (arc c)ᶜ x ≃ₜ ℂ)) :
    IsCellularMap (arc c) (arcEnds c) := by
  have he := exists_homeomorph_edge hc hc1
  rw [← arc_diff_arcEnds] at he
  have hcc : ∀ x ∈ arc c \ arcEnds c,
      connectedComponentIn (arc c \ arcEnds c) x = arc c \ arcEnds c := fun x hx =>
    (isPreconnected_of_homeomorph he.some).connectedComponentIn hx
  exact {
    isClosed := (isClosed_eq (continuous_coord 1) continuous_const).inter
      (isClosed_le continuous_const (continuous_coord 2))
    subset := fun x hx => ⟨hx.1, hx.2.ge⟩
    locallyFinite := fun x => ⟨Set.univ, Filter.univ_mem, (arcEnds_finite c).inter_of_right _⟩
    face := hf
    edge_open := fun x hx => by
      refine ⟨{y | c < y.val 2}, isOpen_lt continuous_const (continuous_coord 2), ?_⟩
      rw [hcc x hx, arc_diff_arcEnds]
      ext y
      exact ⟨fun h => ⟨⟨h.1, h.2.le⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    edge := fun x hx => by
      rw [hcc x hx]
      exact he }

/-- **The type `(1, 2)`**: an arc of a great circle with its two ends is a cellular map on the
sphere, with one face, one edge and two vertices. Its length may be any number between `0` and
`2π`. -/
@[montpellier "88, 14"]
theorem arc_isCellularMap {c : ℝ} (hc : -1 < c) (hc1 : c < 1) :
    IsCellularMap (arc c) (arcEnds c) := by
  have h0 : 0 < 1 - c ^ 2 := by nlinarith
  have he := exists_homeomorph_compl_arc (sqrt_pos.2 h0) (sq_sqrt h0.le)
  refine arc_cellular_of_face hc.le hc1 fun x hx => ?_
  rw [(isPreconnected_of_homeomorph he.some).connectedComponentIn hx]
  exact he

/-- A half-sphere is a cell. -/
theorem exists_homeomorph_half {ε : ℝ} (hε : ε ^ 2 = 1) :
    Nonempty ({x : Sphere.S2 | 0 < ε * x.val 1} ≃ₜ ℂ) := by
  have hε0 : ε ≠ 0 := fun h => by simp [h] at hε
  let w : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun v => !₂[ε * v.1, ε, ε * v.2]
  have hw : ∀ v, w v ≠ 0 := fun v h => hε0 (congrFun (congrArg WithLp.ofLp h) 1)
  have hwc : Continuous w := continuous_vec (by fun_prop) (by fun_prop) (by fun_prop)
  have h0 := continuous_coord 0
  have h1 := continuous_coord 1
  have h2 := continuous_coord 2
  have hne : ∀ x : Sphere.S2, 0 < ε * x.val 1 → x.val 1 ≠ 0 := fun x hx h => by
    rw [h, mul_zero] at hx
    exact hx.false
  have key : Nonempty ({x : Sphere.S2 | 0 < ε * x.val 1} ≃ₜ (Set.univ : Set (ℝ × ℝ))) := by
    refine nonempty_homeomorph (fun x => (x.val 0 / x.val 1, x.val 2 / x.val 1))
      (fun v => sphPoint (w v) (hw v))
      ((h0.continuousOn.div h1.continuousOn hne).prodMk (h2.continuousOn.div h1.continuousOn hne))
      (continuous_sphPoint hw hwc).continuousOn (fun _ _ => Set.mem_univ _) ?_ ?_ ?_
    · intro v _
      change 0 < ε * (sphPoint (w v) (hw v)).val 1
      rw [sphPoint_apply]
      change 0 < ε * (‖w v‖⁻¹ * ε)
      have h3 := inv_pos.2 (norm_pos_iff.2 (hw v))
      nlinarith
    · intro x hx
      have hx1 := hne x hx
      refine sphPoint_eq _ (c := ε / x.val 1) ?_ x (PiLp.ext fun i => ?_)
      · rw [← mul_div_mul_right _ _ hx1]
        exact div_pos hx (mul_self_pos.2 hx1)
      · rw [PiLp.smul_apply, smul_eq_mul]
        fin_cases i
        · change ε * (x.val 0 / x.val 1) = ε / x.val 1 * x.val 0
          ring
        · exact (div_mul_cancel₀ _ hx1).symm
        · change ε * (x.val 2 / x.val 1) = ε / x.val 1 * x.val 2
          ring
    · intro v _
      have h3 := (inv_pos.2 (norm_pos_iff.2 (hw v))).ne'
      refine Prod.ext ?_ ?_
      · change (‖w v‖⁻¹ * (ε * v.1)) / (‖w v‖⁻¹ * ε) = v.1
        rw [mul_div_mul_left _ _ h3, mul_div_cancel_left₀ _ hε0]
      · change (‖w v‖⁻¹ * (ε * v.2)) / (‖w v‖⁻¹ * ε) = v.2
        rw [mul_div_mul_left _ _ h3, mul_div_cancel_left₀ _ hε0]
  exact key.map fun k => (k.trans (Homeomorph.Set.univ _)).trans
    Complex.equivRealProdCLM.symm.toHomeomorph

/-- **The type `(2, 1)`**: a great circle with one point is a cellular map on the sphere, with two
faces, one edge and one vertex. Here `arc (-1)` is the whole circle `y = 0` and `arcEnds (-1)` is
the point `(0, 0, -1)`. -/
@[montpellier "88, 14"]
theorem circle_isCellularMap : IsCellularMap (arc (-1)) (arcEnds (-1)) := by
  have hm : ∀ x : Sphere.S2, x ∈ (arc (-1))ᶜ ↔ x.val 1 ≠ 0 := fun x => by
    rw [mem_compl_arc, or_iff_right]
    nlinarith [sq_add_sq_add_sq x, sq_nonneg (x.val 0), sq_nonneg (x.val 1)]
  have key : ∀ ε : ℝ, ε ^ 2 = 1 → ∀ x : Sphere.S2, 0 < ε * x.val 1 →
      Nonempty (connectedComponentIn (arc (-1))ᶜ x ≃ₜ ℂ) := fun ε hε x hx => by
    have he := exists_homeomorph_half hε
    have hsub : {x : Sphere.S2 | 0 < ε * x.val 1} ⊆ (arc (-1))ᶜ := fun y hy =>
      (hm y).2 fun h => by
        change 0 < ε * y.val 1 at hy
        rw [h, mul_zero] at hy
        exact hy.false
    have hxF := hsub hx
    have hcont := continuous_const (y := ε).mul (continuous_coord 1)
    suffices h : connectedComponentIn (arc (-1))ᶜ x = {x : Sphere.S2 | 0 < ε * x.val 1} by
      rwa [h]
    refine Set.Subset.antisymm ?_
      ((isPreconnected_of_homeomorph he.some).subset_connectedComponentIn hx hsub)
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (v := {x : Sphere.S2 | ε * x.val 1 < 0}) (isOpen_lt continuous_const hcont)
      (isOpen_lt hcont continuous_const) ?_ ?_ ⟨x, mem_connectedComponentIn hxF, hx⟩
    · exact Set.disjoint_left.2 fun y (h1 : 0 < ε * y.val 1) (h2 : ε * y.val 1 < 0) =>
        lt_asymm h1 h2
    · intro y hy
      have h1 := (hm y).1 (connectedComponentIn_subset _ _ hy)
      have hε0 : ε ≠ 0 := fun h => by simp [h] at hε
      exact (mul_ne_zero hε0 h1).lt_or_gt.symm
  refine arc_cellular_of_face le_rfl (by norm_num) fun x hx => ?_
  rcases ((hm x).1 hx).lt_or_gt with h | h
  · exact key (-1) (by norm_num) x (by linarith)
  · exact key 1 (by norm_num) x (by linarith)

/-! ### The groups -/

/-- The reflection of the sphere which changes the sign of the coordinate `i`. -/
noncomputable def flip (i : Fin 3) : Sphere.S2 ≃ᵢ Sphere.S2 :=
  Sphere.mirror (n := EuclideanSpace.single i 1) (by simp)

theorem flip_apply (i j : Fin 3) (x : Sphere.S2) :
    (flip i x).val j = if j = i then -x.val j else x.val j := by
  change x.val j - (2 * Sphere.form _ x) * (EuclideanSpace.single i (1 : ℝ)) j = _
  rw [Sphere.form, EuclideanSpace.inner_single_left, PiLp.single_apply, map_one, one_mul]
  split_ifs with h
  · rw [h]
    ring
  · ring

theorem flip_mul_self (i : Fin 3) : flip i * flip i = 1 :=
  IsometryEquiv.ext fun x => Subtype.ext (PiLp.ext fun j => by
    rw [IsometryEquiv.mul_apply, flip_apply, flip_apply, IsometryEquiv.coe_one, id]
    split_ifs
    exacts [neg_neg _, rfl])

theorem flip_mul_flip_sq (i j : Fin 3) : (flip i * flip j) ^ 2 = 1 := by
  have h : flip i * flip j = flip j * flip i :=
    IsometryEquiv.ext fun x => Subtype.ext (PiLp.ext fun k => by
      rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, flip_apply, flip_apply, flip_apply,
        flip_apply]
      split_ifs <;> rfl)
  rw [sq, mul_assoc, ← mul_assoc (flip j), ← h, mul_assoc, flip_mul_self, mul_one,
    flip_mul_self]

/-- The action of `Γ_{1,2}` on the sphere: `s₀` exchanges the ends of the arc, `s₁ = s₂` exchanges
its two sides. -/
noncomputable def arcAct : GammaPQ 1 2 →* (Sphere.S2 ≃ᵢ Sphere.S2) :=
  lift ![flip 0, flip 1, flip 1] (fun i => by fin_cases i <;> exact flip_mul_self _)
    (flip_mul_flip_sq 0 1) (by rw [pow_one]; exact flip_mul_self 1) (flip_mul_flip_sq 0 1)

/-- The action of `Γ_{2,1}` on the sphere: `s₀ = s₁` exchanges the two directions of the circle at
its point, `s₂` exchanges the two faces. -/
noncomputable def circleAct : GammaPQ 2 1 →* (Sphere.S2 ≃ᵢ Sphere.S2) :=
  lift ![flip 0, flip 0, flip 1] (fun i => by fin_cases i <;> exact flip_mul_self _)
    (flip_mul_flip_sq 0 1) (flip_mul_flip_sq 0 1) (by rw [pow_one]; exact flip_mul_self 0)

/-- A criterion of injectivity on a group of order at most four. -/
theorem injective_of_klein {G H : Type*} [Group G] [Group H] {a b : G}
    (hG : Subgroup.closure {a, b} = ⊤) (ha : a * a = 1) (hb : b * b = 1) (hab : (a * b) ^ 2 = 1)
    (f : G →* H) (h1 : f a ≠ 1) (h2 : f b ≠ 1) (h3 : f (a * b) ≠ 1) : Function.Injective f := by
  refine (injective_iff_map_eq_one f).2 fun g hg => ?_
  have h4 : (a * b) ^ (2 : ℤ) = 1 := by exact_mod_cast hab
  obtain ⟨n, h⟩ := mem_closure_involutions ha hb (hG ▸ Subgroup.mem_top g)
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
  · rw [zpow_mul, h4, one_zpow, one_mul] at h
    rcases h with rfl | rfl
    exacts [rfl, absurd hg h1]
  · rw [zpow_add_one, zpow_mul, h4, one_zpow, one_mul] at h
    rcases h with rfl | rfl
    · exact absurd hg h3
    · rw [map_mul, map_mul] at hg
      have h5 := congrArg f ha
      rw [map_mul, map_one] at h5
      refine absurd ?_ h2
      calc f b = f a * f a * f b * (f a * f a) := by rw [h5, one_mul, mul_one]
        _ = f a * (f a * f b * f a) * f a := by group
        _ = 1 := by rw [hg, mul_one, h5]

theorem flip_ne_one (i : Fin 3) : flip i ≠ 1 := fun h => by
  let x : Sphere.S2 := ⟨EuclideanSpace.single i 1, by simp⟩
  have h1 := congrArg (fun y : Sphere.S2 => y.val i) (DFunLike.congr_fun h x)
  change (flip i x).val i = x.val i at h1
  rw [flip_apply, ite_eq_left rfl] at h1
  have h2 : x.val i = 1 := by simp [x]
  rw [h2] at h1
  norm_num at h1

theorem flip_mul_flip_ne_one : flip 0 * flip 1 ≠ 1 := fun h => by
  let x : Sphere.S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have h1 := congrArg (fun y : Sphere.S2 => y.val 0) (DFunLike.congr_fun h x)
  change (flip 0 (flip 1 x)).val 0 = x.val 0 at h1
  have h2 : x.val 0 = 1 := by simp [x]
  rw [flip_apply, flip_apply, h2] at h1
  norm_num at h1

theorem s_one_two : s 1 2 1 = s 1 2 2 := by
  have h := s_one_mul_two_pow 1 2
  rw [pow_one, mul_eq_one_iff_eq_inv, s_inv] at h
  exact h

theorem s_two_one : s 2 1 0 = s 2 1 1 := by
  have h := s_zero_mul_one_pow 2 1
  rw [pow_one, mul_eq_one_iff_eq_inv, s_inv] at h
  exact h

/-- The action of a homomorphism whose generators change the signs of the first two coordinates. -/
theorem act_preserves {p q : ℕ} (f : GammaPQ p q →* (Sphere.S2 ≃ᵢ Sphere.S2))
    (hf : ∀ i, f (s p q i) = flip 0 ∨ f (s p q i) = flip 1) (c : ℝ) (γ : GammaPQ p q) :
    f γ '' arc c = arc c ∧ f γ '' arcEnds c = arcEnds c := by
  have key : ∀ γ x, ((f γ x).val 1 = 0 ↔ x.val 1 = 0) ∧ (f γ x).val 2 = x.val 2 := by
    intro γ
    have hγ : γ ∈ Subgroup.closure (Set.range (s p q)) := by
      rw [closure_range_s]
      trivial
    induction hγ using Subgroup.closure_induction with
    | mem γ hγ =>
      obtain ⟨i, rfl⟩ := hγ
      intro x
      rcases hf i with h | h <;> rw [h, flip_apply, flip_apply] <;> simp
    | one => simp
    | mul a b _ _ ha hb =>
      intro x
      rw [map_mul, IsometryEquiv.mul_apply]
      exact ⟨(ha _).1.trans (hb x).1, (ha _).2.trans (hb x).2⟩
    | inv a _ ha =>
      intro x
      have h := ha (f a⁻¹ x)
      rw [← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, IsometryEquiv.coe_one,
        id] at h
      exact ⟨h.1.symm, h.2.symm⟩
  have hinv : ∀ γ x, f γ (f γ⁻¹ x) = x := fun γ x => by
    rw [← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one, IsometryEquiv.coe_one, id]
  constructor
  · refine Set.Subset.antisymm ?_ fun x hx => ⟨f γ⁻¹ x, ?_, hinv γ x⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(key γ x).1.2 hx.1, hx.2.trans_eq (key γ x).2.symm⟩
    · exact ⟨(key γ⁻¹ x).1.2 hx.1, hx.2.trans_eq (key γ⁻¹ x).2.symm⟩
  · refine Set.Subset.antisymm ?_ fun x hx => ⟨f γ⁻¹ x, ?_, hinv γ x⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(key γ x).1.2 hx.1, (key γ x).2.trans hx.2⟩
    · exact ⟨(key γ⁻¹ x).1.2 hx.1, (key γ⁻¹ x).2.trans hx.2⟩

/-- `Γ_{1,2}` acts faithfully on the sphere by isometries and preserves the arc and its ends. -/
@[montpellier "88, 13–14"]
theorem arcAct_faithful (c : ℝ) : Function.Injective arcAct ∧
    ∀ γ, arcAct γ '' arc c = arc c ∧ arcAct γ '' arcEnds c = arcEnds c := by
  have h0 : arcAct (s 1 2 0) = flip 0 := lift_s _ _ _ _ _ _
  have h1 : arcAct (s 1 2 1) = flip 1 := lift_s _ _ _ _ _ _
  have h2 : arcAct (s 1 2 2) = flip 1 := lift_s _ _ _ _ _ _
  refine ⟨injective_of_klein (a := s 1 2 0) (b := s 1 2 2) ?_ (s_mul_self _ _ _) (s_mul_self _ _ _)
    (s_zero_mul_two_sq 1 2) _ (h0 ▸ flip_ne_one 0) (h2 ▸ flip_ne_one 1) ?_,
    act_preserves _ (fun i => ?_) c⟩
  · rw [← top_le_iff, ← closure_range_s]
    refine Subgroup.closure_mono ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [Or.inl rfl, Or.inr s_one_two, Or.inr rfl]
  · rw [map_mul, h0, h2]
    exact flip_mul_flip_ne_one
  · fin_cases i
    exacts [Or.inl h0, Or.inr h1, Or.inr h2]

/-- `Γ_{2,1}` acts faithfully on the sphere by isometries and preserves the circle and its point. -/
@[montpellier "88, 13–14"]
theorem circleAct_faithful : Function.Injective circleAct ∧
    ∀ γ, circleAct γ '' arc (-1) = arc (-1) ∧ circleAct γ '' arcEnds (-1) = arcEnds (-1) := by
  have h0 : circleAct (s 2 1 0) = flip 0 := lift_s _ _ _ _ _ _
  have h1 : circleAct (s 2 1 1) = flip 0 := lift_s _ _ _ _ _ _
  have h2 : circleAct (s 2 1 2) = flip 1 := lift_s _ _ _ _ _ _
  refine ⟨injective_of_klein (a := s 2 1 0) (b := s 2 1 2) ?_ (s_mul_self _ _ _) (s_mul_self _ _ _)
    (s_zero_mul_two_sq 2 1) _ (h0 ▸ flip_ne_one 0) (h2 ▸ flip_ne_one 1) ?_,
    act_preserves _ (fun i => ?_) (-1)⟩
  · rw [← top_le_iff, ← closure_range_s]
    refine Subgroup.closure_mono ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [Or.inl rfl, Or.inl s_two_one.symm, Or.inr rfl]
  · rw [map_mul, h0, h2]
    exact flip_mul_flip_ne_one
  · fin_cases i
    exacts [Or.inl h0, Or.inl h1, Or.inr h2]

/-! ### The length of the arc is not determined -/

theorem dist_sq_coord (x y : Sphere.S2) : dist x y ^ 2 =
    2 - 2 * (x.val 0 * y.val 0 + x.val 1 * y.val 1 + x.val 2 * y.val 2) := by
  rw [Sphere.dist_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem sq_le_of_isometry {c c' : ℝ} (hc : c ^ 2 < 1) (e : Sphere.S2 ≃ᵢ Sphere.S2)
    (he : e '' arcEnds c = arcEnds c') : c' ^ 2 ≤ c ^ 2 := by
  have hr : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := sq_sqrt (by linarith)
  let x := spherePoint (√(1 - c ^ 2)) 0 c (by linarith)
  let y := spherePoint (-√(1 - c ^ 2)) 0 c (by linarith)
  obtain ⟨h1, h2⟩ := he.le ⟨x, ⟨rfl, rfl⟩, rfl⟩
  obtain ⟨h3, h4⟩ := he.le ⟨y, ⟨rfl, rfl⟩, rfl⟩
  have h5 : dist x y ^ 2 = 2 - 2 * (√(1 - c ^ 2) * -√(1 - c ^ 2) + 0 * 0 + c * c) :=
    dist_sq_coord x y
  have h6 := dist_sq_coord (e x) (e y)
  rw [e.dist_eq, h5, h1, h2, h4] at h6
  have h7 := sq_add_sq_add_sq (e x)
  have h8 := sq_add_sq_add_sq (e y)
  rw [h1, h2] at h7
  rw [h3, h4] at h8
  nlinarith [sq_nonneg ((e x).val 0 + (e y).val 0)]

theorem not_pos_of_isometry {c c' : ℝ} (hc : c ≤ 0) (e : Sphere.S2 ≃ᵢ Sphere.S2)
    (he : e '' arc c = arc c') : c' ≤ 0 := by
  by_contra! hc'
  let x := spherePoint 1 0 0 (by norm_num)
  let y := spherePoint (-1) 0 0 (by norm_num)
  have h2 := (he.le ⟨x, ⟨rfl, hc⟩, rfl⟩ : e x ∈ arc c').2
  have h4 := (he.le ⟨y, ⟨rfl, hc⟩, rfl⟩ : e y ∈ arc c').2
  have h5 : dist x y ^ 2 = 2 - 2 * (1 * -1 + 0 * 0 + 0 * 0) := dist_sq_coord x y
  have h6 := dist_sq_coord (e x) (e y)
  rw [e.dist_eq, h5] at h6
  have h7 := sq_add_sq_add_sq (e x)
  have h8 := sq_add_sq_add_sq (e y)
  have h9 : ((e x).val 2 + (e y).val 2) ^ 2 ≤ 0 := by
    linarith [sq_nonneg ((e x).val 0 + (e y).val 0), sq_nonneg ((e x).val 1 + (e y).val 1)]
  have h10 : 0 < (e x).val 2 + (e y).val 2 := by linarith
  exact absurd (pow_pos h10 2) h9.not_gt

/-- **The type `(1, 2)` is an exception to (5) b), pages 12 and 13.** Two geodesic maps of type
`(1, 2)` on the unit sphere, arcs of great circles of different lengths, are not isometric. Every
similarity of the sphere is an isometry, so they are not similar either. The type `(1, 2)` is in
the list (a) of page 14. -/
@[montpellier "88, 13"]
theorem p13_similarity_fails {c c' : ℝ} (hc : c ^ 2 < 1) (hc' : c' ^ 2 < 1) (hne : c ≠ c') :
    ¬∃ e : Sphere.S2 ≃ᵢ Sphere.S2, e '' arc c = arc c' ∧ e '' arcEnds c = arcEnds c' := by
  rintro ⟨e, h1, h2⟩
  have hs : ∀ {T T' : Set Sphere.S2}, e '' T = T' → e.symm '' T' = T := by
    rintro T _ rfl
    exact e.toEquiv.symm_image_image T
  have h3 := le_antisymm (sq_le_of_isometry hc e h2) (sq_le_of_isometry hc' e.symm (hs h2))
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h | h
  · exact hne h.symm
  · rcases le_total c 0 with h0 | h0
    · have h4 := not_pos_of_isometry h0 e h1
      exact hne (by linarith)
    · have h4 := not_pos_of_isometry (by linarith : c' ≤ 0) e.symm (hs h1)
      exact hne (by linarith)

end Grothendieck.Folder88.Maps
