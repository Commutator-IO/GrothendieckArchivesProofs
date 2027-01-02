/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder88Geodesic
public import Grothendieck.Combinatorics.Folder88Stars
public import Mathlib.Analysis.Convex.Gauge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Grothendieck.Attr

/-!
# Folder 88, page 12: the geodesic maps are cellular maps

`Folder88Geodesic` realises the bi-flags of the standard map `C_{p,q}` by the images of a triangle
on the sphere, the plane or the half-plane, and defines the graph `K₀` and the set `S₀` of the
vertices. This file proves that `(X₀ ⊃ K₀ ⊃ S₀)` is a cellular map, which completes a) of page 12
for `p, q ≠ 1`.

## Main results

* `IsCellularMap`: the definition of a cellular map used here. It is ours: the folder uses the word
  without defining it.
* `exists_homeomorph_of_convex`: a nonempty open convex subset of a normed space is homeomorphic to
  the space.
* `compl_edgeSet`, `face_eq`, `edge_eq`: the faces (the components of `X₀ - K₀`) and the edges
  (those of `K₀ - S₀`) are the translates of one of them by `Γ_{p,q}`.
* `plane_hasCells`, `hyp_hasCells`, `sph_hasCells`, `exists_cellular_mirrors`: the
  faces are homeomorphic to the plane, the edges to the line, `K₀` is closed, `S₀` is locally
  finite.

## The proof

A face is an intersection of open half-spaces, the images of the half-space of `s₂` by the dihedral
group `⟨s₀, s₁⟩`, infinite if `q` is (`Folder88Stars`). There is a chart in which half-spaces are
affine: the plane itself; the map `z ↦ (re z, |z|²)` on the half-plane; the central projection from
the centre of the face on the sphere (the face is in an open hemisphere). So the face is an open
convex set in the chart. The edges are treated in the same way.

## Not formalised

The types `(1, 2)` and `(2, 1)`: see `Folder88Degenerate`.

## References

* A. Grothendieck, folder 88, pages 10 and 12, facsimile; transcription
  `transcripts/88/batch-01.fr.tex`

The proofs were produced by an AI and are checked by Lean; no person has reviewed them. No claim of
novelty is made.
-/

@[expose] public section

namespace Grothendieck.Folder88.Maps

open Real Topology

/-! ### Open convex sets are cells -/

section Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A nonempty open convex subset of a normed space is homeomorphic to the space. -/
theorem exists_homeomorph_of_convex {C : Set E} (hc : Convex ℝ C) (ho : IsOpen C)
    (hne : C.Nonempty) : Nonempty (C ≃ₜ E) := by
  obtain ⟨x₀, hx₀⟩ := hne
  let s : Set E := (fun v => x₀ + v) ⁻¹' C
  have hs : IsOpen s := ho.preimage (continuous_const.add continuous_id)
  have hsc : Convex ℝ s := hc.translate_preimage_right x₀
  have h0 : (0 : E) ∈ s := by change x₀ + 0 ∈ C; rwa [add_zero]
  have hg : Continuous (gauge s) := continuous_gauge hsc (hs.mem_nhds h0)
  have hlt : ∀ x : C, gauge s (x - x₀) < 1 := fun x =>
    gauge_lt_one_of_mem_of_isOpen hs (by change x₀ + ((x : E) - x₀) ∈ C; simp)
  have hpos : ∀ y : E, 0 < 1 + gauge s y := fun y => by linarith [gauge_nonneg (s := s) y]
  have hmem : ∀ y : E, x₀ + (1 + gauge s y)⁻¹ • y ∈ C := fun y => by
    have h1 : gauge s ((1 + gauge s y)⁻¹ • y) < 1 := by
      rw [gauge_smul_of_nonneg (inv_nonneg.2 (hpos y).le), smul_eq_mul, inv_mul_lt_one₀ (hpos y)]
      linarith
    exact (setOfPred_gauge_lt_one_eq_self_of_isOpen hsc h0 hs).le h1
  exact ⟨{
    toFun := fun x => (1 - gauge s (x - x₀))⁻¹ • ((x : E) - x₀)
    invFun := fun y => ⟨x₀ + (1 + gauge s y)⁻¹ • y, hmem y⟩
    left_inv := fun x => by
      have h1 : 0 < 1 - gauge s (x - x₀) := sub_pos.2 (hlt x)
      refine Subtype.ext ?_
      change x₀ + _ = (x : E)
      rw [gauge_smul_of_nonneg (inv_nonneg.2 h1.le), smul_smul, smul_eq_mul,
        show (1 + (1 - gauge s (x - x₀))⁻¹ * gauge s (x - x₀))⁻¹ * (1 - gauge s (x - x₀))⁻¹ = 1 by
          field_simp; ring, one_smul, add_sub_cancel]
    right_inv := fun y => by
      have h1 := hpos y
      change (1 - gauge s (x₀ + (1 + gauge s y)⁻¹ • y - x₀))⁻¹ •
        (x₀ + (1 + gauge s y)⁻¹ • y - x₀) = y
      rw [add_sub_cancel_left, gauge_smul_of_nonneg (inv_nonneg.2 h1.le), smul_smul, smul_eq_mul,
        show (1 - (1 + gauge s y)⁻¹ * gauge s y)⁻¹ * (1 + gauge s y)⁻¹ = 1 by
          field_simp; ring, one_smul]
    continuous_toFun := by
      have h1 : Continuous fun x : C => (x : E) - x₀ := continuous_subtypeVal.sub continuous_const
      exact ((continuous_const.sub (hg.comp h1)).inv₀ fun x => (sub_pos.2 (hlt x)).ne').smul h1
    continuous_invFun := by
      refine Continuous.subtype_mk (continuous_const.add ?_) _
      exact ((continuous_const.add hg).inv₀ fun y => (hpos y).ne').smul continuous_id }⟩

end Convex

/-! ### Cellular maps on a surface -/

/-- A cellular map `(X ⊃ K ⊃ S)`: `K` is closed, `S` is a locally finite set of points of `K` (the
vertices), the components of the complement of `K` (the faces) are homeomorphic to the plane, and
the components of `K - S` (the edges) are open in `K` and homeomorphic to the line. The folder uses
the word without defining it; this definition is ours. -/
structure IsCellularMap {X : Type*} [TopologicalSpace X] (K S : Set X) : Prop where
  /-- The graph is closed. -/
  isClosed : IsClosed K
  /-- The vertices are on the graph. -/
  subset : S ⊆ K
  /-- The vertices are locally finite. -/
  locallyFinite : ∀ x, ∃ U ∈ 𝓝 x, (U ∩ S).Finite
  /-- The faces are cells. -/
  face : ∀ x ∈ Kᶜ, Nonempty (connectedComponentIn Kᶜ x ≃ₜ ℂ)
  /-- The edges are open in `K`. -/
  edge_open : ∀ x ∈ K \ S, ∃ U, IsOpen U ∧ connectedComponentIn (K \ S) x = K ∩ U
  /-- The edges are cells. -/
  edge : ∀ x ∈ K \ S, Nonempty (connectedComponentIn (K \ S) x ≃ₜ ℝ)

section Star

open MirrorSystem

variable {M : CoxeterMatrix (Fin 3)} {W X : Type*} [Group W] (cs : CoxeterSystem M W)
  [MetricSpace X] {S : MirrorSystem M X} (hS : S.IsTame) [ProperSpace X]
include hS

/-- A star, or its part on a mirror, is a cell if there is a chart in which the equations of the
mirrors are affine up to a positive factor. -/
theorem exists_homeomorph_star {J : Set (Fin 3)} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Z : Set X} (hne : (Z ∩ S.star cs J).Nonempty) (a : X → E) (b : E → X)
    {V : Set E} (hV : IsOpen V) (hVc : Convex ℝ V) (hb : ContinuousOn b V) (hbZ : ∀ v ∈ V, b v ∈ Z)
    (ha : ContinuousOn a (Z ∩ S.star cs J)) (hab : ∀ v ∈ V, a (b v) = v)
    (hba : ∀ x ∈ Z ∩ S.star cs J, a x ∈ V ∧ b (a x) = x) (A : Fin 3 → E → ℝ)
    (hA : ∀ j x y, ∀ s t : ℝ, s + t = 1 → A j (s • x + t • y) = s * A j x + t * A j y)
    (ρ : E → ℝ) (hρ : ∀ v ∈ V, 0 < ρ v) (hf : ∀ j, ∀ v ∈ V, S.f j (b v) = ρ v * A j v) :
    Nonempty (↥(Z ∩ S.star cs J) ≃ₜ E) := by
  let c : W → Fin 3 → Fin 3 → ℝ := fun g k j =>
    cs.geometricRepresentation g⁻¹ (Finsupp.single k 1) j
  have hstar : ∀ v ∈ V, (b v ∈ S.star cs J ↔
      ∀ g ∈ parab cs J, ∀ k ∉ J, 0 < ∑ j, c g k j * A j v) := fun v hv => by
    refine forall₂_congr fun g _ => forall₂_congr fun k _ => ?_
    have h1 : S.f k (S.act cs g (b v)) = ρ v * ∑ j, c g k j * A j v := by
      rw [S.f_act, form, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hf j v hv, smul_eq_mul]
      ring
    rw [h1, mul_pos_iff_of_pos_left (hρ v hv)]
  let C : Set E := V ∩ b ⁻¹' S.star cs J
  have hC : IsOpen C := hb.isOpen_inter_preimage hV (hS.isOpen_star cs J)
  have hCc : Convex ℝ C := by
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ s t hs ht hst
    have hmem := hVc hx hy hs ht hst
    refine ⟨hmem, (hstar _ hmem).2 fun g hg k hk => ?_⟩
    have h1 := (hstar x hx).1 hx' g hg k hk
    have h2 := (hstar y hy).1 hy' g hg k hk
    have h3 : ∑ j, c g k j * A j (s • x + t • y) =
        s * ∑ j, c g k j * A j x + t * ∑ j, c g k j * A j y := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hA j x y s t hst]
      ring
    rw [h3]
    rcases hs.eq_or_lt with rfl | hs'
    · rw [zero_add] at hst
      rw [hst]
      linarith
    · have := mul_pos hs' h1
      have := mul_nonneg ht h2.le
      linarith
  have hCne : C.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    refine ⟨a x, (hba x hx).1, ?_⟩
    change b (a x) ∈ S.star cs J
    rw [(hba x hx).2]
    exact hx.2
  obtain ⟨e⟩ := exists_homeomorph_of_convex hCc hC hCne
  let e' : ↥(Z ∩ S.star cs J) ≃ₜ C := {
    toFun := fun x => ⟨a x, (hba x x.property).1, by
      change b (a x) ∈ S.star cs J
      rw [(hba x x.property).2]
      exact x.property.2⟩
    invFun := fun v => ⟨b v, hbZ v v.property.1, v.property.2⟩
    left_inv := fun x => Subtype.ext (hba x x.property).2
    right_inv := fun v => Subtype.ext (hab v v.property.1)
    continuous_toFun := (continuousOn_iff_continuous_domRestrict.1 ha).subtype_mk _
    continuous_invFun :=
      (continuousOn_iff_continuous_domRestrict.1 (hb.mono Set.inter_subset_left)).subtype_mk _ }
  exact ⟨e'.trans e⟩

/-- If `F` is covered by the translates of a star and meets each of them in a connected set, these
intersections are the components of `F`. -/
theorem connectedComponentIn_eq {J : Set (Fin 3)} {F : Set X}
    (hF : F ⊆ ⋃ w, S.act cs w '' S.star cs J)
    (hc : ∀ w, IsPreconnected (F ∩ S.act cs w '' S.star cs J)) {w : W} {x : X} (hx : x ∈ F)
    (hxw : x ∈ S.act cs w '' S.star cs J) :
    connectedComponentIn F x = F ∩ S.act cs w '' S.star cs J := by
  have ho : ∀ w, IsOpen (S.act cs w '' S.star cs J) := fun w =>
    (S.act cs w).toHomeomorph.isOpenMap _ (hS.isOpen_star cs J)
  refine Set.Subset.antisymm (Set.subset_inter (connectedComponentIn_subset F x) ?_)
    ((hc w).subset_connectedComponentIn ⟨hx, hxw⟩ Set.inter_subset_left)
  let V : Set X := ⋃ w' : {w' //
      Disjoint (S.act cs w '' S.star cs J) (S.act cs w' '' S.star cs J)},
    S.act cs w' '' S.star cs J
  refine IsPreconnected.subset_left_of_subset_union (ho w) (isOpen_iUnion fun w' => ho w')
    (v := V) (Set.disjoint_iUnion_right.2 fun w' => w'.property) ?_
    ⟨x, mem_connectedComponentIn hx, hxw⟩ isPreconnected_connectedComponentIn
  refine (connectedComponentIn_subset F x).trans (hF.trans (Set.iUnion_subset fun w' => ?_))
  by_cases hd : Disjoint (S.act cs w '' S.star cs J) (S.act cs w' '' S.star cs J)
  · exact Set.subset_union_of_subset_right (Set.subset_iUnion (fun w' : {w' //
      Disjoint (S.act cs w '' S.star cs J) (S.act cs w' '' S.star cs J)} =>
      S.act cs w' '' S.star cs J) ⟨w', hd⟩) _
  · refine Set.Subset.trans ?_ Set.subset_union_left
    obtain ⟨_, ⟨y, hy, rfl⟩, ⟨y', hy', he⟩⟩ := Set.not_disjoint_iff.1 hd
    have h1 : S.act cs (w⁻¹ * w') y' = y := by rw [act_mul_apply, he, act_inv_apply]
    have h2 := hS.mem_parab_of_star cs hy' (h1 ▸ hy)
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨S.act cs (w⁻¹ * w') z, (S.act_mem_star_iff cs h2).2 hz, ?_⟩
    rw [← act_mul_apply, mul_inv_cancel_left]

end Star

/-! ### The faces and the edges of the geodesic maps -/

section Map

open MirrorSystem

variable {p q : ℕ} {hp : p ≠ 1} {hq : q ≠ 1} {X : Type*} [MetricSpace X]
  (S : MirrorSystem (coxMatrix hp hq) X)

/-- The open face of the base bi-flag: the points `x` with `f₂ (g x) > 0` for all `g ∈ ⟨s₀, s₁⟩`. -/
noncomputable def face₀ : Set X := S.star (coxSystem hp hq) {0, 1}

/-- The open edge of the base bi-flag: the points `x` of the mirror of `s₂` with `f₁ (g x) > 0` for
all `g ∈ ⟨s₀, s₂⟩`. -/
noncomputable def edge₀ : Set X := {x | S.f 2 x = 0} ∩ S.star (coxSystem hp hq) {0, 2}

theorem geoAct_mem_edgeSet (γ : GammaPQ p q) {x : X} :
    geoAct S γ x ∈ edgeSet S ↔ x ∈ edgeSet S := by
  conv_lhs => rw [← image_edgeSet S γ]
  exact (geoAct S γ).injective.mem_set_image

theorem geoAct_mem_vertexSet (γ : GammaPQ p q) {x : X} :
    geoAct S γ x ∈ vertexSet S ↔ x ∈ vertexSet S := by
  conv_lhs => rw [← image_vertexSet S γ]
  exact (geoAct S γ).injective.mem_set_image

theorem mem_edgeSet_iff {y : X} (hy : y ∈ S.chamber) : y ∈ edgeSet S ↔ S.f 2 y = 0 := by
  refine ⟨?_, fun h => ⟨1, y, hy, h, by simp⟩⟩
  rintro ⟨γ, y', hy', h2, h⟩
  rwa [← S.eq_of_mem_chamber (coxSystem hp hq) hy' hy h]

theorem mem_vertexSet_iff {y : X} (hy : y ∈ S.chamber) :
    y ∈ vertexSet S ↔ S.f 1 y = 0 ∧ S.f 2 y = 0 := by
  refine ⟨?_, fun h => ⟨1, y, hy, h.1, h.2, by simp⟩⟩
  rintro ⟨γ, y', hy', h1, h2, h⟩
  rw [← S.eq_of_mem_chamber (coxSystem hp hq) hy' hy h]
  exact ⟨h1, h2⟩

/-- The group `⟨s₀, s₂⟩` of the edge preserves the mirror of `s₂`. -/
theorem f_two_geoAct_eq_zero_iff {g : GammaPQ p q} (hg : g ∈ parab (coxSystem hp hq) {0, 2})
    (x : X) : S.f 2 (geoAct S g x) = 0 ↔ S.f 2 x = 0 := by
  induction hg using Subgroup.closure_induction generalizing x with
  | mem g hg =>
    obtain ⟨i, hi, rfl⟩ := hg
    rw [coxSystem_simple, geoAct_s, S.f_r, two_mul_cos hp hq]
    rcases hi with rfl | rfl
    · simp
    · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_fin_one]
      constructor <;> intro h <;> linarith
  | one => simp
  | mul a b _ _ ha hb => rw [geoAct_mul, ha, hb]
  | inv a _ ha => rw [← ha, ← geoAct_mul, mul_inv_cancel, map_one, IsometryEquiv.coe_one, id]

variable {S} (hS : S.IsTame) [ProperSpace X]
include hS

theorem edgeSet_inter_star : edgeSet S ∩ S.star (coxSystem hp hq) {0, 2} = edge₀ S := by
  ext x
  refine and_congr_left fun hx => ?_
  obtain ⟨g, hg, y, hy, -, rfl⟩ := (hS.star_eq _).1 hx
  change geoAct S g y ∈ edgeSet S ↔ S.f 2 (geoAct S g y) = 0
  rw [f_two_geoAct_eq_zero_iff S hg, geoAct_mem_edgeSet, mem_edgeSet_iff S hy]

theorem disjoint_vertexSet_star : Disjoint (vertexSet S) (S.star (coxSystem hp hq) {0, 2}) := by
  refine Set.disjoint_left.2 fun x hv hx => ?_
  obtain ⟨g, hg, y, hy, h, rfl⟩ := (hS.star_eq _).1 hx
  change geoAct S g y ∈ vertexSet S at hv
  rw [geoAct_mem_vertexSet, mem_vertexSet_iff S hy] at hv
  exact (h 1 (by decide)).ne' hv.1

theorem disjoint_edgeSet_face₀ : Disjoint (edgeSet S) (face₀ S) := by
  refine Set.disjoint_left.2 fun x hv hx => ?_
  obtain ⟨g, hg, y, hy, h, rfl⟩ := (hS.star_eq _).1 hx
  change geoAct S g y ∈ edgeSet S at hv
  rw [geoAct_mem_edgeSet, mem_edgeSet_iff S hy] at hv
  exact (h 2 (by decide)).ne' hv

/-- The complement of `K₀` is the union of the translates of the base face. -/
theorem compl_edgeSet : (edgeSet S)ᶜ = ⋃ γ, geoAct S γ '' face₀ S := by
  refine Set.Subset.antisymm (fun x hx => ?_) (Set.iUnion_subset fun γ => ?_)
  · obtain ⟨γ, y, hy, rfl⟩ := hS.exists_eq_act (coxSystem hp hq) x
    refine Set.mem_iUnion.2 ⟨γ, y, S.mem_star_of_mem_chamber _ hy fun k hk => ?_, rfl⟩
    have hk2 : k = 2 := by revert hk; revert k; decide
    subst hk2
    refine (hy 2).lt_of_ne' fun h => hx ?_
    change geoAct S γ y ∈ _
    rwa [geoAct_mem_edgeSet, mem_edgeSet_iff S hy]
  · rintro _ ⟨x, hx, rfl⟩ h
    rw [geoAct_mem_edgeSet] at h
    exact Set.disjoint_left.1 (disjoint_edgeSet_face₀ hS) h hx

/-- `K₀ - S₀` is the union of the translates of the base edge. -/
theorem edgeSet_diff : edgeSet S \ vertexSet S = ⋃ γ, geoAct S γ '' edge₀ S := by
  refine Set.Subset.antisymm (fun x hx => ?_) (Set.iUnion_subset fun γ => ?_)
  · obtain ⟨γ, y, hy, rfl⟩ := hS.exists_eq_act (coxSystem hp hq) x
    change geoAct S γ y ∈ _ \ _ at hx
    rw [Set.mem_sdiff, geoAct_mem_edgeSet, geoAct_mem_vertexSet, mem_edgeSet_iff S hy,
      mem_vertexSet_iff S hy] at hx
    refine Set.mem_iUnion.2 ⟨γ, y, ⟨hx.1, S.mem_star_of_mem_chamber _ hy fun k hk => ?_⟩, rfl⟩
    have hk1 : k = 1 := by revert hk; revert k; decide
    subst hk1
    exact (hy 1).lt_of_ne' fun h => hx.2 ⟨h, hx.1⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [← edgeSet_inter_star hS] at hx
    rw [Set.mem_sdiff, geoAct_mem_edgeSet, geoAct_mem_vertexSet]
    exact ⟨hx.1, fun h => Set.disjoint_left.1 (disjoint_vertexSet_star hS) h hx.2⟩

/-- The faces of the geodesic map are the translates of the base face. -/
theorem face_eq (hc : IsPreconnected (face₀ S)) (γ : GammaPQ p q) {x : X}
    (hx : x ∈ geoAct S γ '' face₀ S) :
    connectedComponentIn (edgeSet S)ᶜ x = geoAct S γ '' face₀ S := by
  have hsub : ∀ w, geoAct S w '' face₀ S ⊆ (edgeSet S)ᶜ := fun w => by
    rw [compl_edgeSet hS]; exact Set.subset_iUnion (fun w => geoAct S w '' face₀ S) w
  have h1 : ∀ w, (edgeSet S)ᶜ ∩ geoAct S w '' face₀ S = geoAct S w '' face₀ S := fun w =>
    Set.inter_eq_right.2 (hsub w)
  refine (connectedComponentIn_eq (coxSystem hp hq) hS (compl_edgeSet hS).le (fun w => ?_)
    (hsub γ hx) hx).trans (h1 γ)
  exact (h1 w).symm ▸ hc.image _ (geoAct S w).continuous.continuousOn

theorem edgeSet_diff_inter (γ : GammaPQ p q) : (edgeSet S \ vertexSet S) ∩
    geoAct S γ '' S.star (coxSystem hp hq) {0, 2} = geoAct S γ '' edge₀ S := by
  ext x
  constructor
  · rintro ⟨hx, y, hy, rfl⟩
    rw [Set.mem_sdiff, geoAct_mem_edgeSet] at hx
    exact ⟨y, (edgeSet_inter_star hS).le ⟨hx.1, hy⟩, rfl⟩
  · intro hx
    refine ⟨?_, Set.image_mono Set.inter_subset_right hx⟩
    rw [edgeSet_diff hS]
    exact Set.mem_iUnion.2 ⟨γ, hx⟩

/-- The edges of the geodesic map are the translates of the base edge. -/
theorem edge_eq (hc : IsPreconnected (edge₀ S)) (γ : GammaPQ p q) {x : X}
    (hx : x ∈ geoAct S γ '' edge₀ S) :
    connectedComponentIn (edgeSet S \ vertexSet S) x = geoAct S γ '' edge₀ S := by
  rw [← edgeSet_diff_inter hS] at hx ⊢
  refine connectedComponentIn_eq (coxSystem hp hq) hS ?_ (fun w => ?_) hx.1 hx.2
  · rw [edgeSet_diff hS]
    exact Set.iUnion_mono fun w => Set.image_mono Set.inter_subset_right
  · exact (edgeSet_diff_inter hS w).symm ▸ hc.image _ (geoAct S w).continuous.continuousOn

theorem isClosed_edgeSet : IsClosed (edgeSet S) := by
  have h : edgeSet S = ⋃ γ, S.act (coxSystem hp hq) γ '' (S.chamber ∩ {y | S.f 2 y = 0}) := by
    ext x; simp [edgeSet, geoAct, and_assoc]
  rw [h]
  exact hS.isClosed_iUnion _ (fun _ => hS.isClosed_chamber.inter
    (isClosed_eq (hS.cont 2) continuous_const)) fun _ => Set.inter_subset_left

/-- `S₀` is locally finite, the triangle having at most one vertex on the mirrors of `s₁`, `s₂`. -/
theorem finite_inter_vertexSet
    (hv : {y | y ∈ S.chamber ∧ S.f 1 y = 0 ∧ S.f 2 y = 0}.Subsingleton) {K : Set X}
    (hK : Bornology.IsBounded K) : (K ∩ vertexSet S).Finite := by
  have h := hS.finite_chamber_inter (coxSystem hp hq) hK
  refine (h.biUnion (t := fun γ => geoAct S γ '' {y | y ∈ S.chamber ∧ S.f 1 y = 0 ∧ S.f 2 y = 0})
    fun γ _ => (hv.image _).finite).subset ?_
  rintro _ ⟨hx, γ, y, hy, h1, h2, rfl⟩
  exact Set.mem_biUnion ⟨_, ⟨y, hy, rfl⟩, hx⟩ ⟨y, ⟨hy, h1, h2⟩, rfl⟩

omit [ProperSpace X] in
theorem face₀_nonempty : (face₀ S).Nonempty :=
  let ⟨c, hc⟩ := hS.nonempty
  ⟨c, S.mem_star_of_mem_chamber _ (S.interior_subset hc) fun k _ => hc k⟩

omit [ProperSpace X] in
theorem edge₀_nonempty : (edge₀ S).Nonempty := by
  obtain ⟨m, h0, h2, h1⟩ := hS.vertex 0 2 (by decide) two_ne_zero
  refine ⟨m, h2, S.mem_star_of_mem_chamber _ (fun k => ?_) fun k hk => ?_⟩
  · by_cases hk0 : k = 0
    · rw [hk0, h0]
    by_cases hk2 : k = 2
    · rw [hk2, h2]
    exact (h1 k hk0 hk2).le
  · rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk
    exact h1 k hk.1 hk.2

/-- The base face and the base edge are cells, and the triangle has at most one vertex on the
mirrors of `s₁` and `s₂`. -/
structure HasCells (S : MirrorSystem (coxMatrix hp hq) X) : Prop where
  /-- The triangle has at most one vertex on the mirrors of `s₁` and `s₂`. -/
  vertex : {y | y ∈ S.chamber ∧ S.f 1 y = 0 ∧ S.f 2 y = 0}.Subsingleton
  /-- The base face is homeomorphic to the plane. -/
  face : Nonempty (face₀ S ≃ₜ ℂ)
  /-- The base edge is homeomorphic to the line. -/
  edge : Nonempty (edge₀ S ≃ₜ ℝ)

omit hS [ProperSpace X] in
theorem HasCells.isPreconnected_face₀ (hc : HasCells S) : IsPreconnected (face₀ S) := by
  obtain ⟨e⟩ := hc.face
  have : PreconnectedSpace (face₀ S) := e.symm.surjective.denseRange.preconnectedSpace
    e.symm.continuous
  exact isPreconnected_iff_preconnectedSpace.2 this

omit hS [ProperSpace X] in
theorem HasCells.isPreconnected_edge₀ (hc : HasCells S) : IsPreconnected (edge₀ S) := by
  obtain ⟨e⟩ := hc.edge
  have : PreconnectedSpace (edge₀ S) := e.symm.surjective.denseRange.preconnectedSpace
    e.symm.continuous
  exact isPreconnected_iff_preconnectedSpace.2 this

/-- The geodesic map is a cellular map as soon as the base face and the base edge are cells. -/
theorem HasCells.isCellularMap (hc : HasCells S) : IsCellularMap (edgeSet S) (vertexSet S) := by
  have hfc := hc.isPreconnected_face₀
  have hec := hc.isPreconnected_edge₀
  refine ⟨isClosed_edgeSet hS, vertexSet_subset S, fun x => ⟨_, Metric.ball_mem_nhds x one_pos,
    finite_inter_vertexSet hS hc.vertex Metric.isBounded_ball⟩, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · rw [compl_edgeSet hS] at hx
    obtain ⟨γ, hγ⟩ := Set.mem_iUnion.1 hx
    rw [face_eq hS hfc γ hγ]
    exact hc.face.map ((geoAct S γ).toHomeomorph.image _).symm.trans
  · rw [edgeSet_diff hS] at hx
    obtain ⟨γ, hγ⟩ := Set.mem_iUnion.1 hx
    refine ⟨geoAct S γ '' S.star (coxSystem hp hq) {0, 2},
      (geoAct S γ).toHomeomorph.isOpenMap _ (hS.isOpen_star _ _), ?_⟩
    rw [edge_eq hS hec γ hγ, ← edgeSet_inter_star hS, Set.image_inter (geoAct S γ).injective,
      image_edgeSet]
  · rw [edgeSet_diff hS] at hx
    obtain ⟨γ, hγ⟩ := Set.mem_iUnion.1 hx
    rw [edge_eq hS hec γ hγ]
    exact hc.edge.map ((geoAct S γ).toHomeomorph.image _).symm.trans

end Map

variable {p q : ℕ} (hp : p ≠ 1) (hq : q ≠ 1)

/-! ### The plane -/

section Plane

variable (h : coeff q ^ 2 + coeff p ^ 2 = 4)

theorem plane_hasCells : HasCells (planeMirrors hp hq h) := by
  have hS := planeMirrors_isTame hp hq h
  have hf : ∀ j z, (planeMirrors hp hq h).f j z = Plane.eqn (coeff q / 2) (coeff p / 2) j z :=
    fun _ _ => rfl
  refine ⟨?_, ?_, ?_⟩
  · rintro y ⟨-, h1, h2⟩ z ⟨-, h1', h2'⟩
    rw [hf, Plane.eqn_two] at h2 h2'
    rw [hf, Plane.eqn_one, h2] at h1
    rw [hf, Plane.eqn_one, h2'] at h1'
    refine Complex.ext (h2.trans h2'.symm) ?_
    have hq0 : coeff q / 2 ≠ 0 := fun h0 => by rw [h0] at h1; norm_num at h1
    exact mul_left_cancel₀ hq0 (by linarith)
  · refine Nonempty.map (Homeomorph.setCongr (Set.univ_inter _).symm).trans ?_
    refine exists_homeomorph_star _ hS ((Set.univ_inter _).symm ▸ face₀_nonempty hS) id id
      isOpen_univ convex_univ continuousOn_id (fun _ _ => Set.mem_univ _) continuousOn_id
      (fun _ _ => rfl) (fun _ _ => ⟨Set.mem_univ _, rfl⟩) (planeMirrors hp hq h).f ?_
      (fun _ => 1) (fun _ _ => one_pos) (fun _ _ _ => (one_mul _).symm)
    intro j x y s t hst
    rw [hf, hf, hf]
    simp only [Plane.eqn, Plane.form, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul]
    linear_combination -(Plane.coef (coeff q / 2) (coeff p / 2) j).2.2 * hst
  · refine exists_homeomorph_star _ hS (edge₀_nonempty hS) Complex.im (fun t : ℝ => ⟨0, t⟩)
      isOpen_univ convex_univ ?_ (fun t _ => ?_) Complex.continuous_im.continuousOn
      (fun _ _ => rfl) (fun x hx => ⟨Set.mem_univ _, ?_⟩)
      ![fun t => t, fun t => 1 - coeff q / 2 * t, fun _ => 0] ?_
      (fun _ => 1) (fun _ _ => one_pos) (fun j t _ => ?_)
    · exact (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_const.prodMk continuous_id)).continuousOn
    · exact Plane.eqn_two _ _ _
    · refine Complex.ext ?_ rfl
      have := hx.1
      exact ((Plane.eqn_two _ _ _).symm.trans this).symm
    · intro j x y s t hst
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      · linear_combination -hst
      · ring
    · rw [hf, one_mul]
      fin_cases j
      · exact Plane.eqn_zero _ _ _
      · refine (Plane.eqn_one _ _ _).trans ?_
        change 1 - coeff p / 2 * 0 - coeff q / 2 * t = 1 - coeff q / 2 * t
        ring
      · exact Plane.eqn_two _ _ _

end Plane

/-! ### The half-plane -/

section HalfPlane

open UpperHalfPlane

variable (h : 4 < coeff q ^ 2 + coeff p ^ 2)

/-- The point of the half-plane with real part `v.1` and square of the modulus `v.2`. In the chart
`z ↦ (re z, |z|²)` the geodesics are segments of lines. -/
noncomputable def hypPoint (v : ℝ × ℝ) : ℍ := ofComplex ⟨v.1, √(v.2 - v.1 ^ 2)⟩

theorem hypPoint_re {v : ℝ × ℝ} (hv : v.1 ^ 2 < v.2) : (hypPoint v).re = v.1 := by
  rw [hypPoint, ofComplex_apply_of_im_pos (sqrt_pos.2 (sub_pos.2 hv))]
  rfl

theorem hypPoint_im {v : ℝ × ℝ} (hv : v.1 ^ 2 < v.2) : (hypPoint v).im = √(v.2 - v.1 ^ 2) := by
  rw [hypPoint, ofComplex_apply_of_im_pos (sqrt_pos.2 (sub_pos.2 hv))]
  rfl

theorem hypPoint_im_sq {v : ℝ × ℝ} (hv : v.1 ^ 2 < v.2) :
    (hypPoint v).im ^ 2 = v.2 - v.1 ^ 2 := by
  rw [hypPoint_im hv, sq_sqrt (sub_pos.2 hv).le]

theorem hypPoint_chart (z : ℍ) : hypPoint (z.re, z.re ^ 2 + z.im ^ 2) = z := by
  have hz : z.re ^ 2 < z.re ^ 2 + z.im ^ 2 := lt_add_of_pos_right _ (pow_pos z.im_pos 2)
  refine UpperHalfPlane.ext (Complex.ext (hypPoint_re hz) ?_)
  refine (hypPoint_im hz).trans ?_
  rw [add_sub_cancel_left, sqrt_sq z.im_pos.le]
  rfl

theorem continuousOn_hypPoint : ContinuousOn hypPoint {v | v.1 ^ 2 < v.2} := by
  have h1 : Continuous fun v : ℝ × ℝ => (⟨v.1, √(v.2 - v.1 ^ 2)⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_fst.prodMk
      (continuous_sqrt.comp (continuous_snd.sub (continuous_fst.pow 2))))
  rw [isEmbedding_coe.isInducing.continuousOn_iff]
  exact h1.continuousOn.congr fun v hv => Complex.ext (hypPoint_re hv) (hypPoint_im hv)

theorem convex_hyp : Convex ℝ {v : ℝ × ℝ | v.1 ^ 2 < v.2} := by
  rintro ⟨x, x'⟩ hx ⟨y, y'⟩ hy s t hs ht hst
  change x ^ 2 < x' at hx
  change y ^ 2 < y' at hy
  change (s * x + t * y) ^ 2 < s * x' + t * y'
  have h1 : (s * x + t * y) ^ 2 = s * x ^ 2 + t * y ^ 2 - s * t * (x - y) ^ 2 := by
    obtain rfl : t = 1 - s := by linarith
    ring
  have h2 := mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x - y))
  rcases hs.eq_or_lt with rfl | hs'
  · rw [zero_add] at hst
    subst hst
    linarith
  · have h3 := mul_lt_mul_of_pos_left hx hs'
    have h4 := mul_le_mul_of_nonneg_left hy.le ht
    linarith

/-- The equations of the three mirrors in the chart, up to a factor. -/
noncomputable def hypAff (a b t : ℝ) : Fin 3 → ℝ × ℝ → ℝ :=
  ![fun v => v.2 - 1, fun v => (t - a) * v.2 - 2 * b * v.1 + a + t, fun v => 2 * v.1]

theorem hypAff_affine (a b t : ℝ) (j : Fin 3) (x y : ℝ × ℝ) (r s : ℝ) (hrs : r + s = 1) :
    hypAff a b t j (r • x + s • y) = r * hypAff a b t j x + s * hypAff a b t j y := by
  fin_cases j <;> simp only [hypAff, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  · linear_combination hrs
  · linear_combination -(a + t) * hrs
  · ring

theorem eqn_hypPoint (a b t : ℝ) (j : Fin 3) {v : ℝ × ℝ} (hv : v.1 ^ 2 < v.2) :
    HalfPlane.eqn a b t j (hypPoint v) = (√(v.2 - v.1 ^ 2))⁻¹ * hypAff a b t j v := by
  have h1 := hypPoint_re hv
  have h2 := hypPoint_im_sq hv
  have h3 := hypPoint_im hv
  fin_cases j
  · refine (HalfPlane.eqn_zero _ _ _ _).trans ?_
    rw [h1, h2, h3, div_eq_inv_mul, add_sub_cancel]
    rfl
  · refine (HalfPlane.eqn_one _ _ _ _).trans ?_
    rw [h1, h2, h3, div_eq_inv_mul, add_sub_cancel]
    rfl
  · refine (HalfPlane.eqn_two _ _ _ _).trans ?_
    rw [h1, h3, div_eq_inv_mul]
    rfl

theorem hyp_hasCells : HasCells (hypMirrors hp hq h) := by
  have hS := hypMirrors_isTame hp hq h
  have hf : ∀ j z, (hypMirrors hp hq h).f j z =
      HalfPlane.eqn (coeff q / 2) (coeff p / 2) (hypT p q) j z := fun _ _ => rfl
  have ht := hypT_pos h
  have hre : ∀ z : ℍ, (hypMirrors hp hq h).f 2 z = 0 → z.re = 0 := fun z hz => by
    rw [hf, HalfPlane.eqn_two, div_eq_zero_iff, or_iff_left z.im_pos.ne'] at hz
    linarith
  have hhom : ℝ × ℝ ≃ₜ ℂ := Complex.equivRealProdCLM.symm.toHomeomorph
  refine ⟨?_, ?_, ?_⟩
  · rintro y ⟨-, h1, h2⟩ z ⟨-, h1', h2'⟩
    replace h2 := hre y h2
    replace h2' := hre z h2'
    rw [hf, HalfPlane.eqn_one, h2, div_eq_zero_iff, or_iff_left y.im_pos.ne'] at h1
    rw [hf, HalfPlane.eqn_one, h2', div_eq_zero_iff, or_iff_left z.im_pos.ne'] at h1'
    have h3 : hypT p q - coeff q / 2 ≠ 0 := fun h0 => by
      rw [h0] at h1
      linarith [coeff_nonneg hq]
    have h4 : y.im ^ 2 = z.im ^ 2 := mul_left_cancel₀ h3 (by linarith)
    exact UpperHalfPlane.ext (Complex.ext (h2.trans h2'.symm)
      ((pow_left_inj₀ y.im_pos.le z.im_pos.le two_ne_zero).1 h4))
  · refine Nonempty.map (fun e : _ ≃ₜ ℝ × ℝ => (Homeomorph.setCongr (Set.univ_inter _).symm).trans
      (e.trans hhom)) ?_
    refine exists_homeomorph_star _ hS ((Set.univ_inter _).symm ▸ face₀_nonempty hS)
      (fun z : ℍ => (z.re, z.re ^ 2 + z.im ^ 2)) hypPoint
      (isOpen_lt (continuous_fst.pow 2) continuous_snd) convex_hyp continuousOn_hypPoint
      (fun _ _ => Set.mem_univ _) (Continuous.continuousOn ?_) (fun v hv => Prod.ext ?_ ?_)
      (fun z _ => ⟨lt_add_of_pos_right _ (pow_pos z.im_pos 2), hypPoint_chart z⟩)
      (hypAff (coeff q / 2) (coeff p / 2) (hypT p q)) (hypAff_affine _ _ _)
      (fun v => (√(v.2 - v.1 ^ 2))⁻¹) (fun v hv => inv_pos.2 (sqrt_pos.2 (sub_pos.2 hv)))
      (fun j v hv => eqn_hypPoint _ _ _ j hv)
    · exact continuous_re.prodMk ((continuous_re.pow 2).add (continuous_im.pow 2))
    · exact hypPoint_re hv
    · change (hypPoint v).re ^ 2 + (hypPoint v).im ^ 2 = v.2
      rw [hypPoint_re hv, hypPoint_im_sq hv, add_sub_cancel]
  · have hs : ∀ s : ℝ, 0 < s → ((0, s) : ℝ × ℝ).1 ^ 2 < ((0, s) : ℝ × ℝ).2 := fun s hs => by
      simpa using hs
    refine exists_homeomorph_star _ hS (edge₀_nonempty hS) (fun z : ℍ => z.im ^ 2)
      (fun s => hypPoint (0, s)) isOpen_Ioi (convex_Ioi 0)
      (continuousOn_hypPoint.comp (continuous_const.prodMk continuous_id).continuousOn hs)
      (fun s h0 => ?_) (continuous_im.pow 2).continuousOn (fun s h0 => ?_)
      (fun z hz => ⟨pow_pos z.im_pos 2, ?_⟩)
      (fun j s => hypAff (coeff q / 2) (coeff p / 2) (hypT p q) j (0, s)) ?_
      (fun s => (√(s - 0 ^ 2))⁻¹)
      (fun s h0 => inv_pos.2 (sqrt_pos.2 (sub_pos.2 (hs s h0))))
      (fun j s h0 => eqn_hypPoint _ _ _ j (hs s h0))
    · refine (eqn_hypPoint _ _ _ 2 (hs s h0)).trans ?_
      simp [hypAff]
    · refine (hypPoint_im_sq (hs s h0)).trans ?_
      simp
    · have h1 := hypPoint_chart z
      rwa [hre z hz.1, zero_pow two_ne_zero, zero_add] at h1
    · intro j x y r s hrs
      refine Eq.trans ?_ (hypAff_affine _ _ _ j (0, x) (0, y) r s hrs)
      simp

end HalfPlane

/-! ### The sphere -/

section Sphere

open MirrorSystem

variable (h : coeff q ^ 2 + coeff p ^ 2 < 4)

/-- The point of the sphere on the half-line of a vector. -/
noncomputable def sphPoint (w : EuclideanSpace ℝ (Fin 3)) (hw : w ≠ 0) : Sphere.S2 :=
  ⟨‖w‖⁻¹ • w, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]⟩

theorem sphPoint_apply (w : EuclideanSpace ℝ (Fin 3)) (hw : w ≠ 0) (i : Fin 3) :
    (sphPoint w hw).val i = ‖w‖⁻¹ * w i := rfl

theorem sphPoint_eq {w : EuclideanSpace ℝ (Fin 3)} (hw : w ≠ 0) {c : ℝ} (hc : 0 < c)
    (x : Sphere.S2) (hx : w = c • x.val) : sphPoint w hw = x := by
  have h1 : ‖w‖ = c := by
    rw [hx, norm_smul, mem_sphere_zero_iff_norm.1 x.property, mul_one, norm_of_nonneg hc.le]
  refine Subtype.ext ?_
  change ‖w‖⁻¹ • w = x.val
  rw [h1, hx, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

theorem continuous_sphPoint {E : Type*} [TopologicalSpace E] {w : E → EuclideanSpace ℝ (Fin 3)}
    (hw : ∀ v, w v ≠ 0) (hc : Continuous w) : Continuous fun v => sphPoint (w v) (hw v) :=
  ((hc.norm.inv₀ fun v => norm_ne_zero_iff.2 (hw v)).smul hc).subtype_mk _

theorem continuous_vec {E : Type*} [TopologicalSpace E] {f g k : E → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hk : Continuous k) :
    Continuous fun v => (!₂[f v, g v, k v] : EuclideanSpace ℝ (Fin 3)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> assumption

theorem continuous_coord (i : Fin 3) : Continuous fun x : Sphere.S2 => x.val i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtypeVal

/-- The scalar product with the centre `(t, 0, b)` of the base face. -/
noncomputable def height (a b t : ℝ) (x : Sphere.S2) : ℝ := (t ^ 2 + b ^ 2) * Sphere.eqn a b t 2 x +
  b * Sphere.eqn a b t 1 x + a * b * Sphere.eqn a b t 0 x

theorem height_eq (a b t : ℝ) (x : Sphere.S2) :
    height a b t x = t * (t * x.val 0 + b * x.val 2) := by
  rw [height, Sphere.eqn_zero, Sphere.eqn_one, Sphere.eqn_two]
  ring

/-- The base face is in the open hemisphere around its centre. -/
theorem height_pos {x : Sphere.S2} (hx : x ∈ face₀ (sphMirrors hp hq h)) :
    0 < sphT p q * x.val 0 + coeff p / 2 * x.val 2 := by
  have hS := sphMirrors_isTame hp hq h
  have ht := sphT_pos h
  have ht2 := sphT_sq h
  set S := sphMirrors hp hq h with hSdef
  have hf : ∀ j x, Sphere.eqn (coeff q / 2) (coeff p / 2) (sphT p q) j x = S.f j x :=
    fun _ _ => rfl
  have hinv : ∀ g ∈ parab (coxSystem hp hq) {0, 1}, ∀ x,
      height (coeff q / 2) (coeff p / 2) (sphT p q) (geoAct S g x) =
        height (coeff q / 2) (coeff p / 2) (sphT p q) x := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨i, hi, rfl⟩ := hg
      intro x
      rw [coxSystem_simple, geoAct_s, height, height, hf, hf, hf, hf, hf, hf, S.f_r, S.f_r, S.f_r,
        two_mul_cos hp hq, two_mul_cos hp hq, two_mul_cos hp hq]
      rcases hi with rfl | rfl
      · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_fin_one,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_fin_one,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination coeff p * S.f 1 x * ht2
    | one => intro x; simp
    | mul a b _ _ ha hb => intro x; rw [geoAct_mul, ha, hb]
    | inv a _ ha =>
      intro x
      rw [← ha, ← geoAct_mul, mul_inv_cancel, map_one, IsometryEquiv.coe_one, id]
  obtain ⟨g, hg, y, hy, h2, rfl⟩ := (hS.star_eq _).1 hx
  have h3 := hinv g hg y
  rw [height_eq] at h3
  refine pos_of_mul_pos_right (a := sphT p q) (h3 ▸ ?_) ht.le
  rw [height, hf, hf, hf]
  have h4 := h2 2 (by decide)
  have h5 := hy 0
  have h6 := hy 1
  have h7 := coeff_nonneg hp
  have h8 := coeff_nonneg hq
  positivity

/-- The equations of the three mirrors in the chart of the base face, up to a factor. -/
noncomputable def sphAff (a b t : ℝ) : Fin 3 → ℝ × ℝ → ℝ :=
  ![fun v => v.1, fun v => (t ^ 2 + b ^ 2) * v.2 - a * v.1, fun v => t - b * v.2]

theorem sph_hasCells : HasCells (sphMirrors hp hq h) := by
  have hS := sphMirrors_isTame hp hq h
  have hpos := fun x => height_pos hp hq h (x := x)
  have ht := sphT_pos h
  have hf : ∀ j z, (sphMirrors hp hq h).f j z =
      Sphere.eqn (coeff q / 2) (coeff p / 2) (sphT p q) j z := fun _ _ => rfl
  have hhom : ℝ × ℝ ≃ₜ ℂ := Complex.equivRealProdCLM.symm.toHomeomorph
  generalize ha : coeff q / 2 = a at hf
  generalize hb : coeff p / 2 = b at hf hpos
  have ha0 : 0 ≤ a := by rw [← ha]; linarith [coeff_nonneg hq]
  generalize sphT p q = t at *
  have hN : 0 < t ^ 2 + b ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rintro y ⟨hy, h1, h2⟩ z ⟨hz, h1', h2'⟩
    have h0 := hy 0
    have h0' := hz 0
    rw [hf, Sphere.eqn_zero] at h0 h0'
    rw [hf, Sphere.eqn_two] at h2 h2'
    rw [hf, Sphere.eqn_one, h2] at h1
    rw [hf, Sphere.eqn_one, h2'] at h1'
    have h3 := Sphere.sum_sq y
    have h3' := Sphere.sum_sq z
    rw [h2] at h3
    rw [h2'] at h3'
    have h4 : (t ^ 2 + a ^ 2) * y.val 1 ^ 2 = (t ^ 2 + a ^ 2) * z.val 1 ^ 2 := by
      linear_combination t ^ 2 * h3 - t ^ 2 * h3' - (t * y.val 2 + a * y.val 1) * h1 +
        (t * z.val 2 + a * z.val 1) * h1'
    have h5 : y.val 1 = z.val 1 :=
      (pow_left_inj₀ h0 h0' two_ne_zero).1 (mul_left_cancel₀ (by positivity) h4)
    have h6 : y.val 2 = z.val 2 := by
      rw [h5] at h1
      exact mul_left_cancel₀ ht.ne' (by linarith)
    refine Subtype.ext (PiLp.ext fun i => ?_)
    fin_cases i
    exacts [h2.trans h2'.symm, h5, h6]
  · let w : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun v => !₂[t - b * v.2, v.1, b + t * v.2]
    have hw : ∀ v, t * w v 0 + b * w v 2 = t ^ 2 + b ^ 2 := fun v => by
      change t * (t - b * v.2) + b * (b + t * v.2) = _
      ring
    have hw0 : ∀ v, w v ≠ 0 := fun v h0 => by
      have h1 := hw v
      rw [h0, PiLp.zero_apply, PiLp.zero_apply] at h1
      linarith
    have hwc : Continuous w := continuous_vec (by fun_prop) (by fun_prop) (by fun_prop)
    refine Nonempty.map (fun e : _ ≃ₜ ℝ × ℝ => (Homeomorph.setCongr
      (Set.univ_inter _).symm).trans (e.trans hhom)) ?_
    refine exists_homeomorph_star _ hS ((Set.univ_inter _).symm ▸ face₀_nonempty hS)
      (fun x : Sphere.S2 => ((t ^ 2 + b ^ 2) * x.val 1 / (t * x.val 0 + b * x.val 2),
        (t * x.val 2 - b * x.val 0) / (t * x.val 0 + b * x.val 2)))
      (fun v => sphPoint (w v) (hw0 v)) isOpen_univ convex_univ
      (continuous_sphPoint hw0 hwc).continuousOn
      (fun _ _ => Set.mem_univ _) ?_ (fun v _ => ?_)
      (fun x hx => ⟨Set.mem_univ _, ?_⟩) (sphAff a b t) (fun j x y r s hrs => ?_)
      (fun v => ‖w v‖⁻¹) (fun v _ => inv_pos.2 (norm_pos_iff.2 (hw0 v))) (fun j v _ => ?_)
    · have h0 := continuous_coord 0
      have h1 := continuous_coord 1
      have h2 := continuous_coord 2
      refine ContinuousOn.prodMk (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
        (ContinuousOn.div (by fun_prop) (by fun_prop) ?_) <;>
      exact fun x hx => (hpos x hx.2).ne'
    · have hs : 0 < ‖w v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hw0 v))
      simp only [sphPoint_apply]
      rw [show t * (‖w v‖⁻¹ * w v 0) + b * (‖w v‖⁻¹ * w v 2) = ‖w v‖⁻¹ * (t ^ 2 + b ^ 2) by
        rw [← hw v]; ring]
      refine Prod.ext ?_ ?_
      · change (t ^ 2 + b ^ 2) * (‖w v‖⁻¹ * v.1) / _ = v.1
        rw [div_eq_iff (by positivity)]
        ring
      · change (t * (‖w v‖⁻¹ * (b + t * v.2)) - b * (‖w v‖⁻¹ * (t - b * v.2))) / _ = v.2
        rw [div_eq_iff (by positivity)]
        ring
    · have hl := hpos x hx.2
      refine sphPoint_eq _ (div_pos hN hl) x (PiLp.ext fun i => ?_)
      rw [PiLp.smul_apply, smul_eq_mul]
      fin_cases i
      · change t - b * ((t * x.val 2 - b * x.val 0) / (t * x.val 0 + b * x.val 2)) =
          (t ^ 2 + b ^ 2) / (t * x.val 0 + b * x.val 2) * x.val 0
        field_simp
        ring
      · change (t ^ 2 + b ^ 2) * x.val 1 / (t * x.val 0 + b * x.val 2) =
          (t ^ 2 + b ^ 2) / (t * x.val 0 + b * x.val 2) * x.val 1
        ring
      · change b + t * ((t * x.val 2 - b * x.val 0) / (t * x.val 0 + b * x.val 2)) =
          (t ^ 2 + b ^ 2) / (t * x.val 0 + b * x.val 2) * x.val 2
        field_simp
        ring
    · fin_cases j <;> simp only [sphAff, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · ring
      · linear_combination -t * hrs
    · rw [hf]
      fin_cases j
      · exact Sphere.eqn_zero _ _ _ _
      · refine (Sphere.eqn_one _ _ _ _).trans ?_
        simp only [sphPoint_apply]
        change t * (‖w v‖⁻¹ * (b + t * v.2)) - b * (‖w v‖⁻¹ * (t - b * v.2)) -
          a * (‖w v‖⁻¹ * v.1) = ‖w v‖⁻¹ * ((t ^ 2 + b ^ 2) * v.2 - a * v.1)
        ring
      · exact Sphere.eqn_two _ _ _ _
  · let w : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => !₂[0, s, 1]
    have hw0 : ∀ s, w s ≠ 0 := fun s h0 => by
      have h1 : (1 : ℝ) = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h0
      exact one_ne_zero h1
    have hwc : Continuous w := continuous_vec continuous_const continuous_id continuous_const
    have hpos2 : ∀ x ∈ edge₀ (sphMirrors hp hq h), x.val 0 = 0 ∧ 0 < x.val 2 := fun x hx => by
      have h2 : x.val 0 = 0 := (Sphere.eqn_two a b t x).symm.trans hx.1
      refine ⟨h2, ?_⟩
      have h1 := hx.2 1 (one_mem _) 1 (by decide)
      have h3 := hx.2 _ (simple_mem_parab (coxSystem hp hq) (j := 0) (by simp)) 1 (by decide)
      rw [map_one, IsometryEquiv.coe_one, id, hf, Sphere.eqn_one, h2] at h1
      rw [act_simple, (sphMirrors hp hq h).f_r, two_mul_cos hp hq, hf, hf, Sphere.eqn_one,
        Sphere.eqn_zero, h2] at h3
      have h4 : (!![-2, coeff q, 0; coeff q, -2, coeff p; 0, coeff p, -2] : Matrix _ _ ℝ) 0 1 =
        2 * a := by rw [← ha]; exact (mul_div_cancel₀ _ two_ne_zero).symm
      rw [h4] at h3
      exact pos_of_mul_pos_right (a := t) (by linarith) ht.le
    refine exists_homeomorph_star _ hS (edge₀_nonempty hS)
      (fun x : Sphere.S2 => x.val 1 / x.val 2)
      (fun s => sphPoint (w s) (hw0 s)) isOpen_univ convex_univ
      (continuous_sphPoint hw0 hwc).continuousOn (fun s _ => ?_)
      ((continuous_coord 1).continuousOn.div (continuous_coord 2).continuousOn
        fun x hx => (hpos2 x hx).2.ne') (fun s _ => ?_) (fun x hx => ⟨Set.mem_univ _, ?_⟩)
      ![fun s => s, fun s => t - a * s, fun _ => 0] (fun j x y r s hrs => ?_)
      (fun v => ‖w v‖⁻¹) (fun v _ => inv_pos.2 (norm_pos_iff.2 (hw0 v))) (fun j s _ => ?_)
    · refine (Sphere.eqn_two a b t _).trans ?_
      rw [sphPoint_apply]
      exact mul_zero _
    · have hs : ‖w s‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (hw0 s))
      change ‖w s‖⁻¹ * s / (‖w s‖⁻¹ * 1) = s
      rw [mul_one, mul_div_cancel_left₀ _ hs]
    · obtain ⟨h0, h2⟩ := hpos2 x hx
      refine sphPoint_eq _ (inv_pos.2 h2) x (PiLp.ext fun i => ?_)
      rw [PiLp.smul_apply, smul_eq_mul]
      fin_cases i
      · change (0 : ℝ) = (x.val 2)⁻¹ * x.val 0
        rw [h0, mul_zero]
      · exact div_eq_inv_mul _ _
      · exact (inv_mul_cancel₀ h2.ne').symm
    · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      · linear_combination -t * hrs
      · ring
    · rw [hf]
      fin_cases j
      · exact Sphere.eqn_zero _ _ _ _
      · refine (Sphere.eqn_one _ _ _ _).trans ?_
        simp only [sphPoint_apply]
        change t * (‖w s‖⁻¹ * 1) - b * (‖w s‖⁻¹ * 0) - a * (‖w s‖⁻¹ * s) = ‖w s‖⁻¹ * (t - a * s)
        ring
      · refine (Sphere.eqn_two _ _ _ _).trans ?_
        change ‖w s‖⁻¹ * 0 = ‖w s‖⁻¹ * 0
        rfl

end Sphere

/-- **(5) a) of page 12, with the cells.** For `p, q ≠ 1`, the translates of the side of the
triangle on the mirror of `s₂` and of its end on the mirror of `s₁` form a cellular map on the
sphere, the plane or the half-plane, according to the three lists of (6): its faces are homeomorphic
to the plane and its edges to the line. Its bi-flags are the bi-flags of `C_{p,q}`
(`metrically_regular`, `triangle_smul`). -/
@[montpellier "88, 12"]
theorem exists_cellular_mirrors (hp : p ≠ 1) (hq : q ≠ 1) :
    (IsSpherical p q → ∃ S : MirrorSystem (coxMatrix hp hq) Sphere.S2, S.IsTame ∧
        IsCellularMap (edgeSet S) (vertexSet S)) ∧
      (IsEuclidean p q → ∃ S : MirrorSystem (coxMatrix hp hq) ℂ, S.IsTame ∧
        IsCellularMap (edgeSet S) (vertexSet S)) ∧
      (IsHyperbolic p q → ∃ S : MirrorSystem (coxMatrix hp hq) UpperHalfPlane, S.IsTame ∧
        IsCellularMap (edgeSet S) (vertexSet S)) :=
  ⟨fun h => ⟨_, sphMirrors_isTame hp hq (coeff_lt_four hp hq h),
      (sph_hasCells hp hq _).isCellularMap (sphMirrors_isTame hp hq _)⟩,
    fun h => ⟨_, planeMirrors_isTame hp hq (four_eq_coeff h),
      (plane_hasCells hp hq _).isCellularMap (planeMirrors_isTame hp hq _)⟩,
    fun h => ⟨_, hypMirrors_isTame hp hq (four_lt_coeff h),
      (hyp_hasCells hp hq _).isCellularMap (hypMirrors_isTame hp hq _)⟩⟩

end Grothendieck.Folder88.Maps
