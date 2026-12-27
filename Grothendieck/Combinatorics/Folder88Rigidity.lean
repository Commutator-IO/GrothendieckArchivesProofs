/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Combinatorics.Folder88Cells
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Grothendieck.Attr

/-!
HEADER
-/

@[expose] public section

namespace Grothendieck.Folder88.Maps

open Real Topology MirrorSystem

variable {p q : ℕ} {hp : p ≠ 1} {hq : q ≠ 1} {X : Type*} [MetricSpace X]

/-- An isometry of the surface which preserves the graph `K₀` and the set `S₀` of the vertices. -/
def Preserves (S : MirrorSystem (coxMatrix hp hq) X) (φ : X ≃ᵢ X) : Prop :=
  φ '' edgeSet S = edgeSet S ∧ φ '' vertexSet S = vertexSet S

theorem preserves_geoAct (S : MirrorSystem (coxMatrix hp hq) X) (γ : GammaPQ p q) :
    Preserves S (geoAct S γ) := ⟨image_edgeSet S γ, image_vertexSet S γ⟩

theorem Preserves.mul {S : MirrorSystem (coxMatrix hp hq) X} {φ ψ : X ≃ᵢ X} (h : Preserves S φ)
    (h' : Preserves S ψ) : Preserves S (φ * ψ) := by
  constructor <;> rw [IsometryEquiv.coe_mul, Set.image_comp]
  · rw [h'.1, h.1]
  · rw [h'.2, h.2]

/-- The properties of the three geometries used to determine the isometries of the map. -/
structure IsRigid (S : MirrorSystem (coxMatrix hp hq) X) : Prop where
  /-- The triangle has at most one vertex on the mirrors of `s₁` and `s₂`. -/
  vertex : {y | y ∈ S.chamber ∧ S.f 1 y = 0 ∧ S.f 2 y = 0}.Subsingleton
  /-- The triangle has at most one vertex on the mirrors of `s₀` and `s₂`. -/
  middle : {y | y ∈ S.chamber ∧ S.f 0 y = 0 ∧ S.f 2 y = 0}.Subsingleton
  /-- Two points at the same distances from both vertices are equal or exchanged by `s₂`. -/
  refl : ∀ v ∈ S.chamber, S.f 1 v = 0 → S.f 2 v = 0 → ∀ m ∈ S.chamber, S.f 0 m = 0 →
    S.f 2 m = 0 → ∀ x y, dist x v = dist y v → dist x m = dist y m → y = x ∨ y = S.r 2 x
  /-- The first vertex is a limit of points of the side of the triangle on the mirror of `s₂`. -/
  closure : ∀ v ∈ S.chamber, S.f 1 v = 0 → S.f 2 v = 0 →
    v ∈ closure {y | y ∈ S.chamber ∧ S.f 2 y = 0 ∧ 0 < S.f 1 y}

section Abstract

variable {S : MirrorSystem (coxMatrix hp hq) X} (hS : S.IsTame)
include hS

/-- A point at the same distance of a point off the mirror `i` and of its image by the reflection is
on the mirror. -/
theorem f_eq_zero_of_dist {i : Fin 3} {x v : X} (hv : 0 < S.f i v)
    (h : dist (S.r i x) v = dist x v) : S.f i x = 0 := by
  rcases lt_trichotomy (S.f i x) 0 with h1 | h1 | h1
  · exact absurd h (hS.nearer i x v h1 hv).ne
  · exact h1
  · have h2 : S.f i (S.r i x) < 0 := by
      rw [S.f_r, (coxMatrix hp hq).diagonal, Nat.cast_one, div_one, cos_pi]
      linarith
    have h3 := hS.nearer i _ v h2 hv
    have h4 : S.r i (S.r i x) = x := by
      rw [← geoAct_s, ← geoAct_mul, s_mul_self, map_one, IsometryEquiv.coe_one, id]
    rw [h4] at h3
    exact absurd h h3.ne'

omit hS in
theorem r_r (i : Fin 3) (x : X) : S.r i (S.r i x) = x := by
  rw [← geoAct_s, ← geoAct_mul, s_mul_self, map_one, IsometryEquiv.coe_one, id]

/-- An isometry which sends every point to itself or to its image by the reflection `sᵢ` is the
identity or `sᵢ`. -/
theorem eq_one_or_eq_r {i : Fin 3} {φ : X ≃ᵢ X} (h : ∀ x, φ x = x ∨ φ x = S.r i x) :
    φ = 1 ∨ φ = S.r i := by
  obtain ⟨c, hc⟩ := hS.nonempty
  have key : ∀ ψ : X ≃ᵢ X, (∀ x, ψ x = x ∨ ψ x = S.r i x) → ψ c = c → ψ = 1 := by
    intro ψ hψ hc'
    refine IsometryEquiv.ext fun x => ?_
    rcases hψ x with h1 | h1
    · exact h1
    · have h2 : S.f i x = 0 := f_eq_zero_of_dist hS (hc i) (by
        nth_rewrite 1 [← h1, ← hc']
        exact ψ.dist_eq x c)
      rw [h1, S.r_eq_self_iff.2 h2]
      rfl
  rcases h c with h1 | h1
  · exact Or.inl (key φ h h1)
  · right
    have h2 := key (S.r i * φ) (fun x => ?_) (by rw [IsometryEquiv.mul_apply, h1, r_r])
    · refine IsometryEquiv.ext fun x => ?_
      have h3 : S.r i (φ x) = x := by
        rw [← IsometryEquiv.mul_apply, h2, IsometryEquiv.coe_one, id]
      rw [← r_r (S := S) i (φ x), h3]
    · rw [IsometryEquiv.mul_apply]
      rcases h x with h3 | h3
      · right; rw [h3]
      · left; rw [h3, r_r]

variable [ProperSpace X]

/-- The vertices in the closure of the base edge are its two ends. -/
theorem eq_or_eq_of_mem_closure (hr : IsRigid S) {v x : X} (hv : v ∈ S.chamber) (h1 : S.f 1 v = 0)
    (h2 : S.f 2 v = 0) (hx : x ∈ vertexSet S) (hx' : x ∈ closure (edge₀ S)) :
    x = v ∨ x = S.r 0 v := by
  classical
  let A : GammaPQ p q → Set X := fun w =>
    if w ∈ parab (coxSystem hp hq) {0, 2} then S.chamber ∩ {y | S.f 2 y = 0} else ∅
  have hA : IsClosed (⋃ w, S.act (coxSystem hp hq) w '' A w) := by
    refine hS.isClosed_iUnion _ (fun w => ?_) fun w => ?_
    · by_cases hw : w ∈ parab (coxSystem hp hq) {0, 2}
      · simp only [A, ite_eq_left hw]
        exact hS.isClosed_chamber.inter (isClosed_eq (hS.cont 2) continuous_const)
      · simp only [A, ite_eq_right hw]
        exact isClosed_empty
    · by_cases hw : w ∈ parab (coxSystem hp hq) {0, 2}
      · simp only [A, ite_eq_left hw]
        exact Set.inter_subset_left
      · simp only [A, ite_eq_right hw]
        exact Set.empty_subset _
  have hsub : edge₀ S ⊆ ⋃ w, S.act (coxSystem hp hq) w '' A w := by
    intro y hy
    obtain ⟨g, hg, z, hz, -, rfl⟩ := (hS.star_eq _).1 hy.2
    refine Set.mem_iUnion.2 ⟨g, z, ?_, rfl⟩
    simp only [A, ite_eq_left hg]
    exact ⟨hz, (f_two_geoAct_eq_zero_iff S hg z).1 hy.1⟩
  obtain ⟨g, y, hy, rfl⟩ := Set.mem_iUnion.1 (closure_minimal hsub hA hx')
  by_cases hg : g ∈ parab (coxSystem hp hq) {0, 2}
  swap
  · simp only [A, ite_eq_right hg] at hy
    exact hy.elim
  simp only [A, ite_eq_left hg] at hy
  have hyv : y = v := by
    change geoAct S g y ∈ _ at hx
    rw [geoAct_mem_vertexSet, mem_vertexSet_iff S hy.1] at hx
    exact hr.vertex ⟨hy.1, hx⟩ ⟨hv, h1, h2⟩
  subst hyv
  have key : ∀ x, (geoAct S g x = y ∨ geoAct S g x = S.r 0 y) ↔ (x = y ∨ x = S.r 0 y) := by
    clear hx hx'
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨i, hi, rfl⟩ := hg
      intro x
      rw [coxSystem_simple, geoAct_s]
      rcases hi with rfl | rfl
      · rw [(S.r 0).injective.eq_iff, or_comm]
        refine or_congr_right ?_
        rw [← (S.r 0).injective.eq_iff, r_r]
      · have hy2 : S.r 2 y = y := S.r_eq_self_iff.2 h2
        have hy0 : S.r 2 (S.r 0 y) = S.r 0 y := S.r_eq_self_iff.2 (by
          rw [S.f_r, two_mul_cos hp hq, h2]; simp)
        nth_rewrite 1 [← hy2]
        nth_rewrite 1 [← hy0]
        rw [(S.r 2).injective.eq_iff, (S.r 2).injective.eq_iff]
    | one => intro x; simp
    | mul a b _ _ ha hb => intro x; rw [geoAct_mul, ha, hb]
    | inv a _ ha =>
      intro x
      rw [← ha, ← geoAct_mul, mul_inv_cancel, map_one, IsometryEquiv.coe_one, id]
  exact (key y).2 (Or.inl rfl)

theorem edge₀_eq_component (hc : HasCells S) {x : X} (hx : x ∈ edge₀ S) :
    connectedComponentIn (edgeSet S \ vertexSet S) x = edge₀ S := by
  have h1 : geoAct S 1 '' edge₀ S = edge₀ S := by
    rw [map_one, IsometryEquiv.coe_one, Set.image_id]
  exact (edge_eq hS hc.isPreconnected_edge₀ 1 (h1.symm ▸ hx)).trans h1

/-- An isometry which preserves the map sends the base edge to an edge. -/
theorem exists_image_edge₀ (hc : HasCells S) {φ : X ≃ᵢ X} (hφ : Preserves S φ) :
    ∃ γ, φ '' edge₀ S = geoAct S γ '' edge₀ S := by
  obtain ⟨m, hm⟩ := edge₀_nonempty hS
  have hF : φ '' (edgeSet S \ vertexSet S) = edgeSet S \ vertexSet S := by
    rw [Set.image_sdiff φ.injective, hφ.1, hφ.2]
  have hmF : m ∈ edgeSet S \ vertexSet S := by
    rw [edgeSet_diff hS]
    exact Set.mem_iUnion.2 ⟨1, m, hm, by simp⟩
  have h2 : φ m ∈ edgeSet S \ vertexSet S := hF ▸ Set.mem_image_of_mem φ hmF
  rw [edgeSet_diff hS] at h2
  obtain ⟨γ, hγ⟩ := Set.mem_iUnion.1 h2
  refine ⟨γ, ?_⟩
  rw [← edge_eq hS hc.isPreconnected_edge₀ γ hγ, ← edge₀_eq_component hS hc hm]
  exact (φ.toHomeomorph.image_connectedComponentIn hmF).trans (by
    change connectedComponentIn (φ '' _) (φ m) = _
    rw [hF])

/-- **The isometries of the geodesic map, for `p` finite**: they are given by `Γ_{p,q}`. -/
theorem exists_eq_geoAct (hc : HasCells S) (hr : IsRigid S) (hp0 : p ≠ 0) {φ : X ≃ᵢ X}
    (hφ : Preserves S φ) : ∃ γ, φ = geoAct S γ := by
  obtain ⟨v, h1, h2, h0⟩ := hS.vertex 1 2 (by decide) hp0
  replace h0 := h0 0 (by decide) (by decide)
  have hv : v ∈ S.chamber := fun k => by fin_cases k; exacts [h0.le, h1.ge, h2.ge]
  obtain ⟨m, hm0, hm2, hm1⟩ := hS.vertex 0 2 (by decide) two_ne_zero
  replace hm1 := hm1 1 (by decide) (by decide)
  have hm : m ∈ S.chamber := fun k => by fin_cases k; exacts [hm0.ge, hm1.le, hm2.ge]
  have hstar : ∀ y ∈ S.chamber, 0 < S.f 1 y → y ∈ S.star (coxSystem hp hq) {0, 2} :=
    fun y hy hy1 => S.mem_star_of_mem_chamber _ hy fun k hk => by
      have : k = 1 := by revert hk; revert k; decide
      rwa [this]
  have hmE : m ∈ edge₀ S := ⟨hm2, hstar m hm hm1⟩
  have hvE : v ∈ closure (edge₀ S) := by
    refine closure_mono ?_ (hr.closure v hv h1 h2)
    rintro y ⟨hy, hy2, hy1⟩
    exact ⟨hy2, hstar y hy hy1⟩
  have hvS : v ∈ vertexSet S := (mem_vertexSet_iff S hv).2 ⟨h1, h2⟩
  have hne : S.r 0 v ≠ v := fun h => h0.ne' (S.r_eq_self_iff.1 h)
  have hvS' : S.r 0 v ∈ vertexSet S := by rwa [← geoAct_s, geoAct_mem_vertexSet]
  have hE0 : S.r 0 '' edge₀ S = edge₀ S := by
    have h : ∀ x, S.r 0 x ∈ edge₀ S ↔ x ∈ edge₀ S := fun x => by
      have hg := simple_mem_parab (coxSystem hp hq) (J := {0, 2}) (j := 0) (by simp)
      have h3 := f_two_geoAct_eq_zero_iff S hg x
      have h4 := S.act_mem_star_iff (coxSystem hp hq) hg (x := x)
      rw [coxSystem_simple, geoAct_s] at h3
      rw [act_simple] at h4
      exact and_congr h3 h4
    ext x
    refine ⟨?_, fun hx => ⟨S.r 0 x, (h x).2 hx, r_r 0 x⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact (h y).2 hy
  have hvE' : S.r 0 v ∈ closure (edge₀ S) := by
    rw [← hE0]
    exact (S.r 0).continuous.continuousOn.image_closure.trans subset_rfl ⟨v, hvE, rfl⟩
  -- the case where the base edge and its end are preserved
  have key : ∀ ψ : X ≃ᵢ X, Preserves S ψ → ψ '' edge₀ S = edge₀ S → ψ v = v →
      ∃ γ, ψ = geoAct S γ := by
    intro ψ hψ hE hψv
    have hend : ∀ x ∈ vertexSet S, x ∈ closure (edge₀ S) → ψ x = v ∨ ψ x = S.r 0 v := by
      intro x hx hx'
      refine eq_or_eq_of_mem_closure hS hr hv h1 h2 (hψ.2.le ⟨x, hx, rfl⟩) ?_
      rw [← hE]
      exact ψ.continuous.continuousOn.image_closure ⟨x, hx', rfl⟩
    have hv' : ψ (S.r 0 v) = S.r 0 v := by
      rcases hend _ hvS' hvE' with h | h
      · exact absurd (ψ.injective (h.trans hψv.symm)) hne
      · exact h
    have hmψ : ψ m ∈ edge₀ S := hE.le ⟨m, hmE, rfl⟩
    have hf0 : S.f 0 (ψ m) = 0 := by
      refine f_eq_zero_of_dist hS h0 ?_
      calc dist (S.r 0 (ψ m)) v = dist (ψ m) (S.r 0 v) := by
            rw [← (S.r 0).dist_eq, r_r]
        _ = dist m (S.r 0 v) := by rw [← hv', ψ.dist_eq, hv']
        _ = dist m v := by
            rw [← (S.r 0).dist_eq, r_r, S.r_eq_self_iff.2 hm0]
        _ = dist (ψ m) v := by rw [← ψ.dist_eq, hψv]
    have hf1 : 0 < S.f 1 (ψ m) := by
      have := hmψ.2 1 (one_mem _) 1 (by decide)
      rwa [map_one, IsometryEquiv.coe_one, id] at this
    have hmm : ψ m = m := hr.middle
      ⟨fun k => by fin_cases k; exacts [hf0.ge, hf1.le, (hmψ.1 : S.f 2 _ = 0).ge], hf0, hmψ.1⟩
      ⟨hm, hm0, hm2⟩
    have h3 : ∀ x, ψ x = x ∨ ψ x = S.r 2 x := fun x =>
      hr.refl v hv h1 h2 m hm hm0 hm2 x (ψ x) (by rw [← ψ.dist_eq x v, hψv])
        (by rw [← ψ.dist_eq x m, hmm])
    rcases eq_one_or_eq_r hS h3 with h | h
    · exact ⟨1, by rw [h, map_one]⟩
    · exact ⟨s p q 2, by rw [h, geoAct_s]⟩
  -- reduction to this case
  obtain ⟨γ, hγ⟩ := exists_image_edge₀ hS hc hφ
  have hback : ∀ (γ : GammaPQ p q) (ψ : X ≃ᵢ X), (∃ δ, geoAct S γ⁻¹ * ψ = geoAct S δ) →
      ∃ δ, ψ = geoAct S δ := by
    rintro γ ψ ⟨δ, hδ⟩
    refine ⟨γ * δ, ?_⟩
    rw [map_mul, ← hδ, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  refine hback γ φ ?_
  have hψ := (preserves_geoAct S γ⁻¹).mul hφ
  have hψE : (geoAct S γ⁻¹ * φ) '' edge₀ S = edge₀ S := by
    rw [IsometryEquiv.coe_mul, Set.image_comp, hγ, ← Set.image_comp, ← IsometryEquiv.coe_mul,
      ← map_mul, inv_mul_cancel, map_one, IsometryEquiv.coe_one, Set.image_id]
  generalize geoAct S γ⁻¹ * φ = ψ at hψ hψE
  have hψv : ψ v = v ∨ ψ v = S.r 0 v := by
    refine eq_or_eq_of_mem_closure hS hr hv h1 h2 (hψ.2.le ⟨v, hvS, rfl⟩) ?_
    rw [← hψE]
    exact ψ.continuous.continuousOn.image_closure ⟨v, hvE, rfl⟩
  rcases hψv with h | h
  · exact key ψ hψ hψE h
  · refine hback (s p q 0) ψ (key _ ((preserves_geoAct S _).mul hψ) ?_ ?_)
    · rw [s_inv, geoAct_s, IsometryEquiv.coe_mul, Set.image_comp, hψE, hE0]
    · rw [s_inv, geoAct_s, IsometryEquiv.mul_apply, h, r_r]

end Abstract

/-! ### The three geometries -/

/-- To prove that `y` is the image of `x` by the reflection `s₂`, it is enough to compare the three
equations. -/
theorem eq_r_two (S : MirrorSystem (coxMatrix hp hq) X) {x y : X} (h0 : S.f 0 y = S.f 0 x)
    (h1 : S.f 1 y = S.f 1 x + coeff p * S.f 2 x) (h2 : S.f 2 y = -S.f 2 x) : y = S.r 2 x := by
  refine S.ext _ _ fun i => ?_
  rw [S.f_r, two_mul_cos hp hq]
  fin_cases i
  · simpa using h0
  · simpa using h1
  · refine h2.trans ?_
    change -S.f 2 x = S.f 2 x + -2 * S.f 2 x
    ring

theorem mem_closure_of_path {T : Set X} {c : ℝ → X} (hc : Continuous c)
    (h : ∀ r, 0 ≤ r → r < 1 → c r ∈ T) : c 1 ∈ closure T :=
  map_mem_closure (s := Set.Ico 0 1) hc
    (by rw [closure_Ico zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩) fun r hr => h r hr.1 hr.2

variable (hp hq)

theorem plane_isRigid (h : coeff q ^ 2 + coeff p ^ 2 = 4) : IsRigid (planeMirrors hp hq h) := by
  have hf : ∀ j z, (planeMirrors hp hq h).f j z = Plane.eqn (coeff q / 2) (coeff p / 2) j z :=
    fun _ _ => rfl
  refine ⟨(plane_hasCells hp hq h).vertex, ?_, ?_, ?_⟩
  · rintro y ⟨-, h0, h2⟩ z ⟨-, h0', h2'⟩
    rw [hf, Plane.eqn_two] at h2 h2'
    rw [hf, Plane.eqn_zero] at h0 h0'
    exact Complex.ext (h2.trans h2'.symm) (h0.trans h0'.symm)
  · intro v _ h1 h2 m _ h0 h2' x y hv hm
    rw [hf, Plane.eqn_two] at h2 h2'
    rw [hf, Plane.eqn_zero] at h0
    rw [hf, Plane.eqn_one, h2] at h1
    have hv0 : v.im ≠ 0 := fun h0 => by rw [h0] at h1; norm_num at h1
    replace hv := congrArg (· ^ 2) hv
    replace hm := congrArg (· ^ 2) hm
    simp only [Plane.dist_sq, h2, h2', h0] at hv hm
    have h3 : x.im = y.im := mul_left_cancel₀ hv0 (by linarith)
    rw [h3] at hm
    have h4 : y.re ^ 2 = x.re ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h5 | h5
    · exact Or.inl (Complex.ext h5 h3.symm)
    · right
      apply eq_r_two <;> simp only [hf, Plane.eqn_zero, Plane.eqn_one, Plane.eqn_two, h3, h5]
      ring
  · intro v hv h1 h2
    have h0 := hv 0
    rw [hf, Plane.eqn_two] at h2
    rw [hf, Plane.eqn_zero] at h0
    rw [hf, Plane.eqn_one, h2] at h1
    have hc : Continuous fun r : ℝ => (⟨0, r * v.im⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_const.prodMk (continuous_id.mul continuous_const))
    have h3 := mem_closure_of_path (T := {y | y ∈ (planeMirrors hp hq h).chamber ∧
      (planeMirrors hp hq h).f 2 y = 0 ∧ 0 < (planeMirrors hp hq h).f 1 y}) hc fun r hr hr1 => ?_
    · rwa [one_mul, show (⟨0, v.im⟩ : ℂ) = v from Complex.ext h2.symm rfl] at h3
    · have h4 : 0 < (planeMirrors hp hq h).f 1 ⟨0, r * v.im⟩ := by
        rw [hf, Plane.eqn_one]
        change 0 < 1 - coeff p / 2 * 0 - coeff q / 2 * (r * v.im)
        nlinarith
      have h5 : (planeMirrors hp hq h).f 2 ⟨0, r * v.im⟩ = 0 := Plane.eqn_two _ _ _
      refine ⟨fun k => ?_, h5, h4⟩
      fin_cases k
      · refine (mul_nonneg hr h0).trans_eq (Eq.symm ?_)
        exact Plane.eqn_zero _ _ _
      · exact h4.le
      · exact h5.ge

theorem hyp_isRigid (h : 4 < coeff q ^ 2 + coeff p ^ 2) : IsRigid (hypMirrors hp hq h) := by
  have hf : ∀ j z, (hypMirrors hp hq h).f j z =
      HalfPlane.eqn (coeff q / 2) (coeff p / 2) (hypT p q) j z := fun _ _ => rfl
  have ht := hypT_pos h
  have hre : ∀ z : UpperHalfPlane, (hypMirrors hp hq h).f 2 z = 0 → z.re = 0 := fun z hz => by
    rw [hf, HalfPlane.eqn_two, div_eq_zero_iff, or_iff_left z.im_pos.ne'] at hz
    linarith
  have him : ∀ z : UpperHalfPlane, (hypMirrors hp hq h).f 0 z = 0 → z.re = 0 → z.im = 1 := by
    intro z hz h0
    rw [hf, HalfPlane.eqn_zero, div_eq_zero_iff, or_iff_left z.im_pos.ne', h0] at hz
    exact (pow_left_inj₀ z.im_pos.le zero_le_one two_ne_zero).1 (by linarith)
  have hv1 : ∀ z : UpperHalfPlane, (hypMirrors hp hq h).f 1 z = 0 → z.re = 0 →
      (hypT p q - coeff q / 2) * z.im ^ 2 + coeff q / 2 + hypT p q = 0 := fun z hz h0 => by
    rw [hf, HalfPlane.eqn_one, div_eq_zero_iff, or_iff_left z.im_pos.ne', h0] at hz
    linarith
  refine ⟨(hyp_hasCells hp hq h).vertex, ?_, ?_, ?_⟩
  · rintro y ⟨-, h0, h2⟩ z ⟨-, h0', h2'⟩
    replace h2 := hre y h2
    replace h2' := hre z h2'
    exact UpperHalfPlane.ext (Complex.ext (h2.trans h2'.symm)
      ((him y h0 h2).trans (him z h0' h2').symm))
  · intro v _ h1 h2 m _ h0 h2' x y hv hm
    replace h2 := hre v h2
    replace h2' := hre m h2'
    replace h0 := him m h0 h2'
    replace h1 := hv1 v h1 h2
    have hv0 := v.im_pos
    have hx := x.im_pos
    have hy := y.im_pos
    have hne : v.im ^ 2 ≠ 1 := fun h0 => by rw [h0] at h1; linarith
    replace hv := congrArg cosh hv
    replace hm := congrArg cosh hm
    rw [HalfPlane.cosh_dist_eq, HalfPlane.cosh_dist_eq, div_eq_div_iff (by positivity)
      (by positivity), h2] at hv
    rw [HalfPlane.cosh_dist_eq, HalfPlane.cosh_dist_eq, h2', h0, div_eq_div_iff (by positivity)
      (by positivity)] at hm
    have hv' := mul_left_cancel₀ hv0.ne' (show v.im * ((x.re ^ 2 + x.im ^ 2 + v.im ^ 2) * y.im) =
      v.im * ((y.re ^ 2 + y.im ^ 2 + v.im ^ 2) * x.im) by linear_combination hv / 2)
    have h3 : x.im = y.im :=
      mul_left_cancel₀ (sub_ne_zero.2 hne) (by linear_combination hm / 2 - hv')
    rw [h3] at hv'
    have h4 : y.re ^ 2 = x.re ^ 2 := by linarith [mul_right_cancel₀ hy.ne' hv']
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h4 with h5 | h5
    · exact Or.inl (UpperHalfPlane.ext (Complex.ext h5 h3.symm))
    · right
      apply eq_r_two <;> simp only [hf, HalfPlane.eqn_zero, HalfPlane.eqn_one, HalfPlane.eqn_two,
        h3, h5] <;> ring
  · intro v hv h1 h2
    have h0 := hv 0
    replace h2 := hre v h2
    replace h1 := hv1 v h1 h2
    have hv0 := v.im_pos
    rw [hf, HalfPlane.eqn_zero, h2, le_div_iff₀ hv0] at h0
    have hge : 1 ≤ v.im := by nlinarith
    have hlt : hypT p q < coeff q / 2 := by
      by_contra! hle
      have h3 := mul_nonneg (sub_nonneg.2 hle) (sq_nonneg v.im)
      linarith [coeff_nonneg hq]
    have hpos : ∀ r : ℝ, 0 < 1 + (v.im - 1) * |r| := fun r => by
      have := mul_nonneg (sub_nonneg.2 hge) (abs_nonneg r)
      linarith
    let c : ℝ → UpperHalfPlane := fun r => ⟨⟨0, 1 + (v.im - 1) * |r|⟩, hpos r⟩
    have hc : Continuous c := by
      rw [UpperHalfPlane.isEmbedding_coe.isInducing.continuous_iff]
      exact Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk
        (continuous_const.add (continuous_const.mul continuous_abs)))
    have h3 := mem_closure_of_path (T := {y | y ∈ (hypMirrors hp hq h).chamber ∧
      (hypMirrors hp hq h).f 2 y = 0 ∧ 0 < (hypMirrors hp hq h).f 1 y}) hc fun r hr hr1 => ?_
    · have h4 : c 1 = v := by
        refine UpperHalfPlane.ext (Complex.ext h2.symm ?_)
        change 1 + (v.im - 1) * |1| = v.im
        rw [abs_one]
        ring
      rwa [h4] at h3
    · have hcr : (c r).re = 0 := rfl
      have hci : (c r).im = 1 + (v.im - 1) * r := by
        change 1 + (v.im - 1) * |r| = _
        rw [abs_of_nonneg hr]
      have hci0 := (c r).im_pos
      have hcr1 : 1 ≤ (c r).im := by nlinarith
      have hv2 : 1 < v.im := lt_of_le_of_ne hge fun h => by
        rw [← h] at h1
        linarith
      have hcv : (c r).im < v.im := by nlinarith
      have hcv2 : (c r).im ^ 2 < v.im ^ 2 := pow_lt_pow_left₀ hcv hci0.le two_ne_zero
      have h4 : 0 < (hypMirrors hp hq h).f 1 (c r) := by
        rw [hf, HalfPlane.eqn_one, hcr]
        refine div_pos ?_ hci0
        have := mul_lt_mul_of_neg_left hcv2 (sub_neg.2 hlt)
        linarith
      have h5 : (hypMirrors hp hq h).f 2 (c r) = 0 := by
        rw [hf, HalfPlane.eqn_two, hcr, mul_zero, zero_div]
      have h6 : 0 ≤ (hypMirrors hp hq h).f 0 (c r) := by
        rw [hf, HalfPlane.eqn_zero, hcr]
        refine div_nonneg ?_ hci0.le
        nlinarith
      refine ⟨fun k => ?_, h5, h4⟩
      fin_cases k
      exacts [h6, h4.le, h5.ge]

theorem sph_isRigid (h : coeff q ^ 2 + coeff p ^ 2 < 4) : IsRigid (sphMirrors hp hq h) := by
  have ht := sphT_pos h
  have hc := sph_hasCells hp hq h
  have hS := sphMirrors_isTame hp hq h
  have hf : ∀ j z, (sphMirrors hp hq h).f j z =
      Sphere.eqn (coeff q / 2) (coeff p / 2) (sphT p q) j z := fun _ _ => rfl
  have hm1 : ∀ y ∈ (sphMirrors hp hq h).chamber, (sphMirrors hp hq h).f 0 y = 0 →
      (sphMirrors hp hq h).f 2 y = 0 → y.val 0 = 0 ∧ y.val 1 = 0 ∧ y.val 2 = 1 := by
    intro y hy h0 h2
    have h1 := hy 1
    rw [hf, Sphere.eqn_zero] at h0
    rw [hf, Sphere.eqn_two] at h2
    rw [hf, Sphere.eqn_one, h0, h2] at h1
    have h3 := Sphere.sum_sq y
    rw [h0, h2] at h3
    have h4 : 0 ≤ y.val 2 := nonneg_of_mul_nonneg_right (by linarith) ht
    exact ⟨h2, h0, (pow_left_inj₀ h4 zero_le_one two_ne_zero).1 (by linarith)⟩
  have hS2 : ∀ x y : Sphere.S2, (∀ i, x.val i = y.val i) → x = y := fun x y h =>
    Subtype.ext (PiLp.ext h)
  have hv1 : ∀ v ∈ (sphMirrors hp hq h).chamber, (sphMirrors hp hq h).f 1 v = 0 →
      (sphMirrors hp hq h).f 2 v = 0 → v.val 0 = 0 ∧ sphT p q * v.val 2 = coeff q / 2 * v.val 1 ∧
        0 < v.val 1 := by
    intro v hv h1 h2
    have h0 := hv 0
    rw [hf, Sphere.eqn_zero] at h0
    rw [hf, Sphere.eqn_two] at h2
    rw [hf, Sphere.eqn_one, h2] at h1
    refine ⟨h2, by linarith, h0.lt_of_ne' fun h3 => ?_⟩
    rw [h3] at h1
    have h4 : v.val 2 = 0 := mul_left_cancel₀ ht.ne' (by linarith)
    have h5 := Sphere.sum_sq v
    rw [h2, h3, h4] at h5
    norm_num at h5
  refine ⟨hc.vertex, ?_, ?_, ?_⟩
  · rintro y ⟨hy, h0, h2⟩ z ⟨hz, h0', h2'⟩
    obtain ⟨a0, a1, a2⟩ := hm1 y hy h0 h2
    obtain ⟨b0, b1, b2⟩ := hm1 z hz h0' h2'
    refine hS2 _ _ fun i => ?_
    fin_cases i
    exacts [a0.trans b0.symm, a1.trans b1.symm, a2.trans b2.symm]
  · intro v hvc h1 h2 m hmc h0 h2' x y hv hm
    obtain ⟨a0, a1, a2⟩ := hm1 m hmc h0 h2'
    obtain ⟨b0, b1, b2⟩ := hv1 v hvc h1 h2
    replace hv := congrArg (· ^ 2) hv
    replace hm := congrArg (· ^ 2) hm
    simp only [Sphere.dist_sq, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
      conj_trivial, a0, a1, a2, b0] at hv hm
    have h3 : x.val 2 = y.val 2 := by linarith
    have h4 : x.val 1 = y.val 1 := mul_left_cancel₀ b2.ne' (by rw [h3] at hv; linarith)
    have h5 := Sphere.sum_sq x
    have h6 := Sphere.sum_sq y
    rw [h3, h4] at h5
    have h7 : y.val 0 ^ 2 = x.val 0 ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h7 with h8 | h8
    · refine Or.inl (hS2 _ _ fun i => ?_)
      fin_cases i
      exacts [h8, h4.symm, h3.symm]
    · right
      apply eq_r_two <;> simp only [hf, Sphere.eqn_zero, Sphere.eqn_one, Sphere.eqn_two, h3, h4, h8]
      ring
  · intro v hv h1 h2
    obtain ⟨b0, b1, b2⟩ := hv1 v hv h1 h2
    let w : ℝ → EuclideanSpace ℝ (Fin 3) := fun r => !₂[0, r * v.val 1, r * v.val 2 + (1 - r)]
    have hw0 : ∀ r, w r ≠ 0 := fun r h0 => by
      have h3 : r * v.val 1 = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h0
      have h4 : r * v.val 2 + (1 - r) = 0 :=
        congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h0
      rcases mul_eq_zero.1 h3 with h5 | h5
      · rw [h5] at h4; norm_num at h4
      · exact b2.ne' h5
    have hwc : Continuous w := continuous_vec continuous_const (by fun_prop) (by fun_prop)
    have h3 := mem_closure_of_path (T := {y | y ∈ (sphMirrors hp hq h).chamber ∧
      (sphMirrors hp hq h).f 2 y = 0 ∧ 0 < (sphMirrors hp hq h).f 1 y})
      (continuous_sphPoint hw0 hwc) fun r hr hr1 => ?_
    · rwa [sphPoint_eq (hw0 1) one_pos v (PiLp.ext fun i => ?_)] at h3
      rw [one_smul]
      fin_cases i
      · exact b0.symm
      · exact one_mul _
      · change 1 * v.val 2 + (1 - 1) = v.val 2
        ring
    · have hs : 0 < ‖w r‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (hw0 r))
      have h4 : 0 < (sphMirrors hp hq h).f 1 (sphPoint (w r) (hw0 r)) := by
        rw [hf, Sphere.eqn_one, sphPoint_apply, sphPoint_apply, sphPoint_apply]
        have h5 : sphT p q * (‖w r‖⁻¹ * w r 2) - coeff p / 2 * (‖w r‖⁻¹ * w r 0) -
            coeff q / 2 * (‖w r‖⁻¹ * w r 1) = ‖w r‖⁻¹ * (sphT p q * (1 - r)) := by
          change sphT p q * (‖w r‖⁻¹ * (r * v.val 2 + (1 - r))) - coeff p / 2 * (‖w r‖⁻¹ * 0) -
            coeff q / 2 * (‖w r‖⁻¹ * (r * v.val 1)) = _
          linear_combination ‖w r‖⁻¹ * r * b1
        rw [h5]
        exact mul_pos hs (mul_pos ht (sub_pos.2 hr1))
      have h5 : (sphMirrors hp hq h).f 2 (sphPoint (w r) (hw0 r)) = 0 := by
        rw [hf, Sphere.eqn_two, sphPoint_apply]
        exact mul_zero _
      have h6 : 0 ≤ (sphMirrors hp hq h).f 0 (sphPoint (w r) (hw0 r)) := by
        rw [hf, Sphere.eqn_zero, sphPoint_apply]
        exact mul_nonneg hs.le (mul_nonneg hr b2.le)
      refine ⟨fun k => ?_, h5, h4⟩
      fin_cases k
      exacts [h6, h4.le, h5.ge]

/-! ### Infinite `p`, finite `q ≥ 3` -/

section Ideal

variable {hp hq}

/-- A point of the closed triangle with `f₂ > 0` is in the base face. -/
theorem mem_face₀ (S : MirrorSystem (coxMatrix hp hq) X) {y : X} (hy : y ∈ S.chamber)
    (h2 : 0 < S.f 2 y) : y ∈ face₀ S :=
  S.mem_star_of_mem_chamber _ hy fun k hk => by
    have : k = 2 := by revert hk; revert k; decide
    rwa [this]

/-- An isometry which preserves the map and sends a point of the base face into it preserves the
base face. -/
theorem image_face₀ {S : MirrorSystem (coxMatrix hp hq) X} (hS : S.IsTame) [ProperSpace X]
    (hc : HasCells S) {φ : X ≃ᵢ X} (hφ : Preserves S φ) {x : X} (hx : x ∈ face₀ S)
    (hx' : φ x ∈ face₀ S) : φ '' face₀ S = face₀ S := by
  have h1 : ∀ y ∈ face₀ S, connectedComponentIn (edgeSet S)ᶜ y = face₀ S := fun y hy => by
    have h1 : geoAct S 1 '' face₀ S = face₀ S := by
      rw [map_one, IsometryEquiv.coe_one, Set.image_id]
    exact (face_eq hS hc.isPreconnected_face₀ 1 (h1.symm ▸ hy)).trans h1
  have hF : φ '' (edgeSet S)ᶜ = (edgeSet S)ᶜ := by
    rw [Set.image_compl_eq φ.bijective, hφ.1]
  have hxF : x ∈ (edgeSet S)ᶜ := fun h => Set.disjoint_left.1 (disjoint_edgeSet_face₀ hS) h hx
  rw [← h1 x hx]
  refine (φ.toHomeomorph.image_connectedComponentIn hxF).trans ?_
  change connectedComponentIn (φ '' _) (φ x) = _
  rw [hF, h1 _ hx', h1 x hx]

/-- The properties of the triangle with an ideal vertex (`p` infinite) and a centre `c` of the face
(`q` finite, `q ≥ 3`) used to determine the isometries of the map; `m` is the middle of the edge. -/
structure IsCentred (S : MirrorSystem (coxMatrix hp hq) X) (c m : X) : Prop where
  /-- `c` is the centre of the face. -/
  centre : c ∈ S.chamber ∧ S.f 0 c = 0 ∧ S.f 1 c = 0 ∧ 0 < S.f 2 c
  /-- `m` is the middle of the edge. -/
  middle : m ∈ S.chamber ∧ S.f 0 m = 0 ∧ S.f 2 m = 0
  /-- `c` is a limit of points of the open triangle. -/
  centre_mem : c ∈ closure S.interior
  /-- `m` is a limit of points of the triangle inside the face. -/
  middle_mem : m ∈ closure {y | y ∈ S.chamber ∧ 0 < S.f 2 y}
  /-- The other points of the triangle are nearer to the edge than `c`. -/
  far : ∀ y ∈ S.chamber, y ≠ c → ∃ k ∈ S.chamber, S.f 2 k = 0 ∧ dist y k < dist c m
  /-- `m` is the point of the edge nearest to `c`. -/
  near : ∀ k ∈ S.chamber, S.f 2 k = 0 → dist c k ≤ dist c m → k = m
  /-- Two points at the same distances from `c` and `m` are equal or exchanged by `s₀`. -/
  refl : ∀ x y, dist x c = dist y c → dist x m = dist y m → y = x ∨ y = S.r 0 x

/-- **The isometries of the geodesic map, for `p` infinite and `q ≥ 3` finite.** -/
theorem exists_eq_geoAct_of_centred {S : MirrorSystem (coxMatrix hp hq) X} (hS : S.IsTame)
    [ProperSpace X] (hc : HasCells S) {c m : X} (hcm : IsCentred S c m) {φ : X ≃ᵢ X}
    (hφ : Preserves S φ) : ∃ γ, φ = geoAct S γ := by
  have hback : ∀ (γ : GammaPQ p q) (ψ : X ≃ᵢ X), (∃ δ, geoAct S γ⁻¹ * ψ = geoAct S δ) →
      ∃ δ, ψ = geoAct S δ := by
    rintro γ ψ ⟨δ, hδ⟩
    refine ⟨γ * δ, ?_⟩
    rw [map_mul, ← hδ, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  obtain ⟨hcC, hc0, hc1, hc2⟩ := hcm.centre
  obtain ⟨hmC, hm0, hm2⟩ := hcm.middle
  obtain ⟨γ, y, hy, hγ⟩ := hS.exists_eq_act (coxSystem hp hq) (φ c)
  change geoAct S γ y = φ c at hγ
  refine hback γ φ ?_
  have hψ := (preserves_geoAct S γ⁻¹).mul hφ
  have hψy : (geoAct S γ⁻¹ * φ) c = y := by
    rw [IsometryEquiv.mul_apply, ← hγ, ← geoAct_mul, inv_mul_cancel, map_one,
      IsometryEquiv.coe_one, id]
  generalize geoAct S γ⁻¹ * φ = ψ at hψ hψy
  -- `ψ` fixes `c`
  have hψc : ψ c = c := by
    by_contra hne
    obtain ⟨k, hk, hk2, hlt⟩ := hcm.far y hy (hψy ▸ hne)
    have hkS : k ∈ edgeSet S := (mem_edgeSet_iff S hk).2 hk2
    rw [← hψ.1] at hkS
    obtain ⟨k', ⟨δ, z, hz, hz2, rfl⟩, rfl⟩ := hkS
    rw [← hψy, ψ.dist_eq] at hlt
    have h1 : dist z c ≤ dist (geoAct S δ z) c :=
      hS.dist_le_of_mem_closure (coxSystem hp hq) hcm.centre_mem hz δ
    rw [dist_comm, dist_comm _ c] at h1
    have h2 := hcm.near z hz hz2 (h1.trans hlt.le)
    subst h2
    exact (h1.trans_lt hlt).false
  -- `ψ` sends `m` to the middle of an edge of the base face
  have hcF := mem_face₀ S hcC hc2
  have hF := image_face₀ hS hc hψ hcF (hψc.symm ▸ hcF)
  have hψm : ψ m ∈ closure (face₀ S) := by
    rw [← hF]
    refine ψ.continuous.continuousOn.image_closure ⟨m, ?_, rfl⟩
    refine closure_mono ?_ hcm.middle_mem
    rintro z ⟨hz, hz2⟩
    exact mem_face₀ S hz hz2
  obtain ⟨g, hg, z, hz, hgz⟩ := hS.closure_star_subset _ _ hψm
  change geoAct S g z = ψ m at hgz
  have hz2 : S.f 2 z = 0 := by
    rw [← mem_edgeSet_iff S hz, ← geoAct_mem_edgeSet S g, hgz, ← hψ.1]
    exact ⟨m, (mem_edgeSet_iff S hmC).2 hm2, rfl⟩
  have hgc : geoAct S g c = c := by
    refine S.act_eq_self_of_mem_closure _ (Subgroup.closure_mono (Set.image_mono ?_) hg)
    rintro i (rfl | rfl)
    exacts [hc0, hc1]
  have hzm : z = m := by
    refine hcm.near z hz hz2 (le_of_eq ?_)
    rw [← (geoAct S g).dist_eq, hgc, hgz]
    nth_rewrite 1 [← hψc]
    exact ψ.dist_eq c m
  subst hzm
  refine hback g ψ ?_
  have hfix : ∀ x, geoAct S g x = ψ x → (geoAct S g⁻¹ * ψ) x = x := fun x hx => by
    rw [IsometryEquiv.mul_apply, ← hx, ← geoAct_mul, inv_mul_cancel, map_one,
      IsometryEquiv.coe_one, id]
  have h1 := hfix z hgz
  have h2 := hfix c (hgc.trans hψc.symm)
  generalize geoAct S g⁻¹ * ψ = χ at h1 h2
  rcases eq_one_or_eq_r hS (i := 0) (φ := χ) fun x => hcm.refl x (χ x)
    (by nth_rewrite 2 [← h2]; exact (χ.dist_eq x c).symm)
    (by nth_rewrite 2 [← h1]; exact (χ.dist_eq x z).symm) with h | h
  · exact ⟨1, by rw [h, map_one]⟩
  · exact ⟨s p q 0, by rw [h, geoAct_s]⟩

/-- A criterion for a point to be the image of another by the reflection `s₀`. -/
theorem eq_r_zero (S : MirrorSystem (coxMatrix hp hq) X) {x y : X} (h0 : S.f 0 y = -S.f 0 x)
    (h1 : S.f 1 y = S.f 1 x + coeff q * S.f 0 x) (h2 : S.f 2 y = S.f 2 x) : y = S.r 0 x := by
  refine S.ext _ _ fun i => ?_
  rw [S.f_r, two_mul_cos hp hq]
  fin_cases i
  · refine h0.trans ?_
    change -S.f 0 x = S.f 0 x + -2 * S.f 0 x
    ring
  · simpa using h1
  · simpa using h2

/-- The centre `a + i t` of the face is the point of the triangle the farthest from the edge. -/
theorem far_aux {a t : ℝ} (ha0 : 0 < a) (hs : 0 < t) (hs2 : t ^ 2 = 1 - a ^ 2)
    {y : UpperHalfPlane} (h0 : 1 ≤ y.re ^ 2 + y.im ^ 2) (h1 : y.re ≤ a) (h2 : 0 ≤ y.re)
    (hne : ¬(y.re = a ∧ y.im = t)) : ∃ k : UpperHalfPlane, k.re = 0 ∧ 1 ≤ k.im ^ 2 ∧
      cosh (dist y k) < 1 / t := by
  have hyi := y.im_pos
  have hN : 0 < y.re ^ 2 + y.im ^ 2 := by linarith
  have hr := sqrt_pos.2 hN
  have hr2 := sq_sqrt hN.le
  have hlt : (y.re ^ 2 + y.im ^ 2) * t ^ 2 < y.im ^ 2 := by
    rw [hs2]
    by_contra! hle
    have h3 : y.re ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ h2 h1 2
    have h4 : y.re ^ 2 = a ^ 2 := by nlinarith
    have h5 : y.re = a := (pow_left_inj₀ h2 ha0.le two_ne_zero).1 h4
    rw [h4] at hle h0
    have h6 : y.im ^ 2 = t ^ 2 := by
      rw [hs2]
      refine le_antisymm (le_of_mul_le_mul_left ?_ (pow_pos ha0 2)) (by linarith)
      linear_combination hle
    exact hne ⟨h5, (pow_left_inj₀ hyi.le hs.le two_ne_zero).1 h6⟩
  refine ⟨⟨⟨0, √(y.re ^ 2 + y.im ^ 2)⟩, hr⟩, rfl, h0.trans_eq hr2.symm, ?_⟩
  rw [HalfPlane.cosh_dist_eq]
  change (y.re ^ 2 + y.im ^ 2 - 2 * y.re * 0 + (0 ^ 2 + √(y.re ^ 2 + y.im ^ 2) ^ 2)) /
    (2 * y.im * √(y.re ^ 2 + y.im ^ 2)) < _
  rw [hr2, div_lt_div_iff₀ (by positivity) hs]
  have h6 : √(y.re ^ 2 + y.im ^ 2) * t < y.im := by
    refine lt_of_pow_lt_pow_left₀ 2 hyi.le ?_
    rw [mul_pow, hr2]
    exact hlt
  have h7 := mul_lt_mul_of_pos_left h6 hr
  linear_combination 2 * h7 - 2 * t * hr2

theorem near_aux {t : ℝ} (hs : 0 < t) {c k : UpperHalfPlane} (hkr : k.re = 0)
    (hc : c.re ^ 2 + c.im ^ 2 = 1) (hci : c.im = t) (h : cosh (dist c k) ≤ 1 / t) :
    k.im = 1 := by
  have hki := k.im_pos
  rw [HalfPlane.cosh_dist_eq, hkr, hc, hci, div_le_div_iff₀ (by positivity) hs] at h
  have h6 : (k.im - 1) ^ 2 * t ≤ 0 := by linear_combination h
  have h7 : (k.im - 1) ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_left h6 hs) (sq_nonneg _)
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h7)

theorem refl_aux {a t : ℝ} (ha0 : 0 < a) (hs : 0 < t) {c m x y : UpperHalfPlane}
    (hcr : c.re = a) (hci : c.im = t) (hc1 : a ^ 2 + t ^ 2 = 1) (hmr : m.re = 0) (hmi : m.im = 1)
    (hc : dist x c = dist y c) (hm : dist x m = dist y m) :
    x.re * y.im = y.re * x.im ∧
      (x.re ^ 2 + x.im ^ 2 + 1) * y.im = (y.re ^ 2 + y.im ^ 2 + 1) * x.im ∧
      ((y.re ^ 2 + y.im ^ 2 - 1) * x.im = (x.re ^ 2 + x.im ^ 2 - 1) * y.im ∨
        (y.re ^ 2 + y.im ^ 2 - 1) * x.im = -((x.re ^ 2 + x.im ^ 2 - 1) * y.im)) := by
  have hx := x.im_pos
  have hy := y.im_pos
  replace hc := congrArg cosh hc
  replace hm := congrArg cosh hm
  rw [HalfPlane.cosh_dist_eq, HalfPlane.cosh_dist_eq, div_eq_div_iff (by positivity)
    (by positivity), hcr, hci, hc1] at hc
  rw [HalfPlane.cosh_dist_eq, HalfPlane.cosh_dist_eq, hmr, hmi, div_eq_div_iff (by positivity)
    (by positivity)] at hm
  have hP : (x.re ^ 2 + x.im ^ 2 + 1) * y.im = (y.re ^ 2 + y.im ^ 2 + 1) * x.im := by
    linear_combination hm / 2
  have hR : x.re * y.im = y.re * x.im := by
    have h3 : 4 * t * a * (x.re * y.im) = 4 * t * a * (y.re * x.im) := by
      linear_combination 2 * t * hP - hc
    exact mul_left_cancel₀ (by positivity) h3
  refine ⟨hR, hP, sq_eq_sq_iff_eq_or_eq_neg.1 ?_⟩
  linear_combination -((x.re ^ 2 + x.im ^ 2 + 1) * y.im + (y.re ^ 2 + y.im ^ 2 + 1) * x.im) * hP
    + 4 * (x.re * y.im + y.re * x.im) * hR

/-- The triangle with one ideal vertex. -/
theorem hyp_isCentred (hp0 : p = 0) (hq0 : q ≠ 0) (hq3 : 3 ≤ q)
    (h : 4 < coeff q ^ 2 + coeff p ^ 2) : ∃ c m, IsCentred (hypMirrors hp hq h) c m := by
  have hb : coeff p / 2 = 1 := by rw [hp0, coeff_zero]; norm_num
  have ha0 : 0 < coeff q / 2 := by linarith [one_le_coeff (Or.inr hq3)]
  have ha1 : (coeff q / 2) ^ 2 < 1 := half_coeff_sq_lt hq0 hq
  have ht : hypT p q = coeff q / 2 := by
    have := hypT_sq h
    rw [hb] at this
    exact (pow_left_inj₀ (hypT_pos h).le ha0.le two_ne_zero).1 (by linarith)
  have hf0 : ∀ z, (hypMirrors hp hq h).f 0 z = (z.re ^ 2 + z.im ^ 2 - 1) / z.im :=
    fun z => HalfPlane.eqn_zero _ _ _ z
  have hf1 : ∀ z, (hypMirrors hp hq h).f 1 z = 2 * (coeff q / 2 - z.re) / z.im := fun z => by
    refine (HalfPlane.eqn_one _ _ _ z).trans ?_
    rw [ht, hb]
    ring
  have hf2 : ∀ z, (hypMirrors hp hq h).f 2 z = 2 * z.re / z.im :=
    fun z => HalfPlane.eqn_two _ _ _ z
  have hcoeff : coeff q = 2 * (coeff q / 2) := by ring
  generalize coeff q / 2 = a at *
  have hs : 0 < √(1 - a ^ 2) := sqrt_pos.2 (by linarith)
  have hs2 : √(1 - a ^ 2) ^ 2 = 1 - a ^ 2 := sq_sqrt (by linarith)
  generalize √(1 - a ^ 2) = t at *
  let c : UpperHalfPlane := ⟨⟨a, t⟩, hs⟩
  let m : UpperHalfPlane := ⟨⟨0, 1⟩, one_pos⟩
  have hcr : c.re = a := rfl
  have hci : c.im = t := rfl
  have hmr : m.re = 0 := rfl
  have hmi : m.im = 1 := rfl
  have hcC : (hypMirrors hp hq h).f 0 c = 0 ∧ (hypMirrors hp hq h).f 1 c = 0 ∧
      0 < (hypMirrors hp hq h).f 2 c := by
    rw [hf0, hf1, hf2, hcr, hci, hs2]
    exact ⟨by rw [add_sub_cancel, sub_self, zero_div], by rw [sub_self, mul_zero, zero_div],
      by positivity⟩
  have hmC : (hypMirrors hp hq h).f 0 m = 0 ∧ 0 < (hypMirrors hp hq h).f 1 m ∧
      (hypMirrors hp hq h).f 2 m = 0 := by
    rw [hf0, hf1, hf2, hmr, hmi]
    refine ⟨by norm_num, ?_, by norm_num⟩
    rw [sub_zero, div_one]
    positivity
  have hcm : cosh (dist c m) = 1 / t := by
    rw [HalfPlane.cosh_dist_eq, hcr, hci, hmr, hmi, hs2]
    field_simp
    ring
  have hcoord : ∀ y ∈ (hypMirrors hp hq h).chamber,
      1 ≤ y.re ^ 2 + y.im ^ 2 ∧ y.re ≤ a ∧ 0 ≤ y.re := fun y hy => by
    have h0 := hy 0
    have h1 := hy 1
    have h2 := hy 2
    rw [hf0, le_div_iff₀ y.im_pos] at h0
    rw [hf1, le_div_iff₀ y.im_pos] at h1
    rw [hf2, le_div_iff₀ y.im_pos] at h2
    exact ⟨by linarith, by linarith, by linarith⟩
  have hint : ∀ y : UpperHalfPlane, 1 ≤ y.re ^ 2 + y.im ^ 2 → y.re ≤ a → 0 ≤ y.re →
      y ∈ (hypMirrors hp hq h).chamber := fun y h0 h1 h2 k => by
    have hy := y.im_pos
    fin_cases k
    · refine (div_nonneg ?_ hy.le).trans_eq (hf0 y).symm
      linarith
    · refine (div_nonneg ?_ hy.le).trans_eq (hf1 y).symm
      linarith
    · refine (div_nonneg ?_ hy.le).trans_eq (hf2 y).symm
      linarith
  refine ⟨c, m, ⟨fun k => ?_, hcC⟩, ⟨fun k => ?_, hmC.1, hmC.2.2⟩, ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases k
    exacts [hcC.1.ge, hcC.2.1.ge, hcC.2.2.le]
  · fin_cases k
    exacts [hmC.1.ge, hmC.2.1.le, hmC.2.2.ge]
  · let e : ℝ → UpperHalfPlane := fun r =>
      ⟨⟨a * (1 + r) / 2, t + |1 - r| / t⟩, by change 0 < t + |1 - r| / t; positivity⟩
    have he : Continuous e := by
      rw [UpperHalfPlane.isEmbedding_coe.isInducing.continuous_iff]
      exact Complex.equivRealProdCLM.symm.continuous.comp
        (Continuous.prodMk (by fun_prop) (by fun_prop))
    have h3 := mem_closure_of_path (T := (hypMirrors hp hq h).interior) he fun r hr hr1 => ?_
    · have h4 : e 1 = c := by
        refine UpperHalfPlane.ext (Complex.ext ?_ ?_)
        · change a * (1 + 1) / 2 = a
          ring
        · change t + |1 - 1| / t = t
          simp
      rwa [h4] at h3
    · have hr2 : (e r).re = a * (1 + r) / 2 := rfl
      have hi2 : (e r).im = t + (1 - r) / t := by
        change t + |1 - r| / t = _
        rw [abs_of_pos (sub_pos.2 hr1)]
      have hi0 := (e r).im_pos
      have hd : 0 < 1 - r := sub_pos.2 hr1
      have hN : 1 < (e r).re ^ 2 + (e r).im ^ 2 := by
        have h5 : (t + (1 - r) / t) ^ 2 = t ^ 2 + 2 * (1 - r) + ((1 - r) / t) ^ 2 := by
          field_simp
          ring
        rw [hr2, hi2, h5, hs2]
        have h6 := sq_nonneg ((1 - r) / t)
        have h7 : (a * (1 + r) / 2) ^ 2 = a ^ 2 - a ^ 2 * (1 - r) + a ^ 2 * ((1 - r) / 2) ^ 2 := by
          ring
        have h8 := mul_nonneg (sq_nonneg a) (sq_nonneg ((1 - r) / 2))
        have h9 := mul_lt_mul_of_pos_right ha1 hd
        rw [h7]
        linarith
      intro k
      fin_cases k
      · refine (div_pos ?_ hi0).trans_eq (hf0 _).symm
        linarith
      · refine (div_pos ?_ hi0).trans_eq (hf1 _).symm
        rw [hr2]
        nlinarith
      · refine (div_pos ?_ hi0).trans_eq (hf2 _).symm
        rw [hr2]
        nlinarith
  · let e : ℝ → UpperHalfPlane := fun r => ⟨⟨a * (1 - r), 1⟩, one_pos⟩
    have he : Continuous e := by
      rw [UpperHalfPlane.isEmbedding_coe.isInducing.continuous_iff]
      exact Complex.equivRealProdCLM.symm.continuous.comp
        (Continuous.prodMk (by fun_prop) continuous_const)
    have h3 := mem_closure_of_path (T := {y | y ∈ (hypMirrors hp hq h).chamber ∧
      0 < (hypMirrors hp hq h).f 2 y}) he fun r hr hr1 => ?_
    · have h4 : e 1 = m := by
        refine UpperHalfPlane.ext (Complex.ext ?_ rfl)
        change a * (1 - 1) = 0
        ring
      rwa [h4] at h3
    · have hr2 : (e r).re = a * (1 - r) := rfl
      have hi2 : (e r).im = 1 := rfl
      have h5 : 0 < a * (1 - r) := mul_pos ha0 (sub_pos.2 hr1)
      have h6 := mul_nonneg ha0.le hr
      refine ⟨hint _ ?_ ?_ ?_, ?_⟩
      · rw [hr2, hi2]
        nlinarith
      · rw [hr2]
        linarith
      · rw [hr2]
        exact h5.le
      · rw [hf2, hr2, hi2, div_one]
        linarith
  · intro y hy hne
    obtain ⟨h0, h1, h2⟩ := hcoord y hy
    obtain ⟨k, hkr, hki, hlt⟩ := far_aux ha0 hs hs2 h0 h1 h2 fun h =>
      hne (UpperHalfPlane.ext (Complex.ext h.1 h.2))
    refine ⟨k, hint k ?_ (hkr.trans_le ha0.le) hkr.ge, by rw [hf2, hkr, mul_zero, zero_div], ?_⟩
    · rw [hkr]
      linarith
    · rwa [← hcm, cosh_lt_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg] at hlt
  · intro k _ hk2 hle
    have hkr : k.re = 0 := by
      rw [hf2, div_eq_zero_iff, or_iff_left k.im_pos.ne'] at hk2
      linarith
    refine UpperHalfPlane.ext (Complex.ext hkr
      (near_aux hs (c := c) hkr (by rw [hcr, hci, hs2]; ring) hci ?_))
    rwa [← hcm, cosh_le_cosh, abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg]
  · intro x y hc hm
    have hx := x.im_pos
    have hy := y.im_pos
    obtain ⟨hR, hP, h3 | h3⟩ := refl_aux ha0 hs hcr hci (by rw [hs2]; ring) hmr hmi hc hm
    · left
      have h4 : x.im = y.im := by linarith
      rw [h4] at hR
      exact UpperHalfPlane.ext (Complex.ext (mul_right_cancel₀ hy.ne' hR).symm h4.symm)
    · right
      apply eq_r_zero
      · rw [hf0, hf0, ← neg_div, div_eq_div_iff hy.ne' hx.ne']
        linarith
      · rw [hf0, hf1, hf1, hcoeff, mul_div_assoc', ← add_div, div_eq_div_iff hy.ne' hx.ne']
        linear_combination -a * h3 - a * hP + 2 * hR
      · rw [hf2, hf2, div_eq_div_iff hy.ne' hx.ne']
        linear_combination -2 * hR

end Ideal

end Grothendieck.Folder88.Maps
