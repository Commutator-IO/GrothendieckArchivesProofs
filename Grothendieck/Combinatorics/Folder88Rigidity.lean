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

end Grothendieck.Folder88.Maps
