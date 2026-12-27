/-
Copyright (c) 2026 GrothendieckArchivesProofs contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: GrothendieckArchivesProofs contributors
-/
module

public import Literature.PursuingStacks.DiskRealization
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Homotopy.Contractible

/-!
# The glued disks are contractible, and the canonical coherator has a disk realisation

Step 5 of issue #412.

* `contractibleSpace_of_isPushout`: a pushout `A ⊔_P B` of a contractible space `A` along a map
  `i : P → B` that is the inclusion of a strong deformation retract (`HasSDR`) is contractible.
* `hasSDR_chainMap`: an iterated hemisphere inclusion `D^b → D^h` is one (push linearly to
  `x ↦ (x, √(1 - ‖x‖²), 0, …, 0)` of the first `b` coordinates).
* `contractibleSpace_diskShapes`: every glued disk `D_S` is contractible, by induction on the
  shape.
* `exists_fill`: two maps `D^n → Y` into a contractible space that agree on the boundary sphere
  are the two hemispheres of a map `D^{n+1} → Y` (the cone on the sphere, through the closed
  quotient map `Bool × D^n × [0, 1] → D^{n+1}`, `(ε, x, r) ↦ r (x, ±√(1 - ‖x‖²))`).
* `topTheory_contractible`: every admissible pair of `topTheory` has a filler.
* `canonicalDiskRealization`, `exists_coherator_diskRealization`: the canonical coherator has a
  disk realisation, so the hypotheses of `HomotopyHypothesis` are inhabited.
-/

@[expose] public section

namespace Literature.PursuingStacks.Coherators.Disks

open CategoryTheory CategoryTheory.Limits OAI.Grothendieck OpenProblems.InfinityGroupoids
open ContinuousMap unitInterval

/-! ## Coordinates -/

/-- The first `b` coordinates of a point of `ℝ^h`, `b ≤ h`. -/
noncomputable def proj {h : ℕ} (b : ℕ) (hb : b ≤ h) (y : EuclideanSpace ℝ (Fin h)) :
    EuclideanSpace ℝ (Fin b) :=
  WithLp.toLp 2 fun j => y ⟨j.val, lt_of_lt_of_le j.isLt hb⟩

theorem continuous_proj {h : ℕ} (b : ℕ) (hb : b ≤ h) : Continuous (proj b hb) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => PiLp.continuous_apply 2 _ _)

/-- `y_j²` for `j < h`, and `0` beyond. -/
noncomputable def sqCoord {h : ℕ} (y : EuclideanSpace ℝ (Fin h)) (j : ℕ) : ℝ :=
  if hj : j < h then y ⟨j, hj⟩ ^ 2 else 0

theorem sqCoord_nonneg {h : ℕ} (y : EuclideanSpace ℝ (Fin h)) (j : ℕ) : 0 ≤ sqCoord y j := by
  unfold sqCoord
  split_ifs
  · positivity
  · exact le_rfl

theorem norm_sq_eq_sum {h : ℕ} (y : EuclideanSpace ℝ (Fin h)) :
    ‖y‖ ^ 2 = ∑ j ∈ Finset.range h, sqCoord y j := by
  rw [EuclideanSpace.real_norm_sq_eq, ← Fin.sum_univ_eq_sum_range (sqCoord y) h]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold sqCoord
  rw [dite_eq_left_of_eq_true (eq_true i.isLt)]

theorem norm_sq_proj {h : ℕ} (b : ℕ) (hb : b ≤ h) (y : EuclideanSpace ℝ (Fin h)) :
    ‖proj b hb y‖ ^ 2 = ∑ j ∈ Finset.range b, sqCoord y j := by
  rw [norm_sq_eq_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjb : j < b := Finset.mem_range.1 hj
  unfold sqCoord
  rw [dite_eq_left_of_eq_true (eq_true hjb), dite_eq_left_of_eq_true (eq_true (by omega))]
  rfl

theorem norm_proj_le {h : ℕ} (b : ℕ) (hb : b ≤ h) (y : EuclideanSpace ℝ (Fin h)) :
    ‖proj b hb y‖ ≤ ‖y‖ := by
  have e : ‖proj b hb y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [norm_sq_proj, norm_sq_eq_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hb)
      fun j _ _ => sqCoord_nonneg y j
  nlinarith [norm_nonneg (proj b hb y), norm_nonneg y]

theorem proj_chainPt {b h : ℕ} (hbh : b < h) (ε : Bool) (x : EuclideanSpace ℝ (Fin b)) :
    proj b hbh.le (chainPt h ε x) = x := by
  ext j
  exact chainCoord_lt ε x j.isLt

/-- A point of the unit sphere of `ℝ^{k+1}` is on one of the two hemispheres. -/
theorem exists_eq_chainPt {k : ℕ} (u : EuclideanSpace ℝ (Fin (k + 1))) (hu : ‖u‖ = 1) :
    ∃ ε, chainPt (k + 1) ε (proj k (Nat.le_succ k) u) = u := by
  have hn : ‖proj k (Nat.le_succ k) u‖ ^ 2 + u (Fin.last k) ^ 2 = 1 := by
    have e := norm_sq_eq_sum u
    rw [hu, Finset.sum_range_succ, ← norm_sq_proj k (Nat.le_succ k)] at e
    unfold sqCoord at e
    rw [dite_eq_left_of_eq_true (eq_true (Nat.lt_succ_self k)), one_pow] at e
    exact e.symm
  refine ⟨decide (u (Fin.last k) < 0), ?_⟩
  ext i
  rw [chainPt_apply]
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.val_last, chainCoord_self, show 1 - ‖proj k (Nat.le_succ k) u‖ ^ 2 =
      u (Fin.last k) ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    by_cases hc : u (Fin.last k) < 0
    · rw [decide_eq_true hc, abs_of_neg hc]
      change (-1 : ℝ) * -u (Fin.last k) = u (Fin.last k)
      ring
    · rw [decide_eq_false hc, abs_of_nonneg (not_lt.1 hc)]
      change (1 : ℝ) * u (Fin.last k) = u (Fin.last k)
      ring
  | cast j =>
    rw [Fin.val_castSucc, chainCoord_lt _ _ j.isLt]
    rfl

/-! ## Pushouts along strong deformation retracts -/

/-- `i : P → B` is the inclusion of a strong deformation retract. -/
def HasSDR {P B : TopCat.{0}} (i : P ⟶ B) : Prop :=
  ∃ ρ : B ⟶ P, i ≫ ρ = 𝟙 P ∧ ∃ G : Homotopy (ContinuousMap.id B) (ρ ≫ i).hom,
    ∀ t p, G (t, i p) = i p

/-- Strong deformation retracts are transported along isomorphisms. -/
theorem HasSDR.of_iso {P B P' B' : TopCat.{0}} {i₀ : P ⟶ B} (h : HasSDR i₀) (e₁ : P' ≅ P)
    (e₂ : B' ≅ B) (i : P' ⟶ B') (hi : i ≫ e₂.hom = e₁.hom ≫ i₀) : HasSDR i := by
  obtain ⟨ρ, hρ, G, hG⟩ := h
  have hi' : ∀ p, e₂.hom (i p) = i₀ (e₁.hom p) := fun p => ConcreteCategory.congr_hom hi p
  have h₂ : ∀ y, e₂.inv (e₂.hom y) = y := fun y => ConcreteCategory.congr_hom e₂.hom_inv_id y
  have h₂' : ∀ y, e₂.hom (e₂.inv y) = y := fun y => ConcreteCategory.congr_hom e₂.inv_hom_id y
  have h₁' : ∀ y, e₁.hom (e₁.inv y) = y := fun y => ConcreteCategory.congr_hom e₁.inv_hom_id y
  have hρ' : ∀ p, ρ (i₀ p) = p := fun p => ConcreteCategory.congr_hom hρ p
  refine ⟨e₂.hom ≫ ρ ≫ e₁.inv, ?_, ?_⟩
  · simp only [reassoc_of% hi, reassoc_of% hρ, Iso.hom_inv_id]
  · refine ⟨⟨⟨fun q => e₂.inv (G (q.1, e₂.hom q.2)), by fun_prop⟩, fun y => ?_, fun y => ?_⟩, ?_⟩
    · change e₂.inv (G (0, e₂.hom y)) = y
      rw [G.apply_zero]
      exact h₂ y
    · change e₂.inv (G (1, e₂.hom y)) = i (e₁.inv (ρ (e₂.hom y)))
      rw [G.apply_one]
      change e₂.inv (i₀ (ρ (e₂.hom y))) = i (e₁.inv (ρ (e₂.hom y)))
      calc e₂.inv (i₀ (ρ (e₂.hom y))) = e₂.inv (i₀ (e₁.hom (e₁.inv (ρ (e₂.hom y))))) := by
            rw [h₁']
        _ = e₂.inv (e₂.hom (i (e₁.inv (ρ (e₂.hom y))))) := by rw [hi']
        _ = _ := h₂ _
    · intro t p
      change e₂.inv (G (t, e₂.hom (i p))) = i p
      rw [hi', hG, ← hi', h₂]

/-- **A pushout of a contractible space along a strong deformation retract is contractible.** -/
theorem contractibleSpace_of_isPushout {P A B X : TopCat.{0}} {j : P ⟶ A} {i : P ⟶ B}
    {inl : A ⟶ X} {inr : B ⟶ X} (hp : IsPushout j i inl inr) [ContractibleSpace A]
    (hi : HasSDR i) : ContractibleSpace X := by
  obtain ⟨ρ, hρ, G, hG⟩ := hi
  obtain ⟨a₀, hA⟩ := id_nullhomotopic A
  let T : TopCat.{0} := TopCat.of C(I, X)
  let kA : A ⟶ T := TopCat.ofHom ⟨fun a => ContinuousMap.const I (inl a),
    ContinuousMap.continuous_const'.comp inl.hom.continuous⟩
  let kB : B ⟶ T := TopCat.ofHom (ContinuousMap.curry
    ⟨fun q : B × I => inr (G (q.2, q.1)), by fun_prop⟩)
  have hw : j ≫ kA = i ≫ kB := by
    ext p t
    change inl (j p) = inr (G (t, i p))
    rw [hG]
    exact ConcreteCategory.congr_hom hp.w p
  let K : X ⟶ T := hp.desc kA kB hw
  have hr : j ≫ 𝟙 A = i ≫ ρ ≫ j := by rw [reassoc_of% hρ, Category.comp_id]
  let r : X ⟶ A := hp.desc (𝟙 A) (ρ ≫ j) hr
  let ev : I → (T ⟶ X) := fun t => TopCat.ofHom ⟨fun φ : C(I, X) => φ t,
    continuous_eval_const t⟩
  have e0 : K ≫ ev 0 = 𝟙 X := by
    refine hp.hom_ext ?_ ?_
    · rw [hp.inl_desc_assoc, Category.comp_id]
      rfl
    · rw [hp.inr_desc_assoc, Category.comp_id]
      ext b
      change inr (G (0, b)) = inr b
      rw [G.apply_zero]
      rfl
  have e1 : K ≫ ev 1 = r ≫ inl := by
    refine hp.hom_ext ?_ ?_
    · rw [hp.inl_desc_assoc, hp.inl_desc_assoc, Category.id_comp]
      rfl
    · rw [hp.inr_desc_assoc, hp.inr_desc_assoc, Category.assoc, hp.w]
      ext b
      change inr (G (1, b)) = inr (i (ρ b))
      rw [G.apply_one]
      rfl
  let H : Homotopy (ContinuousMap.id X) (r ≫ inl).hom :=
    { toFun := fun q => K q.2 q.1
      continuous_toFun := (ContinuousMap.continuous_uncurry_of_continuous K.hom).comp
        continuous_swap
      map_zero_left := fun x => ConcreteCategory.congr_hom e0 x
      map_one_left := fun x => ConcreteCategory.congr_hom e1 x }
  have h2 : (r ≫ inl).hom.Homotopic (ContinuousMap.const X (inl a₀)) := by
    have := (ContinuousMap.Homotopic.refl inl.hom).comp
      (hA.comp (ContinuousMap.Homotopic.refl r.hom))
    exact this
  have : Nonempty X := ⟨inl a₀⟩
  exact (contractible_iff_id_nullhomotopic X).2 ⟨inl a₀, ContinuousMap.Homotopic.trans ⟨H⟩ h2⟩

/-! ## Hemisphere inclusions are strong deformation retracts -/

/-- The unit ball of `ℝ^n`. -/
noncomputable abbrev Ball (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 1

theorem norm_chainPt_eq_one {m n : ℕ} (h : m < n) (ε : Bool) {x : EuclideanSpace ℝ (Fin m)}
    (hx : ‖x‖ ≤ 1) : ‖chainPt n ε x‖ = 1 := by
  have e := norm_sq_chainPt h ε hx
  have := norm_nonneg (chainPt n ε x)
  nlinarith

theorem proj_mem {b h : ℕ} (hb : b ≤ h) (y : Ball h) : proj b hb y.val ∈ Ball b :=
  mem_closedBall_zero_iff.2 ((norm_proj_le b hb y.val).trans (mem_closedBall_zero_iff.1 y.property))

theorem chainPt_mem {m n : ℕ} (h : m < n) (ε : Bool) (x : Ball m) : chainPt n ε x.val ∈ Ball n :=
  mem_closedBall_zero_iff.2 (norm_chainPt_le h ε (mem_closedBall_zero_iff.1 x.property))

/-- The retraction `D^h → D^b` keeping the first `b` coordinates. -/
noncomputable def retr {b h : ℕ} (hb : b ≤ h) : TopCat.disk.{0} h ⟶ TopCat.disk.{0} b :=
  TopCat.ofHom ⟨ULift.map fun y : Ball h => (⟨proj b hb y.val, proj_mem hb y⟩ : Ball b),
    continuous_uliftMap _ (((continuous_proj b hb).comp continuous_subtypeVal).subtype_mk _)⟩

/-- The linear homotopy from the identity of `D^h` to the retraction onto a hemisphere. -/
noncomputable def sdrFun {b h : ℕ} (hbh : b < h) (q : I × TopCat.disk.{0} h) :
    TopCat.disk.{0} h :=
  ULift.up ⟨(1 - (q.1 : ℝ)) • q.2.down.val +
      (q.1 : ℝ) • chainPt h false (proj b hbh.le q.2.down.val),
    convex_closedBall (0 : EuclideanSpace ℝ (Fin h)) 1 q.2.down.property
      (chainPt_mem hbh false ⟨_, proj_mem hbh.le q.2.down⟩) (sub_nonneg.2 q.1.property.2)
      q.1.property.1
      (sub_add_cancel 1 _)⟩

theorem continuous_sdrFun {b h : ℕ} (hbh : b < h) : Continuous (sdrFun hbh) := by
  have h1 : Continuous fun q : I × TopCat.disk.{0} h => q.2.down.val :=
    continuous_subtypeVal.comp (continuous_uliftDown.comp continuous_snd)
  have h2 := continuous_chainPt (m := b) h false
  have h3 := continuous_proj b hbh.le
  have h4 : Continuous fun q : I × TopCat.disk.{0} h => (q.1 : ℝ) :=
    continuous_subtypeVal.comp continuous_fst
  exact continuous_uliftUp.comp (Continuous.subtype_mk (by fun_prop) _)

/-- **An iterated hemisphere inclusion is a strong deformation retract.** -/
theorem hasSDR_chainMap {b h : ℕ} (hbh : b < h) : HasSDR (chainMap hbh false) := by
  refine ⟨retr hbh.le, ?_, ⟨⟨⟨sdrFun hbh, continuous_sdrFun hbh⟩, fun y => ?_, fun y => ?_⟩, ?_⟩⟩
  · refine TopCat.hom_ext (ContinuousMap.ext fun p => ULift.ext (Subtype.ext ?_))
    exact proj_chainPt hbh false p.down.val
  · refine ULift.ext (Subtype.ext ?_)
    change (1 - ((0 : I) : ℝ)) • y.down.val + ((0 : I) : ℝ) • _ = y.down.val
    rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
  · refine ULift.ext (Subtype.ext ?_)
    change (1 - ((1 : I) : ℝ)) • y.down.val + ((1 : I) : ℝ) • _ = _
    rw [Set.Icc.coe_one, sub_self, zero_smul, zero_add, one_smul]
    rfl
  · intro t p
    refine ULift.ext (Subtype.ext ?_)
    change (1 - (t : ℝ)) • chainPt h false p.down.val +
      (t : ℝ) • chainPt h false (proj b hbh.le (chainPt h false p.down.val)) =
        chainPt h false p.down.val
    rw [proj_chainPt hbh, ← add_smul, sub_add_cancel, one_smul]

theorem hasSDR_face {b h : ℕ} (hr : b < h) : HasSDR (diskShapes.map (Shape.face hr false)) :=
  (hasSDR_chainMap hr).of_iso (globeIso b) (globeIso h) _ (globeIso_face hr false)

/-! ## The glued disks are contractible -/

theorem contractibleSpace_disk (n : ℕ) : ContractibleSpace (TopCat.disk.{0} n) := by
  have : ContractibleSpace (Ball n) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  exact Homeomorph.ulift.contractibleSpace

/-- **Every glued disk `D_S` is contractible.** -/
theorem contractibleSpace_diskShapes :
    ∀ {n : ℕ} (T : Table n), ContractibleSpace (diskShapes.obj ⟨n, T⟩)
  | _, .globe n => by
    have := contractibleSpace_disk n
    exact (TopCat.homeoOfIso (globeIso n)).contractibleSpace
  | _, .attach T b h hl hr => by
    have := contractibleSpace_diskShapes T
    exact contractibleSpace_of_isPushout (diskShapes_sums ⟨_, T⟩ b h hl hr) (hasSDR_face hr)

/-! ## Filling a sphere in a contractible space -/

/-- The cone parametrisation `(x, r) ↦ r (x, ±√(1 - ‖x‖²))` of a half of `D^{n+1}`. -/
noncomputable def cone (n : ℕ) (ε : Bool) (q : Ball n × I) : Ball (n + 1) :=
  ⟨(q.2 : ℝ) • chainPt (n + 1) ε q.1.val, by
    rw [mem_closedBall_zero_iff, norm_smul, norm_chainPt_eq_one (Nat.lt_succ_self n) ε
      (mem_closedBall_zero_iff.1 q.1.property), mul_one, Real.norm_eq_abs,
      abs_of_nonneg q.2.property.1]
    exact q.2.property.2⟩

theorem continuous_cone (n : ℕ) (ε : Bool) : Continuous (cone n ε) := by
  have h1 : Continuous fun q : Ball n × I => (q.2 : ℝ) := continuous_subtypeVal.comp continuous_snd
  have h2 := continuous_chainPt (m := n) (n + 1) ε
  have h3 : Continuous fun q : Ball n × I => q.1.val := continuous_subtypeVal.comp continuous_fst
  exact Continuous.subtype_mk (by fun_prop) _

/-- The two cones glued: a closed quotient map onto `D^{n+1}`. -/
noncomputable def coneMap (n : ℕ) : (Ball n × I) ⊕ (Ball n × I) → Ball (n + 1) :=
  Sum.elim (cone n false) (cone n true)

theorem cone_eq_cone {n : ℕ} {ε ε' : Bool} {q q' : Ball n × I}
    (e : cone n ε q = cone n ε' q') :
    q.2 = q'.2 ∧ (q.2 = 0 ∨ q.1 = q'.1 ∧ (ε = ε' ∨ ‖q.1.val‖ = 1)) := by
  have e' := congrArg Subtype.val e
  change (q.2 : ℝ) • chainPt (n + 1) ε q.1.val = (q'.2 : ℝ) • chainPt (n + 1) ε' q'.1.val at e'
  have hn := congrArg norm e'
  rw [norm_smul, norm_smul, norm_chainPt_eq_one (Nat.lt_succ_self n) ε
      (mem_closedBall_zero_iff.1 q.1.property), norm_chainPt_eq_one (Nat.lt_succ_self n) ε'
      (mem_closedBall_zero_iff.1 q'.1.property), mul_one, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs,
    abs_of_nonneg q.2.property.1, abs_of_nonneg q'.2.property.1] at hn
  have hr : q.2 = q'.2 := Subtype.ext hn
  refine ⟨hr, ?_⟩
  by_cases h0 : q.2 = 0
  · exact Or.inl h0
  right
  have h0' : (q.2 : ℝ) ≠ 0 := fun h => h0 (Subtype.ext h)
  rw [← hn] at e'
  have ec := smul_right_injective _ h0' e'
  have ex : q.1.val = q'.1.val := by
    rw [← proj_chainPt (Nat.lt_succ_self n) ε q.1.val, ec, proj_chainPt (Nat.lt_succ_self n)]
  refine ⟨Subtype.ext ex, ?_⟩
  by_cases hε : ε = ε'
  · exact Or.inl hε
  right
  have ek := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v (Fin.last n)) ec
  change chainCoord ε q.1.val n = chainCoord ε' q'.1.val n at ek
  rw [chainCoord_self, chainCoord_self, ← ex] at ek
  have hs : Real.sqrt (1 - ‖q.1.val‖ ^ 2) = 0 := by
    cases ε <;> cases ε'
    · exact absurd rfl hε
    · change (1 : ℝ) * _ = -1 * _ at ek
      linarith
    · change (-1 : ℝ) * _ = 1 * _ at ek
      linarith
    · exact absurd rfl hε
  have hle : 1 - ‖q.1.val‖ ^ 2 ≤ 0 := Real.sqrt_eq_zero'.1 hs
  have h1 : ‖q.1.val‖ ≤ 1 := mem_closedBall_zero_iff.1 q.1.property
  nlinarith [norm_nonneg q.1.val]

theorem coneMap_surjective (n : ℕ) : Function.Surjective (coneMap n) := by
  intro v
  by_cases hv : v.val = 0
  · refine ⟨Sum.inl (⟨0, Metric.mem_closedBall_self zero_le_one⟩, 0), Subtype.ext ?_⟩
    change ((0 : I) : ℝ) • _ = v.val
    rw [Set.Icc.coe_zero, zero_smul, hv]
  have hpos : 0 < ‖v.val‖ := norm_pos_iff.2 hv
  have hle : ‖v.val‖ ≤ 1 := mem_closedBall_zero_iff.1 v.property
  have hu : ‖‖v.val‖⁻¹ • v.val‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  obtain ⟨ε, hε⟩ := exists_eq_chainPt _ hu
  let x : Ball n := ⟨proj n (Nat.le_succ n) (‖v.val‖⁻¹ • v.val), mem_closedBall_zero_iff.2
    ((norm_proj_le _ _ _).trans hu.le)⟩
  let r : I := ⟨‖v.val‖, norm_nonneg _, hle⟩
  have key : cone n ε (x, r) = v := by
    refine Subtype.ext ?_
    change ‖v.val‖ • chainPt (n + 1) ε (proj n (Nat.le_succ n) (‖v.val‖⁻¹ • v.val)) = v.val
    rw [hε, smul_inv_smul₀ hpos.ne']
  cases ε
  · exact ⟨Sum.inl (x, r), key⟩
  · exact ⟨Sum.inr (x, r), key⟩

/-- `coneMap` as a continuous map. -/
noncomputable def coneC (n : ℕ) : C((Ball n × I) ⊕ (Ball n × I), Ball (n + 1)) :=
  ⟨coneMap n, (continuous_cone n false).sumElim (continuous_cone n true)⟩

theorem isQuotientMap_coneMap (n : ℕ) : Topology.IsQuotientMap (coneC n) := by
  have : CompactSpace (Ball n) := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  exact (coneC n).continuous.isClosedMap.isQuotientMap (coneC n).continuous
    (coneMap_surjective n)

/-- **Two maps of `D^n` into a contractible space that agree on the boundary sphere are the two
hemispheres of a map of `D^{n+1}`.** -/
theorem exists_fill {Y : TopCat.{0}} [ContractibleSpace Y] (n : ℕ) (f g : TopCat.disk.{0} n ⟶ Y)
    (hfg : ∀ x : TopCat.disk.{0} n, ‖x.down.val‖ = 1 → f x = g x) :
    ∃ z : TopCat.disk.{0} (n + 1) ⟶ Y,
      chainMap (Nat.lt_succ_self n) false ≫ z = f ∧ chainMap (Nat.lt_succ_self n) true ≫ z = g := by
  obtain ⟨y₀, ⟨F⟩⟩ := id_nullhomotopic Y
  let half : Bool → C(Ball n × I, Y) := fun ε =>
    ⟨fun q => F (σ q.2, (bif ε then g else f) (ULift.up q.1)), by
      cases ε
      · exact F.continuous.comp ((continuous_symm.comp continuous_snd).prodMk
          (f.hom.continuous.comp (continuous_uliftUp.comp continuous_fst)))
      · exact F.continuous.comp ((continuous_symm.comp continuous_snd).prodMk
          (g.hom.continuous.comp (continuous_uliftUp.comp continuous_fst)))⟩
  let g₀ : C((Ball n × I) ⊕ (Ball n × I), Y) :=
    ⟨Sum.elim (half false) (half true), (half false).continuous.sumElim (half true).continuous⟩
  have hhalf : ∀ ε ε' (q q' : Ball n × I), cone n ε q = cone n ε' q' → half ε q = half ε' q' := by
    intro ε ε' q q' e
    obtain ⟨hr, h0 | ⟨hx, hε | h1⟩⟩ := cone_eq_cone e
    · change F (σ q.2, _) = F (σ q'.2, _)
      rw [← hr, h0, symm_zero, F.apply_one, F.apply_one]
      rfl
    · subst hε
      change F (σ q.2, _) = F (σ q'.2, _)
      rw [hr, hx]
    · change F (σ q.2, _) = F (σ q'.2, _)
      rw [← hr, ← hx]
      have hq := hfg (ULift.up q.1) h1
      cases ε <;> cases ε'
      · rfl
      · exact congrArg (fun y => F (σ q.2, y)) hq
      · exact congrArg (fun y => F (σ q.2, y)) hq.symm
      · rfl
  have hfac : Function.FactorsThrough g₀ (coneC n) := by
    rintro (q | q) (q' | q') e
    · exact hhalf false false q q' e
    · exact hhalf false true q q' e
    · exact hhalf true false q q' e
    · exact hhalf true true q q' e
  let z' : C(Ball (n + 1), Y) := (isQuotientMap_coneMap n).lift g₀ hfac
  have hz' : ∀ a, z' (coneC n a) = g₀ a := fun a =>
    DFunLike.congr_fun ((isQuotientMap_coneMap n).lift_comp g₀ hfac) a
  refine ⟨TopCat.ofHom (z'.comp ⟨ULift.down, continuous_uliftDown⟩), ?_, ?_⟩
  · ext x
    have e : (⟨chainPt (n + 1) false x.down.val, chainPt_mem (Nat.lt_succ_self n) false x.down⟩ :
        Ball (n + 1)) = coneC n (Sum.inl (x.down, 1)) :=
      Subtype.ext (by change _ = ((1 : I) : ℝ) • _; rw [Set.Icc.coe_one, one_smul])
    change z' ⟨chainPt (n + 1) false x.down.val, _⟩ = f x
    rw [e, hz']
    change F (σ 1, f (ULift.up x.down)) = f x
    rw [symm_one, F.apply_zero]
    rfl
  · ext x
    have e : (⟨chainPt (n + 1) true x.down.val, chainPt_mem (Nat.lt_succ_self n) true x.down⟩ :
        Ball (n + 1)) = coneC n (Sum.inr (x.down, 1)) :=
      Subtype.ext (by change _ = ((1 : I) : ℝ) • _; rw [Set.Icc.coe_one, one_smul])
    change z' ⟨chainPt (n + 1) true x.down.val, _⟩ = g x
    rw [e, hz']
    change F (σ 1, g (ULift.up x.down)) = g x
    rw [symm_one, F.apply_zero]
    rfl

/-! ## `topTheory` is contractible -/

theorem chainMap_globeIso_inv {m n : ℕ} (h : m < n) (ε : Bool) :
    chainMap h ε ≫ (globeIso n).inv = (globeIso m).inv ≫ diskShapes.map (Shape.face h ε) := by
  rw [Iso.comp_inv_eq, Category.assoc, globeIso_face, Iso.inv_hom_id_assoc]

/-- Parallel maps out of a globe agree on the boundary sphere. -/
theorem boundary_agree {S : Shape} : ∀ (n : ℕ) (f g : diskShapes.obj (Shape.globe n) ⟶
    diskShapes.obj S), topTheory.Parallel n f g → ∀ x : TopCat.disk.{0} n, ‖x.down.val‖ = 1 →
      ((globeIso n).inv ≫ f) x = ((globeIso n).inv ≫ g) x
  | 0, _, _, _, x, hx => by
    have h0 : x.down.val = 0 := by
      ext i
      exact i.elim0
    rw [h0, norm_zero] at hx
    exact absurd hx zero_ne_one
  | k + 1, f, g, hpar, x, hx => by
    obtain ⟨h₀, h₁⟩ := hpar
    have h₀' : diskShapes.map (Shape.face (Nat.lt_succ_self k) false) ≫ f =
      diskShapes.map (Shape.face (Nat.lt_succ_self k) false) ≫ g := h₀
    have h₁' : diskShapes.map (Shape.face (Nat.lt_succ_self k) true) ≫ f =
      diskShapes.map (Shape.face (Nat.lt_succ_self k) true) ≫ g := h₁
    obtain ⟨ε, hε⟩ := exists_eq_chainPt x.down.val hx
    let x' : TopCat.disk.{0} k :=
      ULift.up ⟨proj k (Nat.le_succ k) x.down.val, proj_mem (Nat.le_succ k) x.down⟩
    have hx' : chainMap (Nat.lt_succ_self k) ε x' = x := ULift.ext (Subtype.ext hε)
    rw [← hx']
    change ((chainMap (Nat.lt_succ_self k) ε ≫ (globeIso (k + 1)).inv) ≫ f) x' =
      ((chainMap (Nat.lt_succ_self k) ε ≫ (globeIso (k + 1)).inv) ≫ g) x'
    rw [chainMap_globeIso_inv, Category.assoc, Category.assoc]
    cases ε
    · rw [h₀']
    · rw [h₁']

/-- **Every admissible pair of the theory of glued disks has a filler.** -/
theorem topTheory_contractible : Contractible topTheory := by
  rintro ⟨n, S, hS, f, g, hpar⟩
  have := contractibleSpace_diskShapes S.snd
  obtain ⟨z, hz₀, hz₁⟩ := exists_fill (Y := diskShapes.obj S) n ((globeIso n).inv ≫ f)
    ((globeIso n).inv ≫ g) (boundary_agree n f g hpar)
  refine ⟨(globeIso (n + 1)).hom ≫ z, ?_, ?_⟩
  · change diskShapes.map (Shape.face (Nat.lt_succ_self n) false) ≫ (globeIso (n + 1)).hom ≫ z = f
    rw [reassoc_of% (globeIso_face (Nat.lt_succ_self n) false), hz₀]
    exact Iso.hom_inv_id_assoc _ _
  · change diskShapes.map (Shape.face (Nat.lt_succ_self n) true) ≫ (globeIso (n + 1)).hom ≫ z = g
    rw [reassoc_of% (globeIso_face (Nat.lt_succ_self n) true), hz₁]
    exact Iso.hom_inv_id_assoc _ _

/-! ## The canonical coherator has a disk realisation -/

/-- **A disk realisation of the canonical coherator.** -/
noncomputable def canonicalDiskRealization : DiskRealization canonicalCoherator.{0} :=
  diskRealizationOfMorphism
    (Classical.choice
      (exists_morphism_of_contractible canonicalPresentation topTheory_contractible))

/-- **The hypotheses of `HomotopyHypothesis` are inhabited**: there are a coherator of lean-pool's
convention and a disk realisation of it. -/
theorem exists_coherator_diskRealization :
    ∃ C : GlobularTheory.{0}, ∃ _ : C.IsCoherator, Nonempty (DiskRealization C) :=
  ⟨canonicalCoherator, canonicalCoherator_isCoherator, ⟨canonicalDiskRealization⟩⟩

end Literature.PursuingStacks.Coherators.Disks
