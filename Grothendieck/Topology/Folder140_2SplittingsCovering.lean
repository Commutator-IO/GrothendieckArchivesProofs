/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.GroupTheory.Folder140_2Splittings
public import Grothendieck.Topology.Folder140_2RealLoci
import Grothendieck.Attr

/-!
# Fixed points and splittings, for a universal covering (folder 140-2, pages 139–141, 532–534)

A group `Γ` operates by homeomorphisms on a space `U`, and `q : Ũ → U` is a covering with `Ũ`
simply connected and locally path connected. We construct the extension `1 → π → ℰ → Γ → 1` of
page 139, and prove that it satisfies the formal hypotheses of `Folder140_2Splittings`; so the
statement of pages 139 and 140 holds for it (`theoreme`); its title « Théorème » is struck out.

* `Lifts q Γ` is the group `ℰ`: the pairs of a homeomorphism `e` of `Ũ` and of a `γ` in `Γ` such
  that `e` lifts the operation of `γ`. The page says that `ℰ` operates faithfully on `Ũ`. It has
  first supposed that `Γ` operates faithfully on `U`, and has struck out this word; with pairs the
  extension exists in both cases, and `lifts_faithful` proves the faithfulness when `Γ` operates
  faithfully on `U`.
* `kerEquiv`: the kernel `π` of `ℰ → Γ` is the group `Aut_U(Ũ)`, and `exact_sequence` is the exact
  sequence (3) of page 534, with the group `ℰ` in place of `Π₁((Y, d), y)`.

The page supposes `Γ` finite, `U` connected; neither is used here. The local path connectedness of
`Ũ` is not on the page: it is the usual hypothesis of the lifting theorem.

## References

* A. Grothendieck, folder 140-2 (*La Longue Marche à travers la théorie de Galois*),
  pp. 139–141, 532–534, facsimile
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_2Splittings

open Function MulAction Folder140_2RealLoci

variable {D U : Type*} [TopologicalSpace D]

/-- **Page 139**, the group `ℰ` of the liftings to `Ũ` of the operations of `Γ` on `U`. -/
@[montpellier "140-2, 139"]
def Lifts (q : D → U) (Γ : Type*) [Group Γ] [MulAction Γ U] : Subgroup ((D ≃ₜ D) × Γ) where
  carrier := {a | ∀ x, q (a.fst x) = a.snd • q x}
  one_mem' x := (one_smul _ _).symm
  mul_mem' {a b} ha hb x := by
    change q (a.fst (b.fst x)) = (a.snd * b.snd) • q x
    rw [ha, hb, mul_smul]
  inv_mem' {a} ha x := by
    change q (a.fst⁻¹ x) = a.snd⁻¹ • q x
    rw [eq_inv_smul_iff, ← ha]
    exact congrArg q (a.fst.apply_symm_apply x)

variable {q : D → U} {Γ : Type*} [Group Γ] [MulAction Γ U]

/-- The group `ℰ` operates on `Ũ`. -/
instance : MulAction (Lifts q Γ) D where
  smul a x := a.val.fst x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem lifts_smul_def (a : Lifts q Γ) (x : D) : a • x = a.val.fst x := rfl

/-- The projection `ℰ → Γ`. -/
def pr (q : D → U) (Γ : Type*) [Group Γ] [MulAction Γ U] : Lifts q Γ →* Γ :=
  (MonoidHom.snd _ _).comp (Lifts q Γ).subtype

theorem q_smul (a : Lifts q Γ) (x : D) : q (a • x) = pr q Γ a • q x := a.property x

/-- The kernel of `ℰ → Γ` is the group `π = Aut_U(Ũ)`. -/
def kerEquiv (q : D → U) (Γ : Type*) [Group Γ] [MulAction Γ U] :
    (pr q Γ).ker ≃* deck q where
  toFun a := ⟨a.val.val.fst, fun x => by
    rw [a.val.property x, show a.val.val.snd = 1 from a.property, one_smul]⟩
  invFun g := ⟨⟨(g.val, 1), fun x => (g.property x).trans (one_smul _ _).symm⟩, rfl⟩
  left_inv a := Subtype.ext (Subtype.ext (Prod.ext rfl (Eq.symm a.property)))
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- If `Γ` operates faithfully on `U`, then `ℰ` operates faithfully on `Ũ`, page 139. -/
@[montpellier "140-2, 139"]
theorem lifts_faithful [FaithfulSMul Γ U] (hs : Surjective q) : FaithfulSMul (Lifts q Γ) D where
  eq_of_smul_eq_smul {a b} h := by
    refine Subtype.ext (Prod.ext (Homeomorph.ext h) (eq_of_smul_eq_smul (α := U) fun u => ?_))
    obtain ⟨x, rfl⟩ := hs u
    rw [← a.property, ← b.property]
    exact congrArg q (h x)

variable [TopologicalSpace U] [SimplyConnectedSpace D] [LocallyPathConnectedSpace D]
  [ContinuousConstSMul Γ U]

/-- An operation of `Γ` lifts to `Ũ`, with a given value at one point. -/
theorem exists_lift_smul (hq : IsCoveringMap q) (γ : Γ) {x y : D} (h : q y = γ • q x) :
    ∃ a : Lifts q Γ, pr q Γ a = γ ∧ a • x = y := by
  let f (δ : Γ) : C(D, U) := ⟨fun z => δ • q z, hq.continuous.const_smul δ⟩
  obtain ⟨F, ⟨hF, hF'⟩, -⟩ := hq.existsUnique_continuousMap_lifts (f γ) x y h
  obtain ⟨G, ⟨hG, hG'⟩, -⟩ := hq.existsUnique_continuousMap_lifts (f γ⁻¹) y x
    (by change q x = γ⁻¹ • q y; rw [h, inv_smul_smul])
  have h1 : ∀ z, q (F z) = γ • q z := congrFun hF'
  have h2 : ∀ z, q (G z) = γ⁻¹ • q z := congrFun hG'
  have h3 := lift_unique hq (G.continuous.comp F.continuous) continuous_id (e := x)
    (fun z => by change q (G (F z)) = q z; rw [h2, h1, inv_smul_smul]) (by simp [hF, hG])
  have h4 := lift_unique hq (F.continuous.comp G.continuous) continuous_id (e := y)
    (fun z => by change q (F (G z)) = q z; rw [h1, h2, smul_inv_smul]) (by simp [hF, hG])
  exact ⟨⟨(⟨⟨F, G, congrFun h3, congrFun h4⟩, F.continuous, G.continuous⟩, γ), h1⟩, rfl, hF⟩

/-- The extension of page 139 satisfies the formal hypotheses of `Folder140_2Splittings`. -/
theorem isExtAction (hq : IsCoveringMap q) (hs : Surjective q) :
    IsExtAction (pr q Γ) q where
  surj_p γ := by
    obtain ⟨x⟩ := (inferInstance : Nonempty D)
    obtain ⟨y, hy⟩ := hs (γ • q x)
    obtain ⟨a, ha, -⟩ := exists_lift_smul hq γ hy
    exact ⟨a, ha⟩
  surj_q := hs
  map_smul := q_smul
  fibre x y h := exists_lift_smul hq 1 (by rw [one_smul, h])
  free n hn x hx := by
    have h1 : ∀ z, q (n.val.fst z) = q (id z) := fun z => by
      rw [n.property z, show n.val.snd = 1 from hn, one_smul, id]
    have h2 := lift_unique hq n.val.fst.continuous continuous_id h1 (e := x) hx
    exact Subtype.ext (Prod.ext (Homeomorph.ext (congrFun h2)) hn)

/-- **Pages 139–140**, first statement: the map `(*)` from `U^Γ` to the classes of `π`-conjugation
of splittings of `ℰ → Γ`; the points with the class of `Γ'` are the images of those of `Ũ^{Γ'}`, and
the class is in the image if and only if `Ũ^{Γ'} ≠ ∅`; and the equivalence of the conditions a)
and b) of page 140. -/
@[montpellier "140-2, 140"]
theorem theoreme (hq : IsCoveringMap q) (hs : Surjective q) :
    ∃ c : fixedPoints Γ U → SplitClass (pr q Γ),
      (∀ u s, c u = s.cls ↔ ∃ x, q x = u.val ∧ Fixes s x) ∧
      (∀ s : Splitting (pr q Γ), s.cls ∈ Set.range c ↔ ∃ x : D, Fixes s x) ∧
      ((Bijective c ∧ ∀ s : Splitting (pr q Γ), ∀ n ∈ (pr q Γ).ker,
          (∀ γ, Commute n (s.val γ)) → n = 1) ↔
        ∀ s : Splitting (pr q Γ), ∃! x : D, Fixes s x) :=
  have h := isExtAction (Γ := Γ) hq hs
  ⟨classOf h, classOf_eq_iff h, mem_range_iff h, bijective_iff h⟩

/-- If each splitting of `ℰ` has exactly one fixed point in `Ũ` and `Γ` is finite, then the fixed
points of `Γ` in `U` are isolated. -/
theorem discrete_fixedPoints [Finite Γ] (hq : IsCoveringMap q) (hs : Surjective q)
    (h1 : ∀ s : Splitting (pr q Γ), ∃! x : D, Fixes s x) : DiscreteTopology (fixedPoints Γ U) := by
  have h := isExtAction (Γ := Γ) hq hs
  refine discreteTopology_iff_isOpen_singleton.2 fun u => ?_
  obtain ⟨z, hz⟩ := hs u.val
  obtain ⟨s, hsz⟩ := h.exists_splitting z (fun γ => by rw [hz]; exact u.property γ)
  obtain ⟨e, hze, he⟩ := hq.isLocalHomeomorph z
  have h2 : ∀ γ, Continuous fun x : D => s.val γ • x := fun γ => (s.val γ).val.fst.continuous
  have h3 : {x | x ∈ e.source ∧ ∀ γ, s.val γ • x ∈ e.source} ∈ nhds z := by
    refine Filter.inter_mem (e.open_source.mem_nhds hze) (Filter.eventually_all.2 fun γ => ?_)
    refine (h2 γ).continuousAt.eventually_mem ?_
    rw [hsz γ]
    exact e.open_source.mem_nhds hze
  have h4 := hq.isLocalHomeomorph.isOpenMap.image_mem_nhds h3
  rw [hz] at h4
  refine isOpen_singleton_iff_nhds_eq_pure u |>.2 (le_antisymm ?_ (pure_le_nhds u))
  refine Filter.le_pure_iff.2 ?_
  filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds h4] with v hv
  obtain ⟨y, ⟨hy, hy'⟩, hyv⟩ := hv
  have h5 : Fixes s y := fun γ => by
    refine e.injOn (hy' γ) hy ?_
    rw [← he, h.map_smul, s.property, hyv]
    exact v.property γ
  exact Subtype.ext (hyv.symm.trans ((congrArg q ((h1 s).unique h5 hsz)).trans hz))

/-- **Page 197**, question e), for a compact `U`: under the condition b) of page 140 the set of the
classes of `π`-conjugation of splittings is finite. On the page `U` is a surface of finite type,
compact or not. -/
@[montpellier "140-2, 197"]
theorem finite_classes [Finite Γ] [CompactSpace U] [T2Space U] (hq : IsCoveringMap q)
    (hs : Surjective q) (h1 : ∀ s : Splitting (pr q Γ), ∃! x : D, Fixes s x) :
    Finite (SplitClass (pr q Γ)) := by
  have := discrete_fixedPoints hq hs h1
  have h2 : IsClosed (fixedPoints Γ U) := by
    rw [show MulAction.fixedPoints Γ U = ⋂ γ : Γ, {x | γ • x = x} by ext; simp]
    exact isClosed_iInter fun γ => isClosed_eq (continuous_const_smul γ) continuous_id
  have h3 : CompactSpace (fixedPoints Γ U) := isCompact_iff_compactSpace.1 h2.isCompact
  have h4 : Finite (fixedPoints Γ U) := finite_of_compact_of_discrete
  exact Finite.of_surjective _ ((bijective_iff (isExtAction (Γ := Γ) hq hs)).2 h1).1.surjective

/-- **Page 534**, (3): the exact sequence `1 → π → ℰ → G → 1` for a group `G` operating on a
connected `X`, with universal covering `X̃` and `π = Aut_X(X̃)` in place of `Π₁(X, x)`. On the
page the group in the middle is `Π₁((Y, d), y)`, `Y = X/G`; that `ℰ` is this group is the content
of the proposition of pages 532 and 533, which is not proved here. -/
@[montpellier "140-2, 534"]
theorem exact_sequence (hq : IsCoveringMap q) (hs : Surjective q) :
    ∃ i : deck q →* Lifts q Γ,
      Injective i ∧ i.range = (pr q Γ).ker ∧ Surjective (pr q Γ) := by
  refine ⟨(pr q Γ).ker.subtype.comp (kerEquiv q Γ).symm.toMonoidHom,
    Subtype.val_injective.comp (kerEquiv q Γ).symm.injective, ?_, (isExtAction hq hs).surj_p⟩
  rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 (kerEquiv q Γ).symm.surjective,
    ← MonoidHom.range_eq_map, Subgroup.range_subtype]

end Grothendieck.Folder140_2Splittings
