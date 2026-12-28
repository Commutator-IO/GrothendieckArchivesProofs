/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.ZFC.VonNeumann
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the universe axiom and the inaccessible cardinals

A universe, in the sense of SGA 4, I, 0, is a transitive set `U` which is stable under pairs, power
sets and unions of families indexed by its elements. We prove, in the model `ZFSet` of the theory of
sets, that every set belongs to a universe if and only if every cardinal is smaller than a strongly
inaccessible cardinal (`universe_axiom_iff`).

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 5:16:37
-/

@[expose] public section

universe u

open Cardinal Ordinal Order ZFSet
open scoped ZFSet

namespace Buffalo.Topos.Universe

/-- A universe (SGA 4, I, 0, Définition 1). -/
structure IsUniverse (U : ZFSet.{u}) : Prop where
  transitive : ∀ {x y : ZFSet.{u}}, x ∈ y → y ∈ U → x ∈ U
  pair : ∀ {x y : ZFSet.{u}}, x ∈ U → y ∈ U → {x, y} ∈ U
  powerset : ∀ {x : ZFSet.{u}}, x ∈ U → x.powerset ∈ U
  iUnion : ∀ {I : ZFSet.{u}}, I ∈ U → ∀ x : I → ZFSet.{u}, (∀ i, x i ∈ U) → ⋃ i, x i ∈ U

/-- The sets of rank smaller than an inaccessible cardinal form a universe. -/
theorem isUniverse_vonNeumann {κ : Cardinal.{u}} (h : κ.IsInaccessible) :
    IsUniverse (V_ κ.ord) := by
  have hl : IsSuccLimit κ.ord := isSuccLimit_ord h.aleph0_lt.le
  refine ⟨fun hx hy => isTransitive_vonNeumann _ _ hy hx, fun hx hy => ?_, fun hx => ?_,
    fun {I} hI x hx => ?_⟩
  · rw [mem_vonNeumann] at hx hy ⊢
    rw [rank_pair]
    exact max_lt (hl.succ_lt hx) (hl.succ_lt hy)
  · rw [mem_vonNeumann] at hx ⊢
    rw [rank_powerset]
    exact hl.succ_lt hx
  · rw [mem_vonNeumann, rank_iUnion]
    refine lift_iSup_lt_of_lt_cof ?_ fun i => mem_vonNeumann.1 (hx i)
    rw [cardinalMk_coe_sort, ← lift_cof, Cardinal.lift_lift, Cardinal.lift_lt]
    refine lt_of_lt_of_le ?_ h.le_cof_ord
    rw [mem_vonNeumann] at hI
    calc I.card ≤ (V_ (rank I)).card := card_mono (subset_vonNeumann_self I)
      _ = preBeth (rank I) := card_vonNeumann _
      _ < preBeth κ.ord := preBeth_lt_preBeth.2 hI
      _ = κ := h.preBeth_ord

/-- A set has subsets of every smaller cardinal. -/
lemma exists_subset_card {x : ZFSet.{u}} {c : Cardinal.{u}} (h : c ≤ x.card) :
    ∃ y, y ⊆ x ∧ y.card = c := by
  have h1 : lift.{u + 1} c ≤ #x := by rw [cardinalMk_coe_sort]; exact Cardinal.lift_le.2 h
  obtain ⟨p, hp⟩ := le_mk_iff_exists_set.1 h1
  refine ⟨ZFSet.sep (fun z => ∃ hz : z ∈ x, (⟨z, hz⟩ : x) ∈ p) x, fun z hz => (mem_sep.1 hz).1, ?_⟩
  rw [← Cardinal.lift_inj.{u, u + 1}, ← cardinalMk_coe_sort, ← hp]
  exact mk_congr
    { toFun := fun z => ⟨⟨z.val, (mem_sep.1 z.property).1⟩, (mem_sep.1 z.property).2.choose_spec⟩
      invFun := fun z => ⟨z.val.val, mem_sep.2 ⟨z.val.property, z.val.property, z.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {U : ZFSet.{u}} (hU : IsUniverse U)

include hU

lemma IsUniverse.subset {x y : ZFSet.{u}} (hx : x ∈ U) (h : y ⊆ x) : y ∈ U :=
  hU.transitive (mem_powerset.2 h) (hU.powerset hx)

/-- The cardinals of the elements of a universe are those which are smaller than some cardinal. -/
lemma IsUniverse.exists_card : ∃ κ : Cardinal.{u}, ∀ c, c < κ ↔ ∃ x ∈ U, x.card = c := by
  have h0 : {c : Cardinal.{u} | ¬ ∃ x ∈ U, x.card = c}.Nonempty := ⟨U.card, fun ⟨x, hx, h⟩ => by
    refine (cantor x.card).not_ge ?_
    rw [← card_powerset, h]
    exact card_mono fun y hy => hU.transitive hy (hU.powerset hx)⟩
  refine ⟨sInf {c : Cardinal.{u} | ¬ ∃ x ∈ U, x.card = c}, fun c => ⟨fun h => ?_, ?_⟩⟩
  · by_contra hc
    exact (csInf_le' hc).not_gt h
  · rintro ⟨x, hx, rfl⟩
    by_contra hc
    obtain ⟨y, hy, hy'⟩ := exists_subset_card (not_lt.1 hc)
    exact csInf_mem h0 ⟨y, hU.subset hx hy, hy'⟩

/-- The cardinals of the elements of a universe which contains an infinite set are those which are
smaller than some strongly inaccessible cardinal. -/
theorem IsUniverse.exists_inaccessible {w : ZFSet.{u}} (hw : w ∈ U) (hw' : ℵ₀ ≤ w.card) :
    ∃ κ : Cardinal.{u}, κ.IsInaccessible ∧ ∀ c, c < κ ↔ ∃ x ∈ U, x.card = c := by
  obtain ⟨κ, hκ⟩ := hU.exists_card
  have h0 : ℵ₀ < κ := hw'.trans_lt ((hκ _).2 ⟨w, hw, rfl⟩)
  have hs : κ.IsStrongPrelimit := fun c hc => by
    obtain ⟨x, hx, rfl⟩ := (hκ c).1 hc
    exact (hκ _).2 ⟨_, hU.powerset hx, card_powerset x⟩
  refine ⟨κ, ⟨h0, ?_, hs⟩, hκ⟩
  by_contra! hc
  obtain ⟨s, hs1, hs2⟩ := exists_cof_eq κ.ord.ToType
  rw [cof_toType] at hs2
  obtain ⟨I, hI, hI'⟩ := (hκ _).1 hc
  rw [← hs2, ZFSet.card] at hI'
  obtain ⟨e₀⟩ := Cardinal.eq.1 hI'
  let e : I ≃ s := (equivShrink I).trans e₀
  let β : s → Ordinal.{u} := fun a => (ToType.mk.symm a.val).val
  let α : I → Ordinal.{u} := fun i => β (e i)
  have hα : ∀ i, (α i).card < κ := fun i => lt_ord.1 (ToType.mk.symm (e i).val).property
  choose y hy hy' using fun i => (hκ _).1 (hs (hα i))
  have hμ := (hκ _).2 ⟨_, hU.iUnion hI y hy, rfl⟩
  obtain ⟨a, ha, ha'⟩ := hs1 (ToType.mk ⟨(⋃ i, y i).card.ord, ord_lt_ord.2 hμ⟩)
  have h1 : (⋃ i, y i).card.ord ≤ α (e.symm ⟨a, ha⟩) := by
    have h2 := ToType.mk.symm.monotone ha'
    rw [OrderIso.symm_apply_apply] at h2
    change _ ≤ β (e (e.symm ⟨a, ha⟩))
    rw [Equiv.apply_symm_apply]
    exact h2
  have h3 := card_mono (subset_iUnion y (e.symm ⟨a, ha⟩))
  rw [hy'] at h3
  exact ((ord_le.1 h1).trans_lt (cantor _)).not_ge h3

omit hU

/-- ORG14LNb5gE-18997 (5:16:37) [prop], in the model `ZFSet` of the theory of sets: every set is an
element of a universe if and only if every cardinal is smaller than a strongly inaccessible
(uncountable) cardinal. Nothing is said here of what can be proved in ZFC. -/
@[buffalo "ORG14LNb5gE-18997"]
theorem universe_axiom_iff : (∀ x : ZFSet.{u}, ∃ U, IsUniverse U ∧ x ∈ U) ↔
    ∀ c : Cardinal.{u}, ∃ κ, c < κ ∧ κ.IsInaccessible := by
  constructor
  · intro h c
    obtain ⟨U, hU, hx⟩ := h (max c ℵ₀).ord.toZFSet
    have hc : (max c ℵ₀).ord.toZFSet.card = max c ℵ₀ := by rw [card_toZFSet, card_ord]
    obtain ⟨κ, hκ, h1⟩ := hU.exists_inaccessible hx ((le_max_right _ _).trans hc.ge)
    exact ⟨κ, (le_max_left _ _).trans_lt ((h1 _).2 ⟨_, hx, hc⟩), hκ⟩
  · intro h x
    obtain ⟨κ, h1, h2⟩ := h (rank x).card
    exact ⟨V_ κ.ord, isUniverse_vonNeumann h2, mem_vonNeumann.2 (lt_ord.2 h1)⟩

end Buffalo.Topos.Universe
