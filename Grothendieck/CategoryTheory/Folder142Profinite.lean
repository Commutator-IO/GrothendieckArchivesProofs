/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic
import Grothendieck.Attr

/-!
# Folder 142, pages 9 and 10: categories with compact groups of automorphisms

The page takes a category in which every group `Aut X` is profinite, puts on `Hom(X, Y)` the
topology which is the sum of the quotient topologies of the orbits of `Aut X × Aut Y`, and shows
that the composition is continuous if, for every arrow `u : X ⟶ Y`, the image `H_u` in `Aut Y` of
the group `G_u` of the automorphisms of `u` has finite index. We prove this for compact Hausdorff
groups; total disconnectedness is not used.

* `homTopology`: the topology of `Hom(X, Y)`.
* `continuous_middle`: (15), the map `φ ↦ vφu` is continuous.
* `continuous_comp`: (14), the composition `Hom(X, Y) × Hom(Y, Z) ⟶ Hom(X, Z)` is continuous.

The completion `Ĉ₀` of p. 11, its construction and its universal property, are not treated.

## References

* A. Grothendieck, folder 142, transcription `transcripts/142/batch-01.fr.tex`. The facsimile was
  read for pp. 9, 10.
-/

@[expose] public section

namespace Grothendieck.Folder142.Profinite

open CategoryTheory Topology

universe v u

variable {C : Type u} [Category.{v} C] [∀ X : C, TopologicalSpace (Aut X)]

/-- P. 9: the orbit map `(f, g) ↦ g u f⁻¹` of an arrow `u`. -/
@[montpellier "142, 9"]
def orbitMap {X Y : C} (w : X ⟶ Y) (p : Aut X × Aut Y) : X ⟶ Y := p.1.asIso.inv ≫ w ≫ p.2.asIso.hom

/-- P. 9: the topology of `Hom(X, Y)`: a set is open if its inverse image under every orbit map is
open. So the orbits are open, and each has the quotient topology. -/
@[montpellier "142, 9", instance_reducible]
def homTopology (X Y : C) : TopologicalSpace (X ⟶ Y) :=
  ⨆ w : X ⟶ Y, TopologicalSpace.coinduced (orbitMap w) inferInstance

attribute [local instance] homTopology

theorem isOpen_hom {X Y : C} {W : Set (X ⟶ Y)} :
    IsOpen W ↔ ∀ w, IsOpen (orbitMap w ⁻¹' W) := by
  rw [homTopology, isOpen_iSup_iff]
  rfl

theorem continuous_orbitMap {X Y : C} (w : X ⟶ Y) : Continuous (orbitMap w) :=
  ⟨fun _ hW => isOpen_hom.mp hW w⟩

omit [∀ X : C, TopologicalSpace (Aut X)] in
theorem orbitMap_orbitMap {X Y : C} (w : X ⟶ Y) (p q : Aut X × Aut Y) :
    orbitMap (orbitMap w p) q = orbitMap w (q * p) := by
  simp [orbitMap, Aut.mul_asIso]

variable [∀ X : C, IsTopologicalGroup (Aut X)]

/-- P. 9: the orbit maps are open. -/
@[montpellier "142, 9"]
theorem isOpenMap_orbitMap {X Y : C} (w : X ⟶ Y) : IsOpenMap (orbitMap w) := by
  intro U hU
  rw [isOpen_hom]
  intro w'
  by_cases h : ∃ q, orbitMap w q = w'
  · obtain ⟨q, rfl⟩ := h
    have e : orbitMap (orbitMap w q) ⁻¹' (orbitMap w '' U) =
        ⋃ s ∈ {s | orbitMap w s = w}, (fun p => p * q * s) ⁻¹' U := by
      ext p
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, orbitMap_orbitMap,
        Set.mem_ofPred_eq, exists_prop]
      constructor
      · rintro ⟨r, hr, h⟩
        refine ⟨(p * q)⁻¹ * r, ?_, by rwa [mul_inv_cancel_left]⟩
        rw [← orbitMap_orbitMap, h, orbitMap_orbitMap, inv_mul_cancel]
        simp [orbitMap]
      · rintro ⟨s, hs, h⟩
        exact ⟨_, h, by rw [← orbitMap_orbitMap, hs]⟩
    rw [e]
    exact isOpen_biUnion fun s _ => hU.preimage (by fun_prop)
  · convert isOpen_empty
    ext p
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
    rintro ⟨r, -, hr⟩
    refine h ⟨p⁻¹ * r, ?_⟩
    rw [← orbitMap_orbitMap, hr, orbitMap_orbitMap, inv_mul_cancel]
    simp [orbitMap]

omit [∀ X : C, TopologicalSpace (Aut X)] [∀ X : C, IsTopologicalGroup (Aut X)] in
/-- P. 10: the group `G_u` of the automorphisms of an arrow `u : X ⟶ Y`. -/
@[montpellier "142, 10"]
def arrowAut {X Y : C} (w : X ⟶ Y) : Subgroup (Aut X × Aut Y) where
  carrier := {p | w ≫ p.2.asIso.hom = p.1.asIso.hom ≫ w}
  one_mem' := by simp
  mul_mem' := by
    intro p q hp hq
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    simp [Aut.mul_asIso, reassoc_of% hq, hp]
  inv_mem' := by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    change w ≫ p.2.asIso.inv = p.1.asIso.inv ≫ w
    rw [Iso.comp_inv_eq, Category.assoc, hp, Iso.inv_hom_id_assoc]

/-- P. 10: the image `H_u` of `G_u` in `Aut Y`. -/
@[montpellier "142, 10"]
def arrowImage {X Y : C} (w : X ⟶ Y) : Subgroup (Aut Y) :=
  (arrowAut w).map (MonoidHom.snd (Aut X) (Aut Y))

variable [∀ X : C, CompactSpace (Aut X)] [∀ X : C, T2Space (Aut X)]

/-- P. 10, note in the margin: `H_u` is closed, so it is open if and only if it has finite index. -/
@[montpellier "142, 10"]
theorem isOpen_arrowImage_iff {X Y : C} (w : X ⟶ Y)
    (hw : IsClosed (arrowAut w : Set (Aut X × Aut Y))) :
    IsClosed (arrowImage w : Set (Aut Y)) ∧
      (IsOpen (arrowImage w : Set (Aut Y)) ↔ (arrowImage w).FiniteIndex) := by
  have hc : IsClosed (arrowImage w : Set (Aut Y)) := by
    rw [arrowImage, Subgroup.coe_map]
    exact (hw.isCompact.image continuous_snd).isClosed
  refine ⟨hc, fun h => ?_, fun h => (arrowImage w).isOpen_of_isClosed_of_finiteIndex hc⟩
  have := Subgroup.quotient_finite_of_isOpen _ h
  exact Subgroup.finiteIndex_of_finite_quotient

/-- P. 9: the map `(f, g', φ) ↦ g' v φ u f⁻¹`, from which one deduces the composition. -/
theorem continuous_triple {X Y Z : C} (w : X ⟶ Y) (w' : Y ⟶ Z)
    (hw : IsClosed (arrowAut w : Set (Aut X × Aut Y))) (hi : (arrowImage w).FiniteIndex) :
    Continuous fun p : (Aut X × Aut Z) × Aut Y => orbitMap (w ≫ p.2.asIso.hom ≫ w') p.1 := by
  have ho : IsOpen (arrowImage w : Set (Aut Y)) := (isOpen_arrowImage_iff w hw).2.mpr hi
  let G := {p : Aut X × Aut Y // p ∈ (arrowAut w : Set (Aut X × Aut Y))}
  have : CompactSpace G := isCompact_iff_compactSpace.mp hw.isCompact
  rw [continuous_iff_continuousAt]
  rintro ⟨p, a⟩
  -- the open neighbourhood `a H_u` of `a`
  let q : (Aut X × Aut Z) × G → (Aut X × Aut Z) × arrowImage w := fun r =>
    (r.1, ⟨r.2.val.2, ⟨r.2.val, r.2.property, rfl⟩⟩)
  have hqc : Continuous q := by
    refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
    exact continuous_snd.comp (continuous_subtypeVal.comp continuous_snd)
  have hqs : Function.Surjective q := by
    rintro ⟨r, ⟨b, ⟨g, hg, rfl⟩⟩⟩
    exact ⟨(r, ⟨g, hg⟩), rfl⟩
  have hq : IsQuotientMap q := hqc.isClosedMap.isQuotientMap hqc hqs
  have hc : Continuous fun r : (Aut X × Aut Z) × arrowImage w =>
      orbitMap (w ≫ (a * r.2.val).asIso.hom ≫ w') r.1 := by
    rw [hq.continuous_iff]
    have e : (fun r : (Aut X × Aut Z) × arrowImage w =>
        orbitMap (w ≫ (a * r.2.val).asIso.hom ≫ w') r.1) ∘ q = fun r =>
          orbitMap (w ≫ a.asIso.hom ≫ w') (r.1.1 * r.2.val.1⁻¹, r.1.2) := by
      ext r
      have hr : w ≫ r.2.val.2.asIso.hom = r.2.val.1.asIso.hom ≫ w := r.2.property
      change r.1.1.asIso.inv ≫ (w ≫ (r.2.val.2.asIso.hom ≫ a.asIso.hom) ≫ w') ≫ r.1.2.asIso.hom =
        (r.1.1.asIso.inv ≫ r.2.val.1.asIso.hom) ≫ (w ≫ a.asIso.hom ≫ w') ≫ r.1.2.asIso.hom
      simp only [Category.assoc]
      rw [reassoc_of% hr]
    rw [e]
    refine (continuous_orbitMap _).comp ?_
    exact ((continuous_fst.comp continuous_fst).mul
      (continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)).inv).prodMk
        (continuous_snd.comp continuous_fst)
  let S : Set ((Aut X × Aut Z) × Aut Y) := {r | a⁻¹ * r.2 ∈ arrowImage w}
  have hS : IsOpen S := ho.preimage (f := fun r : (Aut X × Aut Z) × Aut Y => a⁻¹ * r.2)
    (by fun_prop)
  have hon : ContinuousOn
      (fun p : (Aut X × Aut Z) × Aut Y => orbitMap (w ≫ p.2.asIso.hom ≫ w') p.1) S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h2 : Continuous fun r : S => a⁻¹ * r.val.2 :=
      continuous_const.mul (continuous_snd.comp continuous_subtypeVal)
    have h1 := hc.comp (f := fun r : S => (r.val.1, (⟨a⁻¹ * r.val.2, r.property⟩ : arrowImage w)))
      ((continuous_fst.comp continuous_subtypeVal).prodMk (h2.subtype_mk _))
    convert h1 using 1
    ext r
    simp only [Set.domRestrict_apply, Function.comp_apply, mul_inv_cancel_left]
  exact hon.continuousAt (hS.mem_nhds (by
    change a⁻¹ * a ∈ arrowImage w
    rw [inv_mul_cancel]
    exact one_mem _))

/-- P. 10, (15): under the hypothesis (16) for `u`, the map `φ ↦ vφu` is continuous. -/
@[montpellier "142, 10"]
theorem continuous_middle {X Y Z : C} (w : X ⟶ Y) (w' : Y ⟶ Z)
    (hw : IsClosed (arrowAut w : Set (Aut X × Aut Y))) (hi : (arrowImage w).FiniteIndex) :
    Continuous fun a : Aut Y => w ≫ a.asIso.hom ≫ w' := by
  have h := (continuous_triple w w' hw hi).comp
    (Continuous.prodMk continuous_const continuous_id : Continuous fun a : Aut Y =>
      ((1 : Aut X × Aut Z), a))
  convert h using 1
  ext a
  simp [orbitMap]

/-- Pp. 9, 10, (14): if the groups `G_u` are closed and the condition (16) holds, the composition is
continuous. -/
@[montpellier "142, 10"]
theorem continuous_comp {X Y Z : C}
    (hw : ∀ w : X ⟶ Y, IsClosed (arrowAut w : Set (Aut X × Aut Y)))
    (hi : ∀ w : X ⟶ Y, (arrowImage w).FiniteIndex) :
    Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨w, w'⟩
  have ho := (isOpenMap_orbitMap w).prodMap (isOpenMap_orbitMap w')
  have hc : Continuous (Prod.map (orbitMap w) (orbitMap w')) :=
    (continuous_orbitMap w).prodMap (continuous_orbitMap w')
  have e : Prod.map (orbitMap w) (orbitMap w') (1, 1) = (w, w') := by simp [orbitMap]
  have hm : Filter.map (Prod.map (orbitMap w) (orbitMap w')) (𝓝 (1, 1)) = 𝓝 (w, w') := by
    rw [← e]
    exact ho.map_nhds_eq hc.continuousAt
  rw [ContinuousAt, ← hm, Filter.tendsto_map'_iff]
  have h : Continuous ((fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) ∘
      Prod.map (orbitMap w) (orbitMap w')) := by
    have h1 := (continuous_triple w w' (hw w) (hi w)).comp
      (g := fun p : (Aut X × Aut Z) × Aut Y => orbitMap (w ≫ p.2.asIso.hom ≫ w') p.1)
      (f := fun r : (Aut X × Aut Y) × (Aut Y × Aut Z) => ((r.1.1, r.2.2), r.2.1⁻¹ * r.1.2))
      (by fun_prop)
    convert h1 using 1
    ext r
    change (r.1.1.asIso.inv ≫ w ≫ r.1.2.asIso.hom) ≫ r.2.1.asIso.inv ≫ w' ≫ r.2.2.asIso.hom =
      r.1.1.asIso.inv ≫ (w ≫ (r.1.2.asIso.hom ≫ r.2.1.asIso.inv) ≫ w') ≫ r.2.2.asIso.hom
    simp only [Category.assoc]
  have h2 := h.tendsto (1, 1)
  rw [Function.comp_apply, e] at h2
  exact h2

end Grothendieck.Folder142.Profinite
