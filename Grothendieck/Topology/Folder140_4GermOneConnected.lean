/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Topology.Folder140_4GermCoverings
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.AlgebraicTopology.SemilocallySimplyConnected.Basic
import TauCeti.AlgebraicTopology.UniversalCover.Covering
import Grothendieck.Attr

/-!
# Folder 140-4, page 242: the germs of spaces which are `1`-connected

A germ `𝒮 = (S, Φ)` is `1`-connected if the functor (48), from the sets to the coverings of `𝒮`, is
an equivalence. Page 242 cuts this condition in two:

* 1°) the functor is fully faithful, `Folder140_4Germs.Cov.zeroConnected_iff`;
* 2°) it is moreover essentially surjective, that is, every `U` in `Φ` contains an element `V` of
  `Φ` such that the exterior homomorphism `π₁(V_α) → π₁(U)` is trivial for all the connected
  components `V_α` of `V`.

This file proves 2°), `essSurj_iff`, for a germ which satisfies 1°), with the following hypotheses,
which the page does not state: `S` is locally path connected, `Φ` has a basis of open sets, and the
open sets of `Φ` are semilocally simply connected. The last one is used only to prove that the
condition is necessary: we apply the functor to the universal covering of an open set of `Φ`.

The condition is written with the base points: for every point `x` of `V`, the image of
`π₁(V, x) → π₁(U, x)` is trivial. The group `π₁(V, x)` is that of the component of `x`.

## Main results

* `exists_section`: for a covering `E → B` and a map `ι : V → B` which kills the fundamental groups,
  with values in one path component of `B`, the inverse image of `E` on `V` is constant;
* `essSurj_iff`: 2°);
* `oneConnected_iff`: the criterion for `1`-connected germs;
* `oneConnected_of`: the conditions are sufficient without the last hypothesis.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, folder 140-4 (*La Longue Marche à travers la théorie de Galois*), p. 242,
  facsimile; `docs/review/folder-140-inventory.md`
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_4Germs

open CategoryTheory Topology Filter Set

universe u

/-! ## Maps which kill the fundamental groups -/

section Topological

/-- The homomorphism of the fundamental groups at `x` is trivial if and only if the images of the
loops at `x` are homotopic to a constant. -/
lemma range_map_eq_bot_iff {V B : Type*} [TopologicalSpace V] [TopologicalSpace B] (ι : C(V, B))
    (x : V) : (FundamentalGroup.map ι x).range = ⊥ ↔
      ∀ γ : Path x x, (γ.map ι.continuous).Homotopic (Path.refl (ι x)) := by
  rw [MonoidHom.range_eq_bot_iff]
  constructor
  · intro h γ
    have h1 := congrArg (fun k => (k (FundamentalGroup.fromPath (.mk γ))).asHom) h
    exact Path.Homotopic.Quotient.exact h1
  · intro h
    ext g : 2
    obtain ⟨γ, hγ⟩ := Quotient.exists_rep (s := Path.Homotopic.setoid x x) g.asHom
    change Path.Homotopic.Quotient.map g.asHom ι = Path.Homotopic.Quotient.refl _
    rw [← hγ]
    exact Path.Homotopic.Quotient.eq.2 (h γ)

variable {V B E : Type u} [TopologicalSpace V] [TopologicalSpace B] [TopologicalSpace E]
  {p : E → B} (hp : IsCoveringMap p) (ι : C(V, B))

include hp in
/-- A lift of `ι` on a connected component. -/
lemma exists_lift [LocallyPathConnectedSpace V]
    (hι : ∀ (x : V) (γ : Path x x), (γ.map ι.continuous).Homotopic (Path.refl (ι x)))
    (b : V) (c : connectedComponent b) (z : E) (hz : p z = ι c) :
    ∃ L : C(connectedComponent b, E), L c = z ∧ ∀ y, p (L y) = ι y := by
  have h1 : IsOpen (connectedComponent b) := isOpen_connectedComponent
  have : LocallyPathConnectedSpace (connectedComponent b) := h1.locallyPathConnectedSpace
  have : PathConnectedSpace (connectedComponent b) := by
    rw [← pathComponent_eq_connectedComponent]
    exact isPathConnected_iff_pathConnectedSpace.1 isPathConnected_pathComponent
  let j : C(connectedComponent b, B) := ι.comp ⟨Subtype.val, continuous_subtypeVal⟩
  have h2 : (FundamentalGroup.map j c).range = ⊥ := (range_map_eq_bot_iff j c).2 fun γ =>
    hι c (γ.map continuous_subtypeVal)
  obtain ⟨L, ⟨hL, hL'⟩, -⟩ := hp.existsUnique_continuousMap_lifts_of_range_le (f := j) (a₀ := c)
    (e₀ := z) hz (h2 ▸ bot_le)
  exact ⟨L, hL, fun y => congrFun hL' y⟩

include hp in
/-- Two lifts of `ι` on a connected component which agree at a point agree. -/
lemma lift_unique {b : V} {L L' : C(connectedComponent b, E)} (h : ∀ y, p (L y) = ι y)
    (h' : ∀ y, p (L' y) = ι y) (c : connectedComponent b) (hc : L c = L' c) : L = L' := by
  have : PreconnectedSpace (connectedComponent b) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponent
  exact DFunLike.coe_injective (hp.eq_of_comp_eq L.continuous L'.continuous
    (funext fun y => (h y).trans (h' y).symm) c hc)

include hp in
/-- Let `E → B` be a covering, and `ι : V → B` a map which kills the fundamental groups of the
components of `V`, with values in one path component of `B`. Then the inverse image of `E` on `V` is
the product of `V` with the fibre of `E` over a point `ι(x₀)`. -/
theorem exists_section [LocallyPathConnectedSpace V]
    (hι : ∀ (x : V) (γ : Path x x), (γ.map ι.continuous).Homotopic (Path.refl (ι x)))
    (x₀ : V) (hj : ∀ y, Joined (ι x₀) (ι y)) :
    ∃ σ : V × Cov.Disc (p ⁻¹' {ι x₀}) → E, Continuous σ ∧ (∀ y e, p (σ (y, e)) = ι y) ∧
      ∀ y z, p z = ι y → ∃! e, σ (y, e) = z := by
  let a : V → V := fun y => (ConnectedComponents.mk y).out
  have ha : ∀ y, y ∈ connectedComponent (a y) := fun y => by
    have h1 : (ConnectedComponents.mk (a y)) = ConnectedComponents.mk y := Quotient.out_eq _
    rw [ConnectedComponents.coe_eq_coe.1 h1]
    exact mem_connectedComponent
  have ha' : ∀ y, ∀ y' ∈ connectedComponent (a y), a y' = a y := fun y y' hy' => by
    have h1 : (ConnectedComponents.mk (a y)) = ConnectedComponents.mk y := Quotient.out_eq _
    have h2 : (ConnectedComponents.mk y') = ConnectedComponents.mk (a y) :=
      ConnectedComponents.coe_eq_coe'.2 hy'
    exact congrArg Quotient.out (h2.trans h1)
  let T : ∀ b, p ⁻¹' {ι x₀} → p ⁻¹' {ι b} := fun b => hp.monodromy (.mk (hj b).somePath)
  have hT : ∀ b, Function.Bijective (T b) := fun b => hp.monodromy_bijective _
  choose L hL hL' using fun (b : V) (z : p ⁻¹' {ι b}) =>
    exists_lift hp ι hι b ⟨b, mem_connectedComponent⟩ z z.property
  have hc : ∀ (b y : V) (hy : y ∈ connectedComponent b) (e), a y = b →
      L (a y) (T (a y) e) ⟨y, ha y⟩ = L b (T b e) ⟨y, hy⟩ := by
    rintro _ y hy e rfl
    rfl
  refine ⟨fun x => L (a x.1) (T (a x.1) x.2) ⟨x.1, ha x.1⟩, ?_, fun y e => hL' _ _ _, ?_⟩
  · refine continuous_prod_of_discrete_right.2 fun e => continuous_iff_continuousAt.2 fun y => ?_
    have h1 : IsOpen (connectedComponent (a y)) := isOpen_connectedComponent
    refine ContinuousOn.continuousAt (s := connectedComponent (a y)) ?_ (h1.mem_nhds (ha y))
    rw [continuousOn_iff_continuous_domRestrict]
    exact (L (a y) (T (a y) e)).continuous.congr fun y' =>
      (hc _ y' y'.property e (ha' y y' y'.property)).symm
  · intro y z hz
    obtain ⟨M, hM, hM'⟩ := exists_lift hp ι hι (a y) ⟨y, ha y⟩ z hz
    obtain ⟨e, he⟩ := (hT (a y)).2 ⟨M ⟨a y, mem_connectedComponent⟩, hM' _⟩
    have h1 : L (a y) (T (a y) e) = M := lift_unique hp ι (hL' _ _) hM'
      ⟨a y, mem_connectedComponent⟩ ((hL _ _).trans (congrArg Subtype.val he))
    refine ⟨e, (congrArg (fun N : C(connectedComponent (a y), E) => N ⟨y, ha y⟩) h1).trans hM,
      fun e' he' => ?_⟩
    have h2 : L (a y) (T (a y) e') = M :=
      lift_unique hp ι (hL' _ _) hM' ⟨y, ha y⟩ (he'.trans hM.symm)
    refine (hT (a y)).1 (Subtype.ext ?_)
    rw [← hL (a y) (T (a y) e'), h2, he]

end Topological

namespace Cov

variable {𝒮 : SpaceGerm.{u}}

/-- A covering of `𝒮` is constant if it is so over an open element of `Φ`. -/
lemma nonempty_iso_const (A : Cov 𝒮) {V : Set 𝒮} (hV : V ∈ 𝒮.filter) (hV' : IsOpen V)
    (hVA : V ⊆ A.base) {F : Type u} (σ : V × Disc F → A.E) (hσ : Continuous σ)
    (h1 : ∀ y e, A.proj (σ (y, e)) = y) (h2 : ∀ (y : V) z, A.proj z = y → ∃! e, σ (y, e) = z) :
    Nonempty ((const 𝒮).obj F ≅ A) := by
  let i : V → A.base := fun y => ⟨y, hVA y.property⟩
  have hi : IsOpenEmbedding i := by
    refine ⟨.of_comp (Continuous.subtype_mk continuous_subtypeVal _) continuous_subtypeVal
      IsEmbedding.subtypeVal, ?_⟩
    have h3 : range i = Subtype.val ⁻¹' V := by
      ext x
      exact ⟨fun ⟨y, hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    exact h3 ▸ hV'.preimage continuous_subtypeVal
  have hf : IsLocalHomeomorph (Prod.fst : V × Disc F → V) := by
    refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun x => ?_
    refine ⟨univ ×ˢ {x.2}, (isOpen_univ.prod (isOpen_discrete _)).mem_nhds ⟨mem_univ _, rfl⟩, ?_⟩
    let k : ↥(univ ×ˢ {x.2} : Set (V × Disc F)) ≃ₜ V :=
      { toFun := fun y => y.val.1
        invFun := fun y => ⟨(y, x.2), mem_univ _, rfl⟩
        left_inv := fun y => Subtype.ext (Prod.ext rfl y.property.2.symm)
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact k.isOpenEmbedding
  have hσ1 : A.p ∘ σ = i ∘ Prod.fst := funext fun x => Subtype.ext (h1 x.1 x.2)
  have hσ2 : IsLocalHomeomorph σ := by
    refine IsLocalHomeomorph.of_comp ?_ A.covering.isLocalHomeomorph hσ
    rw [hσ1]
    exact hi.isLocalHomeomorph.comp hf
  have hσ3 : Function.Injective σ := fun x y h => by
    have h3 : x.1 = y.1 := Subtype.ext ((h1 x.1 x.2).symm.trans
      ((congrArg A.proj h).trans (h1 y.1 y.2)))
    obtain ⟨e, -, he⟩ := h2 x.1 (σ x) (h1 _ _)
    refine Prod.ext h3 ((he _ rfl).trans (he _ ?_).symm)
    rw [h3]
    exact h.symm
  have hσ4 : IsOpenEmbedding σ := hσ2.isOpenEmbedding_of_injective hσ3
  let H := hσ4.isEmbedding.toHomeomorph
  have hr : ∀ z, A.proj z ∈ V → z ∈ range σ := fun z hz => by
    obtain ⟨e, he, -⟩ := h2 ⟨_, hz⟩ z rfl
    exact ⟨_, he⟩
  let f : RevRep (constCov 𝒮 F) A :=
    { W := V
      W_mem := hV
      toFun := fun y => σ (⟨y.val.1, y.property⟩, y.val.2)
      continuous_toFun := hσ.comp <| (Continuous.subtype_mk ((continuous_fst_constCov 𝒮 F).comp
        continuous_subtypeVal) _).prodMk ((continuous_snd_constCov 𝒮 F).comp continuous_subtypeVal)
      proj_toFun := fun y => h1 _ _ }
  let g : RevRep A (constCov 𝒮 F) :=
    { W := V
      W_mem := hV
      toFun := fun z => (A.proj z, (H.symm ⟨z, hr z z.property⟩).2)
      continuous_toFun := Continuous.prodMk (X := 𝒮) (Y := Disc F)
        (A.continuous_proj.comp continuous_subtypeVal) <|
          continuous_snd.comp <| H.symm.continuous.comp <|
            Continuous.subtype_mk continuous_subtypeVal _
      proj_toFun := fun _ => rfl }
  have hH : ∀ z hz, σ (H.symm ⟨z, hz⟩) = z := fun z hz =>
    congrArg Subtype.val (H.apply_symm_apply ⟨z, hz⟩)
  refine ⟨⟨f.hom, g.hom, ?_, ?_⟩⟩
  · refine (RevRep.hom_eq_iff (f := f.comp g) (g := RevRep.id _)).2 ⟨V, hV, fun y hy => ?_⟩
    refine ⟨⟨hy, hy⟩, mem_univ _, Prod.ext (f.proj_toFun ⟨y, hy⟩) ?_⟩
    have h3 := hσ3 (hH (σ (⟨y.1, hy⟩, y.2)) ⟨_, rfl⟩)
    exact congrArg (fun k : V × Disc F => k.2) h3
  · refine (RevRep.hom_eq_iff (f := g.comp f) (g := RevRep.id _)).2 ⟨V, hV, fun z hz => ?_⟩
    refine ⟨⟨hz, hz⟩, mem_univ _, ?_⟩
    have h3 : (H.symm ⟨z, hr z hz⟩).1 = ⟨A.proj z, hz⟩ := Subtype.ext <|
      (h1 _ _).symm.trans (congrArg A.proj (hH z (hr z hz)))
    refine Eq.trans ?_ (hH z (hr z hz))
    exact congrArg σ (Prod.ext h3.symm rfl)

/-- The condition 2°) of page 242: every `U` in `Φ` contains an element `V` of `Φ` such that the
homomorphisms `π₁(V, x) → π₁(U, x)` are trivial. -/
@[montpellier "140-4, 242"]
def KillsLoops (𝒮 : SpaceGerm.{u}) : Prop := ∀ U ∈ 𝒮.filter, ∃ V ∈ 𝒮.filter, ∃ h : V ⊆ U, ∀ x : V,
  (FundamentalGroup.map ⟨inclusion h, continuous_inclusion h⟩ x).range = ⊥

/-- The points of a germ which satisfies 1°) are joined in the open sets of `Φ`. -/
lemma exists_joined [LocallyPathConnectedSpace 𝒮] {U : Set 𝒮} (hU : IsOpen U) {x y : 𝒮}
    (hx : x ∈ U) (hy : y ∈ U) (h : connectedComponentIn U x = connectedComponentIn U y) :
    Joined (⟨x, hx⟩ : U) ⟨y, hy⟩ := by
  have : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  change (⟨y, hy⟩ : U) ∈ pathComponent ⟨x, hx⟩
  rw [pathComponent_eq_connectedComponent]
  have h1 : y ∈ connectedComponentIn U x := h ▸ mem_connectedComponentIn hy
  rw [connectedComponentIn_eq_image hx] at h1
  obtain ⟨z, hz, rfl⟩ := h1
  exact hz

/-- Page 242, 2°), sufficiency. -/
theorem essSurj_of [LocallyPathConnectedSpace 𝒮] (hΦ : ∀ U ∈ 𝒮.filter, interior U ∈ 𝒮.filter)
    (h0 : ZeroConnected 𝒮) (h : KillsLoops 𝒮) : (const 𝒮).EssSurj := by
  refine ⟨fun A => ?_⟩
  have h0 := (zeroConnected_iff hΦ).1 h0
  let U := interior A.base
  obtain ⟨V₁, hV₁, h₁, -, h₂⟩ := h0 U (hΦ _ A.base_mem)
  obtain ⟨V₂, hV₂, h₃, h₄⟩ := h U (hΦ _ A.base_mem)
  let V := interior (V₁ ∩ V₂)
  have hV : V ∈ 𝒮.filter := hΦ _ (inter_mem hV₁ hV₂)
  have hV1 : V ⊆ V₁ := fun x hx => (interior_subset hx).1
  have hV2 : V ⊆ V₂ := fun x hx => (interior_subset hx).2
  obtain ⟨x₀, hx₀⟩ : V.Nonempty := by
    obtain ⟨W, -, hW, hW', -⟩ := h0 V hV
    exact hW'.mono hW
  have : LocallyPathConnectedSpace V := isOpen_interior.locallyPathConnectedSpace
  have hVA : V ⊆ A.base := (hV1.trans h₁).trans interior_subset
  let j : C(U, A.base) := ⟨inclusion interior_subset, continuous_inclusion _⟩
  let ι : C(V, A.base) := ⟨inclusion hVA, continuous_inclusion _⟩
  obtain ⟨σ, hσ, h5, h6⟩ := exists_section A.covering ι (fun x γ => by
      have h7 := (range_map_eq_bot_iff _ _).1 (h₄ ⟨x, hV2 x.property⟩)
        (γ.map (continuous_inclusion hV2))
      exact h7.map j) ⟨x₀, hx₀⟩ fun y => by
      have h7 := exists_joined isOpen_interior (h₁ (hV1 hx₀)) (h₁ (hV1 y.property))
        (h₂ _ (hV1 hx₀) _ (hV1 y.property))
      exact ⟨h7.somePath.map j.continuous⟩
  obtain ⟨i⟩ := nonempty_iso_const A hV isOpen_interior hVA σ hσ
    (fun y e => congrArg Subtype.val (h5 y e)) fun y z hz => h6 y z (Subtype.ext hz)
  exact ⟨_, ⟨i⟩⟩

/-- Page 242: 1°) and 2°) are sufficient for a germ to be `1`-connected. -/
@[montpellier "140-4, 242"]
theorem oneConnected_of [LocallyPathConnectedSpace 𝒮]
    (hΦ : ∀ U ∈ 𝒮.filter, interior U ∈ 𝒮.filter) (h0 : ZeroConnected 𝒮) (h : KillsLoops 𝒮) :
    OneConnected 𝒮 := by
  have h1 := h0.1
  have h2 := h0.2
  have h3 := essSurj_of hΦ h0 h
  exact {}

/-- Page 242, 2°), necessity. -/
theorem killsLoops_of [LocallyPathConnectedSpace 𝒮]
    (hΦ : ∀ U ∈ 𝒮.filter, interior U ∈ 𝒮.filter)
    (hs : ∀ U ∈ 𝒮.filter, IsOpen U → TauCeti.SemilocallySimplyConnectedSpace U)
    (h0 : ZeroConnected 𝒮) (h : (const 𝒮).EssSurj) : KillsLoops 𝒮 := by
  intro U hU
  let U' := interior U
  have hU' : U' ∈ 𝒮.filter := hΦ U hU
  have : LocallyPathConnectedSpace U' := isOpen_interior.locallyPathConnectedSpace
  have := hs U' hU' isOpen_interior
  obtain ⟨V₁, hV₁, h₁, ⟨x₀, hx₀⟩, h₂⟩ := (zeroConnected_iff hΦ).1 h0 U' hU'
  let b : U' := ⟨x₀, h₁ hx₀⟩
  let A : Cov 𝒮 :=
    { base := U'
      base_mem := hU'
      E := TauCeti.UniversalCover b
      p := TauCeti.UniversalCover.proj
      covering := TauCeti.UniversalCover.isCoveringMap b }
  obtain ⟨F, ⟨i⟩⟩ := h.mem_essImage A
  obtain ⟨f, hf⟩ : ∃ f : RevRep (constCov 𝒮 F) A, f.hom = i.hom := exists_revRep _
  obtain ⟨g, hg⟩ : ∃ g : RevRep A (constCov 𝒮 F), g.hom = i.inv := exists_revRep _
  refine ⟨V₁ ∩ f.W ∩ g.W, inter_mem (inter_mem hV₁ f.W_mem) g.W_mem,
    fun x hx => interior_subset (h₁ hx.1.1), fun x => (range_map_eq_bot_iff _ _).2 fun γ => ?_⟩
  have hx : x.val ∈ U' := h₁ x.property.1.1
  obtain ⟨δ⟩ := exists_joined isOpen_interior (h₁ hx₀) hx (h₂ _ hx₀ _ x.property.1.1)
  obtain ⟨z, hz⟩ : ∃ z : A.E, A.proj z = x :=
    ⟨(⟨_, .mk δ⟩ : TauCeti.UniversalCover b), rfl⟩
  let e : Disc F := (g.toFun ⟨z, by rw [mem_preimage, hz]; exact x.property.2⟩).2
  let l : ↥(V₁ ∩ f.W ∩ g.W) → A.E := fun y => f.toFun ⟨(y.val, e), y.property.1.2⟩
  have hl : Continuous l := f.continuous_toFun.comp <| Continuous.subtype_mk
    (Continuous.prodMk (X := 𝒮) (Y := Disc F) continuous_subtypeVal continuous_const) _
  have hl' : ∀ y, A.proj (l y) = y := fun y => f.proj_toFun ⟨(y.val, e), y.property.1.2⟩
  have h3 : (γ.map hl).Homotopic (Path.refl _) := SimplyConnectedSpace.paths_homotopic _ _
  let q : C(A.E, U) := ⟨fun z => ⟨A.proj z, interior_subset (A.p z).property⟩,
    Continuous.subtype_mk A.continuous_proj _⟩
  have h4 := h3.map q
  have h5 : ∀ y, q (l y) = ⟨y.val, interior_subset (h₁ y.property.1.1)⟩ := fun y =>
    Subtype.ext (hl' y)
  obtain ⟨K⟩ := h4
  exact ⟨ContinuousMap.HomotopyRel.cast K (ContinuousMap.ext fun t => h5 (γ t))
    (ContinuousMap.ext fun _ => h5 x)⟩

/-- Page 242, 2°): for a germ `(S, Φ)` which satisfies 1°), the functor (48) is essentially
surjective if and only if every `U` in `Φ` contains an element `V` of `Φ` such that the
homomorphisms from the fundamental groups of the components of `V` to those of `U` are trivial. The
page does not state the hypotheses on `S` and `Φ`. -/
@[montpellier "140-4, 242"]
theorem essSurj_iff [LocallyPathConnectedSpace 𝒮]
    (hΦ : ∀ U ∈ 𝒮.filter, interior U ∈ 𝒮.filter)
    (hs : ∀ U ∈ 𝒮.filter, IsOpen U → TauCeti.SemilocallySimplyConnectedSpace U)
    (h0 : ZeroConnected 𝒮) : (const 𝒮).EssSurj ↔ KillsLoops 𝒮 :=
  ⟨killsLoops_of hΦ hs h0, essSurj_of hΦ h0⟩

/-- Page 242: a germ is `1`-connected if and only if it satisfies 1°) and 2°), with the same
hypotheses. -/
@[montpellier "140-4, 242"]
theorem oneConnected_iff [LocallyPathConnectedSpace 𝒮]
    (hΦ : ∀ U ∈ 𝒮.filter, interior U ∈ 𝒮.filter)
    (hs : ∀ U ∈ 𝒮.filter, IsOpen U → TauCeti.SemilocallySimplyConnectedSpace U) :
    OneConnected 𝒮 ↔ (∀ U ∈ 𝒮.filter, ∃ V ∈ 𝒮.filter, V ⊆ U ∧ V.Nonempty ∧
      ∀ x ∈ V, ∀ y ∈ V, connectedComponentIn U x = connectedComponentIn U y) ∧ KillsLoops 𝒮 := by
  rw [← zeroConnected_iff hΦ]
  constructor
  · intro h
    have h1 : (const 𝒮).IsEquivalence := h
    have h0 : ZeroConnected 𝒮 := ⟨inferInstance, inferInstance⟩
    exact ⟨h0, killsLoops_of hΦ hs h0 inferInstance⟩
  · exact fun h => oneConnected_of hΦ h.1 h.2

end Cov

end Grothendieck.Folder140_4Germs
