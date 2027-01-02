/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Grothendieck.Topology.Folder140_4GermSurface
public import Mathlib.Analysis.Convex.Contractible
import Grothendieck.Attr

/-!
# Folder 140-4, pages 251 to 253: the groupoid of the germs of arcs

Page 251 calls `[I]` the residual germ of `[0, 1]` at `0`. A germ of arc which starts at a point `x`
of a space `X` is a morphism `γ : [I] → D_x*`, where `D_x*` is the residual germ of `X` at `x`.
Since `[I]` is `1`-connected, `γ` defines a fibre functor on the coverings of `D_x*`, and a
universal covering `D~_γ` with a lift of `γ`, unique up to a unique isomorphism. The germs of arcs
are the objects of a groupoid, where an arrow `γ → γ'` is an isomorphism of `D~_γ` with `D~_γ'`.

## Main results

* `oneConnected_arcGerm`: `[I]` is `1`-connected;
* `ArcMap`, `ArcMap.exists_germ`, `ArcMap.germ_eq_iff`: (67) and (68): the germs of arcs are given
  by the continuous maps `φ : [0, ε] → X` with `φ(0) = x` and `φ(t) ≠ x` for `t > 0`, up to equality
  near `0`;
* `Marked`, `Marked.existsUnique`: (70), page 252: the universal coverings of `𝒮` with a lift of a
  `1`-connected germ `T` over `𝒮`; between two of them there is a unique isomorphism;
* `tilde`: the functor from a category of `1`-connected germs over `𝒮` to the groupoid of the
  universal coverings, (89), page 258;
* `Comm`, `comm_isEquivalence`: (74) and (75), page 253, for a point of a topological surface.

The fibre functor (69) is `Cov.fibre` for the germ `[I]` over `D_x*`; that it is an equivalence with
the sets with an action of its group is `Cov.surface_galoisian`. The isomorphism (71) is
`Cov.fibrePrecomp`.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, folder 140-4 (*La Longue Marche à travers la théorie de Galois*), pp. 251–253,
  258, facsimile; `docs/review/folder-140-inventory.md`
-/

@[expose] public noncomputable section

namespace Grothendieck.Folder140_4Germs

open CategoryTheory Topology Filter Set
open scoped unitInterval

universe v w u

/-! ## A criterion for `1`-connected germs -/

/-- A germ is `1`-connected if its filter has a basis of contractible open sets. -/
theorem oneConnected_of_basis {𝒮 : SpaceGerm.{u}} [LocallyPathConnectedSpace 𝒮]
    (h : ∀ U ∈ 𝒮.filter, ∃ V ∈ 𝒮.filter, V ⊆ U ∧ IsOpen V ∧ ContractibleSpace V) :
    Cov.OneConnected 𝒮 := by
  refine Cov.oneConnected_of (fun U hU => ?_) (Cov.zeroConnected_of fun U hU => ?_) fun U hU => ?_
  · obtain ⟨V, hV, hVU, hV', -⟩ := h U hU
    exact mem_of_superset hV (interior_maximal hVU hV')
  · obtain ⟨V, hV, hVU, -, hc⟩ := h U hU
    have h1 : IsPreconnected V := isPreconnected_iff_preconnectedSpace.2 inferInstance
    exact ⟨V, hV, hVU, nonempty_coe_sort.1 inferInstance, fun x hx y hy =>
      connectedComponentIn_eq (h1.subset_connectedComponentIn hx hVU hy)⟩
  · obtain ⟨V, hV, hVU, -, hc⟩ := h U hU
    refine ⟨V, hV, hVU, fun x => (range_map_eq_bot_iff _ _).2 fun γ => ?_⟩
    have h1 : γ.Homotopic (Path.refl x) := SimplyConnectedSpace.paths_homotopic _ _
    exact h1.map ⟨inclusion hVU, continuous_inclusion hVU⟩

/-! ## The germ `[I]` -/

/-- The germ `[I]` of page 251: the residual germ of `[0, 1]` at `0`. -/
@[montpellier "140-4, 251"]
abbrev arcGerm : SpaceGerm.{0} := SpaceGerm.residual I {0}

lemma mem_arcGerm (U : Set ↥({0}ᶜ : Set I)) : U ∈ arcGerm.filter ↔
    ∃ δ > 0, ∀ t : ↥({0}ᶜ : Set I), (t.val.val : ℝ) < δ → t ∈ U := by
  change U ∈ comap Subtype.val (𝓝ˢ {0}) ↔ _
  rw [nhdsSet_singleton, nhds_subtype, comap_comap]
  constructor
  · rintro ⟨V, hV, hU⟩
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1 hV
    refine ⟨δ, hδ, fun t ht => hU (h ?_)⟩
    rw [Metric.mem_ball, Real.dist_eq]
    change |t.val.val - 0| < δ
    rwa [sub_zero, abs_of_nonneg t.val.property.1]
  · rintro ⟨δ, hδ, h⟩
    exact ⟨Iio δ, Iio_mem_nhds hδ, fun t ht => h t ht⟩

lemma arc_pos (t : ↥({0}ᶜ : Set I)) : 0 < t.val.val :=
  lt_of_le_of_ne t.val.property.1 fun h => t.property (Subtype.ext h.symm)

/-- The line, with the filter of the neighbourhoods of `-∞`. -/
abbrev botGerm : SpaceGerm.{0} := ⟨ℝ, atBot⟩

lemma oneConnected_botGerm : Cov.OneConnected botGerm := by
  have : LocallyPathConnectedSpace botGerm := inferInstanceAs (LocallyPathConnectedSpace ℝ)
  refine oneConnected_of_basis fun U hU => ?_
  obtain ⟨a, ha⟩ := mem_atBot_sets.1 hU
  exact ⟨Iio a, Iio_mem_atBot a, fun t ht => ha t (le_of_lt ht), isOpen_Iio,
    (show Convex ℝ (Iio a) from convex_Iio a).contractibleSpace ⟨a - 1, by simp⟩⟩

/-- The logarithm. -/
def arcLog : SpaceGerm.Rep arcGerm botGerm :=
  SpaceGerm.Rep.ofMap (𝒮 := arcGerm) (𝒯 := botGerm) (fun t => Real.log t.val.val)
    (Continuous.log (continuous_subtypeVal.comp continuous_subtypeVal)
      fun t => (arc_pos t).ne') <| by
      refine tendsto_atBot.2 fun b => (mem_arcGerm _).2 ⟨Real.exp b, Real.exp_pos b, fun t ht => ?_⟩
      exact ((Real.log_lt_iff_lt_exp (arc_pos t)).2 ht).le

/-- The exponential. -/
def arcExp : SpaceGerm.Rep botGerm arcGerm where
  dom := Iio 0
  toFun s := ⟨⟨Real.exp s.val, (Real.exp_pos _).le, Real.exp_le_one_iff.2 (le_of_lt s.property)⟩,
    fun h => (Real.exp_pos s.val).ne' (congrArg Subtype.val h)⟩
  continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
    (Real.continuous_exp.comp continuous_subtypeVal) _) _
  preimage_mem V hV := by
    obtain ⟨δ, hδ, h⟩ := (mem_arcGerm V).1 hV
    refine mem_of_superset (inter_mem (Iio_mem_atBot 0) (Iio_mem_atBot (Real.log δ))) ?_
    exact fun s hs => ⟨hs.1, h _ ((Real.lt_log_iff_exp_lt hδ).1 hs.2)⟩

/-- The germ `[I]` is isomorphic to the germ of the line at `-∞`. -/
def arcIso : arcGerm ≅ botGerm where
  hom := arcLog.hom
  inv := arcExp.hom
  hom_inv_id := (SpaceGerm.Rep.hom_eq_iff (f := arcLog.comp arcExp) (g := .id _)).2
    ⟨_, (arcLog.comp arcExp).dom_mem, fun t ht => ⟨ht, mem_univ _,
      Subtype.ext (Subtype.ext (Real.exp_log (arc_pos t)))⟩⟩
  inv_hom_id := (SpaceGerm.Rep.hom_eq_iff (f := arcExp.comp arcLog) (g := .id _)).2
    ⟨Iio 0, Iio_mem_atBot 0, fun s hs => ⟨⟨hs, mem_univ _⟩, mem_univ _, Real.log_exp s⟩⟩

/-- Page 251: the germ `[I]` is `1`-connected. -/
@[montpellier "140-4, 251"]
theorem oneConnected_arcGerm : Cov.OneConnected arcGerm :=
  Cov.oneConnected_of_iso arcIso oneConnected_botGerm

/-! ## The germs of arcs -/

/-- (66), page 251: the germs of arcs in `X` which start at `x`. -/
@[montpellier "140-4, 251"]
abbrev GermArc (X : Type) [TopologicalSpace X] (x : X) : Type :=
  arcGerm ⟶ SpaceGerm.residual X {x}

/-- (67) and (68), page 251: a continuous map `φ : [0, ε] → X` with `φ(0) = x` and `φ(t) ≠ x` for
`0 < t ≤ ε`. The map is defined on the line; its values outside `[0, ε]` play no role. -/
@[montpellier "140-4, 251"]
structure ArcMap (X : Type) [TopologicalSpace X] (x : X) where
  /-- The end of the interval. -/
  ε : ℝ
  ε_pos : 0 < ε
  /-- The map. -/
  φ : ℝ → X
  continuousOn : ContinuousOn φ (Icc 0 ε)
  map_zero : φ 0 = x
  map_ne : ∀ t ∈ Ioc 0 ε, φ t ≠ x

namespace ArcMap

variable {X : Type} [TopologicalSpace X] {x : X}

/-- The morphism of germs defined by a map `φ`. -/
def rep (c : ArcMap X x) : SpaceGerm.Rep arcGerm (SpaceGerm.residual X {x}) where
  dom := {t | t.val.val ≤ c.ε}
  toFun t := ⟨c.φ t.val.val.val, c.map_ne _ ⟨arc_pos t.val, t.property⟩⟩
  continuous_toFun := Continuous.subtype_mk (c.continuousOn.comp_continuous
    (continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_subtypeVal))
    fun t => ⟨(arc_pos t.val).le, t.property⟩) _
  preimage_mem := by
    rintro V ⟨U, hU, hV⟩
    rw [nhdsSet_singleton, ← c.map_zero] at hU
    have h1 := (c.continuousOn 0 ⟨le_rfl, c.ε_pos.le⟩) hU
    obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.1 h1
    refine (mem_arcGerm _).2 ⟨min δ c.ε, lt_min hδ c.ε_pos, fun t ht => ?_⟩
    have h2 : t.val.val ≤ c.ε := (ht.trans_le (min_le_right _ _)).le
    refine ⟨h2, hV (h ⟨?_, (arc_pos t).le, h2⟩)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (arc_pos t)]
    exact ht.trans_le (min_le_left _ _)

/-- The germ of arc defined by a map `φ`. -/
def germ (c : ArcMap X x) : GermArc X x := c.rep.hom

/-- (68), page 251: two maps define the same germ of arc if and only if they agree near `0`. -/
@[montpellier "140-4, 251"]
theorem germ_eq_iff (c c' : ArcMap X x) :
    c.germ = c'.germ ↔ ∃ δ > 0, ∀ t ∈ Icc 0 δ, c.φ t = c'.φ t := by
  constructor
  · intro h
    obtain ⟨W, hW, h⟩ := SpaceGerm.Rep.hom_eq_iff.1 h
    obtain ⟨δ, hδ, h1⟩ := (mem_arcGerm W).1 hW
    refine ⟨min (δ / 2) 1, lt_min (half_pos hδ) one_pos, fun t ht => ?_⟩
    rcases ht.1.eq_or_lt with h2 | h2
    · rw [← h2, c.map_zero, c'.map_zero]
    · have h3 : t < δ := (ht.2.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
      obtain ⟨_, _, e⟩ := h ⟨⟨t, ht.1, ht.2.trans (min_le_right _ _)⟩,
        fun h => h2.ne' (congrArg Subtype.val h)⟩ (h1 _ h3)
      exact congrArg Subtype.val e
  · rintro ⟨δ, hδ, h⟩
    refine SpaceGerm.Rep.hom_eq_iff.2 ⟨_, (mem_arcGerm {t | t.val.val < min δ (min c.ε c'.ε)}).2
      ⟨_, lt_min hδ (lt_min c.ε_pos c'.ε_pos), fun t ht => ht⟩, fun t ht => ?_⟩
    obtain ⟨h1, h2⟩ := lt_min_iff.1 (show t.val.val < min δ (min c.ε c'.ε) from ht)
    obtain ⟨h2, h3⟩ := lt_min_iff.1 h2
    exact ⟨h2.le, h3.le, Subtype.ext (h _ ⟨(arc_pos t).le, h1.le⟩)⟩

/-- (67), page 251: every germ of arc is defined by a map `φ`. -/
@[montpellier "140-4, 251"]
theorem exists_germ (γ : GermArc X x) : ∃ c : ArcMap X x, c.germ = γ := by
  classical
  obtain ⟨r, rfl⟩ := SpaceGerm.exists_rep γ
  obtain ⟨δ, hδ, h⟩ := (mem_arcGerm _).1 r.dom_mem
  let ε := min (δ / 2) 1
  have hε : 0 < ε := lt_min (half_pos hδ) one_pos
  have h0 : ∀ s : ℝ, ∀ hs : 0 < s ∧ s ≤ ε, (⟨⟨s, hs.1.le, hs.2.trans (min_le_right _ _)⟩,
      fun h => hs.1.ne' (congrArg Subtype.val h)⟩ : ↥({0}ᶜ : Set I)) ∈ r.dom := fun s hs =>
    h _ ((hs.2.trans (min_le_left _ _)).trans_lt (half_lt_self hδ))
  let φ : ℝ → X := fun s => if hs : 0 < s ∧ s ≤ ε then (r.toFun ⟨_, h0 s hs⟩).val else x
  have h1 : ContinuousOn φ (Ioc 0 ε) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h2 : (Ioc 0 ε).domRestrict φ = fun s => (r.toFun ⟨_, h0 s.val s.property⟩).val :=
      funext fun s => dite_eq_left s.property
    rw [h2]
    exact continuous_subtypeVal.comp (r.continuous_toFun.comp (Continuous.subtype_mk
      (Continuous.subtype_mk (Continuous.subtype_mk continuous_subtypeVal _) _) _))
  have h2 : φ 0 = x := dite_eq_right fun h => lt_irrefl _ h.1
  refine ⟨⟨ε, hε, φ, fun s hs => ?_, h2, fun s hs => ?_⟩, ?_⟩
  · rcases hs.1.eq_or_lt with rfl | h3
    · intro U hU
      rw [h2] at hU
      have h4 : Subtype.val ⁻¹' U ∈ (SpaceGerm.residual X {x}).filter :=
        preimage_mem_comap (by rwa [nhdsSet_singleton])
      obtain ⟨δ', hδ', h5⟩ := (mem_arcGerm _).1 (r.preimage_mem _ h4)
      refine Metric.mem_nhdsWithin_iff.2 ⟨δ', hδ', fun s hs' => ?_⟩
      rw [mem_preimage]
      by_cases h6 : 0 < s ∧ s ≤ ε
      · have h7 : φ s = (r.toFun ⟨_, h0 s h6⟩).val := dite_eq_left h6
        have h8 : s < δ' := by
          have := hs'.1
          rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos h6.1] at this
        rw [h7]
        exact (h5 ⟨⟨s, h6.1.le, h6.2.trans (min_le_right _ _)⟩,
          fun h => h6.1.ne' (congrArg Subtype.val h)⟩ h8).choose_spec
      · have h7 : φ s = x := dite_eq_right h6
        rw [h7]
        exact mem_of_mem_nhds hU
    · refine (h1 s ⟨h3, hs.2⟩).mono_of_mem_nhdsWithin ?_
      refine mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds h3)) ?_
      exact fun t ht => ⟨ht.2, ht.1.2⟩
  · have h7 : φ s = (r.toFun ⟨_, h0 s hs⟩).val := dite_eq_left hs
    rw [h7]
    exact (r.toFun _).property
  · refine SpaceGerm.Rep.hom_eq_iff.2 ⟨_, (mem_arcGerm {t | t.val.val < ε}).2
      ⟨_, hε, fun t ht => ht⟩, fun t ht => ?_⟩
    have ht' : 0 < t.val.val ∧ t.val.val ≤ ε := ⟨arc_pos t, le_of_lt ht⟩
    exact ⟨ht'.2, h0 _ ht', Subtype.ext (dite_eq_left ht')⟩

end ArcMap

/-! ## The universal covering defined by a `1`-connected germ -/

namespace Cov

variable {𝒮 : SpaceGerm.{u}}

/-- (70), page 252: a universal covering of `𝒮` with a lift of the germ `T` over `𝒮`. -/
@[montpellier "140-4, 252"]
structure Marked (T : Over 𝒮) where
  /-- The universal covering. -/
  cov : RevUniv 𝒮
  /-- The lift. -/
  lift : T ⟶ toOver.obj cov.obj

/-- If `𝒮` has a universal covering, every `1`-connected germ over `𝒮` lifts to it. -/
lemma Marked.nonempty (h : ∃ X : Cov 𝒮, IsUniversal X) {T : Over 𝒮} (hT : OneConnected T.left) :
    Nonempty (Marked T) := by
  obtain ⟨X, hX⟩ := h
  exact (hX.exists_lift hT).map fun j => ⟨⟨X, hX⟩, j⟩

/-- Pages 252 and 258: a morphism `T → T'` of `1`-connected germs over `𝒮` defines a unique morphism
between the universal coverings with lifts of `T` and `T'`. -/
@[montpellier "140-4, 252", montpellier "140-4, 258"]
theorem Marked.existsUnique {T T' : Over 𝒮} (hT : OneConnected T.left) (m : T ⟶ T')
    (D : Marked T) (D' : Marked T') :
    ∃! r : D.cov ⟶ D'.cov, D.lift ≫ toOver.map r.hom = m ≫ D'.lift := by
  obtain ⟨f, hf⟩ := (homFibre D.cov.property hT D.lift D'.cov.obj).surjective (m ≫ D'.lift)
  refine ⟨ObjectProperty.homMk f, hf, fun r hr => ?_⟩
  ext1
  exact (homFibre D.cov.property hT D.lift D'.cov.obj).injective (Eq.trans hr hf.symm)

/-- The morphism of `Marked.existsUnique`. -/
def Marked.map {T T' : Over 𝒮} (hT : OneConnected T.left) (m : T ⟶ T')
    (D : Marked T) (D' : Marked T') : D.cov ⟶ D'.cov := (existsUnique hT m D D').choose

lemma Marked.lift_map {T T' : Over 𝒮} (hT : OneConnected T.left) (m : T ⟶ T')
    (D : Marked T) (D' : Marked T') :
    D.lift ≫ toOver.map (map hT m D D').hom = m ≫ D'.lift :=
  (existsUnique hT m D D').choose_spec.1

lemma Marked.eq_map {T T' : Over 𝒮} (hT : OneConnected T.left) (m : T ⟶ T')
    (D : Marked T) (D' : Marked T') (r : D.cov ⟶ D'.cov)
    (hr : D.lift ≫ toOver.map r.hom = m ≫ D'.lift) : r = map hT m D D' :=
  (existsUnique hT m D D').choose_spec.2 r hr

section Tilde

variable {J : Type w} [Category.{v} J] (S : J ⥤ Over 𝒮) (hS : ∀ i, OneConnected (S.obj i).left)
  (D : ∀ i, Marked (S.obj i))

/-- (89), page 258: the functor from a category of `1`-connected germs over `𝒮` to the groupoid of
the universal coverings of `𝒮`. -/
@[montpellier "140-4, 258"]
def tilde : J ⥤ RevUniv 𝒮 where
  obj i := (D i).cov
  map {i k} f := Marked.map (hS i) (S.map f) (D i) (D k)
  map_id i := (Marked.eq_map _ _ _ _ _ <| by
    rw [S.map_id, Category.id_comp]
    exact (congrArg (fun k => (D i).lift ≫ k) (toOver.map_id _)).trans (Category.comp_id _)).symm
  map_comp {i k l} f g := (Marked.eq_map _ _ _ _ _ <| by
    refine (congrArg (fun q => (D i).lift ≫ q) (toOver.map_comp _ _)).trans ?_
    rw [← Category.assoc, Marked.lift_map, Category.assoc, Marked.lift_map, S.map_comp,
      Category.assoc]).symm

lemma lift_tilde {i k : J} (f : i ⟶ k) :
    (D i).lift ≫ toOver.map ((tilde S hS D).map f).hom = S.map f ≫ (D k).lift :=
  Marked.lift_map (hS i) _ _ _

/-- The functor `tilde` is unique up to isomorphism: a functor `F` with compatible lifts is
isomorphic to it. -/
def tildeIso (F : J ⥤ RevUniv 𝒮) (j : ∀ i, S.obj i ⟶ toOver.obj (F.obj i).obj)
    (hj : ∀ {i k} (f : i ⟶ k), j i ≫ toOver.map (F.map f).hom = S.map f ≫ j k) :
    tilde S hS D ≅ F :=
  NatIso.ofComponents (fun i => (Groupoid.isoEquivHom _ _).symm
    (Marked.map (hS i) (𝟙 _) (D i) ⟨F.obj i, j i⟩)) fun {i k} f => by
      have h1 := Marked.lift_map (hS i) (𝟙 _) (D i) ⟨F.obj i, j i⟩
      have h2 := Marked.lift_map (hS k) (𝟙 _) (D k) ⟨F.obj k, j k⟩
      rw [Category.id_comp] at h1 h2
      refine (Marked.eq_map (hS i) (S.map f) (D i) ⟨F.obj k, j k⟩ _ ?_).trans
        (Marked.eq_map (hS i) (S.map f) (D i) ⟨F.obj k, j k⟩ _ ?_).symm
      · refine (congrArg (fun q => (D i).lift ≫ q) (toOver.map_comp _ _)).trans ?_
        refine (Category.assoc _ _ _).symm.trans ?_
        refine (congrArg (fun q => q ≫ _) (lift_tilde S hS D f)).trans ?_
        exact (Category.assoc _ _ _).trans (congrArg (fun q => S.map f ≫ q) h2)
      · refine (congrArg (fun q => (D i).lift ≫ q) (toOver.map_comp _ _)).trans ?_
        refine (Category.assoc _ _ _).symm.trans ?_
        exact (congrArg (fun q => q ≫ _) h1).trans (hj f)

end Tilde

/-! ## The groupoid of the germs of arcs of a surface -/

section Surface

variable (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] (x : X)

/-- The germ `[I]` over `D_x*` defined by a germ of arc. -/
abbrev arcOver (γ : GermArc X x) : Over (SpaceGerm.residual X {x}) := Over.mk γ

/-- The universal covering `D~_γ` of `D_x*` with a lift of the germ of arc `γ`, page 252. -/
@[montpellier "140-4, 252"]
def arcMarked (γ : GermArc X x) : Marked (arcOver X x γ) :=
  (Marked.nonempty (exists_isUniversal_surface X x) (T := arcOver X x γ)
    oneConnected_arcGerm).some

/-- (74), page 253: the groupoid of the germs of arcs which start at `x`. An arrow from `γ` to `γ'`
is an isomorphism, over `D_x*`, of the universal coverings `D~_γ` and `D~_γ'`. -/
@[montpellier "140-4, 253"]
abbrev Comm : Type := InducedCategory (RevUniv (SpaceGerm.residual X {x}))
  fun γ : GermArc X x => (arcMarked X x γ).cov

/-- A ray of `ℂ`, as a germ of arc. -/
def rayGerm : GermArc ℂ 0 :=
  ArcMap.germ ⟨1, one_pos, fun t => (t : ℂ), Complex.continuous_ofReal.continuousOn,
    Complex.ofReal_zero, fun _ ht h => ht.1.ne' (Complex.ofReal_eq_zero.1 h)⟩

/-- (75), page 253: the functor from the groupoid of the germs of arcs to that of the universal
coverings of `D_x*` is an equivalence. Here for a point of a topological surface. -/
@[montpellier "140-4, 253"]
theorem comm_isEquivalence : (inducedFunctor fun γ : GermArc X x =>
    (arcMarked X x γ).cov).IsEquivalence := by
  have : Nonempty (GermArc X x) := ⟨rayGerm ≫ (surfaceIso X x).inv⟩
  exact inducedFunctor_isEquivalence
    (fun D D' => (D.property.nonempty_hom D'.property).map ObjectProperty.homMk) _

end Surface

end Cov

end Grothendieck.Folder140_4Germs
