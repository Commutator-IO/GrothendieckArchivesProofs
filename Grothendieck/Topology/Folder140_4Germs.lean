/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.NhdsSet
public import Mathlib.Topology.Instances.Real.Lemmas
import Grothendieck.Attr

/-!
# Folder 140-4, pages 241 to 244: germs of spaces

A germ of spaces is a topological space `S` with a filter `Φ` on `S`; the improper filter is allowed
and gives the empty germ. A morphism `(S, Φ) → (S′, Φ′)` is a continuous map `f` from an element of
`Φ` to `S′` such that `f⁻¹(V) ∈ Φ` for `V ∈ Φ′`; two such maps are identified if they agree on an
element of `Φ`. This is the direct limit (46) of page 241.

## Main results

* `SpaceGerm` and its category structure, page 241;
* `ofSpace`, `ofSpace_fullyFaithful`: the topological spaces, with the filter `{S}`, form a full
  subcategory (page 243);
* `around`, `residual`: the germ and the residual germ of `X` around `Y` (page 244);
  `square`: the diagram (52); `residual_eq_bot_iff`: the second is empty if and only if `Y` is open;
* `exists_residual_iff`: a filter `Φ` on a space `S` is that of the residual germ at `ω` of a space
  `S ∪ {ω}` if and only if it has a basis of open sets. Page 244 says that every germ is a residual
  germ of a suitable space `S ∪ {ω}`; it does not state the condition;
* `not_nonempty_iso_residual`: the condition cannot be removed, even up to isomorphism: the germ
  `flag` is isomorphic to no residual germ. We have found this example on no page.

The coverings of germs are in `Folder140_4GermCoverings`.

The pages were located through the transcription of KokunoYumeto/grothendieck-longue-marche
(edition 18, AI-produced, checked by no person) and read on the Montpellier facsimile; page numbers
are ours (the archivists').

## References

* A. Grothendieck, folder 140-4 (*La Longue Marche à travers la théorie de Galois*), pp. 241–244,
  facsimile; `docs/review/folder-140-inventory.md`
-/

@[expose] public section

namespace Grothendieck.Folder140_4Germs

open CategoryTheory Topology Filter Set

universe u

/-- A germ of spaces, page 241: a topological space with a filter, which may be improper. -/
@[montpellier "140-4, 241"]
structure SpaceGerm : Type (u + 1) where
  /-- The space `S`. -/
  carrier : Type u
  [top : TopologicalSpace carrier]
  /-- The filter `Φ`. -/
  filter : Filter carrier

namespace SpaceGerm

instance : CoeSort SpaceGerm.{u} (Type u) := ⟨carrier⟩

instance (𝒮 : SpaceGerm.{u}) : TopologicalSpace 𝒮 := 𝒮.top

/-- A continuous map from a subset of `S` to `S′`, compatible with the filters. The condition for
`V = S′` says that the subset belongs to the filter. -/
structure Rep (𝒮 𝒯 : SpaceGerm.{u}) where
  /-- The subset on which the map is defined. -/
  dom : Set 𝒮
  /-- The map. -/
  toFun : dom → 𝒯
  continuous_toFun : Continuous toFun
  preimage_mem : ∀ V ∈ 𝒯.filter, {x | ∃ h : x ∈ dom, toFun ⟨x, h⟩ ∈ V} ∈ 𝒮.filter

variable {𝒮 𝒯 𝒰 𝒱 : SpaceGerm.{u}}

lemma Rep.dom_mem (f : Rep 𝒮 𝒯) : f.dom ∈ 𝒮.filter :=
  mem_of_superset (f.preimage_mem _ univ_mem) fun _ h => h.choose

/-- Two maps are identified if they agree on an element of `Φ`. -/
instance Rep.setoid (𝒮 𝒯 : SpaceGerm.{u}) : Setoid (Rep 𝒮 𝒯) where
  r f g := ∃ W ∈ 𝒮.filter, ∀ x ∈ W, ∃ (h : x ∈ f.dom) (h' : x ∈ g.dom),
    f.toFun ⟨x, h⟩ = g.toFun ⟨x, h'⟩
  iseqv :=
    { refl := fun f => ⟨_, f.dom_mem, fun _ h => ⟨h, h, rfl⟩⟩
      symm := fun ⟨W, hW, h⟩ => ⟨W, hW, fun x hx =>
        ⟨(h x hx).choose_spec.choose, (h x hx).choose, (h x hx).choose_spec.choose_spec.symm⟩⟩
      trans := fun ⟨W, hW, h⟩ ⟨W', hW', h'⟩ => ⟨W ∩ W', inter_mem hW hW', fun x hx => by
        obtain ⟨a, _, e⟩ := h x hx.1
        obtain ⟨_, b, e'⟩ := h' x hx.2
        exact ⟨a, b, e.trans e'⟩⟩ }

/-- The identity. -/
def Rep.id (𝒮 : SpaceGerm.{u}) : Rep 𝒮 𝒮 where
  dom := univ
  toFun x := x
  continuous_toFun := continuous_subtypeVal
  preimage_mem _ hV := mem_of_superset hV fun _ h => ⟨mem_univ _, h⟩

/-- The composite of two maps, defined on `f⁻¹(S′ⱼ)`. -/
def Rep.comp (f : Rep 𝒮 𝒯) (g : Rep 𝒯 𝒰) : Rep 𝒮 𝒰 where
  dom := {x | ∃ h : x ∈ f.dom, f.toFun ⟨x, h⟩ ∈ g.dom}
  toFun x := g.toFun ⟨f.toFun ⟨x, x.property.choose⟩, x.property.choose_spec⟩
  continuous_toFun := g.continuous_toFun.comp <| Continuous.subtype_mk
    (f.continuous_toFun.comp (Continuous.subtype_mk continuous_subtypeVal _)) _
  preimage_mem V hV := mem_of_superset (f.preimage_mem _ (g.preimage_mem V hV))
    fun _ ⟨h, h', h''⟩ => ⟨⟨h, h'⟩, h''⟩

/-- The germs of spaces form a category, with the morphisms (46) of page 241. -/
@[montpellier "140-4, 241"]
instance : Category SpaceGerm.{u} where
  Hom 𝒮 𝒯 := Quotient (Rep.setoid 𝒮 𝒯)
  id 𝒮 := ⟦Rep.id 𝒮⟧
  comp := Quotient.map₂ Rep.comp fun f f' ⟨W, hW, h⟩ g g' ⟨W', hW', h'⟩ =>
    ⟨_, inter_mem hW (f.preimage_mem _ hW'), fun x ⟨hx, h1, h2⟩ => by
      obtain ⟨a, b, e⟩ := h x hx
      obtain ⟨c, d, e'⟩ := h' _ h2
      refine ⟨⟨a, c⟩, ⟨b, e ▸ d⟩, e'.trans ?_⟩
      change g'.toFun ⟨_, d⟩ = g'.toFun ⟨_, _⟩
      congr 2⟩
  id_comp f := Quotient.inductionOn f fun f =>
    Quotient.sound ⟨_, f.dom_mem, fun _ h => ⟨⟨mem_univ _, h⟩, h, rfl⟩⟩
  comp_id f := Quotient.inductionOn f fun f =>
    Quotient.sound ⟨_, f.dom_mem, fun _ h => ⟨⟨h, mem_univ _⟩, h, rfl⟩⟩
  assoc f g h := Quotient.inductionOn₃ f g h fun f g h =>
    Quotient.sound ⟨_, ((f.comp g).comp h).dom_mem, fun _ ⟨⟨h1, h2⟩, h3⟩ =>
      ⟨⟨⟨h1, h2⟩, h3⟩, ⟨h1, h2, h3⟩, rfl⟩⟩

/-- The morphism of germs defined by a map. -/
def Rep.hom (f : Rep 𝒮 𝒯) : 𝒮 ⟶ 𝒯 := Quotient.mk _ f

lemma exists_rep (f : 𝒮 ⟶ 𝒯) : ∃ g : Rep 𝒮 𝒯, g.hom = f := Quotient.exists_rep f

lemma Rep.hom_eq_iff {f g : Rep 𝒮 𝒯} : f.hom = g.hom ↔ ∃ W ∈ 𝒮.filter, ∀ x ∈ W,
    ∃ (h : x ∈ f.dom) (h' : x ∈ g.dom), f.toFun ⟨x, h⟩ = g.toFun ⟨x, h'⟩ :=
  Quotient.eq (r := Rep.setoid 𝒮 𝒯)

lemma Rep.hom_comp (f : Rep 𝒮 𝒯) (g : Rep 𝒯 𝒰) : f.hom ≫ g.hom = (f.comp g).hom := rfl

lemma Rep.hom_id : (Rep.id 𝒮).hom = 𝟙 𝒮 := rfl

/-- A continuous map defined everywhere. -/
def Rep.ofMap (f : 𝒮 → 𝒯) (hf : Continuous f) (h : Tendsto f 𝒮.filter 𝒯.filter) : Rep 𝒮 𝒯 where
  dom := univ
  toFun x := f x
  continuous_toFun := hf.comp continuous_subtypeVal
  preimage_mem _ hV := mem_of_superset (h hV) fun _ h => ⟨mem_univ _, h⟩

lemma Rep.ofMap_comp {f : 𝒮 → 𝒯} {g : 𝒯 → 𝒰} (hf hg h h') :
    (ofMap f hf h).hom ≫ (ofMap g hg h').hom = (ofMap (g ∘ f) (hg.comp hf) (h'.comp h)).hom :=
  Rep.hom_eq_iff.2 ⟨univ, univ_mem, fun _ _ => ⟨⟨mem_univ _, mem_univ _⟩, mem_univ _, rfl⟩⟩

/-! ## The spaces -/

/-- The germ `(S, {S})` of a space `S`. -/
abbrev whole (X : Type u) [TopologicalSpace X] : SpaceGerm.{u} := ⟨X, ⊤⟩

/-- The morphism of germs defined by a continuous map of spaces. -/
abbrev wholeMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    Rep (whole X) (whole Y) := Rep.ofMap (𝒮 := whole X) (𝒯 := whole Y) f f.continuous tendsto_top

/-- Page 243: the functor from topological spaces to germs, by the filter `{S}`. -/
@[montpellier "140-4, 243"]
def ofSpace : TopCat.{u} ⥤ SpaceGerm.{u} where
  obj X := whole X
  map f := (wholeMap f.hom).hom
  map_comp f g := (Rep.ofMap_comp (𝒮 := whole _) (𝒯 := whole _) (𝒰 := whole _) f.hom.continuous
    g.hom.continuous tendsto_top tendsto_top).symm

/-- Page 243: the category of topological spaces is a full subcategory of that of germs. -/
@[montpellier "140-4, 243"]
theorem ofSpace_fullyFaithful : ofSpace.{u}.Full ∧ ofSpace.{u}.Faithful := by
  constructor
  · refine ⟨fun {X Y} f => ?_⟩
    obtain ⟨g, rfl⟩ : ∃ g : Rep (whole X) (whole Y), g.hom = f := exists_rep (𝒮 := whole X) f
    have h1 : g.dom = univ := mem_top.1 g.dom_mem
    have h : ∀ x : X, x ∈ g.dom := fun x => h1 ▸ mem_univ x
    refine ⟨TopCat.ofHom ⟨fun x => g.toFun ⟨x, h x⟩,
      g.continuous_toFun.comp (Continuous.subtype_mk continuous_id h)⟩, ?_⟩
    exact (Rep.hom_eq_iff (𝒮 := whole X) (𝒯 := whole Y)).2
      ⟨univ, univ_mem, fun x _ => ⟨mem_univ _, h x, rfl⟩⟩
  · refine ⟨fun {X Y} f g h => ?_⟩
    obtain ⟨W, hW, h⟩ := (Rep.hom_eq_iff (f := wholeMap f.hom) (g := wholeMap g.hom)).1 h
    have hW' : W = univ := mem_top.1 hW
    ext x
    exact (h x (hW' ▸ mem_univ x)).choose_spec.choose_spec

/-! ## The germ and the residual germ of `X` around `Y` -/

variable (X : Type u) [TopologicalSpace X] (Y : Set X)

/-- The germ of `X` around `Y`, page 244: `X` with the filter of the neighbourhoods of `Y`. -/
@[montpellier "140-4, 244"]
def around : SpaceGerm.{u} := ⟨X, 𝓝ˢ Y⟩

/-- The residual germ of `X` around `Y`, page 244: `X ∖ Y` with the induced filter. -/
@[montpellier "140-4, 244"]
def residual : SpaceGerm.{u} := ⟨↥Yᶜ, comap Subtype.val (𝓝ˢ Y)⟩

/-- The arrow `Gerres_Y(X) → Germ_Y(X)`. -/
def residualToAround : residual X Y ⟶ around X Y :=
  (Rep.ofMap (𝒮 := residual X Y) (𝒯 := around X Y) Subtype.val continuous_subtypeVal
    tendsto_comap).hom

/-- The arrow `Germ_Y(X) → X`. -/
def aroundToSpace : around X Y ⟶ whole X :=
  (Rep.ofMap (𝒮 := around X Y) (𝒯 := whole X) _root_.id continuous_id
    tendsto_top).hom

/-- The arrow `Gerres_Y(X) → X ∖ Y`. -/
def residualToCompl : residual X Y ⟶ whole ↥Yᶜ :=
  (Rep.ofMap (𝒮 := residual X Y) (𝒯 := whole ↥Yᶜ) _root_.id continuous_id
    tendsto_top).hom

/-- The diagram (52) of page 244 commutes. -/
@[montpellier "140-4, 244"]
theorem square : residualToAround X Y ≫ aroundToSpace X Y =
    residualToCompl X Y ≫ (wholeMap ⟨Subtype.val, continuous_subtypeVal⟩).hom :=
  Rep.hom_eq_iff.2 ⟨univ, univ_mem, fun _ _ =>
    ⟨⟨mem_univ _, mem_univ _⟩, ⟨mem_univ _, mem_univ _⟩, rfl⟩⟩

/-- Page 244: the residual germ of `X` around `Y` is empty if and only if `Y` is open. -/
@[montpellier "140-4, 244"]
theorem residual_eq_bot_iff : (residual X Y).filter = ⊥ ↔ IsOpen Y := by
  change comap (Subtype.val : ↥Yᶜ → X) (𝓝ˢ Y) = ⊥ ↔ IsOpen Y
  rw [← empty_mem_iff_bot, mem_comap]
  constructor
  · rintro ⟨V, hV, h⟩
    have h1 : V ⊆ Y := fun x hx => by_contra fun hY => h (show (⟨x, hY⟩ : ↥Yᶜ) ∈ _ from hx)
    rw [← subset_interior_iff_isOpen]
    exact (subset_interior_iff_mem_nhdsSet.2 hV).trans (interior_mono h1)
  · intro h
    exact ⟨Y, h.mem_nhdsSet_self, fun x hx => x.property hx⟩

/-! ## Residual germs at a point -/

/-- Page 244: a filter `Φ` on a space `S` is that of the residual germ at `ω` of a space `S ∪ {ω}`
if and only if it has a basis of open sets. The condition is not on the page. -/
@[montpellier "140-4, 244"]
theorem exists_residual_iff (S : Type u) [tS : TopologicalSpace S] (Φ : Filter S) :
    (∃ t : TopologicalSpace (Option S), t.induced some = tS ∧ comap some (@nhds _ t none) = Φ) ↔
      ∀ U ∈ Φ, interior U ∈ Φ := by
  constructor
  · rintro ⟨t, ht, rfl⟩ U ⟨V, hV, hU⟩
    obtain ⟨O, hO, hO', hn⟩ := mem_nhds_iff.1 hV
    exact ⟨O, hO'.mem_nhds hn, (interior_maximal ((preimage_mono hO).trans hU)
      (ht ▸ ⟨O, hO', rfl⟩))⟩
  · intro h
    let t : TopologicalSpace (Option S) :=
      { IsOpen := fun W => IsOpen (some ⁻¹' W) ∧ (none ∈ W → some ⁻¹' W ∈ Φ)
        isOpen_univ := ⟨isOpen_univ, fun _ => univ_mem⟩
        isOpen_inter := fun A B hA hB =>
          ⟨hA.1.inter hB.1, fun h => inter_mem (hA.2 h.1) (hB.2 h.2)⟩
        isOpen_sUnion := fun s hs => by
          refine ⟨?_, fun ⟨A, hA, hn⟩ => mem_of_superset ((hs A hA).2 hn) fun x hx => ⟨A, hA, hx⟩⟩
          rw [preimage_sUnion]
          exact isOpen_biUnion fun A hA => (hs A hA).1 }
    refine ⟨t, TopologicalSpace.ext (funext fun O => propext ⟨?_, fun hO => ?_⟩), ?_⟩
    · rintro ⟨W, hW, rfl⟩
      exact hW.1
    · refine ⟨some '' O, ⟨?_, fun ⟨_, _, h⟩ => (Option.some_ne_none _ h).elim⟩, ?_⟩
      · rwa [preimage_image_eq _ (Option.some_injective S)]
      · exact preimage_image_eq _ (Option.some_injective S)
    · ext U
      constructor
      · rintro ⟨V, hV, hU⟩
        obtain ⟨O, hO, hO', hn⟩ := mem_nhds_iff.1 hV
        exact mem_of_superset (hO'.2 hn) ((preimage_mono hO).trans hU)
      · intro hU
        have h1 : some ⁻¹' (insert none (some '' interior U)) = interior U := by
          ext x
          simp
        have h2 : IsOpen (insert none (some '' interior U)) :=
          ⟨h1.symm ▸ isOpen_interior, fun _ => h1.symm ▸ h U hU⟩
        refine ⟨insert none (some '' interior U), h2.mem_nhds (mem_insert _ _), ?_⟩
        rw [h1]
        exact interior_subset

/-- The germ of `ℝ^ℕ` for the filter with basis the subspaces `x₀ = ⋯ = xₙ₋₁ = 0`. -/
def flag : SpaceGerm.{0} := ⟨ℕ → ℝ, ⨅ n : ℕ, 𝓟 {x | ∀ i < n, x i = 0}⟩

lemma mem_flag (U : Set (ℕ → ℝ)) :
    U ∈ flag.filter ↔ ∃ n : ℕ, {x : ℕ → ℝ | ∀ i < n, x i = 0} ⊆ U := by
  change U ∈ ⨅ n : ℕ, 𝓟 {x : ℕ → ℝ | ∀ i < n, x i = 0} ↔ _
  rw [mem_iInf_of_directed]
  · rfl
  · refine directed_of_isDirected_le fun m n hmn => ?_
    exact principal_mono.2 fun x hx i hi => hx i (hi.trans_le hmn)

/-- A germ whose identity factors through a residual germ has an element `U` on which the filter
has a basis of open sets. -/
lemma exists_open_of_retract {𝒮 : SpaceGerm.{u}} {X : Type u} [TopologicalSpace X] {Y : Set X}
    (f : 𝒮 ⟶ residual X Y) (g : residual X Y ⟶ 𝒮) (h : f ≫ g = 𝟙 𝒮) :
    ∃ U ∈ 𝒮.filter, ∀ V ∈ 𝒮.filter, ∃ O, IsOpen O ∧ O ∩ U ⊆ V ∧ O ∩ U ∈ 𝒮.filter := by
  obtain ⟨f, rfl⟩ := exists_rep f
  obtain ⟨g, rfl⟩ := exists_rep g
  obtain ⟨W, hW, h⟩ := Rep.hom_eq_iff.1 (h.trans Rep.hom_id.symm)
  refine ⟨W ∩ f.dom, inter_mem hW f.dom_mem, fun V hV => ?_⟩
  obtain ⟨T, hT, hT'⟩ := g.preimage_mem V hV
  obtain ⟨T', hT1, hT2, hT3⟩ := mem_nhdsSet_iff_exists.1 hT
  have h1 : (Subtype.val ⁻¹' T' : Set ↥Yᶜ) ∈ (residual X Y).filter :=
    ⟨T', hT1.mem_nhdsSet.2 hT2, Subset.rfl⟩
  obtain ⟨O, hO, hO'⟩ := (hT1.preimage continuous_subtypeVal).preimage f.continuous_toFun
  have h2 : ∀ x (hx : x ∈ f.dom), x ∈ O ↔ (f.toFun ⟨x, hx⟩).val ∈ T' := fun x hx =>
    Set.ext_iff.1 hO' ⟨x, hx⟩
  refine ⟨O, hO, ?_, ?_⟩
  · rintro x ⟨hx, hxW, hxf⟩
    obtain ⟨⟨a, b⟩, _, e⟩ := h x hxW
    obtain ⟨c, d⟩ := hT' (hT3 ((h2 x hxf).1 hx))
    have e' : g.toFun ⟨f.toFun ⟨x, a⟩, b⟩ = x := e
    rw [← e']
    exact d
  · refine mem_of_superset (inter_mem (f.preimage_mem _ h1) hW) ?_
    rintro x ⟨⟨a, b⟩, hx⟩
    exact ⟨(h2 x a).2 b, hx, a⟩

/-- The germ `flag` is isomorphic to no residual germ: the sentence of page 244 on all germs needs a
condition on the filter. -/
theorem not_nonempty_iso_residual (X : Type) [TopologicalSpace X] (Y : Set X) :
    ¬ Nonempty (flag ≅ residual X Y) := by
  rintro ⟨e⟩
  obtain ⟨U, hU, h⟩ := exists_open_of_retract e.hom e.inv e.hom_inv_id
  obtain ⟨n, hn⟩ := (mem_flag U).1 hU
  obtain ⟨O, hO, h1, h2⟩ := h {x | ∀ i < n + 1, x i = 0} ((mem_flag _).2 ⟨n + 1, Subset.rfl⟩)
  obtain ⟨m, hm⟩ := (mem_flag _).1 h2
  have h3 : (0 : ℕ → ℝ) ∈ O := (hm fun _ _ => rfl).1
  let s : ℝ → ℕ → ℝ := fun t i => if i = n then t else 0
  have h4 : ∀ᶠ t : ℝ in 𝓝 0, s t ∈ O := by
    have h5 : Continuous s := continuous_pi fun i => by
      by_cases hi : i = n
      · subst hi
        exact continuous_id.congr fun t => (ite_eq_left rfl).symm
      · simpa [s, hi] using continuous_const
    refine h5.continuousAt.eventually (hO.mem_nhds ?_)
    have h6 : s 0 = 0 := funext fun i => ite_self _
    rwa [h6]
  obtain ⟨t, h5, h6⟩ := ((h4.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
  have h7 := h1 ⟨h5, hn fun i hi => ite_eq_right hi.ne⟩ n n.lt_succ_self
  exact h6 ((ite_eq_left rfl).symm.trans h7)

end SpaceGerm

end Grothendieck.Folder140_4Germs
