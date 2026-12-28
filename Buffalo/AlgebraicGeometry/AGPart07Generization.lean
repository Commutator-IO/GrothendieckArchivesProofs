/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart08c
public import StacksFrontier.AlgebraicGeometry.Morphisms.Closure.ImageValuativeDiagram
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, parts 07 and 08: generizations, open and quasi-compact morphisms

The entries on generizing morphisms and on the image of a quasi-compact morphism, for arbitrary
schemes. The files `AGPart07c` and `AGPart08c` treat affine or special cases.

## Main results

* `Buffalo.AG.Part07.prop_35869_all`: an open morphism of schemes is generizing.
* `Buffalo.AG.Part07.prop_36951`: for `f` locally of finite presentation, `f` is open at `x` if and
  only if it is generizing at `x`.
* `Buffalo.AG.Part07.prop_36440_all`, `Buffalo.AG.Part07.prop_36565_iff`,
  `Buffalo.AG.Part07.prop_36760_iff`.
* `Buffalo.AG.Part08.prop_12865_scheme`: `s ∈ closure f(Z)` if and only if `s` has a generization
  in `f(Z)`, for `f` quasi-compact; then `prop_12993_scheme`, `prop_4013_scheme`,
  `prop_4142_scheme`, `prop_4464_scheme`, `prop_4795_range`, `prop_11349_retrocompact`,
  `thm_13186_scheme`.

## Implementation notes

An open morphism is generizing: if `y' ⤳ f(x)` and `x` were not in the closure of the fibre
`f⁻¹(y')`, the complement of this closure would be a neighbourhood of `x` whose image misses `y'`.
Over affine neighbourhoods the fibre is the image of a quasi-compact morphism, so its closure is
the set of specializations of its points.

## References

* the Buffalo lectures on algebraic geometry (1973), videos `Oqhr-Gt66es` (9:57:49 to 10:15:51) and
  `vuys5SNs2eQ` (1:06:53 to 3:39:46)
-/

@[expose] public section

open CategoryTheory Limits Topology AlgebraicGeometry PrimeSpectrum

universe u

namespace Buffalo.AG

variable {X Y Z S S' : Scheme.{u}}

theorem coe_comp (f : X ⟶ Y) (g : Y ⟶ Z) : ⇑(f ≫ g) = ⇑g ∘ ⇑f :=
  funext (Scheme.Hom.comp_apply f g)

/-! ### The image of a quasi-compact morphism -/

namespace Part08

/-- vuys5SNs2eQ-12865 (3:34:25) [prop] If `f : Z ⟶ S` is quasi-compact, `s ∈ closure f(Z)` if and
only if `s` has a generization in `f(Z)`. Stacks 02JQ. -/
@[buffalo "vuys5SNs2eQ-12865"]
theorem prop_12865_scheme (f : Z ⟶ S) [QuasiCompact f] : SpecClosure f := by
  intro s
  constructor
  · intro hs
    have : s ∈ Set.range f.imageι := by
      rw [Scheme.Hom.imageι, Scheme.IdealSheafData.range_subschemeι, Scheme.Hom.support_ker]
      exact hs
    obtain ⟨z, rfl⟩ := this
    exact exists_specializes_of_image_point f z
  · rintro ⟨z, hz⟩
    exact closure_mono (Set.singleton_subset_iff.2 (Set.mem_range_self z))
      (specializes_iff_mem_closure.1 hz)

/-- vuys5SNs2eQ-12993 (3:36:33) [prop] For `f : Z ⟶ S` quasi-compact, `s` is interior to the
complement of `f(Z)` if and only if all generizations of `s` lie outside `f(Z)`. -/
@[buffalo "vuys5SNs2eQ-12993"]
theorem prop_12993_scheme (f : Z ⟶ S) [QuasiCompact f] (s : S) :
    s ∈ interior (Set.range f)ᶜ ↔ ∀ t, t ⤳ s → t ∉ Set.range f := by
  rw [interior_compl, Set.mem_compl_iff, prop_12865_scheme f s]
  constructor
  · rintro h t hts ⟨z, rfl⟩
    exact h ⟨z, hts⟩
  · rintro h ⟨z, hz⟩
    exact h _ hz ⟨z, rfl⟩

/-- vuys5SNs2eQ-4013 (1:06:53) [prop] If `g : S' ⟶ S` is generizing (flat, for instance) and
`f : Z ⟶ S` quasi-compact, `g⁻¹(closure f(Z)) = closure (g⁻¹(f(Z)))`. -/
@[buffalo "vuys5SNs2eQ-4013"]
theorem prop_4013_scheme (f : Z ⟶ S) [QuasiCompact f] (g : S' ⟶ S) :
    (GeneralizingMap g → g ⁻¹' closure (Set.range f) = closure (g ⁻¹' Set.range f)) ∧
      (Flat g → g ⁻¹' closure (Set.range f) = closure (g ⁻¹' Set.range f)) :=
  ⟨prop_4013 (prop_12865_scheme f) g.continuous,
    fun _ => prop_4013 (prop_12865_scheme f) g.continuous (Flat.generalizingMap g)⟩

/-- vuys5SNs2eQ-4142 (1:09:02) [prop] If `g` is generizing and `f : Z ⟶ S` quasi-compact and
dominant, the base change `f' : Z ×_S S' ⟶ S'` is dominant; the converse holds if `g` is
surjective. -/
@[buffalo "vuys5SNs2eQ-4142"]
theorem prop_4142_scheme (f : Z ⟶ S) [QuasiCompact f] (g : S' ⟶ S) (hg : GeneralizingMap g) :
    (IsDominant f → IsDominant (pullback.snd f g)) ∧
      (Surjective g → IsDominant (pullback.snd f g) → IsDominant f) := by
  have h := prop_4142 (prop_12865_scheme f) g.continuous hg
  have hr : Set.range (pullback.snd f g) = g ⁻¹' Set.range f := Scheme.Pullback.range_snd f g
  refine ⟨fun hf => ⟨?_⟩, fun hs hf => ⟨h.2 hs.surj ?_⟩⟩
  · rw [DenseRange, hr]
    exact h.1 hf.denseRange
  · rw [← hr]
    exact hf.denseRange

/-- vuys5SNs2eQ-4464 (1:14:24) [prop] A quasi-compact morphism `f : Z ⟶ S` is dominant if and only
if its fibre at each maximal point of `S` is nonempty. -/
@[buffalo "vuys5SNs2eQ-4464"]
theorem prop_4464_scheme (f : Z ⟶ S) [QuasiCompact f] :
    IsDominant f ↔ ∀ η : S, IsMaximalPoint η → Nonempty (f ⁻¹' {η}) := by
  rw [isDominant_iff]
  refine (prop_4464 (prop_12865_scheme f)).trans (forall₂_congr fun η _ => ?_)
  exact ⟨fun ⟨z, hz⟩ => ⟨z, hz⟩, fun ⟨z, hz⟩ => ⟨z, hz⟩⟩

/-- A locally closed subset is the image of an immersion of schemes, which is quasi-compact when
the subset is retrocompact. -/
theorem exists_immersion_range_eq {T : Set S} (hT : IsLocallyClosed T) :
    ∃ (W : Scheme.{u}) (i : W ⟶ S), IsImmersion i ∧ Set.range i = T ∧
      (IsRetrocompact T → QuasiCompact i) := by
  let U : S.Opens := ⟨coborder T, hT.isOpen_coborder⟩
  let C : TopologicalSpace.Closeds U := ⟨Subtype.val ⁻¹' T, isClosed_preimage_val_coborder⟩
  let I := Scheme.IdealSheafData.vanishingIdeal (X := U.toScheme) C
  have hr : Set.range (I.subschemeι ≫ U.ι) = T := by
    rw [coe_comp, Set.range_comp]
    have h1 : Set.range I.subschemeι = Subtype.val ⁻¹' T := by
      rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
      rfl
    refine (congrArg _ h1).trans ?_
    refine (Subtype.image_preimage_coe _ _).trans (Set.inter_eq_right.2 subset_coborder)
  refine ⟨I.subscheme, I.subschemeι ≫ U.ι, inferInstance, hr, fun hc => ?_⟩
  refine (quasiCompact_iff _).2 fun V hV hVc => ?_
  rw [(I.subschemeι ≫ U.ι).isEmbedding.isInducing.isCompact_iff, Set.image_preimage_eq_inter_range,
    hr, Set.inter_comm]
  exact hc hVc hV

/-- If `T'` is a retrocompact locally closed subset of `S'` which is the inverse image of its image
by a flat quasi-compact `g`, the closures correspond too. -/
theorem preimage_closure_image (g : S' ⟶ S) [QuasiCompact g] (hg : GeneralizingMap g)
    {T' : Set S'} (hT : IsLocallyClosed T') (hc : IsRetrocompact T') :
    g ⁻¹' closure (g '' T') = closure (g ⁻¹' (g '' T')) := by
  obtain ⟨W, i, -, hi, hqc⟩ := exists_immersion_range_eq hT
  have := hqc hc
  have h := (prop_4013_scheme (i ≫ g) g).1 hg
  have hr : Set.range (i ≫ g) = g '' T' := by
    rw [coe_comp, Set.range_comp]
    exact congrArg _ hi
  rwa [hr] at h

/-- vuys5SNs2eQ-4795 (1:19:55) [prop] If `g : S' ⟶ S` is generizing (flat, for instance) and
quasi-compact, the topology induced by `S` on `g(S')` is the quotient topology of `S'`. For `g`
surjective this says that `g` is submersive. -/
@[buffalo "vuys5SNs2eQ-4795"]
theorem prop_4795_range (g : S' ⟶ S) [QuasiCompact g] (hg : GeneralizingMap g) :
    IsQuotientMap (Set.rangeFactorization g) ∧ (Surjective g → IsQuotientMap g) := by
  have key : ∀ T' : Set S', IsClosed T' → g ⁻¹' (g '' T') = T' →
      g ⁻¹' closure (g '' T') = T' := fun T' h h' => by
    rw [preimage_closure_image g hg h.isLocallyClosed (fun U hU _ => hU.inter_left h), h',
      h.closure_eq]
  have hcont : Continuous (Set.rangeFactorization g) := g.continuous.subtype_mk _
  refine ⟨isQuotientMap_iff_isClosed.2 ⟨Set.rangeFactorization_surjective, fun T =>
    ⟨fun h => h.preimage hcont, fun h => ?_⟩⟩, fun hs => isQuotientMap_iff_isClosed.2
    ⟨hs.surj, fun T => ⟨fun h => h.preimage g.continuous, fun h => ?_⟩⟩⟩
  · have h1 : g '' (Set.rangeFactorization g ⁻¹' T) = Subtype.val '' T := by
      ext s
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨_, hx, rfl⟩
      · rintro ⟨⟨_, x, rfl⟩, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
    have h2 := key _ h (by
      rw [h1]
      ext x
      refine ⟨fun ⟨y, hy, hyx⟩ => ?_, fun hx => ⟨_, hx, rfl⟩⟩
      have : y = Set.rangeFactorization g x := Subtype.ext hyx
      exact Set.mem_preimage.2 (this ▸ hy : Set.rangeFactorization g x ∈ T))
    rw [h1] at h2
    refine isClosed_induced_iff.2 ⟨closure (Subtype.val '' T), isClosed_closure, ?_⟩
    ext ⟨_, x, rfl⟩
    exact Set.ext_iff.1 h2 x
  · have h1 : g '' (g ⁻¹' T) = T := Set.image_preimage_eq _ hs.surj
    have h2 := key _ h (by rw [h1])
    rw [h1] at h2
    have h3 := Set.preimage_injective.2 hs.surj h2
    exact closure_eq_iff_isClosed.1 h3

/-- vuys5SNs2eQ-11349 (3:09:09) [prop] If `g : S' ⟶ S` is faithfully flat and quasi-compact, the
retrocompact locally closed subsets of `S` are identified, by `T ↦ g⁻¹(T)`, with those of `S'`
having the same two inverse images in `S'' = S' ×_S S'`. -/
@[buffalo "vuys5SNs2eQ-11349"]
theorem prop_11349_retrocompact (g : S' ⟶ S) [Surjective g] [Flat g] [QuasiCompact g] :
    Function.Injective (fun T : Set S => g ⁻¹' T) ∧
      ∀ T' : Set S', (∃ T : Set S, (IsLocallyClosed T ∧ IsRetrocompact T) ∧ g ⁻¹' T = T') ↔
        (IsLocallyClosed T' ∧ IsRetrocompact T') ∧
          pullback.fst g g ⁻¹' T' = pullback.snd g g ⁻¹' T' := by
  refine ⟨Set.preimage_injective.2 g.surjective, fun T' => ⟨?_, ?_⟩⟩
  · rintro ⟨T, ⟨hT, hc⟩, rfl⟩
    refine ⟨⟨hT.preimage g.continuous, ?_⟩, (prop_10517 g _).1 ⟨T, rfl⟩⟩
    obtain ⟨W, i, _, hi, hqc⟩ := exists_immersion_range_eq hT
    have := hqc hc
    have hr : Set.range (pullback.snd i g) = g ⁻¹' T := by
      rw [← hi]; exact Scheme.Pullback.range_snd i g
    intro U hU hUo
    have h1 : IsCompact (pullback.snd i g ⁻¹' U) :=
      (quasiCompact_iff _).1 inferInstance U hUo hU
    have h2 := h1.image (pullback.snd i g).continuous
    rwa [Set.image_preimage_eq_inter_range, hr, Set.inter_comm] at h2
  · rintro ⟨⟨hT, hc⟩, he⟩
    obtain ⟨T, rfl⟩ := (prop_10517 g T').2 he
    have h1 : g '' (g ⁻¹' T) = T := Set.image_preimage_eq _ g.surjective
    have h2 := preimage_closure_image g (Flat.generalizingMap g) hT hc
    rw [h1] at h2
    have hq := prop_4795 g
    refine ⟨T, ⟨?_, ?_⟩, rfl⟩
    · have h3 : IsClosed (closure T \ T) := by
        rw [← hq.isClosed_preimage, Set.preimage_sdiff, h2]
        have := hT.isOpen_coborder.isClosed_compl
        rwa [coborder, compl_compl] at this
      have h4 : T = closure T ∩ (closure T \ T)ᶜ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff, not_and, not_not]
        exact ⟨fun h => ⟨subset_closure h, fun _ => h⟩, fun h => h.2 h.1⟩
      rw [h4]
      exact isClosed_closure.isLocallyClosed.inter h3.isOpen_compl.isLocallyClosed
    · intro U hU hUo
      have h3 := (hc ((quasiCompact_iff g).1 inferInstance U hUo hU)
        (hUo.preimage g.continuous)).image g.continuous
      rwa [← Set.preimage_inter, Set.image_preimage_eq _ g.surjective] at h3

/-- vuys5SNs2eQ-13186 (3:39:46) [thm] Chevalley's theorem: if `f : Z ⟶ S` is of finite
presentation (locally of finite presentation and quasi-compact are enough), `f(Z)` is locally
constructible in `S`. -/
@[buffalo "vuys5SNs2eQ-13186"]
theorem thm_13186_scheme (f : Z ⟶ S) [LocallyOfFinitePresentation f] [QuasiCompact f] :
    IsLocallyConstructible (Set.range f) := by
  rw [← Set.image_univ]
  exact f.isLocallyConstructible_image .univ

end Part08

/-! ### Open and generizing morphisms -/

namespace Part07

/-- A locally constructible subset of a scheme which contains all generizations of `x` is a
neighbourhood of `x`. -/
theorem mem_nhds_of_forall_specializes {s : Set X} (hs : IsLocallyConstructible s) {x : X}
    (h : ∀ y, y ⤳ x → y ∈ s) : s ∈ 𝓝 x := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (X := X) (U := ⊤) (x := x) trivial
  obtain ⟨p, rfl⟩ : x ∈ Set.range hU.fromSpec := by rwa [hU.range_fromSpec]
  have he := hU.fromSpec.isOpenEmbedding
  have hc := (hs.preimage_of_isOpenEmbedding he).isConstructible
  rw [← he.map_nhds_eq p, Filter.mem_map]
  obtain ⟨B, _, φ, hφ⟩ := exists_range_eq_of_isConstructible hc.compl
  have h1 : p ∈ interior (Set.range (comap φ))ᶜ := (Part08.prop_12993 φ p).2 fun t ht hmem => by
    rw [hφ] at hmem
    exact hmem (h _ (ht.map hU.fromSpec.continuous))
  have h2 := mem_interior_iff_mem_nhds.1 h1
  rw [hφ] at h2
  exact Filter.mem_of_superset h2 (compl_compl _).le

/-- Oqhr-Gt66es-36760 (10:12:40) [prop] A constructible (even locally constructible) subset of a
scheme is open if and only if it is stable under generization. -/
@[buffalo "Oqhr-Gt66es-36760"]
theorem prop_36760_iff {s : Set X} (hs : IsLocallyConstructible s) :
    IsOpen s ↔ StableUnderGeneralization s :=
  ⟨fun h => h.stableUnderGeneralization, fun h => isOpen_iff_mem_nhds.2 fun _ hx =>
    mem_nhds_of_forall_specializes hs fun _ hy => h hy hx⟩

/-- `f` is open at `x`: the image of every neighbourhood of `x` is a neighbourhood of `f(x)`. -/
def IsOpenAt (f : X ⟶ Y) (x : X) : Prop := ∀ N ∈ 𝓝 x, f '' N ∈ 𝓝 (f x)

/-- `f` is generizing at `x`: every generization of `f(x)` is the image of a generization of
`x`. -/
def IsGenerizingAt (f : X ⟶ Y) (x : X) : Prop := ∀ y', y' ⤳ f x → ∃ x', x' ⤳ x ∧ f x' = y'

/-- The case of affine schemes in `IsOpenAt.isGenerizingAt`. -/
theorem exists_specializes_of_forall_mem_image {V U : Scheme.{u}} [IsAffine V] [IsAffine U]
    (g : V ⟶ U) (v : V) (y : U) (h : ∀ N ∈ 𝓝 v, y ∈ g '' N) : ∃ v', v' ⤳ v ∧ g v' = y := by
  let k := pullback.fst g (U.fromSpecResidueField y)
  have hk : Set.range k = g ⁻¹' {y} := by
    refine (Scheme.Pullback.range_fst g _).trans ?_
    rw [Scheme.range_fromSpecResidueField]
  have hcl : v ∈ closure (Set.range k) := by
    by_contra hn
    obtain ⟨w, hw, hw'⟩ := h _ (isClosed_closure.isOpen_compl.mem_nhds hn)
    refine hw (subset_closure ?_)
    rw [hk]
    exact hw'
  obtain ⟨z, hz⟩ := (Part08.prop_12865_scheme k v).1 hcl
  have hz' : k z ∈ g ⁻¹' {y} := hk ▸ Set.mem_range_self z
  exact ⟨k z, hz, hz'⟩

theorem resLE_val (f : X ⟶ Y) {U : Y.Opens} {V : X.Opens} (e : V ≤ f ⁻¹ᵁ U) (v : V.toScheme) :
    U.ι (f.resLE U V e v) = f (V.ι v) := by
  rw [← Scheme.Hom.comp_apply, f.resLE_comp_ι e, Scheme.Hom.comp_apply]

/-- A morphism of schemes which is open at `x` is generizing at `x`. -/
theorem IsOpenAt.isGenerizingAt {f : X ⟶ Y} {x : X} (h : IsOpenAt f x) : IsGenerizingAt f x := by
  intro y' hy'
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y) (U := ⊤) (x := f x) trivial
  obtain ⟨V, hV, hxV, e⟩ := exists_isAffineOpen_mem_and_subset (X := X) (U := f ⁻¹ᵁ U) (x := x) hxU
  have : IsAffine U := hU
  have : IsAffine V := hV
  obtain ⟨v, rfl⟩ : x ∈ Set.range V.ι := by simpa using hxV
  obtain ⟨w, rfl⟩ : y' ∈ Set.range U.ι := by simpa using hy'.mem_open U.isOpen hxU
  obtain ⟨v', hv, hv'⟩ := exists_specializes_of_forall_mem_image (f.resLE U V e) v w fun N hN => by
    obtain ⟨_, ⟨n, hn, rfl⟩, hn'⟩ := mem_of_mem_nhds (hy' (h _ (V.ι.isOpenMap.image_mem_nhds hN)))
    exact ⟨n, hn, U.ι.isOpenEmbedding.injective ((resLE_val f e n).trans hn')⟩
  exact ⟨V.ι v', hv.map V.ι.continuous, (resLE_val f e v').symm.trans (congrArg _ hv')⟩

/-- Oqhr-Gt66es-36951 (10:15:51) [prop] If `f` is locally of finite presentation, `f` is open at
`x` if and only if it is generizing at `x`. -/
@[buffalo "Oqhr-Gt66es-36951"]
theorem prop_36951 (f : X ⟶ Y) [LocallyOfFinitePresentation f] (x : X) :
    IsOpenAt f x ↔ IsGenerizingAt f x := by
  refine ⟨IsOpenAt.isGenerizingAt, fun h N hN => ?_⟩
  obtain ⟨O, hON, hO, hxO⟩ := mem_nhds_iff.1 hN
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y) (U := ⊤) (x := f x) trivial
  obtain ⟨V, hV, hxV, e⟩ := exists_isAffineOpen_mem_and_subset
    (U := f ⁻¹ᵁ U ⊓ ⟨O, hO⟩) (x := x) ⟨hxU, hxO⟩
  have : IsAffine U := hU
  have : IsAffine V := hV
  have e' : V ≤ f ⁻¹ᵁ U := fun _ hv => (e hv).1
  obtain ⟨v, rfl⟩ : x ∈ Set.range V.ι := by simpa using hxV
  let g := f.resLE U V e'
  have : LocallyOfFinitePresentation g :=
    inferInstanceAs (LocallyOfFinitePresentation (f.resLE U V e'))
  have hgv := resLE_val f e' v
  have h1 : Set.range g ∈ 𝓝 (g v) := by
    refine mem_nhds_of_forall_specializes (Part08.thm_13186_scheme g) fun y hy => ?_
    have h2 := hy.map U.ι.continuous
    obtain ⟨x', hx', hx''⟩ := h _ (hgv ▸ h2)
    obtain ⟨v', rfl⟩ : x' ∈ Set.range V.ι := by simpa using hx'.mem_open V.isOpen hxV
    exact ⟨v', U.ι.isOpenEmbedding.injective ((resLE_val f e' v').trans hx'')⟩
  have h2 := U.ι.isOpenMap.image_mem_nhds h1
  refine Filter.mem_of_superset (hgv ▸ h2) ?_
  rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
  have hw : V.ι w ∈ V := by
    have := Set.mem_range_self (f := V.ι) w
    simpa using this
  exact ⟨V.ι w, hON (e hw).2, (resLE_val f e' w).symm⟩

/-- Oqhr-Gt66es-35869 (9:57:49) [prop] An open morphism of schemes is generizing: if `f(x) = y`,
every generization of `y` lifts to a generization of `x`; that is, the map
`Spec 𝒪_{X,x} → Spec 𝒪_{Y,y}` is surjective (its image is described by the generizations). -/
@[buffalo "Oqhr-Gt66es-35869"]
theorem prop_35869_all (f : X ⟶ Y) (hf : IsOpenMap f) : GeneralizingMap f := by
  intro x y' hy'
  exact IsOpenAt.isGenerizingAt (fun N hN => hf.image_mem_nhds hN) y' hy'

/-- The universally generizing morphisms: those all of whose base changes are generizing. -/
def UniversallyGenerizing : MorphismProperty Scheme.{u} :=
  (topologically GeneralizingMap).universally

/-- Oqhr-Gt66es-36440 (10:07:20) [prop] A universally open morphism is universally generizing;
generizing morphisms are stable under composition, universally generizing ones under composition and
base change. -/
@[buffalo "Oqhr-Gt66es-36440"]
theorem prop_36440_all :
    (∀ {X Y : Scheme.{u}} (f : X ⟶ Y), UniversallyOpen f → UniversallyGenerizing f) ∧
      (∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z), GeneralizingMap f → GeneralizingMap g →
        GeneralizingMap (f ≫ g)) ∧
      UniversallyGenerizing.{u}.IsStableUnderComposition ∧
      UniversallyGenerizing.{u}.IsStableUnderBaseChange := by
  have hc : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z), GeneralizingMap f →
      GeneralizingMap g → GeneralizingMap (f ≫ g) := fun f g hf hg => by
    rw [coe_comp]
    exact GeneralizingMap.comp hf hg
  have : (topologically GeneralizingMap : MorphismProperty Scheme.{u}).IsStableUnderComposition :=
    ⟨fun f g hf hg => hc f g hf hg⟩
  refine ⟨fun f hf => ?_, hc, ?_, ?_⟩
  · rw [UniversallyOpen.eq] at hf
    exact MorphismProperty.universally_mono (fun _ _ f hf => prop_35869_all f hf) _ hf
  · exact inferInstanceAs (topologically GeneralizingMap).universally.IsStableUnderComposition
  · exact inferInstanceAs (topologically GeneralizingMap).universally.IsStableUnderBaseChange

/-- Oqhr-Gt66es-36565 (10:09:25) [prop] If `f` is locally of finite presentation, `f` is open if
and only if it is generizing, and universally open if and only if it is universally generizing. -/
@[buffalo "Oqhr-Gt66es-36565"]
theorem prop_36565_iff (f : X ⟶ Y) [LocallyOfFinitePresentation f] :
    (IsOpenMap f ↔ GeneralizingMap f) ∧ (UniversallyOpen f ↔ UniversallyGenerizing f) := by
  refine ⟨⟨prop_35869_all f, isOpenMap_of_generalizingMap f⟩, ⟨prop_36440_all.1 f, fun h => ?_⟩⟩
  rw [UniversallyOpen.eq]
  intro X' Y' i₁ i₂ f' sq
  have : LocallyOfFinitePresentation f' := MorphismProperty.of_isPullback sq.flip ‹_›
  exact isOpenMap_of_generalizingMap f' (h i₁ i₂ f' sq)

end Part07

end Buffalo.AG
