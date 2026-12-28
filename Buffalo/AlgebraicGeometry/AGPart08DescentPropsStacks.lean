/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.AGPart07Generization
public import Buffalo.AlgebraicGeometry.AGPart08b
public import Buffalo.AlgebraicGeometry.SchemeDescent
public import StacksFrontier.AlgebraicGeometry.Descent.FpqcQuasiAffine
public import StacksFrontier.AlgebraicGeometry.Descent.FpqcQuasiFinite
public import StacksFrontier.AlgebraicGeometry.Descent.LocalOnTarget.Immersion
public import StacksFrontier.AlgebraicGeometry.Descent.ProperFpqcLocalAtTarget
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.Descent
import Grothendieck.Attr

/-!
# Buffalo, algebraic geometry, parts 08 and 09: properties of morphisms which descend

Let `g : S' ⟶ S` be faithfully flat and quasi-compact, `f : X ⟶ S` a morphism and `f'` its base
change. The properties of the entries below hold for `f` if and only if they hold for `f'`. The
descent steps are those of AxiomMath/Stacks (chapter 35), pinned in `lakefile.toml`.

## Main results

* `Buffalo.AG.Part08.prop_5811_all`: separated, proper (entry `vuys5SNs2eQ-5811`).
* `Buffalo.AG.Part08.prop_12211_immersion`: open, closed and quasi-compact immersions
  (`vuys5SNs2eQ-12211`).
* `Buffalo.AG.Part09.prop_21606_all`: isomorphisms, immersions, proper morphisms
  (`3ULFIl_2Wis-21606`).
* `Buffalo.AG.Part08.prop_1166_subscheme`, `Buffalo.AG.Part08.prop_10835_subscheme`: the inverse
  image is injective on subschemes (`vuys5SNs2eQ-1166`, `vuys5SNs2eQ-10835`).
* `Buffalo.AG.Part08.prop_10707_all`: exactness for open, closed and retrocompact subschemes
  (`vuys5SNs2eQ-10707`).
* `Buffalo.AG.Part08.prop_3624_flat`: descent of flatness without quasi-compactness of `g`.

## Implementation notes

A subscheme of `S` is a monomorphism `T ⟶ S` which is an immersion, up to isomorphism over `S`;
"the same subscheme" is an isomorphism over `S`. In `prop_10707_all` the condition on the two
inverse images in `S'' = S' ×_S S'` of `T' ⟶ S'` is an isomorphism of subobjects over `S''`.

## References

* the Buffalo lectures on algebraic geometry (1973), videos `vuys5SNs2eQ` (0:19:26 to 3:23:31) and
  `3ULFIl_2Wis` (6:00:06)
* Stacks Project, tags 02L1, 02L3, 02L6, 02L7, 02L8, 02VI
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace Buffalo.AG

variable {S S' X : Scheme.{u}} (g : S' ⟶ S) (f : X ⟶ S)

namespace Part08

/-- vuys5SNs2eQ-5811 (1:36:51) [prop] For `g` faithfully flat and quasi-compact, `f` is separated
(resp. proper) if and only if `f'` is. Stacks 02L1. -/
@[buffalo "vuys5SNs2eQ-5811"]
theorem prop_5811_all [Surjective g] [Flat g] [QuasiCompact g] :
    (IsSeparated (pullback.snd f g) ↔ IsSeparated f) ∧
      (IsProper (pullback.snd f g) ↔ IsProper f) := by
  have := isSeparated_descendsAlong_surjective_inf_flat_inf_quasiCompact.{u}
  have := isProper_descendsAlong_surjective_inf_flat_inf_quasiCompact.{u}
  exact ⟨MorphismProperty.pullback_snd_iff (P := @IsSeparated) (fpqc_hyp g),
    MorphismProperty.pullback_snd_iff (P := @IsProper) (fpqc_hyp g)⟩

/-- vuys5SNs2eQ-12211 (3:23:31) [prop] For `g` faithfully flat and quasi-compact, `f` is an open
(resp. closed, resp. quasi-compact) immersion if and only if `f'` is. Stacks 02L3, 02L6, 02L8. -/
@[buffalo "vuys5SNs2eQ-12211"]
theorem prop_12211_immersion [Surjective g] [Flat g] [QuasiCompact g] :
    (IsOpenImmersion (pullback.snd f g) ↔ IsOpenImmersion f) ∧
      (IsClosedImmersion (pullback.snd f g) ↔ IsClosedImmersion f) ∧
      (IsImmersion (pullback.snd f g) ∧ QuasiCompact (pullback.snd f g) ↔
        IsImmersion f ∧ QuasiCompact f) := by
  have : (@IsImmersion ⊓ @QuasiCompact : MorphismProperty Scheme.{u}).IsStableUnderBaseChange :=
    MorphismProperty.IsStableUnderBaseChange.inf
  exact ⟨MorphismProperty.pullback_snd_iff (P := @IsOpenImmersion) (fpqc_hyp g),
    MorphismProperty.pullback_snd_iff (P := @IsClosedImmersion) (fpqc_hyp g),
    MorphismProperty.pullback_snd_iff
      (P := (@IsImmersion ⊓ @QuasiCompact : MorphismProperty Scheme.{u})) (fpqc_hyp g)⟩

/-- vuys5SNs2eQ-14623 (4:03:43) [prop] (part) For `g` faithfully flat and quasi-compact, `f` is
quasi-affine (resp. quasi-finite, that is of finite type with finite fibres) if and only if `f'`
is. Stacks 02L7, 02VI. -/
@[buffalo "vuys5SNs2eQ-14623"]
theorem prop_14623_quasi [Surjective g] [Flat g] [QuasiCompact g] :
    (IsQuasiAffineHom (pullback.snd f g) ↔ IsQuasiAffineHom f) ∧
      ((LocallyOfFiniteType (pullback.snd f g) ∧ QuasiCompact (pullback.snd f g) ∧
          LocallyQuasiFinite (pullback.snd f g)) ↔
        (LocallyOfFiniteType f ∧ QuasiCompact f ∧ LocallyQuasiFinite f)) := by
  refine ⟨MorphismProperty.pullback_snd_iff (P := @IsQuasiAffineHom) (fpqc_hyp g), ?_⟩
  exact and_congr (prop_3040 g f).1 (and_congr (prop_2750 g f).1
    (MorphismProperty.pullback_snd_iff (P := @LocallyQuasiFinite) (fpqc_hyp g)))

/-- vuys5SNs2eQ-3624 (1:00:24) [prop] (for `F = 𝒪_X`) If `g` is faithfully flat, without any
quasi-compactness, `f` is flat if and only if `f'` is. -/
@[buffalo "vuys5SNs2eQ-3624"]
theorem prop_3624_flat [Surjective g] [Flat g] : Flat (pullback.snd f g) ↔ Flat f := by
  refine ⟨fun h => ?_, fun _ => inferInstance⟩
  have h1 : Flat (pullback.fst f g ≫ f) := by
    rw [pullback.condition]; infer_instance
  exact flat_of_comp_of_surjective_flat (pullback.fst f g) f

/-- A faithfully flat quasi-compact monomorphism is an isomorphism. -/
theorem isIso_of_mono_of_faithfullyFlat {T W : Scheme.{u}} (p : W ⟶ T) [Mono p] [Surjective p]
    [Flat p] [QuasiCompact p] : IsIso p :=
  (prop_5892 p p).1 inferInstance

/-- If `T₁`, `T₂` are subschemes of `S` and `g⁻¹(T₁) ⊂ g⁻¹(T₂)` for a faithfully flat `g`, then
`T₁ ⊂ T₂`. No quasi-compactness of `g` is needed. -/
theorem subscheme_le_of_pullback [Surjective g] [Flat g] {T₁ T₂ : Scheme.{u}} (i₁ : T₁ ⟶ S)
    (i₂ : T₂ ⟶ S) [IsImmersion i₁] [IsImmersion i₂] (h : pullback i₁ g ⟶ pullback i₂ g)
    (hh : h ≫ pullback.snd i₂ g = pullback.snd i₁ g) : ∃ k : T₁ ⟶ T₂, k ≫ i₂ = i₁ := by
  let p := pullback.fst i₁ i₂
  let s : pullback i₁ g ⟶ pullback i₁ i₂ := pullback.lift (pullback.fst i₁ g)
    (h ≫ pullback.fst i₂ g) (by
      rw [Category.assoc, pullback.condition (f := i₂), reassoc_of% hh, pullback.condition])
  have hs : s ≫ p = pullback.fst i₁ g := pullback.lift_fst _ _ _
  have : Surjective (s ≫ p) := by rw [hs]; infer_instance
  have hp : Surjective p := .of_comp s p
  have hcl : IsClosedImmersion p := by
    refine IsClosedImmersion.of_isPreimmersion p ?_
    rw [p.surjective.range_eq]
    exact isClosed_univ
  -- `p` becomes an isomorphism after the faithfully flat base change `T₁ ×_S S' ⟶ T₁`
  let q := pullback.fst i₁ g
  have hq : IsIso (pullback.snd p q) := by
    let r : pullback i₁ g ⟶ pullback p q := pullback.lift s (𝟙 _) (by rw [hs, Category.id_comp])
    have hr : r ≫ pullback.snd p q = 𝟙 _ := pullback.lift_snd _ _ _
    refine ⟨⟨r, ?_, hr⟩⟩
    rw [← cancel_mono (pullback.snd p q), Category.assoc, hr, Category.comp_id, Category.id_comp]
  have hf : Flat p := by
    refine (prop_3624_flat q p).1 inferInstance
  have : IsIso p := isIso_of_mono_of_faithfullyFlat p
  exact ⟨inv p ≫ pullback.snd i₁ i₂, by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩

/-- vuys5SNs2eQ-1166 (0:19:26) [prop] If `g : S' ⟶ S` is faithfully flat, `T ↦ g⁻¹(T)` is
injective on the subschemes of `S`: two subschemes with the same inverse image are equal, that is,
isomorphic over `S`. -/
@[buffalo "vuys5SNs2eQ-1166"]
theorem prop_1166_subscheme [Surjective g] [Flat g] {T₁ T₂ : Scheme.{u}} (i₁ : T₁ ⟶ S)
    (i₂ : T₂ ⟶ S) [IsImmersion i₁] [IsImmersion i₂] (h : pullback i₁ g ≅ pullback i₂ g)
    (hh : h.hom ≫ pullback.snd i₂ g = pullback.snd i₁ g) : ∃ k : T₁ ≅ T₂, k.hom ≫ i₂ = i₁ := by
  obtain ⟨k, hk⟩ := subscheme_le_of_pullback g i₁ i₂ h.hom hh
  obtain ⟨l, hl⟩ := subscheme_le_of_pullback g i₂ i₁ h.inv (by rw [← hh, Iso.inv_hom_id_assoc])
  exact ⟨⟨k, l, by rw [← cancel_mono i₁, Category.assoc, hl, hk, Category.id_comp],
    by rw [← cancel_mono i₂, Category.assoc, hk, hl, Category.id_comp]⟩, hk⟩

/-- vuys5SNs2eQ-10835 (3:00:35) [prop] If `g` is faithfully flat and quasi-compact,
`T ↦ g⁻¹(T)` is injective on the subschemes of `S`, and it reflects inclusions. -/
@[buffalo "vuys5SNs2eQ-10835"]
theorem prop_10835_subscheme [Surjective g] [Flat g] [QuasiCompact g] {T₁ T₂ : Scheme.{u}}
    (i₁ : T₁ ⟶ S) (i₂ : T₂ ⟶ S) [IsImmersion i₁] [IsImmersion i₂] :
    ((∃ h : pullback i₁ g ⟶ pullback i₂ g, h ≫ pullback.snd i₂ g = pullback.snd i₁ g) →
        ∃ k : T₁ ⟶ T₂, k ≫ i₂ = i₁) ∧
      ((∃ h : pullback i₁ g ≅ pullback i₂ g, h.hom ≫ pullback.snd i₂ g = pullback.snd i₁ g) →
        ∃ k : T₁ ≅ T₂, k.hom ≫ i₂ = i₁) :=
  ⟨fun ⟨h, hh⟩ => subscheme_le_of_pullback g i₁ i₂ h hh,
    fun ⟨h, hh⟩ => prop_1166_subscheme g i₁ i₂ h hh⟩

/-- A faithfully flat quasi-compact morphism has zero kernel. -/
theorem ker_eq_bot_of_faithfullyFlat {T W : Scheme.{u}} (r : W ⟶ T) [Surjective r] [Flat r]
    [QuasiCompact r] : r.ker = ⊥ := by
  rw [← Scheme.isIso_subschemeι_iff_eq_bot]
  let ι := r.ker.subschemeι
  let s : W ⟶ pullback ι r := pullback.lift r.toImage (𝟙 _) (by
    rw [Category.id_comp]; exact r.toImage_imageι)
  have hs : s ≫ pullback.snd ι r = 𝟙 _ := pullback.lift_snd _ _ _
  refine (prop_5892 r ι).1 ⟨⟨s, ?_, hs⟩⟩
  rw [← cancel_mono (pullback.snd ι r), Category.assoc, hs, Category.comp_id, Category.id_comp]

/-- The ideal of the scheme-theoretic image of a subscheme `T' ⊂ S'` in `S` has the ideal of `T'`
as inverse image, when the two inverse images of `T'` in `S'' = S' ×_S S'` are equal. -/
theorem comap_ker_eq [Surjective g] [Flat g] [QuasiCompact g] {T' : Scheme.{u}} (i' : T' ⟶ S')
    [QuasiCompact i'] (e : pullback i' (pullback.fst g g) ≅ pullback i' (pullback.snd g g))
    (he : e.hom ≫ pullback.snd _ _ = pullback.snd _ _) : (i' ≫ g).ker.comap g = i'.ker := by
  rw [← ker_pullback_snd_eq_comap_of_flat]
  let c : pullback (i' ≫ g) g ⟶ pullback i' (pullback.fst g g) :=
    pullback.lift (pullback.fst _ _) (pullback.lift (pullback.fst _ _ ≫ i') (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition])) (by rw [pullback.lift_fst])
  let c' : pullback i' (pullback.fst g g) ⟶ pullback (i' ≫ g) g :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.snd _ _) (by
      rw [Category.assoc, ← pullback.condition, ← pullback.condition_assoc])
  have hc : IsIso c := by
    refine ⟨⟨c', ?_, ?_⟩⟩
    · apply pullback.hom_ext <;> simp [c, c']
    · apply pullback.hom_ext
      · simp [c, c']
      · apply pullback.hom_ext
        · simp [c, c', pullback.condition]
        · simp [c, c']
  let r := c ≫ e.hom ≫ pullback.fst i' (pullback.snd g g)
  have hr : pullback.snd (i' ≫ g) g = r ≫ i' := by
    simp only [r, Category.assoc, pullback.condition, reassoc_of% he]
    simp [c]
  rw [hr, Scheme.Hom.ker_comp, ker_eq_bot_of_faithfullyFlat r, Scheme.IdealSheafData.map_bot]

/-- vuys5SNs2eQ-10707 (2:58:27) [prop] The exactness for subschemes: let `g : S' ⟶ S` be faithfully
flat and quasi-compact and `T' ⊂ S'` an open, closed or, more generally, retrocompact subscheme
(a quasi-compact immersion `i'`). Then `T'` is the inverse image of a subscheme `T ⊂ S` of the same
kind if and only if its two inverse images in `S'' = S' ×_S S'` are equal; `T` is then unique
(`prop_10835_subscheme`). -/
@[buffalo "vuys5SNs2eQ-10707"]
theorem prop_10707_all [Surjective g] [Flat g] [QuasiCompact g] {T' : Scheme.{u}} (i' : T' ⟶ S')
    [IsImmersion i'] [QuasiCompact i'] :
    ((∃ (T : Scheme.{u}) (i : T ⟶ S), IsImmersion i ∧ QuasiCompact i ∧
        (IsOpenImmersion i' → IsOpenImmersion i) ∧ (IsClosedImmersion i' → IsClosedImmersion i) ∧
        ∃ h : T' ≅ pullback i g, h.hom ≫ pullback.snd i g = i') ↔
      ∃ e : pullback i' (pullback.fst g g) ≅ pullback i' (pullback.snd g g),
        e.hom ≫ pullback.snd _ _ = pullback.snd _ _) := by
  constructor
  · rintro ⟨T, i, -, -, -, -, h, hh⟩
    have sq : IsPullback (h.hom ≫ pullback.fst i g) i' i g :=
      .of_iso (.of_hasPullback i g) h.symm (.refl _) (.refl _) (.refl _) (by simp)
        (by simp [← hh]) (by simp) (by simp)
    have h1 := (IsPullback.of_hasPullback i' (pullback.fst g g)).paste_horiz sq
    have h2 := (IsPullback.of_hasPullback i' (pullback.snd g g)).paste_horiz sq
    rw [pullback.condition] at h1
    exact ⟨h1.isoIsPullback _ _ h2, by simp⟩
  · rintro ⟨e, he⟩
    let I := (i' ≫ g).ker
    let k := I.subschemeι
    let π := pullback.fst k g
    let k' := pullback.snd k g
    have hker : k'.ker = i'.ker := by
      rw [ker_pullback_snd_eq_comap_of_flat, Scheme.IdealSheafData.ker_subschemeι]
      exact comap_ker_eq g i' e he
    -- `T'` is open in the inverse image of the closed subscheme `V(I)`
    let j' : T' ⟶ pullback k g := IsClosedImmersion.lift k' i' hker.le
    have hj' : j' ≫ k' = i' := IsClosedImmersion.lift_fac _ _ _
    have hopen : IsOpenImmersion j' := by
      let ε := IsClosedImmersion.lift i'.imageι k' (by
        rw [hker, Scheme.Hom.imageι, Scheme.IdealSheafData.ker_subschemeι])
      have hε : ε ≫ i'.imageι = k' := IsClosedImmersion.lift_fac _ _ _
      have : IsIso ε := IsClosedImmersion.isIso_lift _ _ (by
        rw [hker, Scheme.Hom.imageι, Scheme.IdealSheafData.ker_subschemeι])
      have h1 : j' ≫ ε = i'.toImage := by
        rw [← cancel_mono i'.imageι, Category.assoc, hε, hj', i'.toImage_imageι]
      have : IsOpenImmersion (j' ≫ ε) := by rw [h1]; infer_instance
      exact (MorphismProperty.cancel_right_of_respectsIso (P := @IsOpenImmersion) j' ε).1 this
    -- its underlying open subset descends
    have hset : pullback.fst g g ⁻¹' Set.range i' = pullback.snd g g ⁻¹' Set.range i' := by
      rw [← Scheme.Pullback.range_snd i' (pullback.fst g g),
        ← Scheme.Pullback.range_snd i' (pullback.snd g g), ← he, coe_comp, Set.range_comp,
        e.hom.surjective.range_eq, Set.image_univ]
    have hmem : ∀ z, z ∈ Set.range j' ↔ k' z ∈ Set.range i' := by
      intro z
      rw [← hj', coe_comp, Set.range_comp]
      exact (k'.isEmbedding.injective.mem_set_image).symm
    obtain ⟨O, hO, hO'⟩ := (prop_10644 π (Set.range j')).1.2 ⟨j'.isOpenEmbedding.isOpen_range, by
      ext w
      let m : pullback π π ⟶ pullback g g := pullback.map π π g g k' k' k
        pullback.condition pullback.condition
      have h1 : pullback.fst g g (m w) = k' (pullback.fst π π w) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
        exact congrArg (fun t : pullback π π ⟶ S' => t w) (pullback.lift_fst _ _ _)
      have h2 : pullback.snd g g (m w) = k' (pullback.snd π π w) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
        exact congrArg (fun t : pullback π π ⟶ S' => t w) (pullback.lift_snd _ _ _)
      rw [Set.mem_preimage, Set.mem_preimage, hmem, hmem, ← h1, ← h2]
      exact Set.ext_iff.1 hset (m w)⟩
    let U : I.subscheme.Opens := ⟨O, hO⟩
    have sq := (IsPullback.of_hasPullback U.ι π).flip.paste_horiz
      (IsPullback.of_hasPullback k g).flip
    have hr : Set.range j' = Set.range (pullback.snd U.ι π) := by
      rw [Scheme.Pullback.range_snd, Scheme.Opens.range_ι]
      exact hO'
    let a := IsOpenImmersion.isoOfRangeEq j' (pullback.snd U.ι π) hr
    have ha : a.hom ≫ pullback.snd U.ι π = j' := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
    let h : T' ≅ pullback (U.ι ≫ k) g := a ≪≫ sq.flip.isoPullback
    have hh : h.hom ≫ pullback.snd (U.ι ≫ k) g = i' := by
      rw [Iso.trans_hom, Category.assoc, IsPullback.isoPullback_hom_snd, reassoc_of% ha, hj']
    have hs : pullback.snd (U.ι ≫ k) g = h.inv ≫ i' := by rw [← hh, Iso.inv_hom_id_assoc]
    have h1 := prop_12211_immersion g (U.ι ≫ k)
    have h2 : IsImmersion (U.ι ≫ k) ∧ QuasiCompact (U.ι ≫ k) :=
      h1.2.2.1 (by rw [hs]; exact ⟨inferInstance, inferInstance⟩)
    refine ⟨U, U.ι ≫ k, h2.1, h2.2, fun _ => h1.1.1 ?_, fun _ => h1.2.1.1 ?_, h, hh⟩ <;>
      rw [hs] <;> infer_instance

end Part08

namespace Part09

/-- 3ULFIl_2Wis-21606 (6:00:06) [prop] For a faithfully flat quasi-compact base change
`g : S' ⟶ S`, being an isomorphism, a (quasi-compact) immersion or proper are properties of
morphisms which descend. Quasi-compactness of the immersion is part of the hypothesis: it is the
form in Stacks 02L8. -/
@[buffalo "3ULFIl_2Wis-21606"]
theorem prop_21606_all [Surjective g] [Flat g] [QuasiCompact g] :
    (IsIso (pullback.snd f g) → IsIso f) ∧
      (IsImmersion (pullback.snd f g) → QuasiCompact f → IsImmersion f) ∧
      (IsProper (pullback.snd f g) → IsProper f) :=
  ⟨(Part08.prop_5892 g f).1,
    fun h _ => ((Part08.prop_12211_immersion g f).2.2.1 ⟨h, inferInstance⟩).1,
    (Part08.prop_5811_all g f).2.1⟩

end Part09

end Buffalo.AG
