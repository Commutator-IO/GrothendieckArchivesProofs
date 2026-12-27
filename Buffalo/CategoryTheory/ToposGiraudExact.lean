/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposInduced

/-!
# Buffalo, topos theory: Giraud's axioms and exact conservative functors

This file is ours: it is the general criterion used to see that a category of sheaves with
additional structure is a topos.

## Main results

* `isEquivRel_map_of_leftExact`: a left exact functor preserves equivalence relations;
* `isGiraudTopos_of_leftExact`: Giraud's axioms are inherited by a category `D` with a small
  separating family and a faithful conservative functor to a topos, which commutes with small
  colimits and finite limits.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace Buffalo.Topos.Exactness

open Buffalo.Topos.Part02

/-- A left exact functor preserves equivalence relations. -/
theorem isEquivRel_map_of_leftExact {D E : Type*} [Category* D] [Category* E] [HasFiniteLimits D]
    [HasFiniteLimits E] (F : D ⥤ E) [PreservesFiniteLimits F] {R Y : D} {r₁ r₂ : R ⟶ Y}
    (h : IsEquivRel r₁ r₂) : IsEquivRel (F.map r₁) (F.map r₂) where
  mono {Z} a b h₁ h₂ := by
    have hm : Mono (prod.lift r₁ r₂) := ⟨fun u v huv => h.mono u v
      (by simpa using huv =≫ prod.fst) (by simpa using huv =≫ prod.snd)⟩
    have : Mono (F.map (prod.lift r₁ r₂)) := inferInstance
    rw [← cancel_mono (F.map (prod.lift r₁ r₂)), ← cancel_mono (prodComparison F Y Y)]
    refine Limits.prod.hom_ext ?_ ?_ <;>
      simp only [Category.assoc, prodComparison_fst, prodComparison_snd, ← F.map_comp,
        prod.lift_fst, prod.lift_snd, h₁, h₂]
  refl {Z} y := by
    obtain ⟨s, h₁, h₂⟩ := h.refl (𝟙 Y)
    refine ⟨y ≫ F.map s, ?_, ?_⟩ <;> rw [Category.assoc, ← F.map_comp] <;>
      simp only [h₁, h₂, F.map_id, Category.comp_id]
  symm {Z} a := by
    obtain ⟨s, h₁, h₂⟩ := h.symm (𝟙 R)
    refine ⟨a ≫ F.map s, ?_, ?_⟩ <;> rw [Category.assoc, ← F.map_comp] <;>
      simp only [h₁, h₂, Category.id_comp]
  trans {Z} a b hab := by
    obtain ⟨s, h₁, h₂⟩ := h.trans (pullback.fst r₂ r₁) (pullback.snd r₂ r₁) pullback.condition
    have hp := (IsPullback.of_hasPullback r₂ r₁).map F
    refine ⟨hp.lift a b hab ≫ F.map s, ?_, ?_⟩
    · rw [Category.assoc, ← F.map_comp, h₁, F.map_comp, hp.lift_fst_assoc]
    · rw [Category.assoc, ← F.map_comp, h₂, F.map_comp, hp.lift_snd_assoc]

/-- Giraud's axioms are inherited by a category `D` with finite limits, small colimits and a small
separating family, which has a faithful conservative functor `F : D → E` to a topos commuting with
small colimits and with finite limits. -/
theorem isGiraudTopos_of_leftExact {D : Type*} [Category.{u} D] {E : Type*} [Category.{u} E]
    [HasFiniteLimits D] [HasColimitsOfSize.{u, u} D] (F : D ⥤ E) [PreservesFiniteLimits F]
    [F.Faithful] [F.ReflectsIsomorphisms] [PreservesColimitsOfSize.{u, u} F]
    [PreservesColimitsOfShape WalkingParallelPair F] [HasCoequalizers D]
    (hgen : ∃ (ι : Type u) (K : ι → D), IsSeparatingFamily K)
    (hE : IsGiraudTopos E) : IsGiraudTopos D := by
  rw [isGiraudTopos_iff] at hE ⊢
  have := hE.finiteLimits
  have hcop := hE.coproducts
  have : ReflectsColimitsOfSize.{u, u} F := reflectsColimits_of_reflectsIsomorphisms
  have : ReflectsColimitsOfShape WalkingParallelPair F :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  have : ReflectsLimitsOfShape WalkingCospan F :=
    reflectsLimitsOfShape_of_reflectsIsomorphisms
  have huc : ∀ {ι : Type u} {Xs : ι → D} (c : Cofan Xs), IsColimit c →
      IsColimit (Cofan.mk (F.obj c.pt) fun i => F.map (c.inj i)) := fun {ι Xs} c hc =>
    isColimitCofanMkObjOfIsColimit F _ _ hc
  refine ⟨inferInstance, ⟨fun ι => inferInstance⟩, fun {ι Xs} c hc => ?_,
    fun {ι Xs} c hc i => ?_, fun {ι Xs} c hc i j hij P a b hab => ?_,
    fun {R Y} r₁ r₂ hr => ?_, hgen⟩
  · exact IsUniversalColimit.of_mapCocone F (universal_transport
      (F := Discrete.functor Xs ⋙ F) (G := Discrete.functor fun i => F.obj (Xs i))
      (Discrete.natIso fun _ => Iso.refl _) (hE.universal_coproduct _ (huc c hc))
      (isColimitOfPreserves F hc))
  · have : Mono (F.map (c.inj i)) := hE.mono_inj _ (huc c hc) i
    exact F.mono_of_mono_map this
  · obtain ⟨hI⟩ := hE.disjoint _ (huc c hc) i j hij (F.map a) (F.map b)
      (by
        change F.map a ≫ F.map _ = F.map b ≫ F.map _
        rw [← F.map_comp, ← F.map_comp, hab])
    have : HasInitial D := inferInstance
    have h0 : IsInitial (F.obj (⊥_ D)) := initialIsInitial.isInitialObj F
    have h1 : IsIso (F.map (initial.to P)) := by
      have : F.map (initial.to P) = (h0.uniqueUpToIso hI).hom := h0.hom_ext _ _
      rw [this]
      infer_instance
    have h2 : IsIso (initial.to P) := isIso_of_reflects_iso _ F
    exact ⟨initialIsInitial.ofIso (asIso (initial.to P))⟩
  · have hr' : IsEquivRel (F.map r₁) (F.map r₂) := isEquivRel_map_of_leftExact F hr
    have hd := coequalizerIsCoequalizer r₁ r₂
    have hd' := isColimitCoforkMapOfIsColimit F (coequalizer.condition r₁ r₂) hd
    obtain ⟨hp, hu⟩ := hE.quotient_all hr' hd'
    refine ⟨_, ⟨hd⟩, IsPullback.of_map F (coequalizer.condition r₁ r₂) hp, ?_⟩
    exact IsUniversalColimit.of_mapCocone F
      (universal_transport (diagramIsoParallelPair _) hu (isColimitOfPreserves F hd))

end Buffalo.Topos.Exactness
