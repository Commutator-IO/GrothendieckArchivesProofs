/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Buffalo.CategoryTheory.Envelope
public import Buffalo.CategoryTheory.ToposPart05c
import Grothendieck.Attr

/-!
# Buffalo, topos theory: limits in a category of right fractions

Let `L : C ⥤ D` be the localization of a category with small limits at a class of arrows `W` which
has a calculus of right fractions and is stable under small fibre products, for instance the
saturation `Σ'` of a class `Σ` of arrows. We prove that `D` has small limits, that `L` commutes with
them, and that `L` is universal among the functors commuting with small limits which invert `Σ`.
Entries 4gynb9uTEE4-12473, -12667, -11886 and -258 of `docs/buffalo-topos/index.tex`.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 3:18:06–3:31:07
-/

@[expose] public section

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

open Buffalo.Topos.Part05

noncomputable section

section Fractions

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (L : C ⥤ D)
  (W : MorphismProperty C) [L.IsLocalization W] [W.HasRightCalculusOfFractions]

include W

variable {L} in
theorem exists_denominator {X Y : C} (a : L.obj X ⟶ L.obj Y) :
    ∃ (X' : C) (s : X' ⟶ X) (f : X' ⟶ Y), W s ∧ L.map s ≫ a = L.map f := by
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction L W a
  have := Localization.inverts L W _ φ.hs
  refine ⟨φ.X', φ.s, φ.f, φ.hs, ?_⟩
  rw [hφ, MorphismProperty.RightFraction.map_s_comp_map]

variable {L} in
theorem exists_common_denominator {X Y : C} (a b : L.obj X ⟶ L.obj Y) :
    ∃ (X' : C) (s : X' ⟶ X) (f g : X' ⟶ Y), W s ∧ L.map s ≫ a = L.map f ∧
      L.map s ≫ b = L.map g := by
  obtain ⟨X₁, s₁, f₁, h₁, e₁⟩ := exists_denominator W a
  obtain ⟨X₂, s₂, g, h₂, e₂⟩ := exists_denominator W (L.map s₁ ≫ b)
  refine ⟨X₂, s₂ ≫ s₁, s₂ ≫ f₁, g, W.comp_mem _ _ h₂ h₁, ?_, ?_⟩
  · rw [L.map_comp, L.map_comp, Category.assoc, e₁]
  · rw [L.map_comp, Category.assoc, e₂]

omit [W.HasRightCalculusOfFractions] in
theorem epi_map_of_mem {X Y : C} (s : X ⟶ Y) (hs : W s) : Epi (L.map s) := by
  have := Localization.inverts L W _ hs
  infer_instance

/-- The localization functor commutes with equalizers. -/
theorem localization_preservesEqualizer {X Y : C} (f g : X ⟶ Y) [HasEqualizer f g] :
    Nonempty (IsLimit (Fork.ofι (f := L.map f) (g := L.map g) (L.map (equalizer.ι f g))
      (by rw [← L.map_comp, equalizer.condition, L.map_comp]))) := by
  have hmono {Z : D} (a b : Z ⟶ L.obj (equalizer f g))
      (h : a ≫ L.map (equalizer.ι f g) = b ≫ L.map (equalizer.ι f g)) : a = b := by
    have := Localization.essSurj L W
    let e := L.objObjPreimageIso Z
    rw [← cancel_epi e.hom]
    obtain ⟨X', s, p, q, hs, hp, hq⟩ := exists_common_denominator W (e.hom ≫ a) (e.hom ≫ b)
    have := epi_map_of_mem L W s hs
    rw [← cancel_epi (L.map s), hp, hq]
    have h' : L.map (p ≫ equalizer.ι f g) = L.map (q ≫ equalizer.ι f g) := by
      rw [L.map_comp, L.map_comp, ← hp, ← hq]
      simp only [Category.assoc, h]
    obtain ⟨X'', t, ht, h''⟩ := (MorphismProperty.map_eq_iff_precomp L W _ _).1 h'
    refine (MorphismProperty.map_eq_iff_precomp L W _ _).2 ⟨X'', t, ht, ?_⟩
    rw [← cancel_mono (equalizer.ι f g), Category.assoc, Category.assoc, h'']
  have hex {Z : D} (a : Z ⟶ L.obj X) (h : a ≫ L.map f = a ≫ L.map g) :
      ∃ b : Z ⟶ L.obj (equalizer f g), b ≫ L.map (equalizer.ι f g) = a := by
    have := Localization.essSurj L W
    let e := L.objObjPreimageIso Z
    obtain ⟨X', s, k, hs, hk⟩ := exists_denominator W (e.hom ≫ a)
    have h' : L.map (k ≫ f) = L.map (k ≫ g) := by
      rw [L.map_comp, L.map_comp, ← hk]
      simp only [Category.assoc, h]
    obtain ⟨X'', t, ht, h''⟩ := (MorphismProperty.map_eq_iff_precomp L W _ _).1 h'
    have h₁ := Localization.inverts L W _ hs
    have h₂ := Localization.inverts L W _ ht
    let r : X'' ⟶ equalizer f g :=
      equalizer.lift (t ≫ k) (by rw [Category.assoc, Category.assoc, h''])
    have hr : r ≫ equalizer.ι f g = t ≫ k := equalizer.lift_ι _ _
    refine ⟨e.inv ≫ inv (L.map s) ≫ inv (L.map t) ≫ L.map r, ?_⟩
    simp only [Category.assoc]
    rw [← L.map_comp, hr, L.map_comp, IsIso.inv_hom_id_assoc, ← hk, IsIso.inv_hom_id_assoc,
      Iso.inv_hom_id_assoc]
  exact ⟨Fork.IsLimit.mk _ (fun s => (hex s.ι s.condition).choose)
    (fun s => (hex s.ι s.condition).choose_spec)
    (fun s m hm => hmono _ _ (hm.trans (hex s.ι s.condition).choose_spec.symm))⟩

/-- The localization functor commutes with the products indexed by `ι`, if `W` is stable under the
fibre products indexed by `ι`. -/
theorem localization_preservesProduct {ι : Type w} [HasLimitsOfShape (WidePullbackShape ι) C]
    (hW : ∀ {Y : C} (X : ι → C) (u : ∀ i, X i ⟶ Y), (∀ i, W (u i)) → W (WidePullback.base u))
    (X : ι → C) [HasProduct X] :
    Nonempty (IsLimit (Fan.mk (L.obj (∏ᶜ X)) (fun i => L.map (Pi.π X i)))) := by
  have := Localization.essSurj L W
  have hmono {Z : D} (a b : Z ⟶ L.obj (∏ᶜ X))
      (h : ∀ i, a ≫ L.map (Pi.π X i) = b ≫ L.map (Pi.π X i)) : a = b := by
    let e := L.objObjPreimageIso Z
    rw [← cancel_epi e.hom]
    obtain ⟨X', s, p, q, hs, hp, hq⟩ := exists_common_denominator W (e.hom ≫ a) (e.hom ≫ b)
    have := epi_map_of_mem L W s hs
    rw [← cancel_epi (L.map s), hp, hq]
    have h' (i : ι) : ∃ (X'' : C) (t : X'' ⟶ X') (_ : W t),
        t ≫ p ≫ Pi.π X i = t ≫ q ≫ Pi.π X i := by
      refine (MorphismProperty.map_eq_iff_precomp L W _ _).1 ?_
      rw [L.map_comp, L.map_comp, ← hp, ← hq]
      simp only [Category.assoc, h]
    choose X'' t ht h' using h'
    refine (MorphismProperty.map_eq_iff_precomp L W _ _).2 ⟨_, WidePullback.base t, hW X'' t ht, ?_⟩
    refine Pi.hom_ext _ _ (fun i => ?_)
    rw [← WidePullback.π_arrow t i]
    simp only [Category.assoc, h']
  have hex {Z : D} (a : ∀ i, Z ⟶ L.obj (X i)) :
      ∃ b : Z ⟶ L.obj (∏ᶜ X), ∀ i, b ≫ L.map (Pi.π X i) = a i := by
    let e := L.objObjPreimageIso Z
    choose X' s k hs hk using fun i => exists_denominator W (e.hom ≫ a i)
    have h₁ := Localization.inverts L W _ (hW X' s hs)
    refine ⟨e.inv ≫ inv (L.map (WidePullback.base s)) ≫
      L.map (Pi.lift (fun i => WidePullback.π s i ≫ k i)), fun i => ?_⟩
    have hπ : Pi.lift (fun i => WidePullback.π s i ≫ k i) ≫ Pi.π X i =
        WidePullback.π s i ≫ k i := by simp
    simp only [Category.assoc]
    rw [← L.map_comp, hπ, L.map_comp, ← hk, ← L.map_comp_assoc, WidePullback.π_arrow,
      IsIso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  exact ⟨Fan.IsLimit.mk _ (fun s => (hex s.proj).choose) (fun s => (hex s.proj).choose_spec)
    (fun s m hm => hmono _ _ (fun i => (hm i).trans ((hex s.proj).choose_spec i).symm))⟩

/-- Every pair of arrows of `D` is isomorphic to the image of a pair of arrows of `C`. -/
theorem exists_parallelPair_iso {A B : D} (a b : A ⟶ B) :
    ∃ (X Y : C) (f g : X ⟶ Y), Nonempty (parallelPair f g ⋙ L ≅ parallelPair a b) := by
  have := Localization.essSurj L W
  let eA := L.objObjPreimageIso A
  let eB := L.objObjPreimageIso B
  obtain ⟨X', s, f, g, hs, hf, hg⟩ :=
    exists_common_denominator W (eA.hom ≫ a ≫ eB.inv) (eA.hom ≫ b ≫ eB.inv)
  have := Localization.inverts L W _ hs
  refine ⟨X', _, f, g, ⟨NatIso.ofComponents (fun j => match j with
    | .zero => asIso (L.map s) ≪≫ eA
    | .one => eB) ?_⟩⟩
  rintro _ _ (_ | _ | _)
  · change L.map f ≫ eB.hom = (L.map s ≫ eA.hom) ≫ a
    rw [← hf]
    simp
  · change L.map g ≫ eB.hom = (L.map s ≫ eA.hom) ≫ b
    rw [← hg]
    simp
  · simp

theorem localization_preservesEqualizers [HasEqualizers C] :
    PreservesLimitsOfShape WalkingParallelPair L where
  preservesLimit {K} := by
    have (X Y : C) (f g : X ⟶ Y) : PreservesLimit (parallelPair f g) L := by
      obtain ⟨t⟩ := localization_preservesEqualizer L W f g
      exact preservesLimit_of_preserves_limit_cone (equalizerIsEqualizer f g)
        ((isLimitMapConeForkEquiv L (equalizer.condition f g)).symm t)
    exact preservesLimit_of_iso_diagram L (diagramIsoParallelPair K).symm

include L in
theorem localization_hasEqualizers [HasEqualizers C] : HasEqualizers D := by
  have := localization_preservesEqualizers L W
  have (A B : D) (a b : A ⟶ B) : HasLimit (parallelPair a b) := by
    obtain ⟨X, Y, f, g, ⟨e⟩⟩ := exists_parallelPair_iso L W a b
    exact hasLimit_of_iso e
  exact hasEqualizers_of_hasLimit_parallelPair D

section Products

variable {ι : Type w} [HasLimitsOfShape (WidePullbackShape ι) C]
  (hW : ∀ {Y : C} (X : ι → C) (u : ∀ i, X i ⟶ Y), (∀ i, W (u i)) → W (WidePullback.base u))
  [HasProductsOfShape ι C]

include hW in
theorem localization_preservesProducts : PreservesLimitsOfShape (Discrete ι) L where
  preservesLimit {K} := by
    have (X : ι → C) : PreservesLimit (Discrete.functor X) L := by
      obtain ⟨t⟩ := localization_preservesProduct L W hW X
      exact preservesLimit_of_preserves_limit_cone (productIsProduct X)
        ((isLimitMapConeFanMkEquiv L X (Pi.π X)).symm t)
    exact preservesLimit_of_iso_diagram L Discrete.natIsoFunctor.symm

omit [W.HasRightCalculusOfFractions] [HasLimitsOfShape (WidePullbackShape ι) C]
  [HasProductsOfShape ι C] in
theorem exists_discrete_iso (K : Discrete ι ⥤ D) :
    ∃ K' : Discrete ι ⥤ C, Nonempty (K' ⋙ L ≅ K) := by
  have := Localization.essSurj L W
  exact ⟨Discrete.functor (fun i => L.objPreimage (K.obj ⟨i⟩)),
    ⟨Discrete.natIso (fun i => L.objObjPreimageIso (K.obj i))⟩⟩

include L hW in
theorem localization_hasProducts : HasProductsOfShape ι D := by
  have := localization_preservesProducts L W hW
  refine ⟨fun K => ?_⟩
  obtain ⟨K', ⟨e⟩⟩ := exists_discrete_iso L W K
  exact hasLimit_of_iso e

end Products

/-- 4gynb9uTEE4-12667 (3:31:07) [prop] If `C` has small limits and `W` has a calculus of right
fractions and is stable under small fibre products (as is the saturation `Σ'`), `C[W⁻¹]` has small
products, images of those of `C`, and small limits, and `C ⥤ C[W⁻¹]` commutes with them. -/
@[buffalo "4gynb9uTEE4-12667"]
theorem localization_limits [HasLimitsOfSize.{w, w} C]
    (hW : ∀ {ι : Type w} {Y : C} (X : ι → C) (u : ∀ i, X i ⟶ Y), (∀ i, W (u i)) →
      W (WidePullback.base u)) :
    HasLimitsOfSize.{w, w} D ∧ PreservesLimitsOfSize.{w, w} L := by
  have : HasFiniteLimits C := hasFiniteLimits_of_hasLimitsOfSize.{w, w} C
  have h₁ := localization_hasEqualizers L W
  have h₂ := localization_preservesEqualizers L W
  have h₃ : HasProducts.{w} D := ⟨fun ι => localization_hasProducts (ι := ι) L W hW⟩
  have h₄ (ι : Type w) : PreservesLimitsOfShape (Discrete ι) L :=
    localization_preservesProducts L W hW
  exact ⟨has_limits_of_hasEqualizers_and_products,
    preservesLimits_of_preservesEqualizers_and_products L⟩

omit W [L.IsLocalization W] [W.HasRightCalculusOfFractions] in
variable {E : Type u₃} [Category.{v₃} E] {L} in
theorem preservesLimit_of_comp {J : Type w} [Category.{v} J] (K : J ⥤ C) [HasLimit K]
    [PreservesLimit K L] (G : D ⥤ E) [PreservesLimit K (L ⋙ G)] : PreservesLimit (K ⋙ L) G :=
  preservesLimit_of_preserves_limit_cone (isLimitOfPreserves L (limit.isLimit K))
    (isLimitOfPreserves (L ⋙ G) (limit.isLimit K))

/-- A functor `G : C[W⁻¹] ⥤ E` commutes with small limits if its restriction to `C` does. -/
theorem preservesLimits_of_comp [HasLimitsOfSize.{w, w} C]
    (hW : ∀ {ι : Type w} {Y : C} (X : ι → C) (u : ∀ i, X i ⟶ Y), (∀ i, W (u i)) →
      W (WidePullback.base u)) {E : Type u₃} [Category.{v₃} E] (G : D ⥤ E)
    [PreservesLimitsOfSize.{w, w} (L ⋙ G)] : PreservesLimitsOfSize.{w, w} G := by
  obtain ⟨_, _⟩ := localization_limits L W hW
  have : HasFiniteLimits C := hasFiniteLimits_of_hasLimitsOfSize.{w, w} C
  have : HasFiniteLimits D := hasFiniteLimits_of_hasLimitsOfSize.{w, w} D
  have := localization_preservesEqualizers L W
  have h₁ : PreservesFiniteLimits (L ⋙ G) :=
    PreservesLimitsOfSize.preservesFiniteLimits.{w, w} _
  have h₂ : PreservesLimitsOfShape WalkingParallelPair G := ⟨fun {K} => by
    obtain ⟨X, Y, f, g, ⟨e⟩⟩ := exists_parallelPair_iso L W (K.map WalkingParallelPairHom.left)
      (K.map WalkingParallelPairHom.right)
    have := preservesLimit_of_comp (parallelPair f g) (L := L) G
    exact preservesLimit_of_iso_diagram G (e ≪≫ (diagramIsoParallelPair K).symm)⟩
  have h₃ (ι : Type w) : PreservesLimitsOfShape (Discrete ι) G := ⟨fun {K} => by
    obtain ⟨K', ⟨e⟩⟩ := exists_discrete_iso L W K
    have := preservesLimit_of_comp K' (L := L) G
    exact preservesLimit_of_iso_diagram G e⟩
  exact preservesLimits_of_preservesEqualizers_and_products G

end Fractions

/-! ## The saturation of a class of arrows -/

section Saturation

variable {C : Type u} [Category.{v} C] (W : MorphismProperty C)

section Finite

/-- The saturation of `W` relative to the finite limits: the arrows inverted by every left exact
functor inverting `W` (in the universes of `C`). -/
def lexSaturation : MorphismProperty C := fun _ _ f =>
  ∀ (D : Type u) [Category.{v} D] (F : C ⥤ D), PreservesFiniteLimits F →
    W.IsInvertedBy F → IsIso (F.map f)

variable [HasFiniteLimits C]

instance : (lexSaturation W).HasRightCalculusOfFractions where
  id_mem _ := fun _ _ _ _ _ => inferInstance
  comp_mem _ _ hf hg := fun D _ F hF hW => by
    have := hf D F hF hW
    have := hg D F hF hW
    rw [F.map_comp]
    infer_instance
  exists_rightFraction X Y φ :=
    ⟨⟨pullback.fst φ.f φ.s, fun D _ F hF hW => by
      have := φ.hs D F hF hW
      exact ((IsPullback.of_hasPullback φ.f φ.s).map F).isIso_fst_of_isIso,
      pullback.snd φ.f φ.s⟩, pullback.condition⟩
  ext X Y Y' f₁ f₂ s hs hf := by
    refine ⟨equalizer f₁ f₂, equalizer.ι f₁ f₂, ?_, equalizer.condition f₁ f₂⟩
    intro D _ F hF hW
    have := hs D F hF hW
    rw [← map_eq_iff_isIso_map_ι]
    rw [← cancel_mono (F.map s), ← F.map_comp, ← F.map_comp, hf]

theorem lexSaturation_widePullback {ι : Type} [Finite ι] {Y : C} (X : ι → C)
    (f : ∀ i, X i ⟶ Y) (hf : ∀ i, lexSaturation W (f i)) :
    lexSaturation W (WidePullback.base f) := by
  intro D _ F hF hW
  have := Fintype.ofFinite ι
  have hi : ∀ i, IsIso (F.map (f i)) := fun i => hf i D F hF hW
  have hc := isLimitOfPreserves F (limit.isLimit (WidePullbackShape.wideCospan Y X f))
  let s : Cone (WidePullbackShape.wideCospan Y X f ⋙ F) :=
    WidePullbackShape.mkCone (𝟙 (F.obj Y)) (fun i => inv (F.map (f i))) (fun i => by simp)
  refine ⟨⟨hc.lift s, ?_, ?_⟩⟩
  · apply hc.hom_ext
    rintro (_ | i)
    · simp only [Category.assoc, hc.fac, Category.id_comp]
      dsimp [s, WidePullbackShape.mkCone]
      rw [Category.comp_id]
    · simp only [Category.assoc, hc.fac, Category.id_comp]
      dsimp [s, WidePullbackShape.mkCone]
      rw [IsIso.comp_inv_eq, ← F.map_comp]
      congr 1
      exact (WidePullback.π_arrow f i).symm
  · exact hc.fac s none

/-- 4gynb9uTEE4-12473 (3:27:53) [prop] If `C` has finite limits and `Σ'` is the saturation of `Σ`
relative to them, `C[Σ'⁻¹]` has finite limits, and the localization functor is left exact. -/
@[buffalo "4gynb9uTEE4-12473"]
theorem localization_finiteLimits {D : Type u₂} [Category.{v₂} D] (L : C ⥤ D)
    [L.IsLocalization (lexSaturation W)] : HasFiniteLimits D ∧ PreservesFiniteLimits L := by
  have h₁ := localization_hasEqualizers L (lexSaturation W)
  have h₂ := localization_preservesEqualizers L (lexSaturation W)
  have h₃ (n : ℕ) : HasProductsOfShape (Fin n) D :=
    localization_hasProducts L (lexSaturation W) (lexSaturation_widePullback W)
  have h₄ (n : ℕ) : PreservesLimitsOfShape (Discrete (Fin n)) L :=
    localization_preservesProducts L (lexSaturation W) (lexSaturation_widePullback W)
  have : HasFiniteProducts D := ⟨h₃⟩
  have : PreservesFiniteProducts L := ⟨h₄⟩
  exact ⟨hasFiniteLimits_of_hasEqualizers_and_finite_products,
    preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts L⟩

end Finite

variable [HasLimitsOfSize.{v, v} C] {D : Type u₂} [Category.{v₂} D] (L : C ⥤ D)
  [L.IsLocalization (saturation W)]

instance : (saturation W).HasRightCalculusOfFractions :=
  have : HasFiniteLimits C := hasFiniteLimits_of_hasLimitsOfSize.{v, v} C
  saturation_hasRightCalculusOfFractions W

include W in
/-- 4gynb9uTEE4-11886 (3:18:06) [prop] Let `C` have small limits and `Σ'` be the saturation of a
class `Σ` of arrows. The category of fractions `D = C[Σ'⁻¹]` has small limits, `L : C ⥤ D` commutes
with them ... (The smallness of the sets of arrows of `D` is another question, cf.
4gynb9uTEE4-12928.) -/
@[buffalo "4gynb9uTEE4-11886"]
theorem localization_saturation_limits :
    HasLimitsOfSize.{v, v} D ∧ PreservesLimitsOfSize.{v, v} L :=
  localization_limits L (saturation W) (fun X f hf => saturation_widePullback W X f hf)

/-- ... and `L` is universal: restriction along `L` is an equivalence between the functors `D ⥤ E`
commuting with small limits and the functors `C ⥤ E` commuting with small limits which invert the
arrows of `Σ`. -/
@[buffalo "4gynb9uTEE4-11886"]
theorem localization_saturation_universal (E : Type u) [Category.{v} E] :
    ∃ h, (restrict L (fun G : D ⥤ E => PreservesLimitsOfSize.{v, v} G)
      (fun F => PreservesLimitsOfSize.{v, v} F ∧ W.IsInvertedBy F) h).IsEquivalence := by
  obtain ⟨_, hL⟩ := localization_saturation_limits W L
  refine ⟨fun G _ => ⟨comp_preservesLimits _ _, fun X Y f hf => ?_⟩, ?_⟩
  · have := Localization.inverts L (saturation W) _ (le_saturation W _ hf)
    exact inferInstanceAs (IsIso (G.map (L.map f)))
  · have h₁ := (inferInstance : (Localization.whiskeringLeftFunctor' L (saturation W) E).Full)
    have h₂ := (inferInstance : (Localization.whiskeringLeftFunctor' L (saturation W) E).Faithful)
    exact
      { full := ⟨fun f => ⟨ObjectProperty.homMk (h₁.map_surjective f.hom).choose,
          ObjectProperty.hom_ext _ (h₁.map_surjective f.hom).choose_spec⟩⟩
        faithful := ⟨fun h => ObjectProperty.hom_ext _
          (h₂.map_injective (congrArg (fun t => t.hom) h))⟩
        essSurj := ⟨fun F => by
          have hF : (saturation W).IsInvertedBy F.obj :=
            fun X Y f hf => hf E F.obj F.property.1 F.property.2
          let G := Localization.lift F.obj hF L
          have e : L ⋙ G ≅ F.obj := Localization.fac F.obj hF L
          have := F.property.1
          have : PreservesLimitsOfSize.{v, v} (L ⋙ G) := preservesLimits_of_natIso e.symm
          exact ⟨⟨G, preservesLimits_of_comp L (saturation W)
              (fun X f hf => saturation_widePullback W X f hf) G⟩,
            ⟨ObjectProperty.isoMk _ e⟩⟩⟩ }

omit [HasLimitsOfSize.{v, v} C] in
/-- 4gynb9uTEE4-258 (0:04:18) [prop] For `Δ` = categories with small limits, the localization of `C`
in `Δ` at `Σ`, that is, `C ⥤ C[Σ'⁻¹]` by `localization_saturation_universal`, is bijective on
objects: adding axioms adds arrows, not constructions. -/
@[buffalo "4gynb9uTEE4-258"]
theorem localization_saturation_bijective_obj :
    Function.Bijective (saturation W).Q.obj :=
  (funext (Localization.Construction.objEquiv_apply (saturation W))) ▸
    (Localization.Construction.objEquiv (saturation W)).bijective

end Saturation

end

end Buffalo.Topos.Envelope
