/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposGiraud
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the induced topos `E/X` satisfies Giraud's axioms

## Main results

* `over_isGiraudTopos`: if `E` satisfies Giraud's axioms, so does `E/X`, for every object `X`.
* `isGiraudTopos_of_equivalence`: Giraud's axioms pass through an equivalence of categories.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 10:23:20, and video
  `PqCQM3Pcl6Q`, 1:43:57
-/

@[expose] public section

universe v u v' u'

open CategoryTheory Limits

namespace Buffalo.Topos.Exactness

open Buffalo.Topos.Part02

noncomputable section

section Characterization

variable {E : Type u} [Category.{v} E]

/-- Giraud's axioms without a choice of coproducts and coequalizers. -/
structure GiraudAxioms (E : Type u) [Category.{v} E] : Prop where
  finiteLimits : HasFiniteLimits E
  coproducts : HasCoproducts.{v} E
  universal_coproduct : ∀ {ι : Type v} {Xs : ι → E} (c : Cofan Xs), IsColimit c →
    IsUniversalColimit c
  mono_inj : ∀ {ι : Type v} {Xs : ι → E} (c : Cofan Xs), IsColimit c → ∀ i, Mono (c.inj i)
  disjoint : ∀ {ι : Type v} {Xs : ι → E} (c : Cofan Xs), IsColimit c → ∀ i j, i ≠ j →
    ∀ {P : E} (a : P ⟶ Xs i) (b : P ⟶ Xs j), a ≫ c.inj i = b ≫ c.inj j → Nonempty (IsInitial P)
  quotient : ∀ {R Y : E} (r₁ r₂ : R ⟶ Y), IsEquivRel r₁ r₂ →
    ∃ c : Cofork r₁ r₂, Nonempty (IsColimit c) ∧ IsPullback r₁ r₂ c.π c.π ∧ IsUniversalColimit c
  generator : ∃ (ι : Type v) (G : ι → E), IsSeparatingFamily G

/-- If the coproducts are universal, an object with a morphism to an initial object is initial. -/
lemma isInitial_of_universal
    (h : ∀ {ι : Type v} {Xs : ι → E} (c : Cofan Xs), IsColimit c → IsUniversalColimit c)
    {I A : E} (hI : IsInitial I) (f : A ⟶ I) : Nonempty (IsInitial A) := by
  let c : Cofan (PEmpty.elim : PEmpty.{v + 1} → E) := Cofan.mk I fun i => i.elim
  have hc : IsColimit c := Cofan.IsColimit.mk _ (fun s => hI.to _) (fun _ i => i.elim)
    fun _ _ _ => hI.hom_ext _ _
  let c' : Cofan (PEmpty.elim : PEmpty.{v + 1} → E) := Cofan.mk A fun i => i.elim
  obtain ⟨hc'⟩ := h c hc c' (𝟙 _) f (by ext ⟨i⟩; exact i.elim)
    (fun ⟨i⟩ => i.elim) fun ⟨i⟩ => i.elim
  refine ⟨IsInitial.ofUniqueHom (fun Y => Cofan.IsColimit.desc hc' fun i => i.elim) fun Y m =>
    Cofan.IsColimit.hom_ext hc' _ _ fun i => i.elim⟩

theorem isGiraudTopos_iff : IsGiraudTopos E ↔ GiraudAxioms E := by
  constructor
  · intro h
    have := h.finiteLimits
    have hcop := h.coproducts
    have hu : ∀ {ι : Type v} {Xs : ι → E} (c : Cofan Xs), IsColimit c → IsUniversalColimit c :=
      fun {ι Xs} c hc => (h.coproducts_universal_disjoint ι Xs).1.of_iso
        ((colimit.isColimit _).uniqueUpToIso hc)
    have hι : ∀ {ι : Type v} {Xs : ι → E} (c : Cofan Xs) (hc : IsColimit c) (i : ι),
        c.inj i ≫ (hc.coconePointUniqueUpToIso (colimit.isColimit _)).hom = Sigma.ι Xs i :=
      fun c hc i => hc.comp_coconePointUniqueUpToIso_hom _ ⟨i⟩
    refine ⟨h.finiteLimits, h.coproducts, hu, fun {ι Xs} c hc i => ?_,
      fun {ι Xs} c hc i j hij P a b hab => ?_, fun {R Y} r₁ r₂ hr => ?_, h.generator⟩
    · have := (h.coproducts_universal_disjoint ι Xs).2.1 i
      rw [← hι c hc i] at this
      exact mono_of_mono _ (hc.coconePointUniqueUpToIso (colimit.isColimit _)).hom
    · obtain ⟨hI⟩ := (h.coproducts_universal_disjoint ι Xs).2.2 i j hij
      refine isInitial_of_universal hu hI (pullback.lift a b ?_)
      rw [← hι c hc i, ← hι c hc j, reassoc_of% hab]
    · obtain ⟨_, ⟨-, ⟨hl⟩⟩, h₂⟩ := h.equivRel r₁ r₂ hr
      refine ⟨Cofork.ofπ (coequalizer.π r₁ r₂) (coequalizer.condition _ _),
        ⟨coequalizerIsCoequalizer r₁ r₂⟩, ⟨⟨coequalizer.condition _ _⟩, ⟨hl⟩⟩, ?_⟩
      exact h₂.of_iso ((colimit.isColimit _).uniqueUpToIso (coequalizerIsCoequalizer r₁ r₂))
  · intro h
    have := h.finiteLimits
    have hcop := h.coproducts
    refine ⟨h.finiteLimits, h.coproducts, fun ι Xs => ⟨h.universal_coproduct _
      (colimit.isColimit _), fun i => h.mono_inj _ (coproductIsCoproduct Xs) i, fun i j hij =>
        h.disjoint _ (coproductIsCoproduct Xs) i j hij _ _ pullback.condition⟩,
      fun {R Y} r₁ r₂ hr => ?_, h.generator⟩
    obtain ⟨c, ⟨hc⟩, hp, hu⟩ := h.quotient r₁ r₂ hr
    have : HasCoequalizer r₁ r₂ := ⟨⟨c, hc⟩⟩
    refine ⟨this, ⟨hr, ⟨?_⟩⟩, hu.of_iso (hc.uniqueUpToIso (colimit.isColimit _))⟩
    have hπ : c.π ≫ (hc.coconePointUniqueUpToIso (colimit.isColimit _)).hom =
        coequalizer.π r₁ r₂ := hc.comp_coconePointUniqueUpToIso_hom _ WalkingParallelPair.one
    refine PullbackCone.IsLimit.mk _ (fun s => hp.lift s.fst s.snd ?_) (fun s => hp.lift_fst _ _ _)
      (fun s => hp.lift_snd _ _ _) fun s m h₁ h₂ => hp.hom_ext ?_ ?_
    · rw [← cancel_mono (hc.coconePointUniqueUpToIso (colimit.isColimit _)).hom,
        Category.assoc, Category.assoc]
      exact ((congrArg (s.fst ≫ ·) hπ).trans s.condition).trans
        (congrArg (s.snd ≫ ·) hπ).symm
    · rw [h₁, hp.lift_fst]
    · rw [h₂, hp.lift_snd]

end Characterization

/-- Universality of a colimit passes to the colimits of the isomorphic diagrams. -/
lemma universal_transport {D K : Type*} [Category* D] [Category* K] {F G : K ⥤ D} (α : F ≅ G)
    {c : Cocone G} (hu : IsUniversalColimit c) {c' : Cocone F} (hc' : IsColimit c') :
    IsUniversalColimit c' :=
  (hu.precompose_isIso α.hom).of_iso ((hu.precompose_isIso α.hom).isColimit.uniqueUpToIso hc')

/-- The quotient of an equivalence relation, in any choice, is effective and universal. -/
lemma GiraudAxioms.quotient_all {E : Type u} [Category.{v} E] (hE : GiraudAxioms E) {R Y : E}
    {r₁ r₂ : R ⟶ Y} (hr : IsEquivRel r₁ r₂) {c : Cofork r₁ r₂} (hc : IsColimit c) :
    IsPullback r₁ r₂ c.π c.π ∧ IsUniversalColimit c := by
  obtain ⟨d, ⟨hd⟩, hp, hu⟩ := hE.quotient _ _ hr
  refine ⟨?_, hu.of_iso (hd.uniqueUpToIso hc)⟩
  have h : c.π ≫ (hc.coconePointUniqueUpToIso hd).hom = d.π :=
    hc.comp_coconePointUniqueUpToIso_hom hd WalkingParallelPair.one
  rw [← h] at hp
  exact IsKernelPair.cancel_right c.condition hp

/-! ## Induced topoi -/

section Induced

variable {E : Type u} [Category.{v} E]

/-- PqCQM3Pcl6Q-6237 (1:43:57) [def] For an object `X'` of a topos `E`, the induced topos `E/X'`:
the category of objects over `X'` satisfies Giraud's axioms if `E` does. (That `Top(S)/S'` is
`Top(S')` for `S'` étale over `S` is `Etale.sheafOverEquiv`.) -/
@[buffalo "PqCQM3Pcl6Q-6237"]
theorem over_isGiraudTopos (hE : IsGiraudTopos E) (X : E) : IsGiraudTopos (Over X) := by
  rw [isGiraudTopos_iff] at hE ⊢
  have := hE.finiteLimits
  have hcop := hE.coproducts
  have huc : ∀ {ι : Type v} {Xs : ι → Over X} (c : Cofan Xs), IsColimit c →
      IsColimit (Cofan.mk c.pt.left fun i => (c.inj i).left) := fun {ι Xs} c hc =>
    isColimitCofanMkObjOfIsColimit (Over.forget X) _ _ hc
  refine ⟨inferInstance, ⟨fun ι => inferInstance⟩, fun {ι Xs} c hc => ?_, fun {ι Xs} c hc i => ?_,
    fun {ι Xs} c hc i j hij P a b hab => ?_, fun {R Y} r₁ r₂ hr => ?_, ?_⟩
  · exact IsUniversalColimit.of_mapCocone (Over.forget X) (universal_transport
      (F := Discrete.functor Xs ⋙ Over.forget X) (G := Discrete.functor fun i => (Xs i).left)
      (Discrete.natIso fun _ => Iso.refl _) (hE.universal_coproduct _ (huc c hc))
      (isColimitOfPreserves (Over.forget X) hc))
  · have : Mono (c.inj i).left := hE.mono_inj _ (huc c hc) i
    exact Over.mono_of_mono_left _
  · obtain ⟨hI⟩ := hE.disjoint _ (huc c hc) i j hij a.left b.left (congrArg (·.left) hab)
    exact ⟨IsInitial.ofUniqueHom (fun Y => Over.homMk (hI.to _) (hI.hom_ext _ _))
      fun Y m => Over.OverMorphism.ext (hI.hom_ext _ _)⟩
  · have hr' : IsEquivRel r₁.left r₂.left := by
      refine ⟨fun {Z} a b h₁ h₂ => ?_, fun {Z} y => ?_, fun {Z} a => ?_, fun {Z} a b hab => ?_⟩
      · have hb : b ≫ R.hom = a ≫ R.hom := by
          rw [← Over.w r₁, ← Category.assoc, ← h₁, Category.assoc]
        exact congrArg (·.left) (hr.mono (Over.homMk a : Over.mk (a ≫ R.hom) ⟶ R)
          (Over.homMk b hb) (Over.OverMorphism.ext h₁) (Over.OverMorphism.ext h₂))
      · obtain ⟨a, h₁, h₂⟩ := hr.refl (Over.homMk y : Over.mk (y ≫ Y.hom) ⟶ Y)
        exact ⟨a.left, congrArg (·.left) h₁, congrArg (·.left) h₂⟩
      · obtain ⟨b, h₁, h₂⟩ := hr.symm (Over.homMk a : Over.mk (a ≫ R.hom) ⟶ R)
        exact ⟨b.left, congrArg (·.left) h₁, congrArg (·.left) h₂⟩
      · have hb : b ≫ R.hom = a ≫ R.hom := by
          rw [← Over.w r₁, ← Category.assoc, ← hab, Category.assoc, Over.w r₂, Over.w r₁]
        obtain ⟨c, h₁, h₂⟩ := hr.trans (Over.homMk a : Over.mk (a ≫ R.hom) ⟶ R)
          (Over.homMk b hb) (Over.OverMorphism.ext hab)
        exact ⟨c.left, congrArg (·.left) h₁, congrArg (·.left) h₂⟩
    obtain ⟨c, ⟨hc⟩, hp, hu⟩ := hE.quotient _ _ hr'
    let q : c.pt ⟶ X := hc.desc (Cofork.ofπ Y.hom (by rw [Over.w r₁, Over.w r₂]))
    have hq : c.π ≫ q = Y.hom := hc.fac _ WalkingParallelPair.one
    let π : Y ⟶ Over.mk q := Over.homMk c.π hq
    have hπ : r₁ ≫ π = r₂ ≫ π := Over.OverMorphism.ext c.condition
    have hc' : IsColimit ((Over.forget X).mapCocone (Cofork.ofπ π hπ)) :=
      (isColimitMapCoconeCoforkEquiv (Over.forget X) hπ).symm
        (hc.ofIsoColimit (Cofork.isoCoforkOfπ c))
    refine ⟨Cofork.ofπ π hπ, ⟨isColimitOfReflects _ hc'⟩, ?_, ?_⟩
    · exact IsPullback.of_map (Over.forget X) hπ hp
    · exact IsUniversalColimit.of_mapCocone (Over.forget X)
        (universal_transport (diagramIsoParallelPair _) hu hc')
  · obtain ⟨ι, G, hG⟩ := hE.generator
    refine ⟨Σ i, (G i ⟶ X), fun p => Over.mk p.2, fun {A B} f g h => ?_⟩
    ext
    refine hG _ _ fun i a => ?_
    exact congrArg (·.left) (h ⟨i, a ≫ A.hom⟩ (Over.homMk a))

/-- Giraud's axioms pass through an equivalence of categories. -/
theorem isGiraudTopos_of_equivalence {D : Type u'} [Category.{v} D] (e : E ≌ D)
    (hE : IsGiraudTopos E) : IsGiraudTopos D := by
  rw [isGiraudTopos_iff] at hE ⊢
  have := hE.finiteLimits
  have hcop := hE.coproducts
  let F := e.inverse
  have huc : ∀ {ι : Type v} {Xs : ι → D} (c : Cofan Xs), IsColimit c →
      IsColimit (Cofan.mk (F.obj c.pt) fun i => F.map (c.inj i)) := fun {ι Xs} c hc =>
    isColimitCofanMkObjOfIsColimit F _ _ hc
  refine ⟨⟨fun K _ _ =>
      Adjunction.hasLimitsOfShape_of_equivalence F⟩, ⟨fun ι =>
      Adjunction.hasColimitsOfShape_of_equivalence F⟩, fun {ι Xs} c hc => ?_,
    fun {ι Xs} c hc i => ?_, fun {ι Xs} c hc i j hij P a b hab => ?_,
    fun {R Y} r₁ r₂ hr => ?_, ?_⟩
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
    exact ⟨hI.isInitialOfObj F P⟩
  · have hr' : IsEquivRel (F.map r₁) (F.map r₂) := isEquivRel_map e.toAdjunction hr
    obtain ⟨c, ⟨hc⟩, -, -⟩ := hE.quotient _ _ hr'
    have : HasCoequalizer (F.map r₁) (F.map r₂) := ⟨⟨c, hc⟩⟩
    have : HasColimit (parallelPair r₁ r₂ ⋙ F) :=
      hasColimit_of_iso (G := parallelPair r₁ r₂ ⋙ F) (F := parallelPair (F.map r₁) (F.map r₂))
        (diagramIsoParallelPair (parallelPair r₁ r₂ ⋙ F))
    have : HasCoequalizer r₁ r₂ := Adjunction.hasColimit_of_comp_equivalence _ F
    have hd := coequalizerIsCoequalizer r₁ r₂
    have hd' := isColimitCoforkMapOfIsColimit F (coequalizer.condition r₁ r₂) hd
    obtain ⟨hp, hu⟩ := hE.quotient_all hr' hd'
    refine ⟨_, ⟨hd⟩, IsPullback.of_map F (coequalizer.condition r₁ r₂) hp, ?_⟩
    exact IsUniversalColimit.of_mapCocone F
      (universal_transport (diagramIsoParallelPair _) hu (isColimitOfPreserves F hd))
  · obtain ⟨ι, G, hG⟩ := hE.generator
    refine ⟨ι, fun i => e.functor.obj (G i), fun {A B} f g h => F.map_injective ?_⟩
    refine hG _ _ fun i a => (e.toAdjunction.homEquiv _ _).symm.injective ?_
    have := h i ((e.toAdjunction.homEquiv _ _).symm a)
    rwa [← Adjunction.homEquiv_naturality_right_symm,
      ← Adjunction.homEquiv_naturality_right_symm] at this

end Induced

end

end Buffalo.Topos.Exactness
