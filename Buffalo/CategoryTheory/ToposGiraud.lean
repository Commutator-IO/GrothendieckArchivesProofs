/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposExactness
public import Buffalo.CategoryTheory.ToposPart02d
public import Mathlib.CategoryTheory.Sites.RegularEpi
import Grothendieck.Attr

/-!
# Buffalo, topos theory: sheaves on a small site satisfy Giraud's axioms

## Main results

* `sheaf_isGiraudTopos`: the category of sheaves of sets on a small site is a topos in the sense of
  Giraud's axioms, as the lectures state them (`Part02.IsGiraudTopos`).

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 8:44:06, 9:53:11, and video
  `PqCQM3Pcl6Q`, 4:42:04
-/

@[expose] public section

universe v u

open CategoryTheory Limits Opposite TypeCat

namespace Buffalo.Topos.Exactness

open Buffalo.Topos.Part02

noncomputable section

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)

instance hasColimits_sheaf : HasColimitsOfSize.{u, u} (Sheaf J (Type u)) :=
  ⟨fun _ _ => inferInstance⟩

instance hasColimitsOfShape_sheaf (ι : Type u) :
    HasColimitsOfShape (Discrete ι) (Sheaf J (Type u)) :=
  (hasColimits_sheaf J).has_colimits_of_shape _

/-! ## Comparison of colimits of sheaves and of presheaves -/

section Comparison

variable {K : Type*} [Category* K] [HasColimitsOfShape K (Type u)] (F : K ⥤ Sheaf J (Type u))

/-- The associated sheaf of the colimit of the underlying presheaves is the colimit of sheaves. -/
def colimitIso : (presheafToSheaf J (Type u)).obj (colimit (F ⋙ sheafToPresheaf J (Type u))) ≅
    colimit F :=
  let adj := sheafificationAdjunction J (Type u)
  let e : F ≅ (F ⋙ sheafToPresheaf J (Type u)) ⋙ presheafToSheaf J (Type u) :=
    (Functor.rightUnitor F).symm ≪≫ Functor.isoWhiskerLeft F (asIso adj.counit).symm ≪≫
      (Functor.associator _ _ _).symm
  ((IsColimit.precomposeHomEquiv e _).symm
    (isColimitOfPreserves (presheafToSheaf J (Type u))
      (colimit.isColimit (F ⋙ sheafToPresheaf J (Type u))))).coconePointUniqueUpToIso
        (colimit.isColimit F)

lemma map_ι_colimitIso (k : K) :
    (presheafToSheaf J (Type u)).map (colimit.ι (F ⋙ sheafToPresheaf J (Type u)) k) ≫
      (colimitIso J F).hom =
    (sheafificationAdjunction J (Type u)).counit.app (F.obj k) ≫ colimit.ι F k := by
  let adj := sheafificationAdjunction J (Type u)
  let e : F ≅ (F ⋙ sheafToPresheaf J (Type u)) ⋙ presheafToSheaf J (Type u) :=
    (Functor.rightUnitor F).symm ≪≫ Functor.isoWhiskerLeft F (asIso adj.counit).symm ≪≫
      (Functor.associator _ _ _).symm
  have h := ((IsColimit.precomposeHomEquiv e _).symm
    (isColimitOfPreserves (presheafToSheaf J (Type u))
      (colimit.isColimit (F ⋙ sheafToPresheaf J (Type u))))).comp_coconePointUniqueUpToIso_hom
        (colimit.isColimit F) k
  rw [← cancel_epi (e.hom.app k), ← Category.assoc]
  refine h.trans ?_
  simp [e, adj]

end Comparison

/-! ## Coproducts -/

/-- In sets, the injections of a coproduct are injective, with disjoint images. -/
lemma types_coproduct {ι : Type*} {F : Discrete ι ⥤ Type u} {c : Cocone F} (hc : IsColimit c)
    (i j : ι) (x : F.obj ⟨i⟩) (y : F.obj ⟨j⟩) (h : c.ι.app ⟨i⟩ x = c.ι.app ⟨j⟩ y) :
    ∃ hij : j = i, F.map (eqToHom (congrArg Discrete.mk hij)) y = x := by
  classical
  let t : Cocone F :=
    { pt := Option (F.obj ⟨i⟩)
      ι := Discrete.natTrans fun k => ↾fun z =>
        if hk : k.as = i then some (F.map (eqToHom (Discrete.ext hk)) z) else none }
  have h1 : t.ι.app ⟨i⟩ x = t.ι.app ⟨j⟩ y := by
    rw [← hc.fac t ⟨i⟩, ← hc.fac t ⟨j⟩]
    exact congrArg (hc.desc t) h
  have h2 : t.ι.app ⟨i⟩ x = some x := by
    change (if hk : i = i then some (F.map (eqToHom (Discrete.ext hk)) x) else none) = _
    simp
  rw [h2] at h1
  change _ = (if hk : j = i then some (F.map (eqToHom (Discrete.ext hk)) y) else none) at h1
  split_ifs at h1 with hk
  exact ⟨hk, (Option.some.inj h1).symm⟩

section Coproduct

variable {ι : Type u} (Xs : ι → Sheaf J (Type u))

/-- The coproduct of the underlying presheaves, over sections. -/
def evalColimit (U : Cᵒᵖ) : IsColimit (((evaluation _ (Type u)).obj U).mapCocone
    (colimit.cocone (Discrete.functor Xs ⋙ sheafToPresheaf J (Type u)))) :=
  isColimitOfPreserves _ (colimit.isColimit _)

lemma presheaf_mono (i : ι) :
    Mono (colimit.ι (Discrete.functor Xs ⋙ sheafToPresheaf J (Type u)) ⟨i⟩) := by
  rw [NatTrans.mono_iff_mono_app]
  intro U
  rw [mono_iff_injective]
  intro x y h
  obtain ⟨_, h'⟩ := types_coproduct (evalColimit J Xs U) i i x y h
  simpa using h'.symm

lemma presheaf_disjoint {i j : ι} (hij : i ≠ j) {P : Cᵒᵖ ⥤ Type u}
    (a : P ⟶ (Discrete.functor Xs ⋙ sheafToPresheaf J (Type u)).obj ⟨i⟩)
    (b : P ⟶ (Discrete.functor Xs ⋙ sheafToPresheaf J (Type u)).obj ⟨j⟩)
    (h : a ≫ colimit.ι (Discrete.functor Xs ⋙ sheafToPresheaf J (Type u)) ⟨i⟩ =
      b ≫ colimit.ι (Discrete.functor Xs ⋙ sheafToPresheaf J (Type u)) ⟨j⟩) (U : Cᵒᵖ) :
    IsEmpty (P.obj U) := by
  refine ⟨fun x => hij ?_⟩
  exact (types_coproduct (evalColimit J Xs U) i j (a.app U x) (b.app U x)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h U) x)).choose.symm

lemma sheaf_mono_sigma (i : ι) : Mono (Sigma.ι Xs i) := by
  have := presheaf_mono J Xs i
  have h := map_ι_colimitIso J (Discrete.functor Xs) ⟨i⟩
  rw [← IsIso.inv_comp_eq] at h
  change Mono (colimit.ι (Discrete.functor Xs) ⟨i⟩)
  rw [← h]
  infer_instance

lemma sheaf_disjoint (i j : ι) (hij : i ≠ j) :
    Nonempty (IsInitial (pullback (Sigma.ι Xs i) (Sigma.ι Xs j))) := by
  let F := Discrete.functor Xs ⋙ sheafToPresheaf J (Type u)
  let P := pullback (colimit.ι F ⟨i⟩) (colimit.ι F ⟨j⟩)
  have hP : IsInitial P := evaluationJointlyReflectsColimits _ fun U =>
    (isColimitMapCoconeEmptyCoconeEquiv ((evaluation _ _).obj U) P).symm
      ((Types.initial_iff_empty _).2 (presheaf_disjoint J Xs hij (pullback.fst _ _)
      (pullback.snd _ _) pullback.condition U)).some
  let L := presheafToSheaf J (Type u)
  let ε := (sheafificationAdjunction J (Type u)).counit
  have h1 : IsInitial (L.obj P) := hP.isInitialObj L
  have h2 : IsPullback (L.map (pullback.fst (colimit.ι F ⟨i⟩) (colimit.ι F ⟨j⟩)))
      (L.map (pullback.snd _ _)) (L.map (colimit.ι F ⟨i⟩)) (L.map (colimit.ι F ⟨j⟩)) :=
    (IsPullback.of_hasPullback _ _).map L
  have hι (k : ι) : Sigma.ι Xs k ≫ (colimitIso J (Discrete.functor Xs)).inv =
      inv (ε.app (Xs k)) ≫ L.map (colimit.ι F ⟨k⟩) := by
    rw [Iso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
    exact (map_ι_colimitIso J (Discrete.functor Xs) ⟨k⟩).symm
  let q : pullback (Sigma.ι Xs i) (Sigma.ι Xs j) ⟶ L.obj P :=
    h2.lift (pullback.fst _ _ ≫ inv (ε.app (Xs i))) (pullback.snd _ _ ≫ inv (ε.app (Xs j))) (by
      rw [Category.assoc, Category.assoc, ← hι, ← hι, pullback.condition_assoc])
  have := h1.isIso_to q
  exact ⟨h1.ofIso (asIso q).symm⟩

end Coproduct

/-! ## Equivalence relations -/

/-- A right adjoint preserves equivalence relations. -/
lemma isEquivRel_map {D E : Type*} [Category* D] [Category* E] {L : D ⥤ E} {G : E ⥤ D}
    (adj : L ⊣ G) {R Y : E} {r₁ r₂ : R ⟶ Y} (h : IsEquivRel r₁ r₂) :
    IsEquivRel (G.map r₁) (G.map r₂) where
  mono {Z} a b h₁ h₂ := (adj.homEquiv _ _).symm.injective (h.mono _ _
    (by rw [← Adjunction.homEquiv_naturality_right_symm, h₁,
      Adjunction.homEquiv_naturality_right_symm])
    (by rw [← Adjunction.homEquiv_naturality_right_symm, h₂,
      Adjunction.homEquiv_naturality_right_symm]))
  refl {Z} y := by
    obtain ⟨a, h₁, h₂⟩ := h.refl ((adj.homEquiv _ _).symm y)
    refine ⟨adj.homEquiv _ _ a, ?_, ?_⟩ <;>
      rw [← Adjunction.homEquiv_naturality_right, ‹a ≫ _ = _›, Equiv.apply_symm_apply]
  symm {Z} a := by
    obtain ⟨b, h₁, h₂⟩ := h.symm ((adj.homEquiv _ _).symm a)
    refine ⟨adj.homEquiv _ _ b, ?_, ?_⟩ <;>
      rw [← Adjunction.homEquiv_naturality_right, ‹b ≫ _ = _›,
        Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
  trans {Z} a b hab := by
    obtain ⟨c, h₁, h₂⟩ := h.trans ((adj.homEquiv _ _).symm a) ((adj.homEquiv _ _).symm b)
      (by rw [← Adjunction.homEquiv_naturality_right_symm, hab,
        Adjunction.homEquiv_naturality_right_symm])
    refine ⟨adj.homEquiv _ _ c, ?_, ?_⟩ <;>
      rw [← Adjunction.homEquiv_naturality_right, ‹c ≫ _ = _›,
        Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]

/-- In sets, an equivalence relation is the kernel pair of its quotient. -/
lemma isPullback_type {R Y : Type u} {r₁ r₂ : R ⟶ Y}
    (hinj : ∀ a b : R, r₁ a = r₁ b → r₂ a = r₂ b → a = b)
    (heq : Equivalence fun x y => ∃ a, r₁ a = x ∧ r₂ a = y) {c : Cofork r₁ r₂}
    (hc : IsColimit c) : IsPullback r₁ r₂ c.π c.π := by
  rw [Types.isPullback_iff]
  refine ⟨c.condition, fun a b h => hinj a b h.1 h.2, fun y y' h => ?_⟩
  let U : Set Y := {z | ∃ a, r₁ a = y ∧ r₂ a = z}
  have hU : r₁ ⁻¹' U = r₂ ⁻¹' U := by
    ext a
    exact ⟨fun h => heq.trans h ⟨a, rfl, rfl⟩, fun h => heq.trans h (heq.symm ⟨a, rfl, rfl⟩)⟩
  have := Types.coequalizer_preimage_image_eq_of_preimage_eq r₁ r₂ c.π c.condition
    (hc.ofIsoColimit (Cofork.isoCoforkOfπ c)) U hU
  change y' ∈ U
  rw [← this]
  exact ⟨y, heq.refl y, h⟩

/-- **Equivalence relations of sheaves are effective**: an equivalence relation is the kernel pair
of its quotient. -/
theorem isPullback_sheaf {R Y : Sheaf J (Type u)} {r₁ r₂ : R ⟶ Y} (h : IsEquivRel r₁ r₂)
    {c : Cofork r₁ r₂} (hc : IsColimit c) : IsPullback r₁ r₂ c.π c.π := by
  let P := sheafToPresheaf J (Type u)
  let L := presheafToSheaf J (Type u)
  let adj := sheafificationAdjunction J (Type u)
  have hP : IsEquivRel (P.map r₁) (P.map r₂) := isEquivRel_map adj h
  let π := coequalizer.π (P.map r₁) (P.map r₂)
  -- the statement for presheaves, on sections
  have h1 : IsPullback (P.map r₁) (P.map r₂) π π := by
    refine ⟨⟨coequalizer.condition _ _⟩, ⟨evaluationJointlyReflectsLimits _ fun U => ?_⟩⟩
    let ev := (evaluation Cᵒᵖ (Type u)).obj U
    let e : ∀ (G : Cᵒᵖ ⥤ Type u), (yoneda.obj U.unop ⟶ G) ≃ ev.obj G := fun G => yonedaEquiv
    have he : ∀ {G G' : Cᵒᵖ ⥤ Type u} (k : G ⟶ G') (a : yoneda.obj U.unop ⟶ G),
        e G' (a ≫ k) = ev.map k (e G a) := fun _ _ => rfl
    have hinj : ∀ a b, ev.map (P.map r₁) a = ev.map (P.map r₁) b →
        ev.map (P.map r₂) a = ev.map (P.map r₂) b → a = b := fun a b h₁ h₂ => by
      obtain ⟨a, rfl⟩ := (e _).surjective a
      obtain ⟨b, rfl⟩ := (e _).surjective b
      rw [← he, ← he] at h₁ h₂
      rw [hP.mono a b ((e _).injective h₁) ((e _).injective h₂)]
    have heq : Equivalence fun x y => ∃ a, ev.map (P.map r₁) a = x ∧ ev.map (P.map r₂) a = y := by
      refine ⟨fun x => ?_, ?_, ?_⟩
      · obtain ⟨x, rfl⟩ := (e _).surjective x
        obtain ⟨a, h₁, h₂⟩ := hP.refl x
        exact ⟨e _ a, by rw [← he, h₁], by rw [← he, h₂]⟩
      · rintro _ _ ⟨a, rfl, rfl⟩
        obtain ⟨a, rfl⟩ := (e _).surjective a
        obtain ⟨b, h₁, h₂⟩ := hP.symm a
        exact ⟨e _ b, by rw [← he, h₁, he], by rw [← he, h₂, he]⟩
      · rintro _ _ _ ⟨a, rfl, rfl⟩ ⟨b, hab, rfl⟩
        obtain ⟨a, rfl⟩ := (e _).surjective a
        obtain ⟨b, rfl⟩ := (e _).surjective b
        rw [← he, ← he] at hab
        obtain ⟨c, h₁, h₂⟩ := hP.trans a b ((e _).injective hab).symm
        exact ⟨e _ c, by rw [← he, h₁, he], by rw [← he, h₂, he]⟩
    have hcol := isColimitOfPreserves ev (coequalizerIsCoequalizer (P.map r₁) (P.map r₂))
    have := isPullback_type hinj heq
      ((isColimitMapCoconeCoforkEquiv ev (coequalizer.condition _ _)) hcol)
    exact (isLimitMapConePullbackConeEquiv ev _).symm this.isLimit
  -- the associated sheaves
  have h2 : IsPullback (L.map (P.map r₁)) (L.map (P.map r₂)) (L.map π) (L.map π) := h1.map L
  have h3 : IsPullback r₁ r₂ (inv (adj.counit.app Y) ≫ L.map π)
      (inv (adj.counit.app Y) ≫ L.map π) := by
    refine h2.of_iso (asIso (adj.counit.app R)) (asIso (adj.counit.app Y))
      (asIso (adj.counit.app Y)) (Iso.refl _) ?_ ?_ ?_ ?_
    · exact adj.counit.naturality r₁
    · exact adj.counit.naturality r₂
    · simp
    · simp
  let s : Cofork r₁ r₂ := Cofork.ofπ (inv (adj.counit.app Y) ≫ L.map π) h3.w
  have hs : c.π ≫ hc.desc s = inv (adj.counit.app Y) ≫ L.map π :=
    hc.fac s WalkingParallelPair.one
  rw [← hs] at h3
  exact IsKernelPair.cancel_right c.condition h3

/-- The kernel pair of a morphism is an equivalence relation. -/
lemma isEquivRel_of_isPullback {D : Type*} [Category* D] {R Y Z : D} {r₁ r₂ : R ⟶ Y} {p : Y ⟶ Z}
    (h : IsPullback r₁ r₂ p p) : IsEquivRel r₁ r₂ where
  mono _ _ h₁ h₂ := h.hom_ext h₁ h₂
  refl y := ⟨h.lift y y rfl, by simp, by simp⟩
  symm a := ⟨h.lift (a ≫ r₂) (a ≫ r₁) (by simp [h.w]), by simp, by simp⟩
  trans a b hab := ⟨h.lift (a ≫ r₁) (b ≫ r₂)
    (by rw [Category.assoc, h.w, reassoc_of% hab, h.w, Category.assoc]), by simp, by simp⟩

/-- URU5jgTvjhU-9117 (2:31:57) [prop] In `Sh(X)`, as in `Set`, equivalence relations and quotients
are effective and correspond to each other: an equivalence relation is the kernel pair of its
quotient, the kernel pair of a morphism is an equivalence relation, and an epimorphism is the
quotient of its kernel pair. Stated for the sheaves of sets on any small site. -/
@[buffalo "URU5jgTvjhU-9117"]
theorem equivRel_quotient_sheaf {R Y Z : Sheaf J (Type u)} (r₁ r₂ : R ⟶ Y) (p : Y ⟶ Z) :
    (IsEquivRel r₁ r₂ → ∀ c : Cofork r₁ r₂, IsColimit c → IsPullback r₁ r₂ c.π c.π) ∧
    (∀ h : IsPullback r₁ r₂ p p, IsEquivRel r₁ r₂ ∧
      (Epi p → Nonempty (IsColimit (Cofork.ofπ p h.w)))) := by
  refine ⟨fun h c hc => isPullback_sheaf J h hc, fun h => ⟨isEquivRel_of_isPullback h, ?_⟩⟩
  intro hp
  have : IsRegularEpiCategory (Sheaf J (Type u)) := inferInstance
  have : IsRegularEpi p := IsRegularEpiCategory.regularEpiOfEpi p
  exact ⟨IsKernelPair.toCoequalizer' h⟩

/-! ## Giraud's axioms -/

/-- PqCQM3Pcl6Q-16924 (4:42:04) [thm] For a small site `C`, the category of sheaves of sets on `C`
is a topos, in the sense of Giraud's axioms (`Part02.IsGiraudTopos`): finite limits, small
coproducts, disjoint and universal, equivalence relations effective and universal, and a small
generating family. -/
@[buffalo "PqCQM3Pcl6Q-16924"]
theorem sheaf_isGiraudTopos : IsGiraudTopos (Sheaf J (Type u)) where
  finiteLimits := inferInstance
  coproducts := ⟨fun ι => hasColimitsOfShape_sheaf J ι⟩
  coproducts_universal_disjoint ι Xs :=
    ⟨isUniversalColimit_sheaf J (colimit.isColimit _),
      sheaf_mono_sigma J Xs, sheaf_disjoint J Xs⟩
  equivRel r₁ r₂ h := by
    have : HasCoequalizers (Sheaf J (Type u)) := inferInstance
    refine ⟨inferInstance, ⟨h, ?_⟩, isUniversalColimit_sheaf J (colimit.isColimit _)⟩
    exact ⟨(isPullback_sheaf J h (coequalizerIsCoequalizer r₁ r₂)).isLimit⟩
  generator := by
    refine ⟨C, fun U => (presheafToSheaf J (Type u)).obj (yoneda.obj U), fun {E F} f g h => ?_⟩
    apply Sheaf.hom_ext
    ext U x
    have := h U.unop (((sheafificationAdjunction J (Type u)).homEquiv _ _).symm
      (yonedaEquiv.symm x))
    rw [← Adjunction.homEquiv_naturality_right_symm,
      ← Adjunction.homEquiv_naturality_right_symm] at this
    have h1 := congrArg yonedaEquiv (Equiv.injective _ this)
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply] at h1
    exact h1

end

end Buffalo.Topos.Exactness
