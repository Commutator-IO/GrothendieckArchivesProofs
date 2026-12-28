/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.TwoColimitsExistence
public import Buffalo.CategoryTheory.ToposDominating
public import Buffalo.CategoryTheory.PresentedAlgebraic
public import Mathlib.CategoryTheory.WithTerminal.Basic
import Grothendieck.Attr

/-!
# Buffalo, topos theory: exactness properties and 2-colimits by envelopes and localisation

Let `D` be a class of limits and colimits. The existence of the envelopes and of the localisations
in `Cat_D` which are used is taken as a hypothesis, as in the lectures.

## Main results

* `isPresentedBy_of_localisation`: the realisations of a diagram type `Δ` which satisfy the
  hypotheses of an exactness property are the `D`-functors on a localisation of the envelope of `Δ`;
* `DExactness.holds_iff`: the property is then a condition on these functors: they must invert
  further arrows;
* `universalSums_holds_iff`, `universalSums_iff_inverts`: the case of the universality of sums;
* `isBicolimitD_of_localization`: the 2-colimits in `Cat_D`, from those of `Cat`.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe w t v u v₀ u₀ v₁ u₁ v₂ u₂

open CategoryTheory Limits Functor

namespace Buffalo.RelativeLimits

noncomputable section

variable {D : ShapeClass.{w, t}}

/-! ## Elementary exactness properties -/

section Exactness

variable {Δ : Type u₀} [Category.{v₀} Δ]

variable (D Δ) in
/-- An elementary exactness property on the diagram type `Δ`, whose cones and cocones have their
shapes in `D`: the hypotheses, and the conclusions. -/
structure DExactness where
  /-- The cones and cocones assumed to be limits and colimits. -/
  hyp : Axioms.{w, t, w, v₀, u₀} D Δ
  /-- The cones and cocones which must be limits and colimits. -/
  concl : Axioms.{w, t, w, v₀, u₀} D Δ

/-- The exactness property holds in `C`. -/
def DExactness.Holds (P : DExactness D Δ) (C : Type u) [Category.{v} C] : Prop :=
  ∀ G : Δ ⥤ C, P.hyp.IsModel G → P.concl.IsModel G

/-- The elementary exactness property, in the sense of `Buffalo.Topos.Exactness`, attached to `P`,
if `Δ` is small. -/
def DExactness.toElementary {Δ : Type w} [SmallCategory Δ] (P : DExactness D Δ) :
    Topos.Exactness.ElementaryExactness.{w} where
  Δ := Δ
  hypLim := { ι := P.hyp.L, shape := fun l => D.limShape (P.hyp.shapeL l),
              diag := P.hyp.diagL, cone := P.hyp.cone }
  hypColim := { ι := P.hyp.M, shape := fun m => D.colimShape (P.hyp.shapeM m),
                diag := P.hyp.diagM, cocone := P.hyp.cocone }
  conclLim := { ι := P.concl.L, shape := fun l => D.limShape (P.concl.shapeL l),
                diag := P.concl.diagL, cone := P.concl.cone }
  conclColim := { ι := P.concl.M, shape := fun m => D.colimShape (P.concl.shapeM m),
                  diag := P.concl.diagM, cocone := P.concl.cocone }

lemma DExactness.toElementary_holds_iff {Δ : Type w} [SmallCategory Δ] (P : DExactness D Δ)
    (C : Type u) [Category.{v} C] : P.toElementary.Holds C ↔ P.Holds C :=
  ⟨fun h G hG => h G hG.1 hG.2, fun h G h1 h2 => h G ⟨h1, h2⟩⟩

variable {E R : Type u} [Category.{v} E] [Category.{v} R] [HasDLimits D E] {j : Δ ⥤ E}

/-- If `E` is the envelope of `Δ`, and `R` the localisation of `E` at the arrows which compare the
vertices of given cones and cocones with the limits and colimits, the `D`-functors `R ⥤ C` are the
realisations of `Δ` in `C` which send the given cones and cocones to limits and colimits. -/
theorem isPresentedBy_of_localisation (hj : IsEnvelope D j) (S : Axioms.{w, t, w, v₀, u₀} D Δ)
    {F : E ⥤ R} (hF : IsDLocalisation D (comparison S j) F) : IsPresentedBy S (j ⋙ F) where
  hasDLimits := hF.hasDLimits
  isModel := (isModel_iff S j hF.isDFunctor).2 hF.isIso_map
  exists_lift C _ _ G hG := by
    obtain ⟨r, hr, ⟨e⟩⟩ := hj.exists_lift C G
    have h : S.IsModel (j ⋙ r) :=
      ⟨fun l => let ⟨h⟩ := hG.1 l; ⟨IsLimit.mapConeEquiv e.symm h⟩,
        fun m => let ⟨h⟩ := hG.2 m; ⟨IsColimit.mapCoconeEquiv e.symm h⟩⟩
    obtain ⟨r', hr', ⟨e'⟩⟩ := hF.exists_lift C r hr ((isModel_iff S j hr).1 h)
    exact ⟨r', hr', ⟨Functor.associator _ _ _ ≪≫ isoWhiskerLeft j e' ≪≫ e⟩⟩
  bijective C _ _ r r' hr hr' :=
    (hj.bijective C _ _ (hF.isDFunctor.comp D hr) (hF.isDFunctor.comp D hr')).comp
      (hF.bijective C r r' hr hr')

/-- PqCQM3Pcl6Q-23710 (6:35:10) [prop] An elementary exactness property as a condition on functors.
Let `j : Δ ⥤ E` be the envelope of the diagram type in `Cat_D`, and `F : E ⥤ R` the localisation
of `E` at the arrows comparing the vertices of the hypotheses with the limits and colimits. For `C`
in `Cat_D`, the property holds in `C` if and only if every `D`-functor `R ⥤ C` inverts the arrows
comparing the vertices of the conclusions with the limits and colimits. The existence of the
envelope and of the localisation is a hypothesis. -/
@[buffalo "PqCQM3Pcl6Q-23710"]
theorem DExactness.holds_iff (P : DExactness D Δ) (hj : IsEnvelope D j) {F : E ⥤ R}
    (hF : IsDLocalisation D (comparison P.hyp j) F) (C : Type u) [Category.{v} C]
    [HasDLimits D C] : P.Holds C ↔ ∀ r : R ⥤ C, IsDFunctor D r →
      ∀ k, IsIso (r.map (F.map (comparison P.concl j k).hom)) := by
  have hS := isPresentedBy_of_localisation hj P.hyp hF
  constructor
  · intro h r hr
    have hFr := hF.isDFunctor.comp D hr
    exact (isModel_iff P.concl j hFr).1 (h (j ⋙ F ⋙ r) ((isModel_iff P.hyp j hFr).2 fun k =>
      have := hF.isIso_map k
      inferInstanceAs (IsIso (r.map (F.map (comparison P.hyp j k).hom)))))
  · intro h G hG
    obtain ⟨r, hr, ⟨e⟩⟩ := hS.exists_lift C G hG
    have h1 := (isModel_iff P.concl j (hF.isDFunctor.comp D hr)).2 (h r hr)
    exact ⟨fun l => let ⟨h⟩ := h1.1 l; ⟨IsLimit.mapConeEquiv e h⟩,
      fun m => let ⟨h⟩ := h1.2 m; ⟨IsColimit.mapCoconeEquiv e h⟩⟩

/-- PqCQM3Pcl6Q-23710 (6:35:10) [prop], the first half: the realisations of the diagram type which
satisfy the hypotheses are the `D`-functors on the localisation of the envelope. -/
@[buffalo "PqCQM3Pcl6Q-23710"]
def realisationsEquiv (hj : IsEnvelope D j) (S : Axioms.{w, t, w, v₀, u₀} D Δ) {F : E ⥤ R}
    (hF : IsDLocalisation D (comparison S j) F) (C : Type u) [Category.{v} C] [HasDLimits D C] :
    DFunctor D R C ≌ ObjectProperty.FullSubcategory (fun G : Δ ⥤ C => S.IsModel G) :=
  have hS := isPresentedBy_of_localisation hj S hF
  let T : DFunctor D R C ⥤ ObjectProperty.FullSubcategory (fun G : Δ ⥤ C => S.IsModel G) :=
    ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (whiskeringLeft _ _ _).obj (j ⋙ F)) fun r =>
      (isModel_iff S j (hF.isDFunctor.comp D r.property)).2 fun k =>
        have := hF.isIso_map k
        inferInstanceAs (IsIso (r.obj.map (F.map (comparison S j k).hom)))
  have : T.IsEquivalence :=
    { faithful := ⟨fun {r r'} f g h => ObjectProperty.hom_ext _
        ((hS.bijective C r.obj r'.obj r.property r'.property).1 (congrArg (fun k => k.hom) h))⟩
      full := ⟨fun {r r'} f => by
        obtain ⟨τ, hτ⟩ := (hS.bijective C r.obj r'.obj r.property r'.property).2 f.hom
        exact ⟨ObjectProperty.homMk τ, ObjectProperty.hom_ext _ hτ⟩⟩
      essSurj := ⟨fun G => by
        obtain ⟨r, hr, ⟨e⟩⟩ := hS.exists_lift C G.obj G.property
        exact ⟨⟨r, hr⟩, ⟨ObjectProperty.isoMk _ e⟩⟩⟩ }
  T.asEquivalence

end Exactness

/-! ## The universality of sums -/

section Sums

variable (I : Type w)

/-- The diagram type of the universality of sums: the family of the commutative squares
`X'_α ⟶ X_α`, `X' ⟶ X`, `α ∈ I`. -/
abbrev SumsType : Type w := WithTerminal (Discrete I) × Fin 2

namespace SumsType

variable {I}

/-- The vertex `X`. -/
abbrev x : SumsType I := (.star, 1)

/-- The vertex `X'`. -/
abbrev x' : SumsType I := (.star, 0)

/-- The vertex `X_α`. -/
abbrev part (i : I) : SumsType I := (.of ⟨i⟩, 1)

/-- The vertex `X'_α`. -/
abbrev part' (i : I) : SumsType I := (.of ⟨i⟩, 0)

/-- The arrow `X' ⟶ X`. -/
abbrev f : (x' : SumsType I) ⟶ x := (𝟙 _, homOfLE (show (0 : Fin 2) ≤ 1 from zero_le_one))

/-- The arrow `X_α ⟶ X`. -/
abbrev inj (i : I) : part i ⟶ x := (WithTerminal.starTerminal.from _, 𝟙 _)

/-- The arrow `X'_α ⟶ X'`. -/
abbrev inj' (i : I) : part' i ⟶ x' := (WithTerminal.starTerminal.from _, 𝟙 _)

/-- The arrow `X'_α ⟶ X_α`. -/
abbrev fPart (i : I) : part' i ⟶ part i := (𝟙 _, homOfLE (show (0 : Fin 2) ≤ 1 from zero_le_one))

lemma comm (i : I) : fPart i ≫ inj i = inj' i ≫ f :=
  Prod.ext (WithTerminal.starTerminal.hom_ext _ _) (Subsingleton.elim _ _)

end SumsType

open SumsType

variable {I} {a : D.LimIndex} {b : D.ColimIndex}

/-- The universality of sums as an exactness property: if the squares are Cartesian and if `X` is
the sum of the `X_α`, then `X'` is the sum of the `X'_α`. The class `D` has fibre products and the
sums indexed by `I` among its limits and colimits. -/
def universalSums (ea : D.limShape a ≌ WalkingCospan) (eb : D.colimShape b ≌ Discrete I) :
    DExactness D (SumsType I) where
  hyp :=
    { L := I
      shapeL := fun _ => a
      diagL := fun i => ea.functor ⋙ cospan (inj i) f
      cone := fun i => (PullbackCone.mk (fPart i) (inj' i) (comm i)).whisker ea.functor
      M := PUnit
      shapeM := fun _ => b
      diagM := fun _ => eb.functor ⋙ Discrete.functor part
      cocone := fun _ => (Cofan.mk (x (I := I)) inj).whisker eb.functor }
  concl :=
    { L := PEmpty
      shapeL := fun l => l.elim
      diagL := fun l => l.elim
      cone := fun l => l.elim
      M := PUnit
      shapeM := fun _ => b
      diagM := fun _ => eb.functor ⋙ Discrete.functor part'
      cocone := fun _ => (Cofan.mk (x' (I := I)) inj').whisker eb.functor }

variable (ea : D.limShape a ≌ WalkingCospan) (eb : D.colimShape b ≌ Discrete I)
  {C : Type u} [Category.{v} C]

lemma universalSums_hyp_iff (G : SumsType I ⥤ C) : (universalSums ea eb).hyp.IsModel G ↔
    (∀ i, IsPullback (G.map (fPart i)) (G.map (inj' i)) (G.map (inj i)) (G.map f)) ∧
      Nonempty (IsColimit (Cofan.mk (G.obj x) fun i => G.map (inj i))) := by
  have k₁ (i : I) : Nonempty (IsLimit (G.mapCone ((PullbackCone.mk (fPart i) (inj' i)
      (comm i)).whisker ea.functor))) ↔
        IsPullback (G.map (fPart i)) (G.map (inj' i)) (G.map (inj i)) (G.map f) := by
    have hc : G.map (fPart i) ≫ G.map (inj i) = G.map (inj' i) ≫ G.map f := by
      rw [← G.map_comp, ← G.map_comp, comm]
    have e : IsLimit (G.mapCone ((PullbackCone.mk (fPart i) (inj' i) (comm i)).whisker
        ea.functor)) ≃ IsLimit (PullbackCone.mk _ _ hc) :=
      (IsLimit.whiskerEquivalenceEquiv (s := G.mapCone (PullbackCone.mk (fPart i) (inj' i)
        (comm i))) ea).symm.trans (isLimitMapConePullbackConeEquiv G (comm i))
    exact ⟨fun ⟨h⟩ => ⟨⟨hc⟩, ⟨e h⟩⟩, fun h => ⟨e.symm h.isLimit⟩⟩
  have k₂ : IsColimit (G.mapCocone ((Cofan.mk (x (I := I)) inj).whisker eb.functor)) ≃
      IsColimit (Cofan.mk (G.obj x) fun i : I => G.map (inj i)) :=
    (IsColimit.whiskerEquivalenceEquiv (s := G.mapCocone (Cofan.mk (x (I := I)) inj)) eb).symm.trans
      (isColimitMapCoconeCofanMkEquiv G _ _)
  exact ⟨fun h => ⟨fun i => (k₁ i).1 (h.1 i), (h.2 PUnit.unit).map k₂⟩,
    fun h => ⟨fun i => (k₁ i).2 (h.1 i), fun _ => h.2.map k₂.symm⟩⟩

lemma universalSums_concl_iff (G : SumsType I ⥤ C) : (universalSums ea eb).concl.IsModel G ↔
    Nonempty (IsColimit (Cofan.mk (G.obj x') fun i => G.map (inj' i))) := by
  have k₂ : IsColimit (G.mapCocone ((Cofan.mk (x' (I := I)) inj').whisker eb.functor)) ≃
      IsColimit (Cofan.mk (G.obj x') fun i : I => G.map (inj' i)) :=
    (IsColimit.whiskerEquivalenceEquiv
      (s := G.mapCocone (Cofan.mk (x' (I := I)) inj')) eb).symm.trans
        (isColimitMapCoconeCofanMkEquiv G _ _)
  exact ⟨fun h => (h.2 PUnit.unit).map k₂, fun h => ⟨fun l => PEmpty.elim l,
    fun _ => h.map k₂.symm⟩⟩

variable (I C) in
/-- The sums indexed by `I` are universal in `C`: if `X` is the sum of the `X_α`, and if `X'_α` is
the fibre product of `X_α` and `X'` over `X`, then `X'` is the sum of the `X'_α`. -/
def SumsAreUniversal : Prop :=
  ∀ (X X' : C) (f : X' ⟶ X) (Y Y' : I → C) (c : ∀ i, Y i ⟶ X) (c' : ∀ i, Y' i ⟶ X')
    (g : ∀ i, Y' i ⟶ Y i), (∀ i, IsPullback (g i) (c' i) (c i) f) →
      Nonempty (IsColimit (Cofan.mk X c)) → Nonempty (IsColimit (Cofan.mk X' c'))

/-- A family of commutative squares as a functor to the category of arrows. -/
def realisation₀ {X X' : C} {f : X' ⟶ X} {Y Y' : I → C} {c : ∀ i, Y i ⟶ X} {c' : ∀ i, Y' i ⟶ X'}
    {g : ∀ i, Y' i ⟶ Y i} (h : ∀ i, g i ≫ c i = c' i ≫ f) :
    WithTerminal (Discrete I) ⥤ ComposableArrows C 1 :=
  WithTerminal.lift (D := ComposableArrows C 1) (Z := ComposableArrows.mk₁ f)
    (Discrete.functor fun i => ComposableArrows.mk₁ (g i))
    (fun i => ComposableArrows.homMk₁ (c' i.as) (c i.as) (h i.as)) (by
      rintro ⟨i⟩ ⟨j⟩ ⟨⟨rfl⟩⟩
      exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _))

/-- The realisation of the diagram type given by a family of commutative squares. -/
def realisation {X X' : C} {f : X' ⟶ X} {Y Y' : I → C} {c : ∀ i, Y i ⟶ X} {c' : ∀ i, Y' i ⟶ X'}
    {g : ∀ i, Y' i ⟶ Y i} (h : ∀ i, g i ≫ c i = c' i ≫ f) : SumsType I ⥤ C :=
  Functor.uncurry.obj (realisation₀ h)

/-- The exactness property `universalSums` is the universality of sums. -/
theorem universalSums_holds_iff : (universalSums ea eb).Holds C ↔ SumsAreUniversal I C := by
  constructor
  · intro H X X' f' Y Y' c c' g hg hc
    let G₀ := realisation₀ fun i => (hg i).w
    let G : SumsType I ⥤ C := Functor.uncurry.obj G₀
    have h1 (i : I) : G.map (inj i) = c i := (Category.comp_id _).trans rfl
    have h2 (i : I) : G.map (inj' i) = c' i := (Category.comp_id _).trans rfl
    have h0 (z : WithTerminal (Discrete I)) : G.map ((𝟙 z, homOfLE (show (0 : Fin 2) ≤ 1 from
        zero_le_one)) : (z, (0 : Fin 2)) ⟶ (z, 1)) = (G₀.obj z).map (homOfLE zero_le_one) :=
      (congrArg (· ≫ _) (congrArg (fun t => NatTrans.app t (0 : Fin 2)) (G₀.map_id z))).trans
        (Category.id_comp _)
    have h3 (i : I) : G.map (fPart i) = g i := h0 _
    have h4 : G.map f = f' := h0 _
    have h := H G ((universalSums_hyp_iff ea eb G).2 ⟨fun i => ?_, ?_⟩)
    · obtain ⟨h⟩ := (universalSums_concl_iff ea eb G).1 h
      exact ⟨IsColimit.ofIsoColimit h (Cofan.ext (Iso.refl _) fun i =>
        (Category.comp_id _).trans (h2 i))⟩
    · rw [h1, h2, h3, h4]
      exact hg i
    · obtain ⟨h⟩ := hc
      exact ⟨IsColimit.ofIsoColimit h (Cofan.ext (Iso.refl _) fun i =>
        (Category.comp_id _).trans (h1 i).symm)⟩
  · intro H G hG
    obtain ⟨h1, h2⟩ := (universalSums_hyp_iff ea eb G).1 hG
    exact (universalSums_concl_iff ea eb G).2 (H _ _ _ _ _ _ _ _ h1 h2)

/-- PqCQM3Pcl6Q-22678 (6:17:58) [prop] The universality of the sums indexed by `I`, expressed by
inverting arrows. Let `J` be the diagram type of the squares `X'_α ⟶ X_α`, `X' ⟶ X`, let `E` be its
envelope in `Cat_D`, and `R` the localisation of `E` at the arrows expressing that the squares are
Cartesian and that `X` is the sum of the `X_α`. For `C` in `Cat_D`, the sums are universal in `C` if
and only if every `D`-functor `R ⥤ C` inverts the canonical arrow `∐ X'_α ⟶ X'`. The existence of
the envelope and of the localisation is a hypothesis. -/
@[buffalo "PqCQM3Pcl6Q-22678"]
theorem universalSums_iff_inverts {E R : Type u} [Category.{v} E] [Category.{v} R]
    [HasDLimits D E] {j : SumsType I ⥤ E} (hj : IsEnvelope D j) {F : E ⥤ R}
    (hF : IsDLocalisation D (comparison (universalSums ea eb).hyp j) F) [HasDLimits D C] :
    SumsAreUniversal I C ↔ ∀ r : R ⥤ C, IsDFunctor D r →
      IsIso (r.map (F.map (colimit.desc ((eb.functor ⋙ Discrete.functor part') ⋙ j)
        (j.mapCocone ((Cofan.mk (x' (I := I)) inj').whisker eb.functor))))) := by
  rw [← universalSums_holds_iff ea eb, DExactness.holds_iff _ hj hF]
  refine forall₂_congr fun r _ => ⟨fun h => h (.inr PUnit.unit), fun h k => ?_⟩
  obtain l | _ := k
  · exact PEmpty.elim l
  · exact h

end Sums

/-! ## The 2-colimits in `Cat_D` from those of `Cat` -/

section Bicolimit

variable {K : Type u₁} [Category.{v₁} K] (Ψ : K ⥤ Cat.{v, u}) [∀ k, HasDLimits D (Ψ.obj k)]
  {E X : Type u} [Category.{v} E] [Category.{v} X] [HasDLimits D E]

/-- The cocartesian arrows of the Grothendieck construction. -/
def cocartesian : MorphismProperty (Grothendieck Ψ) := fun _ _ f => IsIso f.fiber

/-- The arrows of the envelope `E` of a category `L`, with functors `Ψ(k) ⥤ L` given by
`Q : ∫ Ψ ⥤ L`, which compare the images of the `D`-limits and colimits of the `Ψ(k)` with the
limits and colimits in `E`. -/
def exactnessArrows {L : Type u₂} [Category.{v₂} L] (Q : Grothendieck Ψ ⥤ L) (j : L ⥤ E) :
    (Σ k, (allImageAxioms (D := D) (𝟭 (Ψ.obj k))).L ⊕ (allImageAxioms (D := D) (𝟭 (Ψ.obj k))).M) →
      Arrow E :=
  fun k => comparison (allImageAxioms (𝟭 (Ψ.obj k.1))) (Grothendieck.ι Ψ k.1 ⋙ Q ⋙ j) k.2

variable {Ψ}

theorem isPseudoCoconeD_iff_exactnessArrows {L : Type u₂} [Category.{v₂} L]
    (Q : Grothendieck Ψ ⥤ L) [Q.IsLocalization (cocartesian Ψ)] {j : L ⥤ E} {C : Type u}
    [Category.{v} C] {r : E ⥤ C} (hr : IsDFunctor D r) :
    IsPseudoCoconeD D Ψ (Q ⋙ j ⋙ r) ↔
      ∀ i, IsIso (r.map (exactnessArrows (D := D) Ψ Q j i).hom) := by
  have hk (k : K) : IsDFunctor D (Grothendieck.ι Ψ k ⋙ Q ⋙ j ⋙ r) ↔
      ∀ i, IsIso (r.map (exactnessArrows (D := D) Ψ Q j ⟨k, i⟩).hom) :=
    (isModel_imageAxioms_iff id id (𝟭 (Ψ.obj k))
      ((Grothendieck.ι Ψ k ⋙ Q ⋙ j) ⋙ r)).symm.trans
        (isModel_iff _ (Grothendieck.ι Ψ k ⋙ Q ⋙ j) hr)
  constructor
  · rintro ⟨-, h⟩ ⟨k, i⟩
    exact (hk k).1 (h k) i
  · intro h
    refine ⟨fun {x y} f hf => ?_, fun k => (hk k).2 fun i => h ⟨k, i⟩⟩
    have : IsIso (Q.map f) := Localization.inverts Q (cocartesian Ψ) f hf
    exact inferInstanceAs (IsIso ((j ⋙ r).map (Q.map f)))

/-- PqCQM3Pcl6Q-25915 (7:11:55) [prop] The 2-colimits of `Cat_D`. Let `Ψ` be a diagram of categories
of `Cat_D`. Take its 2-colimit `L` in `Cat`, that is the localisation of `∫ Ψ` at the cocartesian
arrows; then the envelope `E` of `L` in `Cat_D`; then the localisation `X` of `E` in `Cat_D` at the
arrows which compare the images of the `D`-limits and colimits of the `Ψ(k)` with the limits and
colimits in `E`. Then `X` is the 2-colimit of `Ψ` in `Cat_D`. The existence of the envelope and of
the localisation is a hypothesis; it is proved for small diagrams of algebraic categories, `D`
small, in `exists_isBicolimitD_of_small`. -/
@[buffalo "PqCQM3Pcl6Q-25915"]
theorem isBicolimitD_of_localization {L : Type u₂} [Category.{v₂} L] (Q : Grothendieck Ψ ⥤ L)
    [Q.IsLocalization (cocartesian Ψ)] {j : L ⥤ E} (hj : IsEnvelope D j) {F : E ⥤ X}
    (hF : IsDLocalisation D (exactnessArrows (D := D) Ψ Q j) F) :
    IsBicolimitD D Ψ X (Q ⋙ j ⋙ F) where
  hasDLimits := hF.hasDLimits
  isPseudoCocone := (isPseudoCoconeD_iff_exactnessArrows Q hF.isDFunctor).2 hF.isIso_map
  exists_lift C _ _ G hG := by
    have hG' : (cocartesian Ψ).IsInvertedBy G := fun x y f hf => hG.1 f hf
    obtain ⟨r, hr, ⟨e⟩⟩ := hj.exists_lift C (Localization.lift G hG' Q)
    let e₁ : Q ⋙ j ⋙ r ≅ G := isoWhiskerLeft Q e ≪≫ Localization.fac G hG' Q
    have h : IsPseudoCoconeD D Ψ (Q ⋙ j ⋙ r) :=
      ⟨fun f hf => have := hG.1 f hf; (NatIso.isIso_map_iff e₁ f).2 this,
        fun k => (hG.2 k).of_iso D (isoWhiskerLeft _ e₁.symm)⟩
    obtain ⟨r', hr', ⟨e'⟩⟩ :=
      hF.exists_lift C r hr ((isPseudoCoconeD_iff_exactnessArrows Q hr).1 h)
    exact ⟨r', hr', ⟨isoWhiskerLeft Q (isoWhiskerLeft j e') ≪≫ e₁⟩⟩
  bijective C _ _ r r' hr hr' := by
    have := Localization.full_whiskeringLeft Q (cocartesian Ψ) C
    have := Localization.faithful_whiskeringLeft Q (cocartesian Ψ) C
    let W := (whiskeringLeft (Grothendieck Ψ) L C).obj Q
    have h : Function.Bijective
        (fun τ : j ⋙ F ⋙ r ⟶ j ⋙ F ⋙ r' => Functor.whiskerLeft Q τ) :=
      ⟨W.map_injective (X := j ⋙ F ⋙ r) (Y := j ⋙ F ⋙ r'),
        W.map_surjective (X := j ⋙ F ⋙ r) (Y := j ⋙ F ⋙ r')⟩
    exact h.comp ((hj.bijective C _ _ (hF.isDFunctor.comp D hr) (hF.isDFunctor.comp D hr')).comp
      (hF.bijective C r r' hr hr'))

end Bicolimit

end

end Buffalo.RelativeLimits
