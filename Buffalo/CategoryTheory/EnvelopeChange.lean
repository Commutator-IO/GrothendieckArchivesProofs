/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.OppositeAlgebraic
public import Buffalo.CategoryTheory.Saturation
import Grothendieck.Attr

/-!
# Envelopes and localisation: enlarging `D`, adding arrows, imposing equalities

Let `A` be a category with a family of cones and cocones of shapes in `D`, `j : A ⥤ E` the envelope
of `A` in `Cat_D`, and `F : E ⥤ R` the localisation of `E` at the comparison arrows of these cones
and cocones. Then `j ⋙ F` presents `R` (`IsPresentedBy.of_envelope`): the `D`-functors `R ⥤ C` are
the functors `A ⥤ C` which send the cones to limits and the cocones to colimits. No smallness is
needed: the envelope and the localisation are supposed to exist.

## Main results

* `isRelativeEnvelope_of_envelope`: for a subfamily `D₀` of `D` and `R` in `Cat_{D₀}`, the
  restriction to `Cat_D` of the theory represented by `R` is represented by the localisation `R'`,
  at the comparison arrows of the limits and colimits of `R` with shapes in `D₀`, of the envelope of
  `R` in `Cat_D`;
* `isDAlgebraic_restriction`: for `D₀` small, this restriction sends algebraic theories to
  algebraic theories;
* `isArrowAdjunction_of_envelope`: the theory obtained from `T_R` by adding a family `H` of arrows
  is represented by the localisation of the envelope of the category `R[H]`;
* `quotient_isDEqualisation`, `isDEqualisation_of_envelope`: the same for a family of pairs of
  arrows made equal, `R[H]` being replaced by a quotient category.

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 9:04:24, 9:32:49, and video
  `4gynb9uTEE4`, 2:50:40, 2:52:50, 2:56:04
-/

@[expose] public section

universe w t ℓ ℓ₁ v u v₀ u₀

open CategoryTheory Limits Functor

namespace Buffalo.RelativeLimits

noncomputable section

variable {D : ShapeClass.{w, t}}

/-! ## Presentation by an envelope and a localisation -/

section Presentation

variable {A : Type u₀} [Category.{v₀} A] (S : Axioms.{w, t, ℓ, v₀, u₀} D A) {E R : Type u}
  [Category.{v} E] [Category.{v} R] {j : A ⥤ E} {F : E ⥤ R} [HasDLimits D E]

/-- The localisation of the envelope of `A` at the comparison arrows of the axioms is presented by
`A` and the axioms. -/
theorem IsPresentedBy.of_envelope (hj : IsEnvelope D j)
    (hF : IsDLocalisation D (comparison S j) F) : IsPresentedBy S (j ⋙ F) where
  hasDLimits := hF.hasDLimits
  isModel := (isModel_iff S _ hF.isDFunctor).2 hF.isIso_map
  exists_lift C _ _ G hG := by
    obtain ⟨r, hr, ⟨e⟩⟩ := hj.exists_lift C G
    obtain ⟨r', hr', ⟨e'⟩⟩ := hF.exists_lift C r hr ((isModel_iff S _ hr).1 (hG.of_iso e.symm))
    exact ⟨r', hr', ⟨Functor.associator _ _ _ ≪≫ isoWhiskerLeft j e' ≪≫ e⟩⟩
  bijective C _ _ r r' hr hr' :=
    (hj.bijective C _ _ (hF.isDFunctor.comp D hr) (hF.isDFunctor.comp D hr')).comp
      (hF.bijective C r r' hr hr')

end Presentation

/-! ## The limits and colimits of a category as axioms -/

/-- A subfamily of the class `D`, given by a family of its limits and a family of its colimits. -/
abbrev ShapeClass.sub (D : ShapeClass.{w, t}) {L₀ M₀ : Type ℓ₁} (a : L₀ → D.LimIndex)
    (b : M₀ → D.ColimIndex) : ShapeClass.{w, ℓ₁} where
  LimIndex := L₀
  limShape i := D.limShape (a i)
  limCat i := D.limCat (a i)
  ColimIndex := M₀
  colimShape i := D.colimShape (b i)
  colimCat i := D.colimCat (b i)

section Sub

variable {L₀ M₀ : Type ℓ₁} (a : L₀ → D.LimIndex) (b : M₀ → D.ColimIndex)

/-- The images by `H : R ⥤ A` of all the limits and colimits of `R` with shapes in the subfamily. -/
def imageAxioms {R : Type u} [Category.{v} R] [HasDLimits (D.sub a b) R] {A : Type u₀}
    [Category.{v₀} A] (H : R ⥤ A) : Axioms D A where
  L := ULift.{max w u v ℓ₁} (Σ i, D.limShape (a i) ⥤ R)
  shapeL l := a l.down.1
  diagL l := l.down.2 ⋙ H
  cone l :=
    have : HasLimitsOfShape (D.limShape (a l.down.1)) R :=
      HasDLimits.hasLimitsOfShape (D := D.sub a b) l.down.1
    H.mapCone (limit.cone l.down.2)
  M := ULift.{max w u v ℓ₁} (Σ i, D.colimShape (b i) ⥤ R)
  shapeM m := b m.down.1
  diagM m := m.down.2 ⋙ H
  cocone m :=
    have : HasColimitsOfShape (D.colimShape (b m.down.1)) R :=
      HasDLimits.hasColimitsOfShape (D := D.sub a b) m.down.1
    H.mapCocone (colimit.cocone m.down.2)

theorem nonempty_isLimit {K : Type w} [SmallCategory K] {R : Type u} [Category.{v} R]
    [HasLimitsOfShape K R] {C : Type u} [Category.{v} C] {G : R ⥤ C}
    (_ : PreservesLimitsOfShape K G) (F : K ⥤ R) :
    Nonempty (IsLimit (G.mapCone (limit.cone F))) :=
  ⟨isLimitOfPreserves G (limit.isLimit F)⟩

theorem nonempty_isColimit {K : Type w} [SmallCategory K] {R : Type u} [Category.{v} R]
    [HasColimitsOfShape K R] {C : Type u} [Category.{v} C] {G : R ⥤ C}
    (_ : PreservesColimitsOfShape K G) (F : K ⥤ R) :
    Nonempty (IsColimit (G.mapCocone (colimit.cocone F))) :=
  ⟨isColimitOfPreserves G (colimit.isColimit F)⟩

variable {R : Type u} [Category.{v} R] [HasDLimits (D.sub a b) R] {A : Type u₀}
  [Category.{v₀} A] (H : R ⥤ A) {C : Type u} [Category.{v} C]

theorem isModel_imageAxioms_iff (G : A ⥤ C) :
    (imageAxioms a b H).IsModel G ↔ IsDFunctor (D.sub a b) (H ⋙ G) := by
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨fun i => ⟨fun {F} => ?_⟩, fun i => ⟨fun {F} => ?_⟩⟩
    · have : HasLimitsOfShape (D.limShape (a i)) R :=
        HasDLimits.hasLimitsOfShape (D := D.sub a b) i
      exact preservesLimit_of_preserves_limit_cone (limit.isLimit F) (h ⟨i, F⟩).some
    · have : HasColimitsOfShape (D.colimShape (b i)) R :=
        HasDLimits.hasColimitsOfShape (D := D.sub a b) i
      exact preservesColimit_of_preserves_colimit_cocone (colimit.isColimit F) (h' ⟨i, F⟩).some
  · rintro ⟨h, h'⟩
    refine ⟨fun l => ?_, fun m => ?_⟩
    · have : HasLimitsOfShape (D.limShape (a l.down.1)) R :=
        HasDLimits.hasLimitsOfShape (D := D.sub a b) l.down.1
      exact nonempty_isLimit (G := H ⋙ G) (h l.down.1) l.down.2
    · have : HasColimitsOfShape (D.colimShape (b m.down.1)) R :=
        HasDLimits.hasColimitsOfShape (D := D.sub a b) m.down.1
      exact nonempty_isColimit (G := H ⋙ G) (h' m.down.1) m.down.2

end Sub

/-! ## Enlarging `D` -/

section Enlarge

variable {L₀ M₀ : Type ℓ₁} (a : L₀ → D.LimIndex) (b : M₀ → D.ColimIndex) {R E R' : Type u}
  [Category.{v} R] [Category.{v} E] [Category.{v} R'] [HasDLimits (D.sub a b) R] [HasDLimits D E]

/-- 4gynb9uTEE4-10370 (2:52:50) and 4gynb9uTEE4-10564 (2:56:04) [prop] Let `D₀` be a subfamily of
`D`, `R` a category of `Cat_{D₀}`, `E` its envelope in `Cat_D`, and `R'` the localisation of `E` at
the comparison arrows of the limits and colimits of `R` with shapes in `D₀`. Then `R'` represents
the restriction to `Cat_D` of the theory represented by `R`:
`Hom_D(R', C) ≌ Hom_{D₀}(R, C)` for every `C` in `Cat_D`. -/
@[buffalo "4gynb9uTEE4-10370", buffalo "4gynb9uTEE4-10564"]
theorem isRelativeEnvelope_of_envelope {j : R ⥤ E} (hj : IsEnvelope D j) {F : E ⥤ R'}
    (hF : IsDLocalisation D (comparison (imageAxioms a b (𝟭 R)) j) F) :
    IsRelativeEnvelope (D.sub a b) D (j ⋙ F) :=
  have h := IsPresentedBy.of_envelope _ hj hF
  { hasDLimits := h.hasDLimits
    isDFunctor := (isModel_imageAxioms_iff a b (𝟭 R) _).1 h.isModel
    exists_lift := fun C _ _ G hG =>
      h.exists_lift C G ((isModel_imageAxioms_iff a b (𝟭 R) G).2 hG)
    bijective := h.bijective }

/-- Cones and cocones with shapes in the subfamily, with shapes in `D`. -/
def Axioms.push {A : Type u₀} [Category.{v₀} A] (S : Axioms.{w, ℓ₁, ℓ, v₀, u₀} (D.sub a b) A) :
    Axioms.{w, t, ℓ, v₀, u₀} D A where
  L := S.L
  shapeL l := a (S.shapeL l)
  diagL := S.diagL
  cone := S.cone
  M := S.M
  shapeM m := b (S.shapeM m)
  diagM := S.diagM
  cocone := S.cocone

omit [HasDLimits D E] in
/-- For a small subfamily `D₀` of `D` and for `R` essentially small, the envelope of `R` under `D`
keeping the limits and colimits of `D₀` exists and is algebraic, if the free constructions exist
in `Cat_D`. -/
theorem exists_isRelativeEnvelope_of_small [Small.{w} L₀] [Small.{w} M₀]
    {Good : ∀ (R : Type u) [Category.{v} R], Prop} (hG : HasRules.{w, t, v, u} D Good)
    {A : Type w} [SmallCategory A] (e : A ≌ R) : ∃ (R' : Type u) (_ : Category.{v} R') (j : R ⥤ R'),
      IsRelativeEnvelope (D.sub a b) D j ∧ IsDBasic D (fun x : A => j.obj (e.functor.obj x)) := by
  have hs : (D.sub a b).IsSmall := ⟨‹_›, ‹_›⟩
  have : HasDLimits (D.sub a b) A := ⟨fun k =>
    have := HasDLimits.hasLimitsOfShape (D := D.sub a b) (C := R) k
    Adjunction.hasLimitsOfShape_of_equivalence e.functor, fun k =>
    have := HasDLimits.hasColimitsOfShape (D := D.sub a b) (C := R) k
    Adjunction.hasColimitsOfShape_of_equivalence e.functor⟩
  let S := (allAxioms hs A).push a b
  have hS {C : Type u} [Category.{v} C] (G : A ⥤ C) : S.IsModel G ↔ IsDFunctor (D.sub a b) G :=
    isModel_allAxioms_iff hs G
  obtain ⟨R', _, j, h⟩ := hG.exists_isPresentedBy S
  have hb {C : Type u} [Category.{v} C] (r r' : R' ⥤ C) :
      Function.Bijective (fun τ : j ⋙ r ⟶ j ⋙ r' => Functor.whiskerLeft e.inverse τ) :=
    let W := (whiskeringLeft R A C).obj e.inverse
    ⟨W.map_injective (X := j ⋙ r) (Y := j ⋙ r'), W.map_surjective (X := j ⋙ r) (Y := j ⋙ r')⟩
  have hb' {C : Type u} [Category.{v} C] (r r' : R ⥤ C) :
      Function.Bijective (fun τ : r ⟶ r' => Functor.whiskerLeft e.functor τ) :=
    let W := (whiskeringLeft A R C).obj e.functor
    ⟨W.map_injective (X := r) (Y := r'), W.map_surjective (X := r) (Y := r')⟩
  let i : e.functor ⋙ e.inverse ⋙ j ≅ j :=
    (Functor.associator _ _ _).symm ≪≫ isoWhiskerRight e.unitIso.symm j ≪≫ leftUnitor j
  have h' : IsPresentedBy S (e.functor ⋙ e.inverse ⋙ j) :=
    { hasDLimits := h.hasDLimits
      isModel := h.isModel.of_iso i.symm
      exists_lift := fun C _ _ G hG => by
        obtain ⟨r, hr, ⟨e'⟩⟩ := h.exists_lift C G hG
        exact ⟨r, hr, ⟨isoWhiskerRight i r ≪≫ e'⟩⟩
      bijective := fun C _ _ r r' hr hr' =>
        (hb' _ _).comp ((hb r r').comp (h.bijective C r r' hr hr')) }
  refine ⟨R', _, e.inverse ⋙ j, ⟨h.hasDLimits, ?_, fun C _ _ G hG => ?_, fun C _ _ => ?_⟩,
    h'.isDBasic _ hG⟩
  · exact (isDFunctor_of_isEquivalence _).comp _ ((hS j).1 h.isModel)
  · obtain ⟨r, hr, ⟨e'⟩⟩ := h.exists_lift C (e.functor ⋙ G)
      ((hS _).2 ((isDFunctor_of_isEquivalence _).comp _ hG))
    exact ⟨r, hr, ⟨isoWhiskerLeft e.inverse e' ≪≫ (Functor.associator _ _ _).symm ≪≫
      isoWhiskerRight e.counitIso G ≪≫ leftUnitor G⟩⟩
  · intro r r' hr hr'
    exact (hb r r').comp (h.bijective C r r' hr hr')

/-- 4gynb9uTEE4-10240 (2:50:40) [prop, partial] The restriction to `Cat_D` of an algebraic theory on
`Cat_{D₀}` is algebraic, for a small subfamily `D₀` of `D` and a class `D` for which the free
constructions exist: if `R` is algebraic in `Cat_{D₀}`, there is `R'`, algebraic in `Cat_D`, with
`Hom_D(R', C) ≌ Hom_{D₀}(R, C)` for every `C` in `Cat_D`. (The lecture does not suppose `D₀`
small.) -/
@[buffalo "4gynb9uTEE4-10240"]
theorem isDAlgebraic_restriction {D : ShapeClass.{v, t}} (a : L₀ → D.LimIndex)
    (b : M₀ → D.ColimIndex) [Small.{v} L₀] [Small.{v} M₀]
    {Good : ∀ (R : Type u) [Category.{v} R], Prop} (hG : HasRules.{v, t, v, u} D Good)
    {R : Type u} [Category.{v} R] [HasDLimits (D.sub a b) R] (hR : IsDAlgebraic (D.sub a b) R) :
    ∃ (R' : Type u) (_ : Category.{v} R') (j : R ⥤ R'),
      IsRelativeEnvelope (D.sub a b) D j ∧ IsDAlgebraic D R' := by
  obtain ⟨I, i, hi⟩ := hR
  have := (hi.conditionG _).essentiallySmall ⟨‹_›, ‹_›⟩
  obtain ⟨R', _, j, hj, hj'⟩ :=
    exists_isRelativeEnvelope_of_small a b hG (equivSmallModel.{v} R).symm
  exact ⟨R', _, j, hj, _, _, hj'⟩

end Enlarge

/-! ## Adding arrows, imposing equalities -/

section Rules

variable {R A E R' : Type u} [Category.{v} R] [Category.{v} A] [Category.{v} E] [Category.{v} R']
  [HasDLimits D R] [HasDLimits D E] {κ : Type ℓ}

instance : HasDLimits (D.sub id id) R := ‹HasDLimits D R›

/-- All the limits and colimits of `R` with shapes in `D`, sent to `A`. -/
abbrev allImageAxioms (H : R ⥤ A) : Axioms D A :=
  imageAxioms id id H

/-- PqCQM3Pcl6Q-32664 (9:04:24) [prop] Let `R` be in `Cat_D`, with a family `H` of formal arrows
`a k ⟶ b k`. Let `H₁ : R ⥤ A` be the category `R[H]` obtained by adding these arrows to `R`, in the
2-category of categories (envelope of the diagram type `R ∪ H`, with the relations given by the
composition of `R`), `j : A ⥤ E` the envelope of `A` in `Cat_D`, and `F : E ⥤ R'` the localisation
at the arrows expressing the defect of exactness of `R ⥤ E`. Then `R'` represents the theory
obtained by adding the arrows `H` to the theory represented by `R`. -/
@[buffalo "PqCQM3Pcl6Q-32664"]
theorem isArrowAdjunction_of_envelope {a b : κ → R} {H₁ : R ⥤ A}
    {γ : ∀ k, H₁.obj (a k) ⟶ H₁.obj (b k)}
    (h₁ : IsArrowAdjunction ShapeClass.empty.{w, t} a b H₁ γ) {j : A ⥤ E} (hj : IsEnvelope D j)
    {F : E ⥤ R'} (hF : IsDLocalisation D (comparison (allImageAxioms (D := D) H₁) j) F) :
    IsArrowAdjunction D a b (H₁ ⋙ j ⋙ F) (fun k => (j ⋙ F).map (γ k)) := by
  have h := IsPresentedBy.of_envelope _ hj hF
  have hm {C : Type u} [Category.{v} C] (G : A ⥤ C) :
      (allImageAxioms (D := D) H₁).IsModel G ↔ IsDFunctor D (H₁ ⋙ G) :=
    isModel_imageAxioms_iff id id H₁ G
  exact
    { hasDLimits := h.hasDLimits
      isDFunctor := (hm _).1 h.isModel
      exists_lift := fun C _ _ ψ β hψ => by
        obtain ⟨r₁, e₁, -, he₁⟩ := h₁.exists_lift C ψ β (isDFunctor_empty ψ)
        obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift C r₁ ((hm r₁).2 (hψ.of_iso D e₁.symm))
        refine ⟨r, isoWhiskerLeft H₁ e ≪≫ e₁, hr, fun k => ?_⟩
        have hn := e.hom.naturality (γ k)
        change r.map (F.map (j.map (γ k))) ≫ e.hom.app _ ≫ e₁.hom.app _ =
          (e.hom.app _ ≫ e₁.hom.app _) ≫ β k
        rw [Category.assoc, ← he₁, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ e₁.hom.app (b k)) hn
      injective := fun C _ _ r r' hr hr' τ τ' ht =>
        (h.bijective C r r' hr hr').1 (h₁.injective C ((j ⋙ F) ⋙ r) ((j ⋙ F) ⋙ r')
          (isDFunctor_empty _) (isDFunctor_empty _) ht)
      surjective := fun C _ _ r r' σ hr hr' hσ => by
        obtain ⟨τ₁, hτ₁⟩ := h₁.surjective C ((j ⋙ F) ⋙ r) ((j ⋙ F) ⋙ r') σ
          (isDFunctor_empty _) (isDFunctor_empty _) hσ
        obtain ⟨τ, hτ⟩ := (h.bijective C r r' hr hr').2 τ₁
        exact ⟨τ, (congrArg (fun t => Functor.whiskerLeft H₁ t) hτ).trans hτ₁⟩ }

/-- PqCQM3Pcl6Q-34369 (9:32:49) [prop] Making the arrows `f k` and `g k` equal is a 2-universal
problem which has a solution in `Cat_D`: impose the equalities in the 2-category of categories,
`H₁ : R ⥤ A`, take the envelope `j : A ⥤ E`, and invert the comparison arrows, `F : E ⥤ R'`. -/
@[buffalo "PqCQM3Pcl6Q-34369"]
theorem isDEqualisation_of_envelope {a b : κ → R} {f g : ∀ k, a k ⟶ b k} {H₁ : R ⥤ A}
    (h₁ : IsDEqualisation ShapeClass.empty.{w, t} f g H₁) {j : A ⥤ E} (hj : IsEnvelope D j)
    {F : E ⥤ R'} (hF : IsDLocalisation D (comparison (allImageAxioms (D := D) H₁) j) F) :
    IsDEqualisation D f g (H₁ ⋙ j ⋙ F) := by
  have h := IsPresentedBy.of_envelope _ hj hF
  have hm {C : Type u} [Category.{v} C] (G : A ⥤ C) :
      (allImageAxioms (D := D) H₁).IsModel G ↔ IsDFunctor D (H₁ ⋙ G) :=
    isModel_imageAxioms_iff id id H₁ G
  exact
    { hasDLimits := h.hasDLimits
      isDFunctor := (hm _).1 h.isModel
      map_eq := fun k => congrArg (j ⋙ F).map (h₁.map_eq k)
      exists_lift := fun C _ _ ψ hψ hψ' => by
        obtain ⟨r₁, -, ⟨e₁⟩⟩ := h₁.exists_lift C ψ (isDFunctor_empty ψ) hψ'
        obtain ⟨r, hr, ⟨e⟩⟩ := h.exists_lift C r₁ ((hm r₁).2 (hψ.of_iso D e₁.symm))
        exact ⟨r, hr, ⟨isoWhiskerLeft H₁ e ≪≫ e₁⟩⟩
      bijective := fun C _ _ r r' hr hr' =>
        (h₁.bijective C ((j ⋙ F) ⋙ r) ((j ⋙ F) ⋙ r') (isDFunctor_empty _)
          (isDFunctor_empty _)).comp (h.bijective C r r' hr hr') }

/-- The relation given by a family of pairs of arrows. -/
inductive PairRel {a b : κ → R} (f g : ∀ k, a k ⟶ b k) : HomRel R
  | mk (k : κ) : PairRel f g (f k) (g k)

omit [HasDLimits D R] in
/-- The equalities can be imposed in the 2-category of categories: the quotient category. -/
theorem quotient_isDEqualisation {a b : κ → R} (f g : ∀ k, a k ⟶ b k) :
    IsDEqualisation (R' := CategoryTheory.Quotient (PairRel f g)) ShapeClass.empty.{w, t} f g
      (Quotient.functor (PairRel f g)) where
  hasDLimits := inferInstance
  isDFunctor := isDFunctor_empty _
  map_eq k := CategoryTheory.Quotient.sound _ (.mk k)
  exists_lift C _ _ ψ _ hψ :=
    ⟨CategoryTheory.Quotient.lift _ ψ (by rintro _ _ _ _ ⟨k⟩; exact hψ k), isDFunctor_empty _,
      ⟨CategoryTheory.Quotient.lift.isLift _ _ _⟩⟩
  bijective C _ _ r r' _ _ := by
    constructor
    · intro τ τ' h
      ext ⟨x⟩
      exact congrArg (fun t => NatTrans.app t x) h
    · intro σ
      refine ⟨CategoryTheory.Quotient.natTransLift _ σ, ?_⟩
      ext x
      rfl

end Rules

end

end Buffalo.RelativeLimits
