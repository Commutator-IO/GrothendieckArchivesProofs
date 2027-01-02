/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.EffectiveEpi.Basic
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.Biproducts
public import Buffalo.CategoryTheory.ModelsMonadic
public import Buffalo.CategoryTheory.StrictGeneration
import Grothendieck.Attr

/-!
# Buffalo, topos theory: exactness of the category of models of a theory with finite products

Let `S` be the category of the models in sets of a small category `R` with finite products, and let
`b : I → R` be a family of base objects. We prove that the equivalence relations of `S` are
effective, that the free models `Hom(b_i, -)` are finitely presentable and that they detect
the effective epimorphisms: these are the necessary conditions of entry 4gynb9uTEE4-24044 of
`docs/buffalo-topos/index.tex`. The converse is in `Buffalo.CategoryTheory.ModelsCharacterization`.

As an application, the category of torsion-free abelian groups, which has small limits and in
which the free groups of finite rank are strictly generating and stable under finite coproducts, is
not the category of models of any small category with finite products: entry 4gynb9uTEE4-23917.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 6:38:37 and 6:40:44
-/

@[expose] public section

universe w v u u₁ u₂ v₁ v₂

open CategoryTheory Limits Opposite Functor

namespace Buffalo.Topos.Envelope

noncomputable section

/-! ## Equivalence relations -/

section Relations

variable {S : Type u₁} [Category.{v₁} S] {S' : Type u₂} [Category.{v₂} S']

/-- The pair `p, q : E ⟶ X` is an equivalence relation: for every `T`, `Hom(T, E)` is the graph of
an equivalence relation on `Hom(T, X)`. -/
structure IsEquivRel {E X : S} (p q : E ⟶ X) : Prop where
  ext : ∀ ⦃T : S⦄ (a b : T ⟶ E), a ≫ p = b ≫ p → a ≫ q = b ≫ q → a = b
  equiv : ∀ T : S, Equivalence (fun x y : T ⟶ X => ∃ a : T ⟶ E, a ≫ p = x ∧ a ≫ q = y)

variable (S) in
/-- Every equivalence relation is the kernel pair of an arrow. -/
def HasEffectiveEquivRel : Prop := ∀ ⦃E X : S⦄ (p q : E ⟶ X), IsEquivRel p q →
  ∃ (Y : S) (f : X ⟶ Y), IsPullback p q f f

theorem IsEquivRel.map (e : S ≌ S') {E X : S} {p q : E ⟶ X} (h : IsEquivRel p q) :
    IsEquivRel (e.functor.map p) (e.functor.map q) where
  ext T a b ha hb := by
    let k := e.symm.toAdjunction.homEquiv T
    obtain ⟨a, rfl⟩ := (k E).surjective a
    obtain ⟨b, rfl⟩ := (k E).surjective b
    have hk (g : E ⟶ X) : k E a ≫ e.functor.map g = k E b ≫ e.functor.map g ↔ a ≫ g = b ≫ g := by
      rw [← (k X).injective.eq_iff]
      have hk' (a : e.inverse.obj T ⟶ E) : k X (a ≫ g) = k E a ≫ e.functor.map g :=
        Adjunction.homEquiv_naturality_right _ _ _
      rw [hk', hk']
    rw [h.ext a b ((hk p).1 ha) ((hk q).1 hb)]
  equiv T := by
    let k := e.symm.toAdjunction.homEquiv T
    have hk (g : E ⟶ X) (a : e.inverse.obj T ⟶ E) : k E a ≫ e.functor.map g = k X (a ≫ g) :=
      (Adjunction.homEquiv_naturality_right _ _ _).symm
    have key (x y : T ⟶ e.functor.obj X) :
        (∃ a, a ≫ e.functor.map p = x ∧ a ≫ e.functor.map q = y) ↔
          ∃ a, a ≫ p = (k X).symm x ∧ a ≫ q = (k X).symm y := by
      constructor
      · rintro ⟨a, rfl, rfl⟩
        obtain ⟨a, rfl⟩ := (k E).surjective a
        exact ⟨a, by rw [hk, Equiv.symm_apply_apply], by rw [hk, Equiv.symm_apply_apply]⟩
      · rintro ⟨a, h₁, h₂⟩
        exact ⟨k E a, by rw [hk, h₁, Equiv.apply_symm_apply], by
          rw [hk, h₂, Equiv.apply_symm_apply]⟩
    have H := h.equiv (e.inverse.obj T)
    exact ⟨fun x => (key _ _).2 (H.refl _), fun h => (key _ _).2 (H.symm ((key _ _).1 h)),
      fun h h' => (key _ _).2 (H.trans ((key _ _).1 h) ((key _ _).1 h'))⟩

theorem HasEffectiveEquivRel.of_equivalence (e : S ≌ S') (h : HasEffectiveEquivRel S') :
    HasEffectiveEquivRel S := by
  intro E X p q hpq
  obtain ⟨Y, f, hf⟩ := h _ _ (hpq.map e)
  let g := (e.toAdjunction.homEquiv X Y) f
  have hg : e.functor.map g ≫ e.counit.app Y = f :=
    (e.toAdjunction.homEquiv_counit _ _ g).symm.trans (Equiv.symm_apply_apply _ _)
  refine ⟨_, g, IsPullback.of_map e.functor ?_ ?_⟩
  · apply (e.toAdjunction.homEquiv _ _).symm.injective
    rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_left_symm,
      Equiv.symm_apply_apply, hf.w]
  · refine IsPullback.of_iso hf (Iso.refl _) (Iso.refl _) (Iso.refl _) (e.counitIso.app Y).symm
      (by simp) (by simp) ?_ ?_ <;>
    · rw [← hg]
      simp

end Relations

section Models

variable {R : Type u} [SmallCategory R]

theorem isModel_coyoneda (r : R) : IsModel (coyoneda.obj (op r)) :=
  inferInstanceAs (PreservesFiniteProducts (coyoneda.obj (op r)))

/-- The model `Hom(r, -)`. -/
abbrev freeModel (r : R) : ModelCat R := ⟨coyoneda.obj (op r), isModel_coyoneda r⟩

/-- `Hom(Hom(r, -), M) = M(r)`. -/
def freeModelHom (r : R) (M : ModelCat R) : (freeModel r ⟶ M) ≃ M.obj.obj r :=
  (IsModel.fullyFaithfulι.homEquiv).trans coyonedaEquiv

theorem freeModelHom_comp {r : R} {M N : ModelCat R} (a : freeModel r ⟶ M) (φ : M ⟶ N) :
    freeModelHom r N (a ≫ φ) = φ.hom.app r (freeModelHom r M a) := rfl

theorem freeModelHom_symm_comp {r : R} {M N : ModelCat R} (x : M.obj.obj r) (φ : M ⟶ N) :
    (freeModelHom r M).symm x ≫ φ = (freeModelHom r N).symm (φ.hom.app r x) := by
  rw [Equiv.eq_symm_apply, freeModelHom_comp, Equiv.apply_symm_apply]

/-- A filtered colimit of models is a model. -/
theorem isModel_colimit {J : Type u} [SmallCategory J] [IsFiltered J] (K : J ⥤ R ⥤ Type u)
    (hK : ∀ j, IsModel (K.obj j)) : IsModel (colimit K) := by
  have : PreservesFiniteProducts K.flip := ⟨fun n =>
    preservesLimitsOfShape_of_evaluation _ _ (fun j => (hK j).preserves n)⟩
  have : PreservesFiniteProducts (K.flip ⋙ colim) := ⟨fun n => inferInstance⟩
  exact ⟨fun n => preservesLimitsOfShape_of_natIso (colimitIsoFlipCompColim K).symm⟩

instance {J : Type u} [SmallCategory J] [IsFiltered J] :
    (IsModel (R := R) : ObjectProperty (R ⥤ Type u)).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro M ⟨p⟩
    have h := isModel_colimit p.diag p.prop_diag_obj
    exact ⟨fun n => have := h.preserves n; preservesLimitsOfShape_of_natIso (F := colimit p.diag)
      ((colimit.isColimit p.diag).coconePointUniqueUpToIso p.isColimit)⟩

theorem freeModel_isFinitelyPresentable (r : R) : IsFinitelyPresentable.{u} (freeModel r) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimits]
  refine ⟨fun J _ _ => ?_⟩
  exact preservesColimitsOfShape_of_natIso
    (F := (IsModel (R := R)).ι ⋙ (evaluation R (Type u)).obj r)
    (NatIso.ofComponents (fun M => (freeModelHom r M).symm.toIso) (fun φ => by
      ext x
      exact (freeModelHom_symm_comp x φ).symm))

section Relation

variable {E M : ModelCat R} {p q : E ⟶ M} (h : IsEquivRel p q)

include h

theorem rel_ext {r : R} {a b : E.obj.obj r} (h₁ : p.hom.app r a = p.hom.app r b)
    (h₂ : q.hom.app r a = q.hom.app r b) : a = b := by
  apply (freeModelHom r E).symm.injective
  apply h.ext
  · rw [freeModelHom_symm_comp, freeModelHom_symm_comp, h₁]
  · rw [freeModelHom_symm_comp, freeModelHom_symm_comp, h₂]

theorem rel_equiv (r : R) :
    Equivalence (fun x y : M.obj.obj r => ∃ a, p.hom.app r a = x ∧ q.hom.app r a = y) := by
  have key (x y : M.obj.obj r) : (∃ a, p.hom.app r a = x ∧ q.hom.app r a = y) ↔
      ∃ a : freeModel r ⟶ E, a ≫ p = (freeModelHom r M).symm x ∧
        a ≫ q = (freeModelHom r M).symm y := by
    constructor
    · rintro ⟨a, rfl, rfl⟩
      exact ⟨(freeModelHom r E).symm a, freeModelHom_symm_comp _ _, freeModelHom_symm_comp _ _⟩
    · rintro ⟨a, h₁, h₂⟩
      exact ⟨freeModelHom r E a, by rw [← freeModelHom_comp, h₁, Equiv.apply_symm_apply],
        by rw [← freeModelHom_comp, h₂, Equiv.apply_symm_apply]⟩
  have H := h.equiv (freeModel r)
  exact ⟨fun x => (key _ _).2 (H.refl _), fun h => (key _ _).2 (H.symm ((key _ _).1 h)),
    fun h h' => (key _ _).2 (H.trans ((key _ _).1 h) ((key _ _).1 h'))⟩

/-- The equivalence relation on `M(r)`. -/
def relSetoid (r : R) : Setoid (M.obj.obj r) := ⟨_, rel_equiv h r⟩

/-- The quotient of `M` by an equivalence relation, computed argumentwise. -/
def relQuotient : R ⥤ Type u where
  obj r := Quotient (relSetoid h r)
  map f := ↾Quotient.map (sa := relSetoid h _) (sb := relSetoid h _) (M.obj.map f) (by
    rintro _ _ ⟨a, rfl, rfl⟩
    exact ⟨E.obj.map f a, NatTrans.naturality_apply _ _ _, NatTrans.naturality_apply _ _ _⟩)
  map_id r := by
    ext x
    induction x using Quotient.ind with | _ x => simp
  map_comp f g := by
    ext x
    induction x using Quotient.ind with | _ x => simp

/-- The projection on the quotient. -/
def relProj : M.obj ⟶ relQuotient h where
  app r := ↾fun x => Quotient.mk (relSetoid h r) x

theorem relProj_eq_iff {r : R} {x y : M.obj.obj r} :
    (relProj h).app r x = (relProj h).app r y ↔ ∃ a, p.hom.app r a = x ∧ q.hom.app r a = y :=
  Quotient.eq (r := relSetoid h r)

theorem relProj_surjective (r : R) : Function.Surjective ((relProj h).app r) :=
  Quotient.mk_surjective

theorem isModel_relQuotient [HasFiniteProducts R] : IsModel (relQuotient h) := by
  refine isModel_of_bijective (fun n X y => ?_) (fun n X x x' hx => ?_)
  · choose z hz using fun i => relProj_surjective h _ (y i)
    obtain ⟨a, ha⟩ := M.property.exists_elem (productIsProduct X) z
    exact ⟨(relProj h).app _ a, fun i => by rw [← NatTrans.naturality_apply, ha, hz]⟩
  · obtain ⟨y, rfl⟩ := relProj_surjective h _ x
    obtain ⟨y', rfl⟩ := relProj_surjective h _ x'
    have hy (i) := (relProj_eq_iff h (x := M.obj.map (Pi.π X i) y)
      (y := M.obj.map (Pi.π X i) y')).1 (by
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hx])
    choose a ha hb using hy
    obtain ⟨e, he⟩ := E.property.exists_elem (productIsProduct X) a
    refine (relProj_eq_iff h).2 ⟨e, ?_, ?_⟩
    · refine M.property.ext_elem (productIsProduct X) (fun i => ?_)
      rw [← NatTrans.naturality_apply, he, ha]
    · refine M.property.ext_elem (productIsProduct X) (fun i => ?_)
      rw [← NatTrans.naturality_apply, he, hb]

end Relation

/-- The equivalence relations are effective in the category of models. -/
theorem models_hasEffectiveEquivRel [HasFiniteProducts R] : HasEffectiveEquivRel (ModelCat R) := by
  intro E M p q h
  let Q : ModelCat R := ⟨relQuotient h, isModel_relQuotient h⟩
  let π : M ⟶ Q := ObjectProperty.homMk (relProj h)
  have hw : p ≫ π = q ≫ π := by
    ext r a
    exact (relProj_eq_iff h).2 ⟨a, rfl, rfl⟩
  have key (s : PullbackCone π π) (r : R) (x : s.pt.obj.obj r) :
      ∃ a, p.hom.app r a = s.fst.hom.app r x ∧ q.hom.app r a = s.snd.hom.app r x :=
    (relProj_eq_iff h).1 (ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg (fun t => t.hom) s.condition) r) x)
  choose l h₁ h₂ using key
  let L (s : PullbackCone π π) : s.pt ⟶ E := ObjectProperty.homMk
    { app := fun r => ↾l s r
      naturality := fun r r' f => by
        ext x
        refine rel_ext h ?_ ?_
        · change p.hom.app r' (l s r' _) = p.hom.app r' (E.obj.map f (l s r x))
          rw [h₁, NatTrans.naturality_apply, h₁]
          exact NatTrans.naturality_apply s.fst.hom f x
        · change q.hom.app r' (l s r' _) = q.hom.app r' (E.obj.map f (l s r x))
          rw [h₂, NatTrans.naturality_apply, h₂]
          exact NatTrans.naturality_apply s.snd.hom f x }
  refine ⟨Q, π, ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw L (fun s => ?_) (fun s => ?_)
    (fun s m e₁ e₂ => ?_)⟩⟩⟩
  · ext r x
    exact h₁ s r x
  · ext r x
    exact h₂ s r x
  · ext r x
    refine rel_ext h ?_ ?_
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (fun t => t.hom) e₁) r) x).trans (h₁ s r x).symm
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (fun t => t.hom) e₂) r) x).trans (h₂ s r x).symm

section EffectiveEpi

variable {M N : ModelCat R} (f : M ⟶ N)

/-- A morphism of models which is surjective is an effective epimorphism. -/
theorem effectiveEpi_of_surjective (hf : ∀ r, Function.Surjective (f.hom.app r)) :
    EffectiveEpi f := by
  choose l hl using hf
  have key {W : ModelCat R} (e : M ⟶ W)
      (h : ∀ {Z : ModelCat R} (g₁ g₂ : Z ⟶ M), g₁ ≫ f = g₂ ≫ f → g₁ ≫ e = g₂ ≫ e) {r : R}
      (x y : M.obj.obj r) (hxy : f.hom.app r x = f.hom.app r y) :
      e.hom.app r x = e.hom.app r y := by
    have := h ((freeModelHom r M).symm x) ((freeModelHom r M).symm y) (by
      rw [freeModelHom_symm_comp, freeModelHom_symm_comp, hxy])
    rwa [freeModelHom_symm_comp, freeModelHom_symm_comp, EmbeddingLike.apply_eq_iff_eq] at this
  exact ⟨⟨
    { desc := fun e h => ObjectProperty.homMk
        { app := fun r => ↾fun y => e.hom.app r (l r y)
          naturality := fun r r' φ => by
            ext y
            change e.hom.app r' (l r' (N.obj.map φ y)) = _
            rw [key e h (l r' (N.obj.map φ y)) (M.obj.map φ (l r y))
              (by rw [hl, NatTrans.naturality_apply, hl])]
            exact NatTrans.naturality_apply _ _ _ }
      fac := fun e h => by
        ext r x
        exact key e h _ _ (hl _ _)
      uniq := fun e h m hm => by
        ext r y
        change _ = e.hom.app r (l r y)
        rw [← hm]
        change _ = m.hom.app r (f.hom.app r (l r y))
        rw [hl]
        rfl }⟩⟩

/-- An effective epimorphism of models is surjective. -/
theorem surjective_of_effectiveEpi [HasFiniteProducts R] [EffectiveEpi f] (r : R) :
    Function.Surjective (f.hom.app r) := by
  let Im : ModelCat R := ⟨imageFunctor f.hom, isModel_imageFunctor f.hom M.property N.property⟩
  let f' : M ⟶ Im := ObjectProperty.homMk (toImageFunctor f.hom)
  let j : Im ⟶ N := ObjectProperty.homMk (imageFunctorι f.hom)
  have hf : f' ≫ j = f := rfl
  have hj {Z : ModelCat R} (a b : Z ⟶ Im) (h : a ≫ j = b ≫ j) : a = b := by
    ext r x
    exact Subtype.ext (ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun t => t.hom) h) r) x)
  let d : N ⟶ Im := EffectiveEpi.desc f f' (fun g₁ g₂ h => hj _ _ (by
    rw [Category.assoc, Category.assoc, hf, h]))
  have hd : d ≫ j = 𝟙 N := by
    rw [← cancel_epi f, EffectiveEpi.fac_assoc, hf, Category.comp_id]
  intro y
  obtain ⟨x, hx⟩ := (d.hom.app r y).property
  exact ⟨x, hx.trans (ConcreteCategory.congr_hom (NatTrans.congr_app
    (congrArg (fun t => t.hom) hd) r) y)⟩

/-- A morphism of models is an effective epimorphism if and only if it is surjective on the values
at the base objects. -/
theorem models_effectiveEpi_iff [HasFiniteProducts R] {I : Type u} {b : I → R} (hb : IsBase b) :
    EffectiveEpi f ↔ ∀ i, Function.Surjective (fun g : freeModel (b i) ⟶ M => g ≫ f) := by
  have key (i : I) : Function.Surjective (fun g : freeModel (b i) ⟶ M => g ≫ f) ↔
      Function.Surjective (f.hom.app (b i)) := by
    constructor
    · intro h y
      obtain ⟨g, hg⟩ := h ((freeModelHom _ N).symm y)
      refine ⟨freeModelHom _ M g, ?_⟩
      exact (congrArg _ hg).trans (Equiv.apply_symm_apply _ _)
    · intro h g
      obtain ⟨x, hx⟩ := h (freeModelHom _ N g)
      refine ⟨(freeModelHom _ M).symm x, ?_⟩
      change (freeModelHom _ M).symm x ≫ f = g
      rw [freeModelHom_symm_comp, hx, Equiv.symm_apply_apply]
  simp only [key]
  refine ⟨fun _ i => surjective_of_effectiveEpi f _, fun h => effectiveEpi_of_surjective f ?_⟩
  intro r y
  obtain ⟨n, a, p, ⟨hp⟩⟩ := hb r
  choose z hz using fun k => h (a k) (N.obj.map (p k) y)
  obtain ⟨x, hx⟩ := M.property.exists_elem hp z
  exact ⟨x, N.property.ext_elem hp (fun k => by rw [← NatTrans.naturality_apply, hx, hz])⟩

end EffectiveEpi

/-- 4gynb9uTEE4-24044 (6:40:44) [thm] (the conditions are
necessary; for the converse see `models_characterization`) Let `S` be the
category of the models in sets of a small category `R` with finite products and base objects `b_i`,
`i ∈ I`. Then `S` has small limits, its equivalence relations are effective, and the free models
`Hom(b_i, -)` are finitely presentable and detect the effective epimorphisms: `f` is one if and only
if the maps `Hom(Hom(b_i, -), f)` are surjective. -/
@[buffalo "4gynb9uTEE4-24044"]
theorem models_exactness [HasFiniteProducts R] {I : Type u} {b : I → R} (hb : IsBase b) :
    HasLimits (ModelCat R) ∧ HasEffectiveEquivRel (ModelCat R) ∧
    (∀ i, IsFinitelyPresentable.{u} (freeModel (b i))) ∧
    ∀ {M N : ModelCat R} (f : M ⟶ N),
      EffectiveEpi f ↔ ∀ i, Function.Surjective (fun g : freeModel (b i) ⟶ M => g ≫ f) := by
  let _ : Reflective (IsModel (R := R) : ObjectProperty (R ⥤ Type u)).ι :=
    ⟨_, Adjunction.ofIsRightAdjoint _⟩
  exact ⟨hasLimits_of_reflective IsModel.ι, models_hasEffectiveEquivRel,
    fun i => freeModel_isFinitelyPresentable _, fun f => models_effectiveEpi_iff f hb⟩

/-- The morphism of free models defined by an arrow of `R`. -/
abbrev freeModelMap {r r' : R} (f : r ⟶ r') : freeModel r' ⟶ freeModel r :=
  ObjectProperty.homMk (coyoneda.map f.op)

theorem freeModelMap_comp {r r' : R} (f : r ⟶ r') {M : ModelCat R} (g : freeModel r ⟶ M) :
    freeModelHom r' M (freeModelMap f ≫ g) = M.obj.map f (freeModelHom r M g) := by
  have := NatTrans.naturality_apply g.hom f (𝟙 r)
  refine Eq.trans ?_ this
  change g.hom.app r' (f ≫ 𝟙 r') = g.hom.app r' (𝟙 r ≫ f)
  rw [Category.comp_id, Category.id_comp]

variable (R) in
/-- The functor `Rᵒᵖ ⥤ S`, `r ↦ Hom(r, -)`, whose essential image is the subcategory `Σ₀`. -/
abbrev freeModels : Rᵒᵖ ⥤ ModelCat R :=
  IsModel.lift coyoneda (fun r => isModel_coyoneda r.unop)

/-- 4gynb9uTEE4-23917 (6:38:37) [cex] For a theory `R` defined by finite products, the subcategory
`Σ₀ ≃ Rᵒᵖ` of `S` is stable under finite coproducts: the coproduct of the free models `Hom(X_i, -)`
is `Hom(∏ X_i, -)`; ... -/
@[buffalo "4gynb9uTEE4-23917"]
theorem freeModel_coproduct {n : ℕ} {X : Fin n → R} {r : R} {p : ∀ i, r ⟶ X i}
    (hr : IsLimit (Fan.mk r p)) :
    Nonempty (IsColimit (Cofan.mk (freeModel r) (fun i => freeModelMap (p i)))) := by
  choose a ha using fun s : Cofan (fun i => freeModel (X i)) =>
    s.pt.property.exists_elem hr (fun i => freeModelHom _ _ (s.inj i))
  refine ⟨Cofan.IsColimit.mk _ (fun s => (freeModelHom r s.pt).symm (a s)) (fun s i => ?_)
    (fun s m hm => ?_)⟩
  · apply (freeModelHom _ _).injective
    refine (freeModelMap_comp _ _).trans ?_
    rw [Equiv.apply_symm_apply, ha]
  · rw [Equiv.eq_symm_apply]
    refine s.pt.property.ext_elem hr (fun i => ?_)
    rw [ha, ← hm i]
    exact (freeModelMap_comp _ _).symm

/-- ... and it is strictly generating (dense) in `S`; ... -/
@[buffalo "4gynb9uTEE4-23917"]
instance freeModels_isDense : (freeModels R).IsDense := by
  have h₁ : (Presheaf.restrictedYoneda (freeModels R)).Faithful := ⟨fun {M N φ ψ} h => by
    ext r x
    have := ConcreteCategory.congr_hom (NatTrans.congr_app h (op (op r)))
      ((freeModelHom r M).symm x)
    change (freeModelHom r M).symm x ≫ φ = (freeModelHom r M).symm x ≫ ψ at this
    rwa [freeModelHom_symm_comp, freeModelHom_symm_comp, EmbeddingLike.apply_eq_iff_eq] at this⟩
  have h₂ : (Presheaf.restrictedYoneda (freeModels R)).Full := ⟨fun {M N} α => by
    let α' (r : R) (g : freeModel r ⟶ M) : freeModel r ⟶ N := α.app (op (op r)) g
    have hα {r r' : R} (f : r ⟶ r') (g : freeModel r ⟶ M) :
        α' r' (freeModelMap f ≫ g) = freeModelMap f ≫ α' r g :=
      NatTrans.naturality_apply α (Quiver.Hom.op f.op) g
    let φ : M ⟶ N := ObjectProperty.homMk
      { app := fun r => ↾fun x => freeModelHom r N (α' r ((freeModelHom r M).symm x))
        naturality := fun r r' f => by
          ext x
          change freeModelHom r' N (α' r' ((freeModelHom r' M).symm (M.obj.map f x))) =
            N.obj.map f (freeModelHom r N (α' r ((freeModelHom r M).symm x)))
          rw [← freeModelMap_comp, ← hα]
          refine congrArg (fun t => freeModelHom r' N (α' r' t)) ?_
          rw [Equiv.symm_apply_eq, freeModelMap_comp, Equiv.apply_symm_apply] }
    refine ⟨φ, ?_⟩
    ext r g
    change g ≫ φ = α' r.unop.unop g
    apply (freeModelHom _ _).injective
    rw [freeModelHom_comp]
    change freeModelHom _ N (α' _ ((freeModelHom _ M).symm _)) = _
    rw [Equiv.symm_apply_apply]⟩
  exact isDense_of_restrictedYoneda _

end Models

/-! ## Torsion-free abelian groups -/

section TorsionFree

/-- The torsion-free abelian groups. -/
def isTorsionFree : ObjectProperty AddCommGrpCat.{0} :=
  fun G => ∀ (n : ℕ) (x : G), n ≠ 0 → n • x = 0 → x = 0

/-- The category of torsion-free abelian groups. -/
abbrev TorsionFree := isTorsionFree.FullSubcategory

instance (J : Type) [SmallCategory J] : isTorsionFree.IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro G ⟨p⟩ n x hn hx
    have h : AddCommGrpCat.ofHom (zmultiplesHom G x) = 0 := p.isLimit.hom_ext (fun j => by
      ext
      have h' : (p.π.app j).hom x = 0 := p.prop_diag_obj j n _ hn (by
        rw [← _root_.map_nsmul, hx, _root_.map_zero])
      have h'' : (p.π.app j).hom ((1 : ℤ) • x) = 0 := by rw [one_smul, h']
      simpa using h'')
    have := ConcreteCategory.congr_hom h (1 : ℤ)
    change (1 : ℤ) • x = 0 at this
    rwa [one_smul] at this

/-- The torsion-free group defined by a type of integral functions. -/
abbrev tfPi (ι : Type) : TorsionFree := ⟨AddCommGrpCat.of (ι → ℤ), fun n x hn hx => by
  funext i
  have h : n • x i = 0 := congrFun hx i
  rw [nsmul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hn)⟩

/-- The free abelian groups of finite rank. -/
def isFreeFinite : ObjectProperty TorsionFree :=
  fun G => ∃ n : ℕ, Nonempty (tfPi (Fin n) ≅ G)

theorem tfPi_mem (ι : Type) [Finite ι] : isFreeFinite (tfPi ι) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨n, ⟨isTorsionFree.isoMk
    (AddEquiv.toAddCommGrpIso (AddEquiv.arrowCongr e.symm (AddEquiv.refl ℤ)))⟩⟩

/-- The homomorphism `ℤ^ι ⟶ G`, for `ι` finite, defined by a family of elements of `G`. -/
def tfComb {ι : Type} [Fintype ι] {G : TorsionFree} (x : ι → G.obj) : tfPi ι ⟶ G :=
  ObjectProperty.homMk (AddCommGrpCat.ofHom (Fintype.linearCombination ℤ x).toAddMonoidHom)

theorem tfComb_single {ι : Type} [Fintype ι] [DecidableEq ι] {G : TorsionFree} (x : ι → G.obj)
    (i : ι) : (tfComb x).hom.hom (Pi.single i (1 : ℤ)) = x i := by
  refine (Fintype.linearCombination_apply_single ℤ x i 1).trans (one_smul _ _)

theorem tfPi_ext {ι : Type} [Finite ι] [DecidableEq ι] {G : TorsionFree} {f g : tfPi ι ⟶ G}
    (h : ∀ i, f.hom.hom (Pi.single i (1 : ℤ)) = g.hom.hom (Pi.single i (1 : ℤ))) : f = g := by
  refine ObjectProperty.hom_ext _ (AddCommGrpCat.hom_ext (AddMonoidHom.functions_ext _ _ _ ?_))
  intro i n
  have hn : (Pi.single i n : ι → ℤ) = n • Pi.single i (1 : ℤ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hn]
  exact (map_zsmul f.hom.hom n _).trans ((congrArg _ (h i)).trans (map_zsmul g.hom.hom n _).symm)

/-- The homomorphism `ℤ ⟶ G` defined by an element of `G`. -/
abbrev tfElem {G : TorsionFree} (x : G.obj) : tfPi Unit ⟶ G := tfComb (fun _ => x)

theorem tfElem_one {G : TorsionFree} (x : G.obj) :
    (tfElem x).hom.hom (Pi.single () (1 : ℤ)) = x := tfComb_single _ _

theorem tfElem_comp {G H : TorsionFree} (x : G.obj) (f : G ⟶ H) :
    tfElem x ≫ f = tfElem (f.hom.hom x) := by
  refine tfPi_ext (fun i => ?_)
  refine Eq.trans ?_ (tfElem_one _).symm
  exact congrArg f.hom.hom (tfElem_one x)

/-- The free groups of finite rank are stable under finite coproducts in the category of
torsion-free abelian groups. -/
theorem isFreeFinite_coproduct {ι : Type} [Finite ι] {X : ι → TorsionFree}
    (hX : ∀ i, isFreeFinite (X i)) {c : Cofan X} (hc : IsColimit c) : isFreeFinite c.pt := by
  classical
  have := Fintype.ofFinite ι
  choose n e using hX
  replace e := fun i => (e i).some
  let T := tfPi (Σ i, Fin (n i))
  let c' : Cofan X := Cofan.mk T
    (fun i => (e i).inv ≫ tfComb (fun k => Pi.single (⟨i, k⟩ : Σ i, Fin (n i)) (1 : ℤ)))
  let d (s : Cofan X) : T ⟶ s.pt :=
    tfComb (fun x => (s.inj x.fst).hom.hom ((e x.fst).hom.hom.hom (Pi.single x.snd (1 : ℤ))))
  have h₁ (i : ι) (k : Fin (n i)) :
      ((e i).hom ≫ c'.inj i).hom.hom (Pi.single k (1 : ℤ)) =
        Pi.single (⟨i, k⟩ : Σ i, Fin (n i)) (1 : ℤ) := by
    change ((e i).hom ≫ (e i).inv ≫ _).hom.hom _ = _
    rw [Iso.hom_inv_id_assoc]
    exact tfComb_single _ _
  have hc' : IsColimit c' := by
    refine Cofan.IsColimit.mk _ d (fun s i => ?_) (fun s m hm => ?_)
    · rw [← cancel_epi (e i).hom]
      refine tfPi_ext (fun k => ?_)
      refine (congrArg (d s).hom.hom (h₁ i k)).trans ?_
      exact tfComb_single _ _
    · refine tfPi_ext (fun x => ?_)
      refine Eq.trans ?_ (tfComb_single _ _).symm
      rw [← hm]
      exact congrArg m.hom.hom (h₁ x.fst x.snd).symm
  obtain ⟨N, ⟨f⟩⟩ := tfPi_mem (Σ i, Fin (n i))
  exact ⟨N, ⟨f ≪≫ hc'.coconePointUniqueUpToIso hc⟩⟩

/-- The free groups of finite rank are strictly generating (dense) in the category of torsion-free
abelian groups. -/
theorem isFreeFinite_isDense : isFreeFinite.ι.IsDense := by
  let U : isFreeFinite.FullSubcategory := ⟨tfPi Unit, tfPi_mem Unit⟩
  let B : isFreeFinite.FullSubcategory := ⟨tfPi Bool, tfPi_mem Bool⟩
  have h₁ : (Presheaf.restrictedYoneda isFreeFinite.ι).Faithful := ⟨fun {G H φ ψ} h => by
    ext x
    have := ConcreteCategory.congr_hom (NatTrans.congr_app h (op U)) (tfElem x)
    change tfElem x ≫ φ = tfElem x ≫ ψ at this
    rw [tfElem_comp, tfElem_comp] at this
    have := congrArg (fun t => t.hom.hom (Pi.single () (1 : ℤ))) this
    exact (tfElem_one _).symm.trans (this.trans (tfElem_one _))⟩
  have h₂ : (Presheaf.restrictedYoneda isFreeFinite.ι).Full := ⟨fun {G H} α => by
    let a (F : isFreeFinite.FullSubcategory) (g : F.obj ⟶ G) : F.obj ⟶ H := α.app (op F) g
    have ha {F F' : isFreeFinite.FullSubcategory} (f : F.obj ⟶ F'.obj) (g : F'.obj ⟶ G) :
        a F (f ≫ g) = f ≫ a F' g :=
      NatTrans.naturality_apply α (Quiver.Hom.op (ObjectProperty.homMk f)) g
    let φ (x : G.obj) : H.obj := (a U (tfElem x)).hom.hom (Pi.single () (1 : ℤ))
    have hφ (F : isFreeFinite.FullSubcategory) (g : F.obj ⟶ G) (x : F.obj.obj) :
        φ (g.hom.hom x) = (a F g).hom.hom x := by
      change (a U (tfElem _)).hom.hom _ = _
      rw [← tfElem_comp, ha, tfElem_comp]
      exact tfElem_one _
    have hadd (x y : G.obj) : φ (x + y) = φ x + φ y := by
      let g : B.obj ⟶ G := tfComb (fun i => cond i x y)
      have e₁ : g.hom.hom (Pi.single true (1 : ℤ)) = x := tfComb_single _ _
      have e₂ : g.hom.hom (Pi.single false (1 : ℤ)) = y := tfComb_single _ _
      have h := hφ B g
      rw [← e₁, ← e₂, ← _root_.map_add, h, h, h, _root_.map_add]
    let Φ : G ⟶ H := ObjectProperty.homMk (AddCommGrpCat.ofHom (AddMonoidHom.mk' φ hadd))
    refine ⟨Φ, ?_⟩
    ext F g
    change g ≫ Φ = a F.unop g
    ext x
    exact hφ F.unop g x⟩
  exact isDense_of_restrictedYoneda _

/-- In the category of torsion-free abelian groups, congruence modulo `2` on `ℤ` is an equivalence
relation which is not effective. -/
theorem torsionFree_not_hasEffectiveEquivRel : ¬ HasEffectiveEquivRel TorsionFree := by
  intro H
  let X : TorsionFree := tfPi Unit
  let E : TorsionFree := tfPi Bool
  let mk {T : TorsionFree} (f : T.obj →+ (Bool → ℤ)) : T ⟶ E :=
    ObjectProperty.homMk (AddCommGrpCat.ofHom f)
  let P : (Bool → ℤ) →+ (Unit → ℤ) :=
    { toFun := fun v _ => v true, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let Q : (Bool → ℤ) →+ (Unit → ℤ) :=
    { toFun := fun v _ => v true + 2 * v false
      map_zero' := by ext; simp
      map_add' := fun v w => by ext; simp only [Pi.add_apply]; ring }
  let p : E ⟶ X := ObjectProperty.homMk (AddCommGrpCat.ofHom P)
  let q : E ⟶ X := ObjectProperty.homMk (AddCommGrpCat.ofHom Q)
  have key {T : TorsionFree} (x y : T ⟶ X) : (∃ a : T ⟶ E, a ≫ p = x ∧ a ≫ q = y) ↔
      ∃ d : T.obj →+ ℤ, ∀ t,
        (y.hom.hom t : Unit → ℤ) () = (x.hom.hom t : Unit → ℤ) () + 2 * d t := by
    constructor
    · rintro ⟨a, rfl, rfl⟩
      exact ⟨(Pi.evalAddMonoidHom (fun _ : Bool => ℤ) false).comp a.hom.hom, fun t => rfl⟩
    · rintro ⟨d, hd⟩
      let x' : T.obj →+ ℤ := (Pi.evalAddMonoidHom (fun _ : Unit => ℤ) ()).comp x.hom.hom
      refine ⟨mk (AddMonoidHom.mk' (fun t b => cond b (x' t) (d t)) (fun s t => ?_)), ?_, ?_⟩
      · funext b
        cases b
        · exact _root_.map_add d s t
        · exact _root_.map_add x' s t
      · ext t
        rfl
      · ext t
        exact (hd t).symm
  have hpq : IsEquivRel p q := by
    refine ⟨fun T a b h₁ h₂ => ?_, fun T =>
      ⟨fun x => ?_, fun {x y} h => ?_, fun {x y z} h h' => ?_⟩⟩
    · ext t i
      have e₁ : (a.hom.hom t : Bool → ℤ) true = (b.hom.hom t : Bool → ℤ) true :=
        congrArg (fun f => (f.hom.hom t : Unit → ℤ) ()) h₁
      have e₂ : (a.hom.hom t : Bool → ℤ) true + 2 * (a.hom.hom t : Bool → ℤ) false =
          (b.hom.hom t : Bool → ℤ) true + 2 * (b.hom.hom t : Bool → ℤ) false :=
        congrArg (fun f => (f.hom.hom t : Unit → ℤ) ()) h₂
      cases i
      · change (a.hom.hom t : Bool → ℤ) false = (b.hom.hom t : Bool → ℤ) false
        omega
      · exact e₁
    · exact (key _ _).2 ⟨0, fun t => by simp⟩
    · obtain ⟨d, hd⟩ := (key _ _).1 h
      exact (key _ _).2 ⟨-d, fun t => by rw [hd, AddMonoidHom.neg_apply]; ring⟩
    · obtain ⟨d, hd⟩ := (key _ _).1 h
      obtain ⟨d', hd'⟩ := (key _ _).1 h'
      exact (key _ _).2 ⟨d + d', fun t => by rw [hd', hd, AddMonoidHom.add_apply]; ring⟩
  obtain ⟨Y, f, hf⟩ := H p q hpq
  let o : X.obj := Pi.single () (1 : ℤ)
  have h₀ : f.hom.hom o = 0 := by
    refine Y.property 2 _ two_ne_zero ?_
    have h : f.hom.hom (P (Pi.single false 1)) = f.hom.hom (Q (Pi.single false 1)) :=
      congrArg (fun g => g.hom.hom (Pi.single false (1 : ℤ))) hf.w
    have hP : P (Pi.single false 1) = 0 := by ext; simp [P]
    have hQ : Q (Pi.single false 1) = 2 • Pi.single () (1 : ℤ) := by ext; simp [Q]
    rw [hP, hQ] at h
    exact (map_nsmul f.hom.hom 2 o).symm.trans (h.symm.trans (map_zero f.hom.hom))
  have hf₀ : tfElem o ≫ f = tfElem (0 : X.obj) ≫ f := by
    rw [tfElem_comp, tfElem_comp, h₀]
    exact congrArg _ (map_zero f.hom.hom).symm
  obtain ⟨d, hd⟩ := (key _ _).1 ⟨hf.lift _ _ hf₀, hf.lift_fst _ _ hf₀, hf.lift_snd _ _ hf₀⟩
  have h := hd (Pi.single () (1 : ℤ))
  have e₁ : ((tfElem (0 : X.obj)).hom.hom (Pi.single () (1 : ℤ)) : Unit → ℤ) () = 0 :=
    congrFun (tfElem_one (0 : X.obj)) ()
  have e₂ : ((tfElem o).hom.hom (Pi.single () (1 : ℤ)) : Unit → ℤ) () = 1 :=
    (congrFun (tfElem_one o) ()).trans (Pi.single_eq_same _ _)
  rw [e₁, e₂] at h
  omega

/-- ... but this does not characterize the pairs `(S, Σ₀)`: the category `S` of torsion-free abelian
groups has small limits, the full subcategory `Σ₀` of the free groups of finite rank is stable under
finite coproducts and strictly generating in `S`, but `S` is not equivalent to the category of
models of any small category with finite products, because it has an equivalence relation which is
not effective. (The example is ours.) -/
@[buffalo "4gynb9uTEE4-23917"]
theorem torsionFree_not_models : HasLimits TorsionFree ∧
    (∀ {n : ℕ} {X : Fin n → TorsionFree}, (∀ i, isFreeFinite (X i)) → ∀ {c : Cofan X},
      IsColimit c → isFreeFinite c.pt) ∧
    isFreeFinite.ι.IsDense ∧
    ∀ (R : Type) [SmallCategory R] [HasFiniteProducts R], IsEmpty (TorsionFree ≌ ModelCat R) :=
  ⟨⟨fun _ _ => hasLimitsOfShape_of_closedUnderLimits _ _⟩,
    fun hX _ hc => isFreeFinite_coproduct hX hc, isFreeFinite_isDense, fun _ _ _ =>
      ⟨fun e => torsionFree_not_hasEffectiveEquivRel (.of_equivalence e
        models_hasEffectiveEquivRel)⟩⟩

end TorsionFree

end

end Buffalo.Topos.Envelope
