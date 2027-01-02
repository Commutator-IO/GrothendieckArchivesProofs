/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ElementaryTopos
public import Buffalo.CategoryTheory.ToposDiaconescu
public import Buffalo.Topology.SoberTopos
public import Mathlib.CategoryTheory.Limits.Presheaf
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.Topology.Sheaves.Skyscraper
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Topology.Instances.Real.Lemmas
import Grothendieck.Attr

/-!
# Buffalo, topos theory: full subtheories which do not come from a subtopos

Let `f : R' → R` be a morphism of topoi. If `R'` is a subtopos of `R`, that is if `f_*` is fully
faithful, then for every topos `E` the functor from the morphisms `E → R'` to the morphisms `E → R`
is fully faithful. We show that the converse is false.

Let `X` be a space whose points are closed, and `X'` the same set with the discrete topology. The
morphism `Sh(X') → Sh(X)` attached to the identity map induces, for every topos `E`, a fully
faithful functor from the points of `X'` with values in `E` to those of `X`
(`precomp_stalks_full`, `precomp_stalks_faithful`). Its direct image is not full as soon as a point
of `X` is not isolated (`not_full_rightAdjoint`). The topos `Sh(X')` is here the category of the
families of sets indexed by `X`, and the inverse image sends a sheaf to the family of its stalks.

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 1:11:47
-/

@[expose] public section

universe u w

open CategoryTheory Limits TopologicalSpace Opposite

namespace Buffalo.Topos.Subtopos

open Buffalo.Topos.Part02 Buffalo.Topos.Classify Buffalo.Topos.Elementary Buffalo.Topos.Exactness

noncomputable section

variable (X : TopCat.{u})

/-- The topos of the families of sets indexed by the points of `X`. -/
abbrev Fam : Type (u + 1) := (Discrete X)ᵒᵖ ⥤ Type u

/-- The inverse image functor of the morphism `X' → X`, where `X'` is the set `X` with the discrete
topology: the family of the stalks of a sheaf. -/
def stalks : TopCat.Sheaf (Type u) X ⥤ Fam X :=
  TopCat.Sheaf.forget (Type u) X ⋙ Functor.flip (Functor.leftOp (Discrete.functor fun x : X =>
    op (TopCat.Presheaf.stalkFunctor (Type u) x)))

instance : PreservesFiniteLimits (stalks X) := by
  refine preservesFiniteLimits_of_evaluation _ fun x => ?_
  exact Equivariant.stalk_preservesFiniteLimits x.unop.as

instance : PreservesColimitsOfSize.{u, u} (stalks X) := by
  refine preservesColimits_of_evaluation _ fun x => ?_
  exact (Adjunction.ofIsLeftAdjoint (TopCat.Sheaf.forget (Type u) X ⋙
    TopCat.Presheaf.stalkFunctor (Type u) x.unop.as)).leftAdjoint_preservesColimits

lemma stalks_isInverseImage : IsInverseImage _ _ (stalks X) :=
  ⟨inferInstance, isLeftAdjoint_of_preservesColimits _ _⟩

variable {X} in
lemma opens_hom_eq {U V : Opens X} (f g : U ⟶ V) : f = g := Subsingleton.elim _ _

instance : (Opens.grothendieckTopology X).Subcanonical := by
  refine .of_isSheaf_yoneda_obj _ fun U => (isSheaf_iff_isSheaf_of_type _ _).1 ?_
  refine (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (X := X) (yoneda.obj U)).2
    fun ι V s _ => ⟨homOfLE (iSup_le fun i => leOfHom (s i)),
      fun i => opens_hom_eq _ _,
      fun _ _ => opens_hom_eq _ _⟩

variable {X}

/-- The sheaf represented by an open set. -/
abbrev opn (U : Opens X) : TopCat.Sheaf (Type u) X := (Opens.grothendieckTopology X).yoneda.obj U

/-- The family of sets with one element at the point `x` and empty elsewhere. -/
abbrev pt (x : X) : Fam X := uliftYoneda.{u}.obj (Discrete.mk x)

lemma mem_of_stalk {U : Opens X} {x : X} (t : ((stalks X).obj (opn U)).obj (op ⟨x⟩)) : x ∈ U := by
  obtain ⟨V, hV, s, -⟩ := TopCat.Presheaf.exists_germ_eq (opn U).obj (x := x) t
  exact leOfHom s hV

lemma stalk_subsingleton (U : Opens X) (x : (Discrete X)ᵒᵖ) :
    Subsingleton (((stalks X).obj (opn U)).obj x) := by
  refine ⟨fun s t => ?_⟩
  obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (opn U).obj (x := x.unop.as) s
  obtain ⟨W, hW, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq (opn U).obj (x := x.unop.as) t
  exact TopCat.Presheaf.germ_ext (opn U).obj (V ⊓ W) ⟨hV, hW⟩ (homOfLE inf_le_left)
    (homOfLE inf_le_right) (opens_hom_eq _ _)

lemma eq_of_pt {x y : X} (t : (pt x).obj (op ⟨y⟩)) : y = x := Discrete.eq_of_hom t.down

instance (x : X) (y : (Discrete X)ᵒᵖ) : Subsingleton ((pt x).obj y) :=
  ⟨fun s t => ULift.ext
    ((inferInstance : Subsingleton (y.unop ⟶ Discrete.mk x)).elim s.down t.down)⟩

lemma hom_ext_of_subsingleton {P Q : Fam X} (h : ∀ x, Subsingleton (Q.obj x)) (f g : P ⟶ Q) :
    f = g := NatTrans.ext (funext fun x => ConcreteCategory.hom_ext _ _ fun _ =>
  (h x).elim _ _)

section Values

variable {E : Type w} [Category.{u} E]

/-- The image of a subobject of the final object by a left exact functor. -/
lemma subsingleton_hom {R : Type*} [Category* R] [HasFiniteLimits R] {G : R ⥤ E}
    [PreservesFiniteLimits G] {S : R} (h : ∀ {P : R} (f g : P ⟶ S), f = g) (T : E) :
    Subsingleton (T ⟶ G.obj S) := by
  have h1 : Mono (terminal.from S) := ⟨fun f g _ => h f g⟩
  have h2 : Mono (G.map (terminal.from S)) := inferInstance
  exact ⟨fun f g => h2.right_cancellation f g
    ((IsTerminal.isTerminalObj G _ terminalIsTerminal).hom_ext _ _)⟩

/-- Two morphisms from the image of `P` are equal if they are so on the images of a family of
morphisms to `P` which separates the morphisms from `P`. -/
lemma adj_ext {R : Type*} [Category* R] (G : R ⥤ E) [G.IsLeftAdjoint] {P : R} {κ : Type*}
    {Y : κ → R} (c : ∀ k, Y k ⟶ P) (hc : ∀ {Z : R} (f g : P ⟶ Z), (∀ k, c k ≫ f = c k ≫ g) → f = g)
    {Z : E} (u v : G.obj P ⟶ Z) (h : ∀ k, G.map (c k) ≫ u = G.map (c k) ≫ v) : u = v := by
  let adj := Adjunction.ofIsLeftAdjoint G
  refine (adj.homEquiv _ _).injective (hc _ _ fun k => ?_)
  rw [← Adjunction.homEquiv_naturality_left, h, Adjunction.homEquiv_naturality_left]

variable (G G' : InvIm (Fam X) E)

instance instLex : PreservesFiniteLimits G.obj := G.property.1

instance instAdj : G.obj.IsLeftAdjoint := G.property.2

/-- The morphisms between inverse images on `Fam X` are determined by, and constructed from, their
values on the objects `pt x`. -/
def homEquivPt (hE : IsGiraudTopos E) : (G.obj ⟶ G'.obj) ≃
    (uliftYoneda.{u} ⋙ G.obj ⟶ (uliftYoneda.{u} : Discrete X ⥤ Fam X) ⋙ G'.obj) :=
  have := hasColimits_of_isGiraudTopos hE
  have := Presheaf.isLeftKanExtension_along_uliftYoneda_of_preservesColimits.{u} (L := G.obj)
    (Iso.refl (uliftYoneda.{u} ⋙ G.obj))
  G.obj.homEquivOfIsLeftKanExtension
    (Iso.refl (uliftYoneda.{u} ⋙ G.obj)).inv G'.obj

lemma subsingleton_pt (T : E) (x : X) : Subsingleton (T ⟶ G'.obj.obj (pt x)) :=
  subsingleton_hom (R := Fam X) (fun f g => hom_ext_of_subsingleton (fun _ => inferInstance) f g) T

lemma subsingleton_opn (T : E) (U : Opens X) :
    Subsingleton (T ⟶ G'.obj.obj ((stalks X).obj (opn U))) :=
  subsingleton_hom (R := Fam X) (fun f g => hom_ext_of_subsingleton (stalk_subsingleton U) f g) T

/-- There is at most one morphism between two inverse images on `Fam X`. -/
lemma subsingleton_invIm (hE : IsGiraudTopos E) : Subsingleton (G.obj ⟶ G'.obj) :=
  ⟨fun _ _ => (homEquivPt G G' hE).injective (NatTrans.ext (funext fun x =>
    (subsingleton_pt G' _ x.as).elim _ _))⟩

/-- There is at most one morphism between two inverse images on `Sh(X)` which come from
`Fam X`. -/
lemma subsingleton_stalks : Subsingleton (stalks X ⋙ G.obj ⟶ stalks X ⋙ G'.obj) := by
  constructor
  intro f g
  refine NatTrans.ext (funext fun P => ?_)
  have := (stalks_isInverseImage X).2
  refine adj_ext (stalks X ⋙ G.obj) (κ := Σ U : Opens X, opn U ⟶ P) (fun k => k.2)
    (fun {Z} a b h => ?_) _ _ fun k => ?_
  · refine CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _
      fun s => ?_))
    have h1 := congrArg (Opens.grothendieckTopology X).yonedaEquiv
      (h ⟨U.unop, (Opens.grothendieckTopology X).yonedaEquiv.symm s⟩)
    rwa [GrothendieckTopology.yonedaEquiv_comp, GrothendieckTopology.yonedaEquiv_comp,
      Equiv.apply_symm_apply] at h1
  · rw [f.naturality, g.naturality]
    exact congrArg (· ≫ _) ((subsingleton_opn G' _ k.1).elim _ _)

variable (hE : IsGiraudTopos E)

include hE in
/-- A morphism between the inverse images on `Sh(X)` gives morphisms between the values at the
objects `pt x`. -/
lemma exists_pt [T1Space X] (γ : stalks X ⋙ G.obj ⟶ stalks X ⋙ G'.obj) (x : X) :
    Nonempty (G.obj.obj (pt x) ⟶ G'.obj.obj (pt x)) := by
  obtain ⟨hel, -, -⟩ := isGiraudTopos_iff_elementary.1 hE
  have := hel.finiteLimits
  obtain ⟨_, ⟨_⟩⟩ := hel.closed
  obtain ⟨⟨𝒞⟩⟩ := hel.classifier
  let c : ∀ y : X, G'.obj.obj (pt y) ⟶ G'.obj.obj (⊤_ (Fam X)) := fun y =>
    G'.obj.map (terminal.from _)
  have hT : IsTerminal (G'.obj.obj (⊤_ (Fam X))) := IsTerminal.isTerminalObj _ _ terminalIsTerminal
  have hc : Extremal 𝒞 c := fun φ hφ => by
    refine adj_ext G'.obj (fun y : X => terminal.from (pt y)) (fun {Z} a b h => ?_) _ _
      fun y => (hφ y).trans (comp_tr _).symm
    refine NatTrans.ext (funext fun y => ConcreteCategory.hom_ext _ _ fun t => ?_)
    have h1 := congrArg (fun k => k.app y ⟨𝟙 _⟩) (h y.unop.as)
    have h2 : (terminal.from (pt y.unop.as)).app y ⟨𝟙 _⟩ = t := by
      have h3 : ∀ s t : (⊤_ (Fam X)).obj y, s = t := fun s t => uliftYonedaEquiv.{u}.symm.injective
        (Subsingleton.elim _ _)
      exact h3 _ _
    rw [← h2]
    exact h1
  have hm : Mono (c x) := ⟨fun f g _ => (subsingleton_pt G' _ x).elim f g⟩
  obtain ⟨φ, hφ⟩ := exists_pred 𝒞 (c x)
  let t : G.obj.obj (pt x) ⟶ G'.obj.obj (⊤_ (Fam X)) := hT.from _
  have h1 : t ≫ φ = tr 𝒞 _ := hc.stable t (t ≫ φ) fun y Z a b _ => by
    rw [holds_comp, hφ]
    suffices h : Nonempty (Z ⟶ G'.obj.obj (pt x)) from ⟨h.some, hT.hom_ext _ _⟩
    by_cases hxy : y = x
    · subst hxy
      exact ⟨b⟩
    let U : Opens X := ⟨{y}ᶜ, isOpen_compl_singleton⟩
    have hx : x ∈ U := fun h => hxy (Set.mem_singleton_iff.1 h).symm
    let i : pt x ⟶ (stalks X).obj (opn U) := uliftYonedaEquiv.{u}.symm
      (TopCat.Presheaf.germ (opn U).obj U x hx (𝟙 U))
    let e : (stalks X).obj (opn U) ⨯ pt y ⟶ pt x :=
      { app := fun z => ↾fun s => by
          refine False.elim ?_
          have h1 : z.unop.as ∈ U := mem_of_stalk ((prod.fst :
            (stalks X).obj (opn U) ⨯ pt y ⟶ _).app z s)
          exact h1 (eq_of_pt ((prod.snd : (stalks X).obj (opn U) ⨯ pt y ⟶ _).app z s))
        naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim _ _ }
    exact ⟨prod.lift (a ≫ G.obj.map i ≫ γ.app (opn U)) b ≫
      inv (prodComparison G'.obj _ _) ≫ G'.obj.map e⟩
  obtain ⟨u, -⟩ := (hφ t).1 h1
  exact ⟨u⟩

include hE in
/-- For every topos `E`, the functor from the points of `X'` to the points of `X` with values in
`E` is faithful. -/
theorem precomp_stalks_faithful :
    (InvIm.precomp (E := E) (stalks_isInverseImage X)).Faithful :=
  ⟨fun {G G'} _ _ _ => ObjectProperty.hom_ext _ ((subsingleton_invIm G G' hE).elim _ _)⟩

include hE in
/-- For every topos `E`, the functor from the points of `X'` to the points of `X` with values in
`E` is full, if the points of `X` are closed. -/
theorem precomp_stalks_full [T1Space X] :
    (InvIm.precomp (E := E) (stalks_isInverseImage X)).Full :=
  ⟨fun {G G'} γ => by
    let α : G.obj ⟶ G'.obj := (homEquivPt G G' hE).symm
      { app := fun x => (exists_pt G G' hE γ.hom x.as).some
        naturality := fun _ y _ => (subsingleton_pt G' _ y.as).elim _ _ }
    exact ⟨ObjectProperty.homMk α,
      ObjectProperty.hom_ext _ ((subsingleton_stalks G G').elim _ _)⟩⟩

end Values

/-- If a point of `X` is not isolated, the direct image functor of `X' → X` is not full. -/
theorem not_full_rightAdjoint {x : X} (hx : ¬ IsOpen {x}) {r : Fam X ⥤ TopCat.Sheaf (Type u) X}
    (adj : stalks X ⊣ r) : ¬ r.Full := by
  intro hr
  let Q : Fam X := (Functor.const _).obj PEmpty
  have h : ∀ y : (Discrete X)ᵒᵖ, ((stalks X).obj (r.obj (pt x))).obj y → False := fun y t => by
    obtain ⟨V, hV, s, -⟩ := TopCat.Presheaf.exists_germ_eq (r.obj (pt x)).obj
      (x := y.unop.as) t
    let g : (stalks X).obj (opn V) ⟶ pt x := (adj.homEquiv _ _).symm
      ((Opens.grothendieckTopology X).yonedaEquiv.symm s)
    have h1 : ∀ z ∈ V, z = x := fun z hz => eq_of_pt (g.app (op ⟨z⟩)
      (TopCat.Presheaf.germ (opn V).obj V z hz (𝟙 V)))
    have h2 : (V : Set X) = {x} := Set.eq_singleton_iff_unique_mem.2 ⟨h1 _ hV ▸ hV, h1⟩
    exact hx (h2 ▸ V.isOpen)
  let k : (stalks X).obj (r.obj (pt x)) ⟶ Q :=
    { app := fun y => ↾fun t => (h y t).elim
      naturality := fun y _ _ => ConcreteCategory.hom_ext _ _ fun t => (h y t).elim }
  obtain ⟨m, -⟩ := hr.map_surjective (adj.homEquiv _ _ k)
  exact (m.app (op ⟨x⟩) ⟨𝟙 _⟩ : PEmpty).elim

/-- ORG14LNb5gE-4307 (1:11:47) [prop], refuted as it is stated: there are topoi `R` and `R'` and a
morphism of topoi `R' → R`, with inverse image `F`, such that the functor from the morphisms
`E → R'` to the morphisms `E → R` is fully faithful for every topos `E`, while the direct image
functors, that is the right adjoints of `F`, are not full: `R'` is not a subtopos of `R` by this
morphism. -/
@[buffalo "ORG14LNb5gE-4307"]
theorem exists_fullyFaithful_not_subtopos :
    ∃ (R R' : Type (u + 1)) (_ : Category.{u} R) (_ : Category.{u} R') (F : R ⥤ R')
      (hF : IsInverseImage R R' F), IsGiraudTopos R ∧ IsGiraudTopos R' ∧
      (∀ (E : Type w) [Category.{u} E], IsGiraudTopos E →
        (InvIm.precomp (E := E) hF).Full ∧ (InvIm.precomp (E := E) hF).Faithful) ∧
      ∀ r : R' ⥤ R, (F ⊣ r) → ¬ r.Full := by
  let X : TopCat.{u} := TopCat.of (ULift.{u} ℝ)
  have hX : ¬ IsOpen {(⟨0⟩ : X)} := fun h => by
    have h1 := h.preimage (continuous_uliftUp : Continuous (ULift.up.{u} : ℝ → ULift.{u} ℝ))
    have h2 : (ULift.up.{u} : ℝ → ULift.{u} ℝ) ⁻¹' {⟨0⟩} = {0} := by ext; simp
    rw [h2] at h1
    exact not_isOpen_singleton (0 : ℝ) h1
  have : T1Space X := inferInstanceAs (T1Space (ULift.{u} ℝ))
  exact ⟨TopCat.Sheaf (Type u) X, Fam X, inferInstance, inferInstance, stalks X,
    stalks_isInverseImage X, sheaf_isGiraudTopos _,
    isGiraudTopos_of_equivalence (sheafBotEquivalence (Type u)) (sheaf_isGiraudTopos _),
    fun E _ hE => ⟨precomp_stalks_full hE, precomp_stalks_faithful hE⟩,
    fun _ adj => not_full_rightAdjoint hX adj⟩

end

end Buffalo.Topos.Subtopos
