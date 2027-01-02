/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposClassifiedPoints
public import Buffalo.CategoryTheory.ToposObjectSubtopoi
public import Buffalo.CategoryTheory.ToposSum
import Grothendieck.Attr

/-!
# Buffalo, topos theory: locally connected topoi, and a converse characterization of topoi

## Main results

* `isRightAdjoint_of_continuous`: a functor out of a topos commuting with small limits has a left
  adjoint;
* `essential_iff_products`: the morphism `E → pt` is essential if and only if the constant sheaf
  functor commutes with products;
* `products_iff_locallyConnected`: this holds if and only if every object is a sum of connected
  objects;
* `isGiraudTopos_of_lex_extension`: a cocomplete category with a small strictly generating
  subcategory closed under finite limits, for which the left exact functors have a left exact
  extension to presheaves, is a topos.

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 1:24:13, and video
  `ORG14LNb5gE`, 4:15:02 and 5:01:24
-/

@[expose] public section

universe v w w'

open CategoryTheory Limits Opposite

namespace Buffalo.Topos.Classify

open Buffalo.Topos.Part02 Buffalo.Topos.Part03 Buffalo.Topos.Exactness Buffalo.Topos.Sum

section Adjoint

variable {E : Type w} [Category.{v} E]

/-- A functor out of a topos commuting with small limits has a left adjoint. -/
theorem isRightAdjoint_of_continuous {R : Type w'} [Category.{v} R] (hR : IsGiraudTopos R)
    (F : R ⥤ E) [PreservesLimitsOfSize.{v, v} F] : F.IsRightAdjoint := by
  obtain ⟨C, _, J, ⟨e⟩⟩ := isGiraudTopos_iff_exists_sheaf.1 hR
  have h1 : (e.inverse ⋙ F).IsRightAdjoint :=
    have : PreservesLimitsOfSize.{v, v} (e.inverse ⋙ F) := comp_preservesLimits _ _
    Exactness.isRightAdjoint_of_preservesLimits J _
  exact Functor.isRightAdjoint_of_iso ((Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e.unitIso.symm F ≪≫ Functor.leftUnitor F :
      e.functor ⋙ e.inverse ⋙ F ≅ F)

/-- ORG14LNb5gE-18084 (5:01:24) [prop] The morphism `f : E → pt` is essential, that is `f^*` has a
left adjoint, if and only if the constant sheaf functor `f^*` commutes with small products. -/
@[buffalo "ORG14LNb5gE-18084"]
theorem essential_iff_products (f : TopMor E (Type v)) :
    f.inv.IsRightAdjoint ↔ ∀ K : Type v, PreservesLimitsOfShape (Discrete K) f.inv := by
  constructor
  · intro h K
    infer_instance
  · intro h
    have := f.lex
    have := preservesLimits_of_preservesEqualizers_and_products f.inv
    exact isRightAdjoint_of_continuous point_isGiraudTopos f.inv

end Adjoint

/-! ## Locally connected topoi -/

section Connected

variable {E : Type w} [Category.{v} E]

/-- An object is connected if it is not initial and if in every decomposition as a sum of two
objects one of them is initial. -/
def IsConnectedObj (X : E) : Prop :=
  IsEmpty (IsInitial X) ∧ ∀ {A B : E} (a : A ⟶ X) (b : B ⟶ X),
    Nonempty (IsColimit (BinaryCofan.mk a b)) → Nonempty (IsInitial A) ∨ Nonempty (IsInitial B)

variable (E) in
/-- A category is locally connected if every object is a sum of connected objects. -/
def IsLocallyConnectedTopos : Prop :=
  ∀ X : E, ∃ (ι : Type v) (Xs : ι → E) (c : ∀ i, Xs i ⟶ X),
    Nonempty (IsColimit (Cofan.mk X c)) ∧ ∀ i, IsConnectedObj (Xs i)

variable (f : TopMor E (Type v))

/-- The morphism `f^*(pt) → f^*(I)` attached to an element of `I`. -/
abbrev pt {I : Type v} (i : I) : f.inv.obj PUnit.{v + 1} ⟶ f.inv.obj I := f.inv.map (↾fun _ => i)

lemma pt_map {I K : Type v} (i : I) (g : I → K) : pt f i ≫ f.inv.map (↾g) = pt f (g i) :=
  (f.inv.map_comp _ _).symm

/-- The constant morphism `X → f^*(I)`. -/
noncomputable abbrev const {I : Type v} (X : E) (i : I) : X ⟶ f.inv.obj I :=
  (invPointIsTerminal f).from X ≫ pt f i

lemma const_map {I K : Type v} (X : E) (i : I) (g : I → K) :
    const f X i ≫ f.inv.map (↾g) = const f X (g i) :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pt_map f i g))

lemma comp_const {I : Type v} {X Y : E} (h : X ⟶ Y) (i : I) : h ≫ const f Y i = const f X i :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ((invPointIsTerminal f).hom_ext _ _))

variable (hE : GiraudAxioms E)

include hE

/-- An object on which two different constant morphisms agree is initial. -/
lemma isInitial_of_const_eq {I : Type v} {X : E} {i j : I} (hij : i ≠ j)
    (h : const f X i = const f X j) : Nonempty (IsInitial X) :=
  hE.disjoint _ (invIsColimit f I) i j hij _ _ h

/-- A morphism from a connected object to a constant object is constant. -/
lemma exists_const {X : E} (hX : IsConnectedObj X) {I : Type v} (h : X ⟶ f.inv.obj I) :
    ∃ i, h = const f X i := by
  have := hE.finiteLimits
  have := hE.coproducts
  let c := invIsColimit f I
  obtain ⟨hd⟩ := hE.decomp c h
  let Xs : I → E := fun j => pullback h (pt f j)
  let p : ∀ j, Xs j ⟶ X := fun j => pullback.fst h (pt f j)
  have hd' : IsColimit (Cofan.mk X p) := hd
  obtain ⟨i, hi⟩ : ∃ i, IsEmpty (IsInitial (Xs i)) := by
    by_contra hne
    push Not at hne
    refine hX.1.false (IsInitial.ofUniqueHom
      (fun T => Cofan.IsColimit.desc hd' fun j => (hne j).some.to T) fun T m => ?_)
    exact Cofan.IsColimit.hom_ext hd' _ _ fun j => (hne j).some.hom_ext _ _
  have hpi : ∀ j, p j ≫ h = const f (Xs j) j := fun j => pullback.condition.trans
    (congrArg (· ≫ _) ((invPointIsTerminal f).hom_ext _ _))
  let B : E := ∐ fun j : {j // j ≠ i} => Xs j.val
  let b : B ⟶ X := Sigma.desc fun j => p j.val
  have hb : ∀ j : {j // j ≠ i}, Sigma.ι (fun j : {j // j ≠ i} => Xs j.val) j ≫ b = p j.val :=
    fun j => by simp [b]
  classical
  have hbin : IsColimit (BinaryCofan.mk (p i) b) := by
    refine BinaryCofan.IsColimit.mk _ (fun {T} u w => Cofan.IsColimit.desc hd' fun j =>
      if hj : j = i then eqToHom (by rw [hj]) ≫ u else Sigma.ι (fun j : {j // j ≠ i} => Xs j.val)
        ⟨j, hj⟩ ≫ w) (fun {T} u w => ?_) (fun {T} u w => ?_) fun {T} u w m h1 h2 => ?_
    · refine (Cofan.IsColimit.fac hd' _ i).trans ?_
      simp
    · refine Limits.Sigma.hom_ext _ _ fun j => ?_
      rw [← Category.assoc]
      refine (congrArg (· ≫ _) (hb j)).trans ((Cofan.IsColimit.fac hd' _ j.val).trans ?_)
      simp [j.property]
    · refine Cofan.IsColimit.hom_ext hd' _ _ fun j => ?_
      refine Eq.trans ?_ (Cofan.IsColimit.fac hd' _ j).symm
      by_cases hj : j = i
      · subst hj
        simpa using h1
      · simp only [hj, dite_false]
        rw [← h2, ← Category.assoc]
        exact congrArg (· ≫ m) (hb ⟨j, hj⟩).symm
  obtain hA | hB := hX.2 _ _ ⟨hbin⟩
  · exact (hi.false hA.some).elim
  · refine ⟨i, Cofan.IsColimit.hom_ext hd' _ _ fun j => ?_⟩
    by_cases hj : j = i
    · subst hj
      exact (hpi j).trans (comp_const f _ _).symm
    · obtain ⟨h3⟩ := isInitial_of_universal (fun c hc => hE.universal_coproduct c hc) hB.some
        (Sigma.ι (fun j : {j // j ≠ i} => Xs j.val) ⟨j, hj⟩)
      exact h3.hom_ext _ _

/-- PqCQM3Pcl6Q-5053 (1:24:13) [prop], first half: if every object of the topos `E` is a sum of
connected objects, the inverse image `Set ⥤ E` commutes with products. -/
theorem products_of_locallyConnected (h : IsLocallyConnectedTopos E) (K : Type v) :
    PreservesLimitsOfShape (Discrete K) f.inv := by
  have key : ∀ I : K → Type v, PreservesLimit (Discrete.functor I) f.inv := by
    intro I
    let c : Fan I := Fan.mk (∀ k, I k) fun k => ↾fun x => x k
    have hc : IsLimit c := Fan.IsLimit.mk _ (fun s => ↾fun x k => s.proj k x) (fun _ _ => rfl)
      fun s m hm => by
        ext x
        exact funext fun k => ConcreteCategory.congr_hom (hm k) x
    -- on a connected object
    have h1 : ∀ {X : E}, IsConnectedObj X → ∀ z : ∀ k, X ⟶ f.inv.obj (I k),
        ∃ t : X ⟶ f.inv.obj (∀ k, I k), ∀ k, t ≫ f.inv.map (c.proj k) = z k := by
      intro X hX z
      choose x hx using fun k => exists_const f hE hX (z k)
      exact ⟨const f X x, fun k => (const_map f X x _).trans (hx k).symm⟩
    have h2 : ∀ {X : E}, IsConnectedObj X → ∀ s t : X ⟶ f.inv.obj (∀ k, I k),
        (∀ k, s ≫ f.inv.map (c.proj k) = t ≫ f.inv.map (c.proj k)) → s = t := by
      intro X hX s t hst
      obtain ⟨x, rfl⟩ := exists_const f hE hX s
      obtain ⟨y, rfl⟩ := exists_const f hE hX t
      refine congrArg (const f X) (funext fun k => ?_)
      by_contra hne
      obtain ⟨h3⟩ := isInitial_of_const_eq f hE hne
        ((const_map f X x _).symm.trans ((hst k).trans (const_map f X y _)))
      exact hX.1.false h3
    refine preservesLimit_of_preserves_limit_cone hc
      ((isLimitMapConeFanMkEquiv f.inv _ _).symm ?_)
    have h3 : ∀ {X : E} (s t : X ⟶ f.inv.obj (∀ k, I k)),
        (∀ k, s ≫ f.inv.map (c.proj k) = t ≫ f.inv.map (c.proj k)) → s = t := by
      intro X s t hst
      obtain ⟨ι, Xs, p, ⟨hp⟩, hXs⟩ := h X
      refine Cofan.IsColimit.hom_ext hp _ _ fun i => h2 (hXs i) _ _ fun k => ?_
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hst k)).trans
        (Category.assoc _ _ _).symm)
    have h4 : ∀ {X : E} (z : ∀ k, X ⟶ f.inv.obj (I k)),
        ∃ t : X ⟶ f.inv.obj (∀ k, I k), ∀ k, t ≫ f.inv.map (c.proj k) = z k := by
      intro X z
      obtain ⟨ι, Xs, p, ⟨hp⟩, hXs⟩ := h X
      choose t ht using fun i => h1 (hXs i) fun k => p i ≫ z k
      refine ⟨Cofan.IsColimit.desc hp t, fun k => Cofan.IsColimit.hom_ext hp _ _ fun i => ?_⟩
      refine (Category.assoc _ _ _).symm.trans ?_
      exact (congrArg (· ≫ _) (Cofan.IsColimit.fac hp t i)).trans (ht i k)
    exact Fan.IsLimit.mk _ (fun s => (h4 s.proj).choose) (fun s => (h4 s.proj).choose_spec)
      fun s m hm => h3 _ _ fun k => (hm k).trans ((h4 s.proj).choose_spec k).symm
  exact ⟨fun {F} => preservesLimit_of_iso_diagram _ (Discrete.natIsoFunctor (F := F)).symm⟩

/-- PqCQM3Pcl6Q-5053 (1:24:13) [prop], second half: if the inverse image `Set ⥤ E` has a left
adjoint, every object of the topos `E` is a sum of connected objects. -/
theorem locallyConnected_of_essential (h : f.inv.IsRightAdjoint) : IsLocallyConnectedTopos E := by
  have := hE.finiteLimits
  intro X
  let L := f.inv.leftAdjoint
  let adj : L ⊣ f.inv := Adjunction.ofIsRightAdjoint f.inv
  let η : X ⟶ f.inv.obj (L.obj X) := adj.unit.app X
  let I : Type v := L.obj X
  let Xs : I → E := fun i => pullback η (pt f i)
  let p : ∀ i, Xs i ⟶ X := fun i => pullback.fst η (pt f i)
  obtain ⟨hp⟩ : Nonempty (IsColimit (Cofan.mk X p)) := hE.decomp (invIsColimit f I) η
  have hη : ∀ i, p i ≫ η = const f (Xs i) i := fun i => pullback.condition.trans
    (congrArg (· ≫ _) ((invPointIsTerminal f).hom_ext _ _))
  -- the morphisms to a constant object factor through `η`
  have hfac : ∀ {K : Type v} (t : X ⟶ f.inv.obj K), ∃ g : I → K, t = η ≫ f.inv.map (↾g) := by
    intro K t
    exact ⟨(adj.homEquiv X K).symm t, ((adj.homEquiv X K).apply_symm_apply t).symm.trans
      (adj.homEquiv_unit X K _)⟩
  have hcst : ∀ {K : Type v} (t : X ⟶ f.inv.obj K) (g : I → K), t = η ≫ f.inv.map (↾g) → ∀ i,
      p i ≫ t = const f (Xs i) (g i) := by
    rintro K _ g rfl i
    rw [← Category.assoc, hη]
    exact const_map f _ i g
  classical
  have hloc : ∀ (i : I) {K : Type v} (u : Xs i ⟶ f.inv.obj K), ∃ k, u = const f (Xs i) k := by
    intro i K u
    by_cases hK : Nonempty K
    · obtain ⟨k₀⟩ := hK
      let t : X ⟶ f.inv.obj K := Cofan.IsColimit.desc hp fun j =>
        if hj : j = i then eqToHom (by rw [hj]) ≫ u else const f _ k₀
      have ht : p i ≫ t = u := (Cofan.IsColimit.fac hp _ i).trans (by simp)
      obtain ⟨g, hg⟩ := hfac t
      exact ⟨g i, ht.symm.trans (hcst t g hg i)⟩
    · have : IsEmpty K := not_nonempty_iff.1 hK
      let t : X ⟶ f.inv.obj (Option K) := Cofan.IsColimit.desc hp fun j =>
        if hj : j = i then eqToHom (by rw [hj]) ≫ u ≫ f.inv.map (↾some) else const f _ none
      have hI : IsInitial (f.inv.obj K) :=
        IsInitial.ofUniqueHom (fun T => Cofan.IsColimit.desc (invIsColimit f K) fun k =>
          (this.false k).elim) fun T m => Cofan.IsColimit.hom_ext (invIsColimit f K) _ _ fun k =>
            (this.false k).elim
      obtain ⟨hJ⟩ := isInitial_of_universal (fun c hc => hE.universal_coproduct c hc) hI u
      -- `X i` is then initial, which contradicts the fact that `i` is a value of the unit
      exfalso
      let a : I → ULift.{v} Bool := fun _ => ⟨false⟩
      let b : I → ULift.{v} Bool := fun j => ⟨decide (j = i)⟩
      have hab : η ≫ f.inv.map (↾a) = η ≫ f.inv.map (↾b) := by
        refine Cofan.IsColimit.hom_ext hp _ _ fun j => ?_
        refine (hcst _ a rfl j).trans (Eq.trans ?_ (hcst _ b rfl j).symm)
        by_cases hj : j = i
        · subst hj
          exact hJ.hom_ext _ _
        · simp [a, b, hj]
      have h1 : (adj.homEquiv X _) (↾a) = (adj.homEquiv X _) (↾b) :=
        (adj.homEquiv_unit _ _ _).trans (hab.trans (adj.homEquiv_unit _ _ _).symm)
      have h2 := ConcreteCategory.congr_hom ((adj.homEquiv X _).injective h1) i
      have h3 : (⟨false⟩ : ULift.{v} Bool) = ⟨decide (i = i)⟩ := h2
      simp at h3
  refine ⟨I, Xs, p, ⟨hp⟩, fun i => ⟨⟨fun hJ => ?_⟩, fun {A B} a b ⟨hAB⟩ => ?_⟩⟩
  · obtain ⟨k, -⟩ := hloc i (hJ.to (f.inv.obj PEmpty.{v + 1}))
    exact k.elim
  · let u : Xs i ⟶ f.inv.obj (ULift.{v} Bool) :=
      hAB.desc (BinaryCofan.mk (const f A ⟨true⟩) (const f B ⟨false⟩))
    have hua : a ≫ u = const f A ⟨true⟩ := hAB.fac _ ⟨.left⟩
    have hub : b ≫ u = const f B ⟨false⟩ := hAB.fac _ ⟨.right⟩
    obtain ⟨⟨k⟩, hk⟩ := hloc i u
    rw [hk, comp_const] at hua hub
    cases k
    · exact .inl (isInitial_of_const_eq f hE (by simp) hua)
    · exact .inr (isInitial_of_const_eq f hE (by simp) hub)

omit hE

/-- PqCQM3Pcl6Q-5053 (1:24:13) [prop] The inverse image `Set ⥤ E` commutes with infinite products
if and only if the topos `E` is locally connected: every object is a sum of connected objects. -/
@[buffalo "PqCQM3Pcl6Q-5053"]
theorem products_iff_locallyConnected (hT : IsGiraudTopos E) :
    (∀ K : Type v, PreservesLimitsOfShape (Discrete K) f.inv) ↔ IsLocallyConnectedTopos E :=
  ⟨fun h => locallyConnected_of_essential f (isGiraudTopos_iff.1 hT)
    ((essential_iff_products f).2 h), products_of_locallyConnected f (isGiraudTopos_iff.1 hT)⟩

end Connected

/-! ## A converse characterization of topoi -/

/-- ORG14LNb5gE-15302 (4:15:02) [prop] Let `i : C ⥤ E` be a small full subcategory closed under
finite limits of a category with small colimits, strictly generating: for every `X`, a compatible
family of morphisms `C ∋ c → T` indexed by the morphisms `c → X` comes from one and only one
morphism `X → T`. If every left exact functor `C ⥤ E` has a left exact extension `Ĉ ⥤ E` commuting
with colimits, then `E` is a topos. (Only the extension of `i` is used.) -/
@[buffalo "ORG14LNb5gE-15302"]
theorem isGiraudTopos_of_lex_extension {E : Type w} [Category.{v} E] {C : Type v} [SmallCategory C]
    (i : C ⥤ E) [i.Full] [i.Faithful] [PreservesFiniteLimits i]
    (hi : ∀ (X T : E) (x : ∀ c, (i.obj c ⟶ X) → (i.obj c ⟶ T)),
      (∀ c c' (f : i.obj c ⟶ X) (f' : i.obj c' ⟶ X) {Z : E} (a : Z ⟶ i.obj c) (a' : Z ⟶ i.obj c'),
        a ≫ f = a' ≫ f' → a ≫ x c f = a' ≫ x c' f') → ∃! t : X ⟶ T, ∀ c f, f ≫ t = x c f)
    (h : ∀ F : C ⥤ E, PreservesFiniteLimits F → ∃ L : (Cᵒᵖ ⥤ Type v) ⥤ E,
      L.IsLeftAdjoint ∧ PreservesFiniteLimits L ∧ Nonempty (yoneda ⋙ L ≅ F)) :
    IsGiraudTopos E := by
  obtain ⟨L, hL, hlex, ⟨e⟩⟩ := h i inferInstance
  let N := L.rightAdjoint
  let adj : L ⊣ N := Adjunction.ofIsLeftAdjoint L
  -- the sections of `N X`
  let s (c : C) (X : E) : (i.obj c ⟶ X) ≃ (N.obj X).obj (op c) :=
    ((e.app c).homCongr (Iso.refl X)).symm.trans ((adj.homEquiv _ _).trans yonedaEquiv)
  have hs : ∀ (c : C) {X Y : E} (f : i.obj c ⟶ X) (g : X ⟶ Y),
      s c Y (f ≫ g) = (N.map g).app (op c) (s c X f) := by
    intro c X Y f g
    have h1 : ((e.app c).homCongr (Iso.refl Y)).symm (f ≫ g) =
        ((e.app c).homCongr (Iso.refl X)).symm f ≫ g := by simp [Iso.homCongr]
    change yonedaEquiv (adj.homEquiv _ _ (((e.app c).homCongr (Iso.refl Y)).symm (f ≫ g))) = _
    rw [h1, adj.homEquiv_naturality_right, yonedaEquiv_comp]
    rfl
  have hs' : ∀ {c d : C} (k : d ⟶ c) {X : E} (f : i.obj c ⟶ X),
      s d X (i.map k ≫ f) = (N.obj X).map k.op (s c X f) := by
    intro c d k X f
    have h1 : ((e.app d).homCongr (Iso.refl X)).symm (i.map k ≫ f) =
        L.map (yoneda.map k) ≫ ((e.app c).homCongr (Iso.refl X)).symm f := by
      have h2 : L.map (yoneda.map k) ≫ e.hom.app c = e.hom.app d ≫ i.map k := e.hom.naturality k
      simp [Iso.homCongr, reassoc_of% h2]
    change yonedaEquiv (adj.homEquiv _ _ (((e.app d).homCongr (Iso.refl X)).symm (i.map k ≫ f))) = _
    rw [h1, adj.homEquiv_naturality_left, ← yonedaEquiv_naturality]
    rfl
  have hsep : ∀ {Z T : E} (u w : Z ⟶ T), (∀ c (f : i.obj c ⟶ Z), f ≫ u = f ≫ w) → u = w := by
    intro Z T u w huw
    obtain ⟨t, -, ht⟩ := hi Z T (fun c f => f ≫ w) fun c c' f f' Z' a a' haa => by
      rw [← Category.assoc, haa, Category.assoc]
    exact (ht u huw).trans (ht w fun _ _ => rfl).symm
  have hff : N.Faithful := ⟨fun {X Y} g g' hg => hsep _ _ fun c f => (s c Y).injective (by
    rw [hs, hs, hg])⟩
  have hfull : N.Full := ⟨fun {X Y} α => by
    obtain ⟨t, ht, -⟩ := hi X Y (fun c f => (s c Y).symm (α.app (op c) (s c X f))) (by
      intro c c' f f' Z a a' haa
      refine hsep _ _ fun d g => ?_
      obtain ⟨k, hk⟩ := i.map_surjective (g ≫ a)
      obtain ⟨k', hk'⟩ := i.map_surjective (g ≫ a')
      rw [← Category.assoc, ← Category.assoc, ← hk, ← hk']
      refine (s d Y).injective ?_
      rw [hs', hs', Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← NatTrans.naturality_apply,
        ← NatTrans.naturality_apply, ← hs', ← hs', hk, hk', Category.assoc, haa, Category.assoc])
    refine ⟨t, ?_⟩
    ext ⟨c⟩ x
    obtain ⟨f, rfl⟩ := (s c X).surjective x
    exact (hs c f t).symm.trans
      ((congrArg (s c Y) (ht c f)).trans (Equiv.apply_symm_apply _ _))⟩
  exact isGiraudTopos_iff_exists_presheaf.2 ⟨C, inferInstance, N, L, hfull, hff, ⟨adj⟩, hlex⟩

end Buffalo.Topos.Classify
