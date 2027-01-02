/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.IndCardinal
public import Buffalo.CategoryTheory.CardinalFiltration
public import Buffalo.CategoryTheory.IndContinuous
public import Mathlib.CategoryTheory.SmallRepresentatives
public import Mathlib.CategoryTheory.Presentable.Adjunction
import Grothendieck.Attr

/-!
# Buffalo, topos theory: categories of functors with values in an accessible category

Let `E` be an accessible category and `I` a small category. We prove that `Hom(I, E)` is accessible,
as is `Hom(I[I⁻¹], E)`, the category of the functors `I ⥤ E` sending every arrow to an isomorphism:
entry 4gynb9uTEE4-5061 of `docs/buffalo-topos/index.tex`.

If `E` is `Ind_κ(C)`, then `Hom(I, E)` is the category of the families, functorial in `i`, of
presheaves on `C` with `κ`-filtered categories of elements. By an argument of
Löwenheim-Skolem type, every such object is, for a suitable cardinal `ν`, the `ν⁺`-directed union of
the subobjects of the same type with at most `ν` elements.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 1:24:21
* [Adámek, J. and Rosický, J., *Locally presentable and accessible
  categories*][Adamek_Rosicky_1994], 2.36 and 2.39 (the proof given here is a variant of theirs)
-/

@[expose] public section

universe w v u u₁

open CategoryTheory Limits Opposite Functor Cardinal

namespace Buffalo.Topos.Envelope

noncomputable section

namespace FunctorAccessible

/-! ## Closure under operations of small arity -/

section Closure

variable {κ ν : Cardinal.{w}} [Fact κ.IsRegular] {X Ω : Type w} {Ar : Ω → Type w}

/-- One step of the closure of a set under a family of operations. -/
def closureStep (r : X → Set X) (out : ∀ ω, (Ar ω → X) → Set X) (A : Set X) : Set X :=
  (A ∪ ⋃ x : A, r x) ∪ ⋃ p : Σ ω, Ar ω → A, out p.1 (fun a => p.2 a)

theorem mk_iUnion_le_of_le (h₀ : ℵ₀ ≤ ν) {ι : Type w} (hι : #ι ≤ ν) (f : ι → Set X)
    (hf : ∀ i, #(f i) ≤ ν) : #(⋃ i, f i) ≤ ν :=
  (mk_iUnion_le f).trans ((mul_le_mul' hι (ciSup_le' hf)).trans (mul_eq_self h₀).le)

omit [Fact κ.IsRegular] in
theorem mk_closureStep_le (h₀ : ℵ₀ ≤ ν) (hν : ν ^ κ = ν) (hΩ : #Ω ≤ ν) (hAr : ∀ ω, #(Ar ω) < κ)
    {r : X → Set X} (hr : ∀ x, #(r x) ≤ ν) {out : ∀ ω, (Ar ω → X) → Set X}
    (hout : ∀ ω m, #(out ω m) ≤ ν) {A : Set X} (hA : #A ≤ ν) : #(closureStep r out A) ≤ ν := by
  have h₂ {a b : Cardinal.{w}} (ha : a ≤ ν) (hb : b ≤ ν) : a + b ≤ ν :=
    (add_le_add ha hb).trans (add_eq_self h₀).le
  refine (mk_union_le _ _).trans (h₂ ((mk_union_le _ _).trans
    (h₂ hA (mk_iUnion_le_of_le h₀ hA _ (fun x => hr _)))) (mk_iUnion_le_of_le h₀ ?_ _ (fun p =>
      hout _ _)))
  rw [mk_sigma]
  refine (sum_le_mk_mul_iSup _).trans ((mul_le_mul' hΩ (ciSup_le' (fun ω => ?_))).trans
    (mul_eq_self h₀).le)
  rw [← power_def]
  exact (power_le_power_right hA).trans ((power_le_power_left
    (aleph0_pos.trans_le h₀).ne' (hAr ω).le).trans hν.le)

/-- Every set with at most `ν` elements is contained in a set with at most `ν` elements which is
stable under a family of at most `ν` operations of arity `< κ`, if `ν ^ κ = ν`. -/
theorem exists_closed (hκ : κ ≤ ν) (hν : ν ^ κ = ν) (hΩ : #Ω ≤ ν) (hAr : ∀ ω, #(Ar ω) < κ)
    (r : X → Set X) (hr : ∀ x, #(r x) ≤ ν) (out : ∀ ω, (Ar ω → X) → Set X)
    (hout : ∀ ω m, #(out ω m) ≤ ν) {S : Set X} (hS : #S ≤ ν) :
    ∃ T : Set X, S ⊆ T ∧ #T ≤ ν ∧ (∀ x ∈ T, r x ⊆ T) ∧
      ∀ ω m, (∀ a, m a ∈ T) → out ω m ⊆ T := by
  have h₀ : ℵ₀ ≤ ν := (IsRegular.aleph0_le (Fact.out : κ.IsRegular)).trans hκ
  let O := κ.ord.ToType
  let U : O → Set X := WellFoundedLT.fix (fun a U =>
    S ∪ ⋃ b : Set.Iio a, closureStep r out (U b.val b.property))
  have hU (a : O) : U a = S ∪ ⋃ b : Set.Iio a, closureStep r out (U b.val) :=
    WellFoundedLT.fix_eq _ a
  have hO : #O ≤ ν := by rw [mk_ord_toType]; exact hκ
  have hUc (a : O) : #(U a) ≤ ν := by
    induction a using WellFoundedLT.induction with
    | ind a ih =>
      rw [hU]
      refine (mk_union_le _ _).trans ((add_le_add hS (mk_iUnion_le_of_le h₀
        ((mk_set_le _).trans hO) _ (fun b => ?_))).trans (add_eq_self h₀).le)
      exact mk_closureStep_le h₀ hν hΩ hAr hr hout (ih b.val b.property)
  have hstep {a b : O} (h : b < a) : closureStep r out (U b) ⊆ U a := by
    rw [hU a]
    exact (Set.subset_iUnion (fun b : Set.Iio a => closureStep r out (U b.val)) ⟨b, h⟩).trans
      Set.subset_union_right
  have hmono {a b : O} (h : b < a) : U b ⊆ U a :=
    (Set.subset_union_left.trans Set.subset_union_left).trans (hstep h)
  have hbound {ι : Type w} (hι : #ι < κ) (f : ι → O) : ∃ b, ∀ i, f i ≤ b :=
    ⟨IsCardinalFiltered.max (κ := κ) f (by rwa [hasCardinalLT_iff_cardinal_mk_lt]),
      fun i => leOfHom (IsCardinalFiltered.toMax f _ i)⟩
  have hmax (a : O) : ∃ b, a < b := by
    have : NoMaxOrder O := noMaxOrder (IsRegular.aleph0_le Fact.out)
    exact exists_gt a
  have : Nonempty O := IsCardinalFiltered.nonempty O κ
  refine ⟨⋃ a, U a, ?_, mk_iUnion_le_of_le h₀ hO _ hUc, fun x hx => ?_, fun ω m hm => ?_⟩
  · refine Set.Subset.trans ?_ (Set.subset_iUnion U (Classical.arbitrary O))
    rw [hU]
    exact Set.subset_union_left
  · obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx
    obtain ⟨b, hb⟩ := hmax a
    refine Set.Subset.trans ?_ ((hstep hb).trans (Set.subset_iUnion U b))
    exact (Set.subset_iUnion (fun x : U a => r x) ⟨x, ha⟩).trans
      (Set.subset_union_right.trans Set.subset_union_left)
  · choose a ha using fun i => Set.mem_iUnion.1 (hm i)
    obtain ⟨b, hb⟩ := hbound (hAr ω) a
    obtain ⟨c, hc⟩ := hmax b
    have hm' (i) : m i ∈ U b := (hb i).lt_or_eq.elim (fun h => hmono h (ha i)) (fun h => h ▸ ha i)
    refine Set.Subset.trans ?_ ((hstep hc).trans (Set.subset_iUnion U c))
    exact (Set.subset_iUnion (fun p : Σ ω, Ar ω → U b => out p.1 (fun a => p.2 a))
      ⟨ω, fun i => ⟨m i, hm' i⟩⟩).trans Set.subset_union_right

end Closure

/-! ## Full subcategories of presheaves stable under small operations -/

section Presheaf

variable {D : Type w} [SmallCategory D]

/-- The elements of a presheaf. -/
abbrev Elt (G : Dᵒᵖ ⥤ Type w) : Type w := Σ d, G.obj d

theorem mk_over_le {ν : Cardinal.{w}} (hD : #(Σ d d' : D, d ⟶ d') ≤ ν) (d : D) :
    #(Σ d', d' ⟶ d) ≤ ν :=
  (mk_le_of_injective (f := fun p : Σ d', d' ⟶ d =>
    (⟨p.1, d, p.2⟩ : Σ d d' : D, d ⟶ d')) (by
      rintro ⟨a, f⟩ ⟨b, g⟩ h
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
      exact Sigma.ext rfl (Sigma.mk.inj_iff.1 (eq_of_heq h)).2)).trans hD

/-- A presheaf with few elements is presentable. -/
theorem isCardinalPresentable_of_mk_le {ν : Cardinal.{w}} (h₀ : ℵ₀ ≤ ν)
    [Fact (Order.succ ν).IsRegular] (hD : #(Σ d d' : D, d ⟶ d') ≤ ν) {G : Dᵒᵖ ⥤ Type w}
    (hG : #(Elt G) ≤ ν) : IsCardinalPresentable G (Order.succ ν) := by
  have (X : CostructuredArrow yoneda G) : IsCardinalPresentable
      ((CostructuredArrow.proj yoneda G ⋙ yoneda).obj X) (Order.succ ν) :=
    yoneda_isCardinalPresentable _ _
  refine isCardinalPresentable_of_isColimit _ (isColimitTautCocone G) (Order.succ ν) ?_
  rw [hasCardinalLT_iff_cardinal_mk_lt, Order.lt_succ_iff]
  let f (p : Σ y : Elt G, Σ d', d' ⟶ y.1.unop) : Arrow (CostructuredArrow yoneda G) :=
    Arrow.mk (CostructuredArrow.homMk p.2.2 rfl :
      CostructuredArrow.mk (yoneda.map p.2.2 ≫ yonedaEquiv.symm p.1.2) ⟶
        CostructuredArrow.mk (yonedaEquiv.symm p.1.2))
  have key {X Y : D} (g : X ⟶ Y) (t : G.obj (op Y)) (s : yoneda.obj X ⟶ G)
      (hg : yoneda.map g ≫ yonedaEquiv.symm t = s) :
      ∃ p, f p = Arrow.mk (CostructuredArrow.homMk g hg : CostructuredArrow.mk s ⟶
        CostructuredArrow.mk (yonedaEquiv.symm t)) := by
    subst hg
    exact ⟨⟨⟨op Y, t⟩, X, g⟩, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨X, Y, g⟩
    obtain ⟨Y, t, rfl⟩ := Y.mk_surjective
    obtain ⟨X, s, rfl⟩ := X.mk_surjective
    obtain ⟨t, rfl⟩ := yonedaEquiv.symm.surjective t
    exact key g.left t s (CostructuredArrow.w g)
  refine (mk_le_of_surjective hf).trans ?_
  rw [mk_sigma]
  exact (sum_le_mk_mul_iSup _).trans ((mul_le_mul' hG
    (ciSup_le' (fun y : Elt G => mk_over_le hD y.1.unop))).trans (mul_eq_self h₀).le)

/-- The inverse image of an essentially small property by a fully faithful functor. -/
theorem essentiallySmall_inverseImage {A : Type u} [Category.{v} A] {B : Type u₁}
    [Category.{w} B] (F : A ⥤ B) [F.Full] [F.Faithful] (Q : ObjectProperty B)
    [ObjectProperty.EssentiallySmall.{w} Q] :
    ObjectProperty.EssentiallySmall.{w} (Q.inverseImage F) := by
  obtain ⟨R, _, hR⟩ := ObjectProperty.EssentiallySmall.exists_small_le' Q
  let Z := {Y : Subtype R // ∃ X, Nonempty (F.obj X ≅ Y.val)}
  choose X hX using fun Y : Z => Y.property
  refine ⟨ObjectProperty.ofObj X, ?_, fun Y hY => ?_⟩
  · have : Small.{w} (Subtype R) := inferInstance
    have : Small.{w} Z := inferInstance
    infer_instance
  · obtain ⟨Y', hY', ⟨e⟩⟩ := hR _ hY
    let z : Z := ⟨⟨Y', hY'⟩, Y, ⟨e⟩⟩
    exact ⟨_, ObjectProperty.ofObj_apply _ z, ⟨F.preimageIso (e ≪≫ (hX z).some.symm)⟩⟩

variable (D) in
theorem exists_cardinal (κ : Cardinal.{w}) [Fact κ.IsRegular] (Ω : Type w) :
    ∃ ν : Cardinal.{w}, κ ≤ ν ∧ ν ^ κ = ν ∧ #Ω ≤ ν ∧ #(Σ d d' : D, d ⟶ d') ≤ ν := by
  have hκ : ℵ₀ ≤ κ := IsRegular.aleph0_le Fact.out
  let a := max κ (max #Ω #(Σ d d' : D, d ⟶ d'))
  have ha : a ≤ a ^ κ := self_le_power a (one_le_aleph0.trans hκ)
  refine ⟨a ^ κ, (le_max_left _ _).trans ha, ?_, ?_, ?_⟩
  · rw [← power_mul, mul_eq_self hκ]
  · exact ((le_max_left _ _).trans (le_max_right _ _)).trans ha
  · exact ((le_max_right _ _).trans (le_max_right _ _)).trans ha

variable {κ : Cardinal.{w}} [Fact κ.IsRegular] (K : ObjectProperty (Dᵒᵖ ⥤ Type w))
  (hJ : ∀ (J : Type w) [SmallCategory J] [IsCardinalFiltered J κ],
    K.IsClosedUnderColimitsOfShape J)
  {Ω : Type w} {Ar : Ω → Type w} (hAr : ∀ ω, #(Ar ω) < κ)
  (out : ∀ (G : Dᵒᵖ ⥤ Type w), K G → ∀ ω, (Ar ω → Elt G) → Set (Elt G))
  (hout : ∀ G hG ω m, (out G hG ω m).Subsingleton)
  (hK : ∀ G hG (H : Subfunctor G), (∀ ω m, (∀ a, (m a).2 ∈ H.obj (m a).1) →
    ∀ y ∈ out G hG ω m, y.2 ∈ H.obj y.1) → K H.toFunctor)

include hJ hAr hout hK

/-- A full subcategory of a category of presheaves which is stable under `κ`-filtered colimits, and
under the subobjects stable under a small family of operations of arity `< κ`, is accessible. -/
theorem isAccessibleCategory_of_operations : IsAccessibleCategory.{w} K.FullSubcategory := by
  obtain ⟨ν, hκ, hν, hΩ, hD⟩ := exists_cardinal D κ Ω
  have h₀ : ℵ₀ ≤ ν := (IsRegular.aleph0_le (Fact.out : κ.IsRegular)).trans hκ
  have : Fact (Order.succ ν).IsRegular := ⟨isRegular_succ h₀⟩
  have hμ : κ ≤ Order.succ ν := hκ.trans (Order.le_succ ν)
  have hcl (J : Type w) [SmallCategory J] [IsCardinalFiltered J (Order.succ ν)] :
      K.IsClosedUnderColimitsOfShape J := by
    have := IsCardinalFiltered.of_le J hμ
    exact hJ J
  have : HasCardinalFilteredColimits.{w} K.FullSubcategory (Order.succ ν) :=
    ⟨fun J _ _ => hasColimitsOfShape_of_hasColimitsOfShape_createsColimitsOfShape K.ι⟩
  have : K.ι.IsCardinalAccessible (Order.succ ν) := ⟨fun J _ _ => inferInstance⟩
  let P : ObjectProperty K.FullSubcategory := fun X => #(Elt X.obj) ≤ ν
  have hP : P ≤ isCardinalPresentable _ (Order.succ ν) := fun X hX =>
    have := isCardinalPresentable_of_mk_le h₀ hD hX
    isCardinalPresentable_of_ι K X
  have : ObjectProperty.EssentiallySmall.{w} P := by
    have := essentiallySmall_inverseImage K.ι
      (isCardinalPresentable (Dᵒᵖ ⥤ Type w) (Order.succ ν))
    exact .of_le (Q := (isCardinalPresentable (Dᵒᵖ ⥤ Type w) (Order.succ ν)).inverseImage K.ι)
      (fun X hX => isCardinalPresentable_of_mk_le h₀ hD hX)
  suffices h : P.IsCardinalFilteredGenerator (Order.succ ν) from
    ⟨Order.succ ν, inferInstance,
      { toHasCardinalFilteredGenerator := h.hasCardinalFilteredGenerator }⟩
  refine ⟨hP, fun X => ?_⟩
  -- the restrictions of the elements
  let r (x : Elt X.obj) : Set (Elt X.obj) :=
    Set.range (fun p : Σ d', d' ⟶ x.1.unop => ⟨op p.1, X.obj.map p.2.op x.2⟩)
  have hr (x) : #(r x) ≤ ν := mk_range_le.trans (mk_over_le hD _)
  have hout' (ω m) : #(out X.obj X.property ω m) ≤ ν := by
    have := (hout X.obj X.property ω m).coe_sort
    exact (mk_le_one_iff_set_subsingleton.2 (hout X.obj X.property ω m)).trans
      (one_le_aleph0.trans h₀)
  let J := {T : Set (Elt X.obj) // #T ≤ ν ∧ (∀ x ∈ T, r x ⊆ T) ∧
    ∀ ω m, (∀ a, m a ∈ T) → out X.obj X.property ω m ⊆ T}
  have hS {S : Set (Elt X.obj)} (hS : #S ≤ ν) : ∃ T : J, S ⊆ T.val := by
    obtain ⟨T, h₁, h₂⟩ := exists_closed hκ hν hΩ hAr r hr (out X.obj X.property) hout' hS
    exact ⟨⟨T, h₂⟩, h₁⟩
  have : IsCardinalFiltered J (Order.succ ν) := isCardinalFiltered_preorder _ _ (fun ι f hι => by
    obtain ⟨T, hT⟩ := hS (mk_iUnion_le_of_le h₀ (Order.lt_succ_iff.1 hι) (fun i => (f i).val)
      (fun i => (f i).property.1))
    exact ⟨T, fun i => (Set.subset_iUnion (fun i => (f i).val) i).trans hT⟩)
  have : IsFiltered J := isFiltered_of_isCardinalFiltered J (Order.succ ν)
  let sub (T : J) : Subfunctor X.obj :=
    { obj := fun d => {x | (⟨d, x⟩ : Elt X.obj) ∈ T.val}
      map := fun f x hx => T.property.2.1 _ hx ⟨⟨_, f.unop⟩, rfl⟩ }
  have hsub (T : J) : K (sub T).toFunctor :=
    hK X.obj X.property (sub T) (fun ω m hm y hy => T.property.2.2 ω m hm hy)
  have hle {T T' : J} (h : T ≤ T') : sub T ≤ sub T' := fun d x hx => h hx
  let F : J ⥤ K.FullSubcategory :=
    { obj := fun T => ⟨(sub T).toFunctor, hsub T⟩
      map := fun f => ObjectProperty.homMk (Subfunctor.homOfLe (hle (leOfHom f))) }
  let c : Cocone F :=
    { pt := X
      ι := { app := fun T => ObjectProperty.homMk (sub T).ι } }
  have hc : IsColimit (K.ι.mapCocone c) := evaluationJointlyReflectsColimits _ (fun d =>
    Types.FilteredColimit.isColimitOf _ _
      (fun x => by
        obtain ⟨T, hT⟩ := hS (S := {(⟨d, x⟩ : Elt X.obj)})
          (by rw [mk_singleton]; exact one_le_aleph0.trans h₀)
        exact ⟨T, ⟨x, hT rfl⟩, rfl⟩)
      (fun T T' x y hxy => ⟨IsFiltered.max T T', IsFiltered.leftToMax T T',
        IsFiltered.rightToMax T T', Subtype.ext hxy⟩))
  refine ⟨J, inferInstance, inferInstance, ⟨?_⟩⟩
  exact
    { diag := F
      ι := c.ι
      isColimit := isColimitOfReflects K.ι hc
      prop_diag_obj := fun T => (mk_le_of_injective (f := fun x : Elt (sub T).toFunctor =>
        (⟨⟨x.1, x.2.val⟩, x.2.property⟩ : T.val)) (by
          rintro ⟨d, x, hx⟩ ⟨d', x', hx'⟩ h
          obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (congrArg Subtype.val h)
          obtain rfl := eq_of_heq h
          rfl)).trans T.property.1 }

end Presheaf

/-! ## Presheaves with filtered categories of elements, in terms of elements -/

section Flat

variable {C : Type w} [SmallCategory C] {κ : Cardinal.{w}} [Fact κ.IsRegular]
  {X : Cᵒᵖ ⥤ Type w} {S : Type w} [SmallCategory S]

variable (X) in
/-- `x` is a diagram of elements of `X` over the diagram `v` of `C`. -/
def IsCompatible (v : S ⥤ C) (x : ∀ s, X.obj (op (v.obj s))) : Prop :=
  ∀ ⦃s s' : S⦄ (f : s ⟶ s'), X.map (v.map f).op (x s') = x s

variable (X) in
/-- The element `y` of `X(c)` is the vertex of a cocone over the diagram `x`. -/
def IsVertex (v : S ⥤ C) (x : ∀ s, X.obj (op (v.obj s))) (y : Σ c : C, X.obj (op c)) : Prop :=
  ∃ φ : ∀ s, v.obj s ⟶ y.1, (∀ ⦃s s' : S⦄ (f : s ⟶ s'), v.map f ≫ φ s' = φ s) ∧
    ∀ s, X.map (φ s).op y.2 = x s

theorem exists_isVertex (hX : elementsFiltered κ X) (hS : HasCardinalLT (Arrow S) κ) (v : S ⥤ C)
    (x : ∀ s, X.obj (op (v.obj s))) (hx : IsCompatible X v x) : ∃ y, IsVertex X v x y := by
  have : IsCardinalFiltered (CostructuredArrow yoneda X) κ := hX
  let u : S ⥤ CostructuredArrow yoneda X :=
    { obj := fun s => CostructuredArrow.mk (yonedaEquiv.symm (x s))
      map := fun f => CostructuredArrow.homMk (v.map f)
        ((yonedaEquiv_symm_naturality_left _ _ _).trans (congrArg _ (hx f)))
      map_id := fun s => by ext; exact v.map_id s
      map_comp := fun f g => by ext; exact v.map_comp f g }
  let t := IsCardinalFiltered.cocone u hS
  refine ⟨⟨t.pt.left, yonedaEquiv t.pt.hom⟩, fun s => (t.ι.app s).left, fun s s' f => ?_,
    fun s => ?_⟩
  · exact congrArg CommaMorphism.left (t.w f)
  · rw [yonedaEquiv_naturality]
    exact (congrArg yonedaEquiv (CostructuredArrow.w (t.ι.app s))).trans
      (Equiv.apply_symm_apply _ _)

theorem elementsFiltered_of_exists_isVertex
    (h : ∀ (S : SmallCategoryCardinalLT κ) (v : SmallCategoryCardinalLT.categoryFamily κ S ⥤ C)
      (x : ∀ s, X.obj (op (v.obj s))), IsCompatible X v x → ∃ y, IsVertex X v x y) :
    elementsFiltered κ X := by
  constructor
  intro A _ F hA
  obtain ⟨S, ⟨e⟩⟩ := SmallCategoryCardinalLT.exists_equivalence κ A hA
  let u := e.functor ⋙ F
  obtain ⟨⟨c, y⟩, φ, h₁, h₂⟩ := h S (u ⋙ CostructuredArrow.proj yoneda X)
    (fun s => yonedaEquiv (u.obj s).hom) (fun s s' f => by
      rw [yonedaEquiv_naturality]
      exact congrArg yonedaEquiv (CostructuredArrow.w (u.map f)))
  let t : Cocone u :=
    { pt := CostructuredArrow.mk (yonedaEquiv.symm y)
      ι :=
        { app := fun s => CostructuredArrow.homMk (φ s) (by
            refine (yonedaEquiv_symm_naturality_left _ _ _).trans ?_
            exact (Equiv.symm_apply_eq _).2 (h₂ s))
          naturality := fun s s' f => by
            ext
            exact (h₁ f).trans (Category.comp_id _).symm } }
  exact ⟨(Cocone.precompose (e.invFunIdAssoc F).inv).obj (t.whisker e.inverse)⟩

end Flat

/-! ## Functors with values in `Ind_κ(C)` -/

section IndCard

variable {C : Type w} [SmallCategory C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
  {I : Type w} [SmallCategory I]

/-- The presheaf `G(i, -)`. -/
abbrev slice (G : (Iᵒᵖ × C)ᵒᵖ ⥤ Type w) (i : I) : Cᵒᵖ ⥤ Type w :=
  (Prod.sectR (op i) C).op ⋙ G

variable (C I) in
/-- The presheaves `G` on `Iᵒᵖ × C` such that `G(i, -)` is in `Ind_κ(C)` for all `i`. -/
def slicesFiltered : ObjectProperty ((Iᵒᵖ × C)ᵒᵖ ⥤ Type w) :=
  fun G => ∀ i, elementsFiltered κ (slice G i)

instance (J : Type w) [SmallCategory J] [IsCardinalFiltered J κ] :
    (slicesFiltered C κ I).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro G ⟨p⟩ i
    exact elementsFiltered_of_isColimit κ
      (isColimitOfPreserves ((whiskeringLeft _ _ _).obj (Prod.sectR (op i) C).op) p.isColimit)
      (fun j => p.prop_diag_obj j i)

instance : (slicesFiltered C κ I).IsClosedUnderIsomorphisms where
  of_iso e h i := (elementsFiltered κ).prop_of_iso (isoWhiskerLeft _ e) (h i)

variable (C I) in
theorem slicesFiltered_isAccessibleCategory :
    IsAccessibleCategory.{w} (slicesFiltered C κ I).FullSubcategory := by
  choose y hy using fun (G) (hG : slicesFiltered C κ I G) (i : I)
    (S : SmallCategoryCardinalLT κ) (v : SmallCategoryCardinalLT.categoryFamily κ S ⥤ C) x hx =>
      exists_isVertex (hG i) (SmallCategoryCardinalLT.hasCardinalLT κ S) v x hx
  have hJ (J : Type w) [SmallCategory J] [IsCardinalFiltered J κ] :
      (slicesFiltered C κ I).IsClosedUnderColimitsOfShape J := inferInstance
  refine isAccessibleCategory_of_operations (κ := κ) (slicesFiltered C κ I) hJ
    (Ω := I × Σ S : SmallCategoryCardinalLT κ, SmallCategoryCardinalLT.categoryFamily κ S ⥤ C)
    (Ar := fun ω => SmallCategoryCardinalLT.categoryFamily κ ω.2.1) (fun ω => ?_)
    (fun G hG ω m => {z | ∃ (x : ∀ s, (slice G ω.1).obj (op (ω.2.2.obj s)))
      (hx : IsCompatible (slice G ω.1) ω.2.2 x), (∀ s, m s = ⟨op (op ω.1, ω.2.2.obj s), x s⟩) ∧
        z = ⟨op (op ω.1, (y G hG ω.1 ω.2.1 ω.2.2 x hx).1), (y G hG ω.1 ω.2.1 ω.2.2 x hx).2⟩})
    ?_ ?_
  · rw [← hasCardinalLT_iff_cardinal_mk_lt]
    refine (SmallCategoryCardinalLT.hasCardinalLT κ ω.2.1).of_injective
      (fun s => Arrow.mk (𝟙 s)) (fun s s' h => ?_)
    exact congrArg (fun f => f.left) h
  · rintro G hG ω m _ ⟨x, hx, hm, rfl⟩ _ ⟨x', hx', hm', rfl⟩
    obtain rfl : x = x' := funext (fun s =>
      eq_of_heq (Sigma.mk.inj_iff.1 ((hm s).symm.trans (hm' s))).2)
    rfl
  · intro G hG H h i
    refine elementsFiltered_of_exists_isVertex (fun S v x hx => ?_)
    have hx' : IsCompatible (slice G i) v (fun s => (x s).val) :=
      fun s s' f => congrArg Subtype.val (hx f)
    have hm := h (i, ⟨S, v⟩) (fun s => ⟨op (op i, v.obj s), (x s).val⟩) (fun s => (x s).property)
      _ ⟨fun s => (x s).val, hx', fun _ => rfl, rfl⟩
    obtain ⟨φ, h₁, h₂⟩ := hy G hG i S v _ hx'
    exact ⟨⟨_, ⟨_, hm⟩⟩, φ, h₁, fun s => Subtype.ext (h₂ s)⟩

/-- `Hom(I, Hom(Cᵒᵖ, Set)) ≃ Hom((Iᵒᵖ × C)ᵒᵖ, Set)`. -/
def uncurryEquiv : (I ⥤ Cᵒᵖ ⥤ Type w) ≌ ((Iᵒᵖ × C)ᵒᵖ ⥤ Type w) :=
  currying.trans (((prodOpEquiv Iᵒᵖ C).trans
    ((opOpEquivalence I).prod (CategoryTheory.Equivalence.refl (C := Cᵒᵖ)))).symm.congrLeft)

/-- The functors with values in `Ind_κ(C)`. -/
theorem slicesFiltered_uncurry (F : I ⥤ Cᵒᵖ ⥤ Type w) :
    slicesFiltered C κ I (uncurryEquiv.functor.obj F) ↔ ∀ i, elementsFiltered κ (F.obj i) :=
  forall_congr' (fun i => (elementsFiltered κ).prop_iff_of_iso
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun {c c'} f => by
      change ((F.map (𝟙 i)).app c ≫ (F.obj i).map f) ≫ 𝟙 _ = 𝟙 _ ≫ (F.obj i).map f
      rw [F.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id])))

variable (C I) in
theorem functor_indCard_isAccessibleCategory : IsAccessibleCategory.{w} (I ⥤ IndCard κ C) := by
  let P : ObjectProperty (I ⥤ Cᵒᵖ ⥤ Type w) := fun F => ∀ i, elementsFiltered κ (F.obj i)
  let W : (I ⥤ IndCard κ C) ⥤ P.FullSubcategory :=
    P.lift ((whiskeringRight I _ _).obj (elementsFiltered (C := C) κ).ι)
      (fun F i => (F.obj i).property)
  have : W.IsEquivalence :=
    { essSurj := ⟨fun F => ⟨(elementsFiltered κ).lift F.obj F.property,
        ⟨ObjectProperty.isoMk _ (Iso.refl _)⟩⟩⟩ }
  have e : P.FullSubcategory ≌ (slicesFiltered C κ I).FullSubcategory :=
    uncurryEquiv.congrFullSubcategory (by
      ext F
      exact slicesFiltered_uncurry κ F)
  have := slicesFiltered_isAccessibleCategory C κ I
  exact (W.asEquivalence.trans e).symm.isAccessibleCategory

end IndCard

end FunctorAccessible

/-- 4gynb9uTEE4-5061 (1:24:21) [prop] For `E` accessible and `I` small, `Hom(I, E)` is accessible,
as is `Hom(I[I⁻¹], E)`, which is the category of the functors `I ⥤ E` sending every arrow to an
isomorphism. -/
@[buffalo "4gynb9uTEE4-5061"]
theorem functors_isAccessibleCategory {E : Type u₁} [Category.{w} E] [IsAccessibleCategory.{w} E]
    (I : Type w) [SmallCategory I] :
    IsAccessibleCategory.{w} (I ⥤ E) ∧
    IsAccessibleCategory.{w} ((⊤ : MorphismProperty I).Localization ⥤ E) ∧
    IsAccessibleCategory.{w} ((⊤ : MorphismProperty I).FunctorsInverting E) := by
  obtain ⟨κ, _, _⟩ := IsAccessibleCategory.exists_cardinal.{w} E
  let e := accessibleEquivIndCard κ E
  have key (I : Type w) [SmallCategory I] : IsAccessibleCategory.{w} (I ⥤ E) :=
    have := FunctorAccessible.functor_indCard_isAccessibleCategory (SmallPresentable κ E) κ I
    (e.congrRight (E := I)).symm.isAccessibleCategory
  have h := key (⊤ : MorphismProperty I).Localization
  exact ⟨key I, h, (Localization.Construction.whiskeringLeftEquivalence ⊤ E).isAccessibleCategory⟩

end

end Buffalo.Topos.Envelope
