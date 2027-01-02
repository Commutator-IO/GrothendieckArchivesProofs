/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposPart06a
public import Mathlib.CategoryTheory.Limits.VanKampen
import Grothendieck.Attr

/-!
# Buffalo, topos theory: accessibility of the objects of a category with a small generating family

Let `E` be a category with fibre products and kernels, in which the `κ₀`-filtered colimits exist and
are universal, and such that the kernels of double arrows commute with them. Let `G` be a small
family of objects such that every object `X` is the target of a strictly epimorphic family with
sources in `G`. Then every object of `E` is accessible.

The statement of the lectures does not suppose that the `κ₀`-filtered colimits are universal. This
hypothesis is used here to lift the morphisms `X ⟶ colim Y_α`; the kernels give the uniqueness of
the liftings.

## Main results

* `exists_index`: an increasing `κ`-filtered system of subsets of a set with less than `κ` elements
  is stationary;
* `exists_eq_of_kernels`: the uniqueness of the liftings, from the accessibility of the kernels;
* `isPresentable_of_generating`: every object is accessible;
* `isPiAccessibleCat_of_generating`: the category is accessible.

## References

* the Buffalo lectures on topos theory (1973), video `4gynb9uTEE4`, 4:37:34
-/

@[expose] public section

universe v u

open CategoryTheory Limits Opposite Cardinal

namespace Buffalo.Topos.Part06

/-- An increasing system of subsets of a set with less than `κ` elements, indexed by a `κ`-filtered
category, is stationary. -/
lemma exists_index {κ : Cardinal.{v}} [Fact κ.IsRegular] {J : Type v} [SmallCategory J]
    [IsCardinalFiltered J κ] {S : Type v} (hS : HasCardinalLT S κ) (R : J → Set S)
    (hR : ∀ {j j' : J}, (j ⟶ j') → R j ⊆ R j') : ∃ j₀, ∀ j, R j ⊆ R j₀ := by
  choose f hf using fun s : {s : S // ∃ j, s ∈ R j} => s.property
  have h1 : HasCardinalLT {s : S // ∃ j, s ∈ R j} κ :=
    hS.of_injective _ Subtype.val_injective
  exact ⟨IsCardinalFiltered.max f h1, fun j s hs =>
    hR (IsCardinalFiltered.toMax f h1 ⟨s, j, hs⟩) (hf ⟨s, j, hs⟩)⟩

section

variable {E : Type u} [Category.{v} E] {ι : Type v} (G : ι → E)

/-- Every object is the target of a strictly epimorphic family with sources in `G`. -/
def StrictlyGenerating : Prop :=
  ∀ X : E, EffectiveEpiFamily (fun p : Σ i, (G i ⟶ X) => G p.1) fun p => p.2

variable {G}

lemma StrictlyGenerating.ext (hG : StrictlyGenerating G) {X Y : E} {u w : X ⟶ Y}
    (h : ∀ i (g : G i ⟶ X), g ≫ u = g ≫ w) : u = w := by
  have := hG X
  exact EffectiveEpiFamily.hom_ext (fun p : Σ i, (G i ⟶ X) => G p.1) (fun p => p.2) _ _
    fun p => h p.1 p.2

lemma StrictlyGenerating.exists_desc (hG : StrictlyGenerating G) {X Y : E}
    (e : ∀ i, (G i ⟶ X) → (G i ⟶ Y))
    (h : ∀ {Z : E} i k (g : G i ⟶ X) (g' : G k ⟶ X) (a : Z ⟶ G i) (b : Z ⟶ G k),
      a ≫ g = b ≫ g' → a ≫ e i g = b ≫ e k g') :
    ∃ u : X ⟶ Y, ∀ i (g : G i ⟶ X), g ≫ u = e i g := by
  have := hG X
  exact ⟨EffectiveEpiFamily.desc (fun p : Σ i, (G i ⟶ X) => G p.1) (fun p => p.2)
    (fun p => e p.1 p.2) fun p q a b hab => h p.1 q.1 p.2 q.2 a b hab,
    fun i g => EffectiveEpiFamily.fac (fun p : Σ i, (G i ⟶ X) => G p.1) (fun p => p.2) _ _ ⟨i, g⟩⟩

section Kernels

variable [HasEqualizers E] {κ₀ : Cardinal.{v}} [Fact κ₀.IsRegular]
  {J : Type v} [SmallCategory J] {F : J ⥤ E} {c : Cocone F}

/-- The composites of `u : P ⟶ F j` with the transition morphisms. -/
def pairMap {P : E} {j : J} (u : P ⟶ F.obj j) :
    (Functor.const (Under j)).obj P ⟶ Under.forget j ⋙ F where
  app a := u ≫ F.map a.hom
  naturality a b f := by
    change 𝟙 P ≫ u ≫ F.map b.hom = (u ≫ F.map a.hom) ≫ F.map f.right
    rw [Category.id_comp, Category.assoc, ← F.map_comp, Under.w]

/-- The double arrows `P ⇉ F j'`, for `j ⟶ j'`. -/
def pairDiagram {P : E} {j : J} (u w : P ⟶ F.obj j) : Under j ⥤ WalkingParallelPair ⥤ E :=
  (parallelPair (pairMap u) (pairMap w)).flip

/-- The double arrow `P ⇉ colim F`, as a cocone. -/
noncomputable def pairCocone (c : Cocone F) {P : E} {j : J} (u w : P ⟶ F.obj j) :
    Cocone (pairDiagram u w) where
  pt := parallelPair (u ≫ c.ι.app j) (w ≫ c.ι.app j)
  ι :=
    { app := fun a =>
        { app := WalkingParallelPair.rec (𝟙 P) (c.ι.app a.right)
          naturality := by
            rintro _ _ (_ | _ | _)
            · change (u ≫ F.map a.hom) ≫ c.ι.app a.right = 𝟙 P ≫ u ≫ c.ι.app j
              rw [Category.id_comp, Category.assoc, c.w]
            · change (w ≫ F.map a.hom) ≫ c.ι.app a.right = 𝟙 P ≫ w ≫ c.ι.app j
              rw [Category.id_comp, Category.assoc, c.w]
            · exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans
                ((Category.id_comp _).trans ((Category.comp_id _).symm.trans
                  (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _).symm))) }
      naturality := fun a b f => by
        refine NatTrans.ext (funext fun | .zero => ?_ | .one => ?_)
        · rfl
        · exact (c.w f.right).trans (Category.comp_id _).symm }

/-- The double arrow `P ⇉ colim F` is the colimit of the double arrows `P ⇉ F j'`. -/
noncomputable def pairCoconeIsColimit [IsFiltered J] (hc : IsColimit c) {P : E} {j : J}
    (u w : P ⟶ F.obj j) : IsColimit (pairCocone c u w) :=
  have : CategoryTheory.IsConnected (Under j) := IsFiltered.isConnected _
  evaluationJointlyReflectsColimits _ fun
    | .zero => isColimitConstCocone (Under j) P
    | .one => (Functor.Final.isColimitWhiskerEquiv (Under.forget j) c).symm hc

/-- If two morphisms `P ⟶ F j` have the same image in the colimit, then their kernels in the
`F j'`, `j ⟶ j'`, are jointly epimorphic. -/
lemma jointly_epi_kernels [(lim : (WalkingParallelPair ⥤ E) ⥤ E).IsCardinalAccessible κ₀]
    [IsCardinalFiltered J κ₀] (hc : IsColimit c) {P : E} {j : J} (u w : P ⟶ F.obj j)
    (huw : u ≫ c.ι.app j = w ≫ c.ι.app j) {T : E} {x y : P ⟶ T}
    (h : ∀ (a : Under j), equalizer.ι (u ≫ F.map a.hom) (w ≫ F.map a.hom) ≫ x =
      equalizer.ι (u ≫ F.map a.hom) (w ≫ F.map a.hom) ≫ y) : x = y := by
  have := isFiltered_of_isCardinalFiltered J κ₀
  have : PreservesColimitsOfShape (Under j) (lim : (WalkingParallelPair ⥤ E) ⥤ E) :=
    Functor.preservesColimitsOfShape_of_isCardinalAccessible _ κ₀ _
  have hl := isColimitOfPreserves (lim : (WalkingParallelPair ⥤ E) ⥤ E)
    (pairCoconeIsColimit hc u w)
  let K := parallelPair (u ≫ c.ι.app j) (w ≫ c.ι.app j)
  let q : limit K ⟶ P := limit.π K .zero
  have hq : q ≫ x = q ≫ y := by
    refine hl.hom_ext fun a => ?_
    let r : limit ((pairDiagram u w).obj a) ⟶ P := limit.π ((pairDiagram u w).obj a) .zero
    have h1 : lim.map ((pairCocone c u w).ι.app a) ≫ q = r :=
      (limMap_π _ _).trans (Category.comp_id _)
    have h2 : r ≫ u ≫ F.map a.hom = r ≫ w ≫ F.map a.hom :=
      (limit.w ((pairDiagram u w).obj a) WalkingParallelPairHom.left).trans
        (limit.w ((pairDiagram u w).obj a) WalkingParallelPairHom.right).symm
    have h3 : r ≫ x = r ≫ y := by
      rw [← equalizer.lift_ι r h2, Category.assoc, h a, Category.assoc]
    change lim.map ((pairCocone c u w).ι.app a) ≫ q ≫ x =
      lim.map ((pairCocone c u w).ι.app a) ≫ q ≫ y
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ x) h1).trans (h3.trans
      ((congrArg (· ≫ y) h1.symm).trans (Category.assoc _ _ _))))
  have hs : equalizer.lift (𝟙 P) (by rw [huw]) ≫ q = 𝟙 P := equalizer.lift_ι _ _
  have h4 := congrArg (equalizer.lift (𝟙 P) (by rw [huw]) ≫ ·) hq
  simp only [← Category.assoc, hs, Category.id_comp] at h4
  exact h4

variable [(lim : (WalkingParallelPair ⥤ E) ⥤ E).IsCardinalAccessible κ₀]
  {κ : Cardinal.{v}} [Fact κ.IsRegular] (hκ : κ₀ ≤ κ) [IsCardinalFiltered J κ]

include hκ

/-- The uniqueness of the liftings: two morphisms `P ⟶ F j` with the same image in a `κ`-filtered
colimit are equal in some `F j'`, if `P` receives less than `κ` morphisms from the generators. -/
lemma exists_eq_of_kernels (hG : StrictlyGenerating G) (hc : IsColimit c) {P : E}
    (hP : HasCardinalLT (Σ i, (G i ⟶ P)) κ) {j : J} (u w : P ⟶ F.obj j)
    (huw : u ≫ c.ι.app j = w ≫ c.ι.app j) :
    ∃ (j' : J) (a : j ⟶ j'), u ≫ F.map a = w ≫ F.map a := by
  have := IsCardinalFiltered.of_le J hκ
  obtain ⟨a₀, h₀⟩ := exists_index hP
    (fun a : Under j => {p | p.2 ≫ u ≫ F.map a.hom = p.2 ≫ w ≫ F.map a.hom})
    (fun {a b} f p hp => by
      have h1 := congrArg (· ≫ F.map f.right) (hp : _ = _)
      simp only [Category.assoc, ← F.map_comp, Under.w] at h1
      exact h1)
  refine ⟨a₀.right, a₀.hom, jointly_epi_kernels (κ₀ := κ₀) hc u w huw fun a => hG.ext fun i g => ?_⟩
  have h1 : (⟨i, g ≫ equalizer.ι (u ≫ F.map a.hom) (w ≫ F.map a.hom)⟩ : Σ i, (G i ⟶ P)) ∈
      {p : Σ i, (G i ⟶ P) | p.2 ≫ u ≫ F.map a.hom = p.2 ≫ w ≫ F.map a.hom} := by
    change (g ≫ equalizer.ι _ _) ≫ _ = (g ≫ equalizer.ι _ _) ≫ _
    rw [Category.assoc, equalizer.condition, Category.assoc]
  have h2 := h₀ a h1
  change (g ≫ equalizer.ι _ _) ≫ _ = (g ≫ equalizer.ι _ _) ≫ _ at h2
  simpa only [Category.assoc] using h2

/-- The existence of the liftings: if the `κ`-filtered colimit is universal, every morphism to it
factors through some `F j`. -/
lemma exists_lift [HasPullbacks E] (hG : StrictlyGenerating G) (hc : IsUniversalColimit c) {X : E}
    (hX : HasCardinalLT (Σ i, (G i ⟶ X)) κ)
    (hXX : HasCardinalLT ((Σ i, (G i ⟶ X)) × (Σ i, (G i ⟶ X))) κ)
    (hP : ∀ (p q : Σ i, (G i ⟶ X)), HasCardinalLT (Σ i, (G i ⟶ pullback p.2 q.2)) κ)
    (f : X ⟶ c.pt) : ∃ (j : J) (g : X ⟶ F.obj j), g ≫ c.ι.app j = f := by
  have := IsCardinalFiltered.of_le J hκ
  -- the points of `X` which can be lifted
  let R (j : J) : Set (Σ i, (G i ⟶ X)) := {p | ∃ s : G p.1 ⟶ F.obj j, s ≫ c.ι.app j = p.2 ≫ f}
  obtain ⟨j₀, h₀⟩ := exists_index hX R fun {j j'} φ p ⟨s, hs⟩ =>
    ⟨s ≫ F.map φ, by rw [Category.assoc, c.w, hs]⟩
  choose s hs using fun p : {p // p ∈ R j₀} => p.property
  -- the liftings can be chosen compatible
  choose j₁ a₁ ha₁ using fun x : {p // p ∈ R j₀} × {p // p ∈ R j₀} =>
    exists_eq_of_kernels hκ hG hc.isColimit (hP x.1.val x.2.val)
      (pullback.fst x.1.val.2 x.2.val.2 ≫ s x.1) (pullback.snd x.1.val.2 x.2.val.2 ≫ s x.2) (by
        rw [Category.assoc, Category.assoc, hs, hs, pullback.condition_assoc])
  have hS : HasCardinalLT ({p // p ∈ R j₀} × {p // p ∈ R j₀}) κ :=
    hXX.of_injective (Prod.map Subtype.val Subtype.val)
      (Subtype.val_injective.prodMap Subtype.val_injective)
  obtain ⟨k, b, a, hab⟩ := IsCardinalFiltered.wideSpan a₁ hS
  have key {Z : E} (p q : {p // p ∈ R j₀}) (g : Z ⟶ G p.val.1) (g' : Z ⟶ G q.val.1)
      (hgg : g ≫ p.val.2 = g' ≫ q.val.2) : g ≫ s p ≫ F.map a = g' ≫ s q ≫ F.map a := by
    have h1 := congrArg (fun m => pullback.lift g g' hgg ≫ m ≫ F.map (b (p, q))) (ha₁ (p, q))
    simp only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd_assoc, ← F.map_comp,
      hab] at h1
    exact h1
  -- the pull-back of the colimit
  let F' : J ⥤ E :=
    { obj := fun j => pullback f (c.ι.app j)
      map := fun {j j'} φ => pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ F.map φ) (by
        rw [Category.assoc, c.w, pullback.condition])
      map_id := fun j => pullback.hom_ext (by simp) (by simp)
      map_comp := fun φ ψ => pullback.hom_ext (by simp) (by simp) }
  let c' : Cocone F' :=
    { pt := X
      ι :=
        { app := fun j => pullback.fst _ _
          naturality := fun j j' φ => (pullback.lift_fst _ _ _).trans (Category.comp_id _).symm } }
  let α : F' ⟶ F :=
    { app := fun j => pullback.snd _ _
      naturality := fun j j' φ => pullback.lift_snd _ _ _ }
  have hp (j : J) : IsPullback (c'.ι.app j) (α.app j) f (c.ι.app j) := .of_hasPullback _ _
  obtain ⟨hc'⟩ := hc c' α f (NatTrans.ext (funext fun j => (pullback.condition).symm))
    (fun j j' φ => .of_right (h₁₂ := c'.ι.app j') (h₂₂ := c.ι.app j') (by
      rw [c'.w, c.w]
      exact hp j) (α.naturality φ) (hp j')) hp
  have hm {j : J} {i : ι} (g : G i ⟶ F'.obj j) : (⟨i, g ≫ c'.ι.app j⟩ : Σ i, (G i ⟶ X)) ∈ R j₀ :=
    h₀ j ⟨g ≫ α.app j, by
      change (g ≫ α.app j) ≫ c.ι.app j = (g ≫ c'.ι.app j) ≫ f
      rw [Category.assoc, Category.assoc, (hp j).w]⟩
  choose v hv using fun j => hG.exists_desc (X := F'.obj j) (Y := F.obj k)
    (fun i g => s ⟨⟨i, g ≫ c'.ι.app j⟩, hm g⟩ ≫ F.map a) fun i k g g' x y hxy =>
      key ⟨⟨i, _⟩, hm g⟩ ⟨⟨k, _⟩, hm g'⟩ x y (by
        change x ≫ g ≫ c'.ι.app j = y ≫ g' ≫ c'.ι.app j
        rw [← Category.assoc, hxy, Category.assoc])
  let d : Cocone F' :=
    { pt := F.obj k
      ι :=
        { app := v
          naturality := fun j j' φ => by
            refine Eq.trans ?_ (Category.comp_id _).symm
            refine hG.ext fun i g => ?_
            rw [← Category.assoc, hv, hv]
            refine (Category.id_comp _).symm.trans ((key ⟨⟨i, _⟩, hm (g ≫ F'.map φ)⟩
              ⟨⟨i, _⟩, hm g⟩ (𝟙 _) (𝟙 _) ?_).trans
              (Category.id_comp _))
            change 𝟙 _ ≫ (g ≫ F'.map φ) ≫ c'.ι.app j' = 𝟙 _ ≫ g ≫ c'.ι.app j
            rw [Category.assoc, c'.w] } }
  refine ⟨k, hc'.desc d, hc'.hom_ext fun j => hG.ext fun i g => ?_⟩
  rw [hc'.fac_assoc]
  change g ≫ v j ≫ c.ι.app k = g ≫ c'.ι.app j ≫ f
  rw [← Category.assoc, hv, Category.assoc, c.w, hs, Category.assoc]

end Kernels

/-- 4gynb9uTEE4-16654 (4:37:34) [prop], with one more hypothesis. Let `E` be a category with fibre
products and kernels of double arrows, in which the `κ₀`-filtered colimits exist, such that the
kernels `(u, v) ↦ Ker(u, v)` form a `κ₀`-accessible functor, and let `G` be a small family of
objects such that every object is the target of a strictly epimorphic family with sources in `G`.
We suppose moreover that the `κ₀`-filtered colimits are universal, that is stable under base change.
Then every object of `E` is accessible: `Hom(X, -)` commutes with the `κ`-filtered colimits, for
some regular cardinal `κ` (`isPiAccessibleCat_of_generating` for `E` itself). The
additional hypothesis is not in the statement of the lectures. -/
@[buffalo "4gynb9uTEE4-16654"]
theorem isPresentable_of_generating [HasEqualizers E] [HasPullbacks E] (κ₀ : Cardinal.{v})
    [Fact κ₀.IsRegular] [(lim : (WalkingParallelPair ⥤ E) ⥤ E).IsCardinalAccessible κ₀]
    (hU : ∀ (J : Type v) [SmallCategory J] [IsCardinalFiltered J κ₀] (F : J ⥤ E) (c : Cocone F),
      IsColimit c → IsUniversalColimit c)
    (hG : StrictlyGenerating G) (X : E) : IsPresentable.{v} X := by
  let S := Σ i, (G i ⟶ X)
  obtain ⟨κ, hκ, h1, h2⟩ := exists_regular_ge (fun _ : PUnit.{v + 1} => κ₀)
    (S ⊕ (S × S) ⊕ (Σ x : S × S, Σ i, (G i ⟶ pullback x.1.2 x.2.2)))
  have : Fact κ.IsRegular := ⟨hκ⟩
  have h3 : IsCardinalPresentable X κ := by
    refine IsCardinalPresentable.mk fun J _ _ F c hc => ?_
    have := IsCardinalFiltered.of_le J (h1 ⟨⟩)
    have hS : HasCardinalLT S κ := h2.of_injective _ Sum.inl_injective
    refine ⟨fun g => exists_lift (h1 ⟨⟩) hG (hU J F c hc) hS
      (h2.of_injective _ (Sum.inr_injective.comp Sum.inl_injective)) (fun p q => ?_) g,
      fun j u w huw => exists_eq_of_kernels (h1 ⟨⟩) hG hc hS u w huw⟩
    exact h2.of_injective (fun y => Sum.inr (Sum.inr ⟨(p, q), y⟩)) fun y y' h => by
      simpa using h
  exact isPresentable_of_isCardinalPresentable X κ

/-- The full subcategory of the objects `G i` is dense. -/
lemma StrictlyGenerating.isDense (hG : StrictlyGenerating G) :
    (ObjectProperty.ofObj G).ι.IsDense where
  isDenseAt X := by
    let P := ObjectProperty.ofObj G
    let g₀ (i : ι) : P.FullSubcategory := ⟨G i, ⟨i⟩⟩
    refine ⟨IsColimit.ofExistsUnique fun s => ?_⟩
    let e (i : ι) (g : G i ⟶ X) : G i ⟶ s.pt := s.ι.app (CostructuredArrow.mk (Y := g₀ i) g)
    have he {i k : ι} (a : G i ⟶ G k) (g : G k ⟶ X) (g' : G i ⟶ X) (h : a ≫ g = g') :
        a ≫ e k g = e i g' := by
      subst h
      let m : CostructuredArrow.mk (S := P.ι) (Y := g₀ i) (a ≫ g) ⟶
          CostructuredArrow.mk (S := P.ι) (Y := g₀ k) g :=
        CostructuredArrow.homMk (ObjectProperty.homMk a) rfl
      exact (s.ι.naturality m).trans (Category.comp_id _)
    obtain ⟨u, hu⟩ := hG.exists_desc e fun i k g g' a b hab => hG.ext fun l t => by
      rw [← Category.assoc, ← Category.assoc, he (t ≫ a) g _ rfl, he (t ≫ b) g' _ rfl]
      congr 1
      rw [Category.assoc, hab, Category.assoc]
    refine ⟨u, fun A => ?_, fun u' hu' => hG.ext fun i g => ?_⟩
    · obtain ⟨⟨_, ⟨i⟩⟩, ⟨⟨⟩⟩, g⟩ := A
      exact (congrArg (· ≫ u) (Category.id_comp g)).trans (hu i g)
    · refine Eq.trans ?_ (hu i g).symm
      exact (congrArg (· ≫ u') (Category.id_comp g).symm).trans
        (hu' (CostructuredArrow.mk (Y := g₀ i) g))

/-- 4gynb9uTEE4-16654 (4:37:34) [prop], second part, with the same additional hypothesis as in
`isPresentable_of_generating`: the category `E` is accessible, in the sense of the lectures. -/
@[buffalo "4gynb9uTEE4-16654"]
theorem isPiAccessibleCat_of_generating [HasEqualizers E] [HasPullbacks E] (κ₀ : Cardinal.{v})
    [Fact κ₀.IsRegular] [HasCardinalFilteredColimits.{v} E κ₀]
    [(lim : (WalkingParallelPair ⥤ E) ⥤ E).IsCardinalAccessible κ₀]
    (hU : ∀ (J : Type v) [SmallCategory J] [IsCardinalFiltered J κ₀] (F : J ⥤ E) (c : Cocone F),
      IsColimit c → IsUniversalColimit c)
    (hG : StrictlyGenerating G) : ∃ π : Cardinal.{v}, ℵ₀ ≤ π ∧ IsPiAccessibleCat.{v} π E := by
  choose κ hκ h using fun i => (isPresentable_of_generating κ₀ hU hG (G i)).exists_cardinal
  obtain ⟨π, hπ, h1, -⟩ := exists_regular_ge (fun x : Option ι => x.elim κ₀ κ) PUnit
  have h0 : κ₀ ≤ π := h1 none
  have : Fact (Order.succ π).IsRegular := ⟨isRegular_succ hπ.aleph0_le⟩
  have := HasCardinalFilteredColimits.of_le (C := E) (h0.trans (Order.le_succ π))
  refine ⟨π, hπ.aleph0_le, satisfiesL_of_hasCardinalFilteredColimits hπ.aleph0_le,
    ObjectProperty.ofObj G, inferInstance, ?_, hG.isDense⟩
  rintro _ ⟨i⟩
  have : IsCardinalPresentable (G i) (Order.succ π) :=
    isCardinalPresentable_of_le (κ := κ i) (G i) ((h1 (some i)).trans (Order.le_succ π))
  exact isPiAccessibleObj_of_isCardinalPresentable hπ.aleph0_le (G i)

end

end Buffalo.Topos.Part06
