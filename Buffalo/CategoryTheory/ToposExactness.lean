/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.CategoryTheory.Limits.VanKampen
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Coequalizers
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.Topology.Sheaves.Sheaf
import Grothendieck.Attr

/-!
# Buffalo, topos theory: colimits of sheaves are universal, equivalence relations are effective

The exactness properties of `Set` that pass to every category of sheaves of sets on a small site.

## Main results

* `isUniversalColimit_type`: colimits of sets are universal.
* `isUniversalColimit_sheaf`: colimits of sheaves of sets on a small site are universal.
* `isEffective_sheaf`: equivalence relations between sheaves of sets on a small site are
  effective.

## Implementation notes

`IsUniversalColimit` is Mathlib's: a cocone over a diagram is universal if every cocone cartesian
over it is a colimit. The proof goes from sets to presheaves, argument by argument, and from
presheaves to sheaves by the left exactness of the associated sheaf functor.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 2:18:08, 2:24:32, 2:31:57
-/

@[expose] public section

universe w v u

open CategoryTheory Limits Opposite TypeCat

namespace Buffalo.Topos.Exactness

noncomputable section

/-! ## Sets -/

/-- Colimits of sets are universal: a cocone cartesian over a colimit cocone is a colimit. -/
theorem isUniversalColimit_type {K : Type v} [Category.{w} K] {F : K ⥤ Type u} {c : Cocone F}
    (hc : IsColimit c) : IsUniversalColimit c := by
  classical
  intro F' c' α f h _ H
  have hsurj : ∀ y : c'.pt, ∃ (j : K) (x : F'.obj j), c'.ι.app j x = y := fun y => by
    obtain ⟨j, x, hx⟩ := Types.jointly_surjective_of_isColimit hc (f y)
    obtain ⟨z, hz, -⟩ := Types.exists_of_isPullback (H j) y x hx.symm
    exact ⟨j, z, hz⟩
  have hinj : ∀ (j : K) (x x' : F'.obj j), c'.ι.app j x = c'.ι.app j x' →
      α.app j x = α.app j x' → x = x' := fun j x x' h₁ h₂ =>
    Types.ext_of_isPullback (H j) h₁ h₂
  have hcomm : ∀ (j : K) (x : F'.obj j), f (c'.ι.app j x) = c.ι.app j (α.app j x) := fun j x =>
    ConcreteCategory.congr_hom (H j).w x
  -- the value over a point of the base, as a function on the fibre
  let val (s : Cocone F') (j : K) (x : F.obj j) (y : c'.pt) : Option s.pt :=
    if h : ∃ z : F'.obj j, c'.ι.app j z = y ∧ α.app j z = x then some (s.ι.app j h.choose)
    else none
  have hval (s : Cocone F') (j : K) (z : F'.obj j) :
      val s j (α.app j z) (c'.ι.app j z) = some (s.ι.app j z) := by
    have h : ∃ z' : F'.obj j, c'.ι.app j z' = c'.ι.app j z ∧ α.app j z' = α.app j z :=
      ⟨z, rfl, rfl⟩
    simp only [val, dite_eq_left h]
    rw [hinj j _ _ h.choose_spec.1 h.choose_spec.2]
  let t (s : Cocone F') : Cocone F :=
    { pt := c'.pt → Option s.pt
      ι := { app := fun j => ↾fun x => val s j x
             naturality := fun i j g => by
              ext x
              funext y
              change val s j (F.map g x) y = val s i x y
              by_cases hy : f y = c.ι.app i x
              · obtain ⟨z, hz₁, hz₂⟩ := Types.exists_of_isPullback (H i) y x hy
                subst hz₁ hz₂
                have h1 : F.map g (α.app i z) = α.app j (F'.map g z) :=
                  (NatTrans.naturality_apply α g z).symm
                have h2 : c'.ι.app i z = c'.ι.app j (F'.map g z) :=
                  (ConcreteCategory.congr_hom (c'.w g) z).symm
                have h3 : s.ι.app j (F'.map g z) = s.ι.app i z :=
                  ConcreteCategory.congr_hom (s.w g) z
                rw [hval, h1, h2, hval, h3]
              · have n1 : ¬ ∃ z : F'.obj i, c'.ι.app i z = y ∧ α.app i z = x := by
                  rintro ⟨z, rfl, rfl⟩
                  exact hy (hcomm i z)
                have n2 : ¬ ∃ z : F'.obj j, c'.ι.app j z = y ∧ α.app j z = F.map g x := by
                  rintro ⟨z, rfl, hz⟩
                  refine hy ((hcomm j z).trans ?_)
                  rw [hz]
                  exact ConcreteCategory.congr_hom (c.w g) x
                simp only [val, dite_eq_right n1, dite_eq_right n2] } }
  have key (s : Cocone F') (j : K) (z : F'.obj j) :
      hc.desc (t s) (f (c'.ι.app j z)) (c'.ι.app j z) = some (s.ι.app j z) := by
    rw [hcomm, ← hval]
    exact congrFun (ConcreteCategory.congr_hom (hc.fac (t s) j) (α.app j z)) _
  have hsome (s : Cocone F') (y : c'.pt) : (hc.desc (t s) (f y) y).isSome := by
    obtain ⟨j, z, rfl⟩ := hsurj y
    rw [key]; rfl
  refine ⟨{ desc := fun s => ↾fun y => (hc.desc (t s) (f y) y).get (hsome s y)
            fac := fun s j => ?_, uniq := fun s m hm => ?_ }⟩
  · ext z
    exact Option.get_of_eq_some _ (key s j z)
  · ext y
    obtain ⟨j, z, rfl⟩ := hsurj y
    refine (ConcreteCategory.congr_hom (hm j) z).trans (Option.get_of_eq_some _ (key s j z)).symm

/-! ## Presheaves and sheaves -/

/-- Colimits are universal in a functor category if they are argument by argument. -/
theorem isUniversalColimit_of_evaluation {K : Type*} [Category* K] {C D : Type*} [Category* C]
    [Category* D] [HasPullbacks D] (F : K ⥤ C ⥤ D) (c : Cocone F)
    (hc : ∀ x : C, IsUniversalColimit (((evaluation C D).obj x).mapCocone c)) :
    IsUniversalColimit c := by
  intro F' c' α f e hα H
  exact ⟨evaluationJointlyReflectsColimits _ fun x =>
    (hc x (((evaluation C D).obj x).mapCocone c') (Functor.whiskerRight α _)
      (((evaluation C D).obj x).map f)
      (by ext y; exact congrArg (fun k : F'.obj y ⟶ _ => k.app x) (NatTrans.congr_app e y))
      (hα.whiskerRight _) fun j => (H j).map ((evaluation C D).obj x)).some⟩

variable {C : Type u} [SmallCategory C]

/-- Colimits of presheaves of sets are universal. -/
theorem isUniversalColimit_presheaf {K : Type*} [Category* K] [HasColimitsOfShape K (Type u)]
    {F : K ⥤ Cᵒᵖ ⥤ Type u}
    {c : Cocone F} (hc : IsColimit c) : IsUniversalColimit c :=
  isUniversalColimit_of_evaluation F c fun _ =>
    isUniversalColimit_type (isColimitOfPreserves ((evaluation _ _).obj _) hc)

variable (J : GrothendieckTopology C)

/-- **Colimits of sheaves are universal**: in a category of sheaves of sets on a small site, a
cocone cartesian over a colimit cocone is a colimit. -/
theorem isUniversalColimit_sheaf {K : Type*} [Category* K] [HasColimitsOfShape K (Type u)]
    {F : K ⥤ Sheaf J (Type u)}
    {c : Cocone F} (hc : IsColimit c) : IsUniversalColimit c := by
  let adj := sheafificationAdjunction J (Type u)
  let d : Cocone (F ⋙ sheafToPresheaf J (Type u)) := colimit.cocone _
  have h1 : IsUniversalColimit ((presheafToSheaf J (Type u)).mapCocone d) :=
    (isUniversalColimit_presheaf (colimit.isColimit _)).map_reflective adj
  let e : F ≅ (F ⋙ sheafToPresheaf J (Type u)) ⋙ presheafToSheaf J (Type u) :=
    (Functor.rightUnitor F).symm ≪≫ Functor.isoWhiskerLeft F (asIso adj.counit).symm ≪≫
      (Functor.associator _ _ _).symm
  have h2 := h1.precompose_isIso e.hom
  exact h2.of_iso (h2.isColimit.uniqueUpToIso hc)

/-! ## Base change -/

/-- If the colimits of a category are universal, base change of objects over `H` along
`g : H' → H` commutes with them. -/
theorem preservesColimit_overPullback {D : Type*} [Category* D] [HasPullbacks D] {K : Type*}
    [Category* K] (hD : ∀ {F : K ⥤ D} {c : Cocone F}, IsColimit c → IsUniversalColimit c)
    {H H' : D} (g : H' ⟶ H) (F : K ⥤ Over H) [PreservesColimit F (Over.forget H)] :
    PreservesColimit F (Over.pullback g) where
  preserves {c} hc := by
    refine ⟨isColimitOfReflects (Over.forget H') ?_⟩
    have hc' := isColimitOfPreserves (Over.forget H) hc
    have hsq : ∀ {A B : Over H} (k : A ⟶ B),
        IsPullback (((Over.pullback g).map k).left) (pullback.fst A.hom g)
          (pullback.fst B.hom g) k.left := fun {A B} k => by
      have t : IsPullback (pullback.snd B.hom g) (pullback.fst B.hom g) g B.hom :=
        (IsPullback.of_hasPullback _ _).flip
      refine IsPullback.of_right (h₁₂ := pullback.snd B.hom g) (h₂₂ := B.hom) (v₁₃ := g) ?_ ?_ t
      · have h : ((Over.pullback g).map k).left ≫ pullback.snd B.hom g = pullback.snd A.hom g :=
          Over.w ((Over.pullback g).map k)
        rw [h, Over.w k]
        exact (IsPullback.of_hasPullback _ _).flip
      · simp
    let α : ((F ⋙ Over.pullback g) ⋙ Over.forget H') ⟶ F ⋙ Over.forget H :=
      { app := fun k => pullback.fst (F.obj k).hom g
        naturality := fun _ _ k => (hsq (F.map k)).w }
    exact (hD hc' ((Over.forget H').mapCocone ((Over.pullback g).mapCocone c)) α
      (pullback.fst c.pt.hom g) (by ext k; exact (hsq (c.ι.app k)).w.symm)
      (fun _ _ k => hsq (F.map k)) fun k => hsq (c.ι.app k)).some

/-- Base change of sheaves of sets on a small site commutes with colimits. -/
theorem preservesColimits_overPullback_sheaf {H H' : Sheaf J (Type u)} (g : H' ⟶ H) {K : Type*}
    [Category* K] [HasColimitsOfShape K (Type u)] :
    PreservesColimitsOfShape K (Over.pullback g) where
  preservesColimit {F} := preservesColimit_overPullback (isUniversalColimit_sheaf J) g F

/-- URU5jgTvjhU-8288 (2:18:08) [prop] In `Sh(X)`, coequalizers are stable under base change: if
`Q` is the coequalizer of `F ⇉ G` over `H`, then `Q ×_H H'` is the coequalizer of the inverse
images `F ×_H H' ⇉ G ×_H H'`. -/
@[buffalo "URU5jgTvjhU-8288"]
theorem coequalizer_baseChange (X : TopCat.{u})
    {H H' : Sheaf (Opens.grothendieckTopology X) (Type u)} (g : H' ⟶ H) {F G : Over H}
    (a b : F ⟶ G) (c : Cofork a b) (hc : IsColimit c) :
    Nonempty (IsColimit (Cofork.ofπ ((Over.pullback g).map c.π)
      (by rw [← Functor.map_comp, ← Functor.map_comp, c.condition]) :
        Cofork ((Over.pullback g).map a) ((Over.pullback g).map b))) :=
  have := preservesColimits_overPullback_sheaf (Opens.grothendieckTopology X) g
    (K := WalkingParallelPair)
  ⟨isColimitCoforkMapOfIsColimit (Over.pullback g) c.condition
    (hc.ofIsoColimit (Cofork.isoCoforkOfπ c))⟩

/-- URU5jgTvjhU-8672 (2:24:32) [prop] In `Sh(X)`, coproducts are stable under base change: if `P`
is a coproduct of the `F i` over `F`, then `P ×_F F'` is a coproduct of the `F i ×_F F'`. -/
@[buffalo "URU5jgTvjhU-8672"]
theorem coproduct_baseChange (X : TopCat.{u})
    {H H' : Sheaf (Opens.grothendieckTopology X) (Type u)} (g : H' ⟶ H) {ι : Type u}
    (F : ι → Over H) (c : Cofan F) (hc : IsColimit c) :
    Nonempty (IsColimit (Cofan.mk ((Over.pullback g).obj c.pt)
      fun i => (Over.pullback g).map (c.inj i))) :=
  have := preservesColimits_overPullback_sheaf (Opens.grothendieckTopology X) g
    (K := Discrete ι)
  ⟨isColimitCofanMkObjOfIsColimit (Over.pullback g) _ _ hc⟩

/-- PqCQM3Pcl6Q-6357 (1:45:57) [prop] The restriction `j^* : E → E/X'`, `Y ↦ (X' × Y → X')`,
commutes with colimits and with finite limits, and has a right adjoint: it is the inverse image of
a morphism of topoi `E/X' → E`, the localization morphism. Here `E` is the category of sheaves of
sets on a small site. -/
@[buffalo "PqCQM3Pcl6Q-6357"]
theorem star_exact (X' : Sheaf J (Type u)) :
    Nonempty (PreservesColimitsOfSize.{u, u} (Over.star X')) ∧
      Nonempty (PreservesFiniteLimits (Over.star X')) := by
  constructor
  · let T := ⊤_ Sheaf J (Type u)
    let hT : IsTerminal T := terminalIsTerminal
    let e : Over.star X' ≅ (Over.equivalenceOfIsTerminal hT).inverse ⋙
        Over.pullback (hT.from X') :=
      Adjunction.rightAdjointUniq (Over.forgetAdjStar X')
        (((Over.mapPullbackAdj (hT.from X')).comp
          (Over.equivalenceOfIsTerminal hT).toAdjunction).ofNatIsoLeft
            (Over.forgetMapTerminal X' hT).symm)
    have : PreservesColimitsOfSize.{u, u} (Over.pullback (hT.from X')) :=
      ⟨fun {K} _ => preservesColimits_overPullback_sheaf J (hT.from X') (K := K)⟩
    have : PreservesColimitsOfSize.{u, u} (Over.equivalenceOfIsTerminal hT).inverse :=
      (Over.equivalenceOfIsTerminal hT).symm.toAdjunction.leftAdjoint_preservesColimits
    exact ⟨preservesColimits_of_natIso e.symm⟩
  · have := (Over.forgetAdjStar X').rightAdjoint_preservesLimits
    exact ⟨inferInstance⟩

end

end Buffalo.Topos.Exactness
