/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposFinitelyPresentable
public import Buffalo.CategoryTheory.ToposTimesPresheaves
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the rings over a sum of copies of the terminal object

Let `E` be a topos and `I` a sum of copies of the terminal object, indexed by a small set `ι`. The
objects over `I` are the families of objects indexed by `ι` (`sumOver`, `sumOver_isEquivalence`),
hence the rings of the topos `E/I` are the families of rings of `E`. The rings of a topos are
given here by the left exact functors out of the category `Kᵒᵖ`, `K` being the category of the
finitely presented rings: they are the inverse images from the topos `R` of the presheaves on `Kᵒᵖ`,
the classifying topos of rings.

If `B` is a topos and `I` the sum of `n` copies of the terminal object of `B`, it follows that the
classifying topos of a ring over `I` is the product `Rⁿ × B` (`exists_classifying_ringOver`).

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 4:09:38
-/

@[expose] public section

universe v w

open CategoryTheory Limits Opposite

namespace Buffalo.Topos.Classify

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness

section Sums

variable {E : Type w} [Category.{v} E] (hE : IsGiraudTopos E) {ι : Type v} {T : ι → E}
  (hT : ∀ i, IsTerminal (T i)) {c : Cofan T} (hc : IsColimit c)

/-- The sums which we choose. -/
noncomputable def sumCofan (Y : ι → E) : Cofan Y :=
  have := hE.coproducts
  Cofan.mk (∐ Y) (Sigma.ι Y)

/-- They are sums. -/
noncomputable def isColimitSumCofan (Y : ι → E) : IsColimit (sumCofan hE Y) :=
  have := hE.coproducts
  coproductIsCoproduct Y

/-- The morphism from a sum to the sum of the copies of the terminal object. -/
noncomputable def sumStr (c : Cofan T) (Y : ι → E) : (sumCofan hE Y).pt ⟶ c.pt :=
  Cofan.IsColimit.desc (isColimitSumCofan hE Y) fun i => (hT i).from (Y i) ≫ c.inj i

lemma inj_sumStr (c : Cofan T) (Y : ι → E) (i : ι) : (sumCofan hE Y).inj i ≫ sumStr hE hT c Y =
    (hT i).from (Y i) ≫ c.inj i := Cofan.IsColimit.fac _ _ _

/-- The sum of a family of morphisms. -/
noncomputable def sumMap {Y Y' : ι → E} (f : Y ⟶ Y') : (sumCofan hE Y).pt ⟶ (sumCofan hE Y').pt :=
  Cofan.IsColimit.desc (isColimitSumCofan hE Y) fun i => f i ≫ (sumCofan hE Y').inj i

lemma inj_sumMap {Y Y' : ι → E} (f : Y ⟶ Y') (i : ι) :
    (sumCofan hE Y).inj i ≫ sumMap hE f = f i ≫ (sumCofan hE Y').inj i := Cofan.IsColimit.fac _ _ _

lemma sumMap_id (Y : ι → E) : sumMap hE (𝟙 Y) = 𝟙 _ :=
  Cofan.IsColimit.hom_ext (isColimitSumCofan hE Y) _ _ fun i =>
    (inj_sumMap hE _ i).trans ((Category.id_comp _).trans (Category.comp_id _).symm)

lemma sumMap_comp {Y Y' Y'' : ι → E} (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    sumMap hE (f ≫ g) = sumMap hE f ≫ sumMap hE g :=
  Cofan.IsColimit.hom_ext (isColimitSumCofan hE Y) _ _ fun i => by
    rw [inj_sumMap, ← Category.assoc, inj_sumMap, Category.assoc, inj_sumMap, ← Category.assoc]
    rfl

lemma sumMap_sumStr (c : Cofan T) {Y Y' : ι → E} (f : Y ⟶ Y') :
    sumMap hE f ≫ sumStr hE hT c Y' = sumStr hE hT c Y :=
  Cofan.IsColimit.hom_ext (isColimitSumCofan hE Y) _ _ fun i => by
    rw [← Category.assoc, inj_sumMap, Category.assoc, inj_sumStr, inj_sumStr, ← Category.assoc]
    exact congrArg (· ≫ _) ((hT i).hom_ext _ _)

/-- The sum of a family, as an object over the sum of the copies of the terminal object. -/
noncomputable def sumOver (c : Cofan T) : (ι → E) ⥤ Over c.pt where
  obj Y := Over.mk (sumStr hE hT c Y)
  map f := Over.homMk (sumMap hE f) (sumMap_sumStr hE hT c f)
  map_id Y := Over.OverMorphism.ext (sumMap_id hE Y)
  map_comp f g := Over.OverMorphism.ext (sumMap_comp hE f g)

lemma inj_sumOver_map (c : Cofan T) {Y Y' : ι → E} (f : Y ⟶ Y') (i : ι) :
    (sumCofan hE Y).inj i ≫ ((sumOver hE hT c).map f).left = f i ≫ (sumCofan hE Y').inj i :=
  inj_sumMap hE f i

include hc in
/-- A morphism to a sum which lands over the summand `i` factors through this summand. -/
lemma exists_lift_sum (Y : ι → E) (i : ι) {Z : E} (a : Z ⟶ (sumCofan hE Y).pt)
    (ha : a ≫ sumStr hE hT c Y = (hT i).from Z ≫ c.inj i) :
    ∃ b : Z ⟶ Y i, b ≫ (sumCofan hE Y).inj i = a := by
  have := hE.finiteLimits
  have hG := isGiraudTopos_iff.1 hE
  let m := pullback.fst a ((sumCofan hE Y).inj i)
  have : Mono ((sumCofan hE Y).inj i) := hG.mono_inj _ (isColimitSumCofan hE Y) i
  have : Mono m := inferInstance
  have : Epi m := ⟨fun u v huv => hG.decomp_ext (isColimitSumCofan hE Y) a fun j P g g' hg => by
    by_cases hj : i = j
    · subst hj
      have h1 : g = pullback.lift g g' hg ≫ m := (pullback.lift_fst _ _ _).symm
      rw [h1, Category.assoc, Category.assoc, huv]
    · obtain ⟨hP⟩ := hG.disjoint c hc i j hj ((hT i).from P) (g' ≫ (hT j).from _) (by
        have h2 := congrArg (· ≫ sumStr hE hT c Y) hg
        simp only [Category.assoc, ha, inj_sumStr] at h2
        rw [Category.assoc, ← h2, ← Category.assoc]
        exact congrArg (· ≫ _) ((hT i).hom_ext _ _))
      exact hP.hom_ext _ _⟩
  have : IsIso m := hG.balanced m
  exact ⟨inv m ≫ pullback.snd _ _, by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]⟩

include hc in
/-- In a topos, the objects over a sum of copies of the terminal object are the families of objects
indexed by the summands. -/
theorem sumOver_isEquivalence : (sumOver hE hT c).IsEquivalence where
  faithful := ⟨fun {Y Y'} f g h => funext fun i => by
    have : Mono ((sumCofan hE Y').inj i) :=
      (isGiraudTopos_iff.1 hE).mono_inj _ (isColimitSumCofan hE Y') i
    rw [← cancel_mono ((sumCofan hE Y').inj i), ← inj_sumOver_map hE hT c f,
      ← inj_sumOver_map hE hT c g, h]⟩
  full := ⟨fun {Y Y'} φ => by
    have h1 : ∀ i, ∃ b : Y i ⟶ Y' i, b ≫ (sumCofan hE Y').inj i =
        (sumCofan hE Y).inj i ≫ φ.left := fun i => exists_lift_sum hE hT hc Y' i _ (by
      exact (Category.assoc _ _ _).trans ((congrArg _ (Over.w φ)).trans (inj_sumStr hE hT c Y i)))
    choose f hf using h1
    refine ⟨f, Over.OverMorphism.ext (Cofan.IsColimit.hom_ext (isColimitSumCofan hE Y) _ _
      fun i => ?_)⟩
    exact (inj_sumOver_map hE hT c f i).trans (hf i)⟩
  essSurj := ⟨fun Z => by
    have := hE.finiteLimits
    obtain ⟨hd⟩ := (isGiraudTopos_iff.1 hE).decomp hc Z.hom
    let Y : ι → E := fun i => pullback Z.hom (c.inj i)
    refine ⟨Y, ⟨Over.isoMk ((isColimitSumCofan hE Y).coconePointUniqueUpToIso hd) ?_⟩⟩
    refine Cofan.IsColimit.hom_ext (isColimitSumCofan hE Y) _ _ fun i => ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Z.hom)
      ((isColimitSumCofan hE Y).comp_coconePointUniqueUpToIso_hom hd ⟨i⟩)).trans ?_)
    refine (pullback.condition (f := Z.hom) (g := c.inj i)).trans
      (Eq.trans ?_ (inj_sumStr hE hT c Y i).symm)
    exact congrArg (· ≫ _) ((hT i).hom_ext _ _)⟩

end Sums

/-! ## The left exact functors with values in the objects over a sum -/

section Rings

variable (D : Type v) [SmallCategory D]

/-- The left exact functors. For `D = Kᵒᵖ`, `K` being the category of the finitely presented rings,
and for a topos `E`, they are the rings of `E`. -/
abbrev LexFun (E : Type*) [Category* E] :=
  ObjectProperty.FullSubcategory fun F : D ⥤ E => PreservesFiniteLimits F

variable {D} {E : Type w} [Category.{v} E]

/-- An equivalence of categories transports the left exact functors. -/
noncomputable def lexCongr {E' : Type*} [Category* E'] (e : E ≌ E') :
    LexFun D E ≌ LexFun D E' :=
  let L : LexFun D E ⥤ LexFun D E' := ObjectProperty.lift _
    ((ObjectProperty.ι _) ⋙ (Functor.whiskeringRight D E E').obj e.functor) fun F =>
      have := F.property
      comp_preservesFiniteLimits F.obj e.functor
  have h : (Functor.whiskeringRight D E E').obj e.functor = e.congrRight.functor := rfl
  have : ((Functor.whiskeringRight D E E').obj e.functor).IsEquivalence := by
    rw [h]; infer_instance
  have : L.Full := Functor.Full.of_comp_faithful_iso (F := L) (G := ObjectProperty.ι _) (Iso.refl _)
  have : L.Faithful := Functor.Faithful.of_comp_iso (F := L) (G := ObjectProperty.ι _) (Iso.refl _)
  have : L.EssSurj := ⟨fun F => by
    have := F.property
    exact ⟨⟨F.obj ⋙ e.inverse, comp_preservesFiniteLimits _ _⟩, ⟨ObjectProperty.isoMk _
      (Functor.isoWhiskerLeft F.obj e.counitIso ≪≫ Functor.rightUnitor _)⟩⟩⟩
  have : L.IsEquivalence := { }
  L.asEquivalence

section Pi

variable {ι : Type v} {K : Type} [SmallCategory K]

/-- A cone of families is a limit cone if its components are so. -/
def isLimitPi {F : K ⥤ (ι → E)} {c : Cone F}
    (h : ∀ i, IsLimit ((Pi.eval (fun _ => E) i).mapCone c)) :
    IsLimit c where
  lift s i := (h i).lift ((Pi.eval (fun _ => E) i).mapCone s)
  fac s j := funext fun i => (h i).fac ((Pi.eval (fun _ => E) i).mapCone s) j
  uniq s m hm := funext fun i => (h i).uniq ((Pi.eval (fun _ => E) i).mapCone s) (m i) fun j =>
    congrFun (hm j) i

lemma preservesFiniteLimits_eval [HasFiniteLimits E] (i : ι) :
    PreservesFiniteLimits (Pi.eval (fun _ : ι => E) i) :=
  ⟨fun K _ _ => ⟨fun {F} => by
    let c : Cone F :=
      { pt := fun i => limit (F ⋙ Pi.eval (fun _ => E) i)
        π := { app := fun j i => limit.π (F ⋙ Pi.eval (fun _ => E) i) j
               naturality := fun _ _ f => funext fun i =>
                (limit.cone (F ⋙ Pi.eval (fun _ => E) i)).π.naturality f } }
    have hc : ∀ i, IsLimit ((Pi.eval (fun _ => E) i).mapCone c) := fun i =>
      (limit.isLimit _).ofIsoLimit (Cone.ext (Iso.refl _) fun _ => (Category.id_comp _).symm)
    exact preservesLimit_of_preserves_limit_cone (isLimitPi hc) (hc i)⟩⟩

variable (ι) in
/-- The left exact functors with values in the families of objects are the families of left exact
functors. -/
noncomputable def lexPi [HasFiniteLimits E] : LexFun D (ι → E) ≌ (ι → LexFun D E) :=
  let L : LexFun D (ι → E) ⥤ (ι → LexFun D E) :=
    { obj := fun F i => ⟨F.obj ⋙ Pi.eval (fun _ => E) i,
        have := F.property
        have := preservesFiniteLimits_eval (E := E) i
        comp_preservesFiniteLimits _ _⟩
      map := fun α i => ObjectProperty.homMk (Functor.whiskerRight α.hom (Pi.eval (fun _ => E) i)) }
  have : L.Faithful := ⟨fun {F G} α β h => ObjectProperty.hom_ext _ (NatTrans.ext (funext fun d =>
    funext fun i => congrArg (fun k => (k i).hom.app d) h))⟩
  have : L.Full := ⟨fun {F G} φ => ⟨ObjectProperty.homMk
    { app := fun d i => (φ i).hom.app d
      naturality := fun _ _ f => funext fun i => (φ i).hom.naturality f }, rfl⟩⟩
  have : L.EssSurj := ⟨fun G => ⟨⟨Functor.pi' fun i => (G i).obj, ⟨fun K _ _ => ⟨fun {_} =>
    ⟨fun {_} hc => ⟨isLimitPi fun i =>
      have := (G i).property
      (isLimitOfPreserves (G i).obj hc).ofIsoLimit
        (Cone.ext (Iso.refl _) fun _ => (Category.id_comp _).symm)⟩⟩⟩⟩⟩,
    ⟨Pi.isoMk fun i => ObjectProperty.isoMk _ (Iso.refl _)⟩⟩⟩
  have : L.IsEquivalence := { }
  L.asEquivalence

end Pi

variable (D) in
/-- If `I` is a sum of copies of the terminal object of a topos `E`, indexed by `ι`, the inverse
images from the topos of the presheaves on `Dᵒᵖ` to `E/I` are the families of such inverse images
to `E`. -/
@[buffalo "ORG14LNb5gE-14978"]
noncomputable def invImOverSum [HasFiniteLimits D] (hE : IsGiraudTopos E) {ι : Type v} {T : ι → E}
    (hT : ∀ i, IsTerminal (T i)) {c : Cofan T} (hc : IsColimit c) :
    InvIm (Dᵒᵖ ⥤ Type v) (Over c.pt) ≌ (ι → InvIm (Dᵒᵖ ⥤ Type v) E) :=
  have := hE.finiteLimits
  have := sumOver_isEquivalence hE hT hc
  (((presheafClassifiesLex (over_isGiraudTopos hE c.pt)).trans
    (lexCongr (sumOver hE hT c).asEquivalence.symm)).trans (lexPi ι)).trans
      (Equivalence.pi fun _ => (presheafClassifiesLex hE).symm)

end Rings

/-! ## The classifying topos of a ring over a sum of copies of the terminal object -/

section Classifying

variable {C : Type v} [SmallCategory C] [HasFiniteLimits C] (J : GrothendieckTopology C)

/-- ORG14LNb5gE-14978 (4:09:38) [prop], for a sum of copies of the terminal object: let `B` be the
topos of the sheaves on a small site with finite limits, and `I` the sum in `B` of `n` copies of
the terminal object. Let `R` be the classifying topos of rings, that is the topos of the presheaves
on `Kᵒᵖ`, `K` being the category of the finitely presented rings. There is a topos `P`, the sheaves
on a small site, such that, for every topos `E`,

* the inverse images from `P` to `E` are the pairs formed of an inverse image `F` from `B` to `E`
  and of `n` inverse images from `R` to `E`: `P` is the product `Rⁿ × B`;
* for each inverse image `F` from `B` to `E`, the systems of `n` inverse images from `R` to `E` are
  the inverse images from `R` to `E/F(I)`, that is the rings of the topos `E/F(I)`.

So `P` classifies the rings over `I`. -/
@[buffalo "ORG14LNb5gE-14978"]
theorem exists_classifying_ringOver (n : ℕ) {T : ULift.{v} (Fin n) → Sheaf J (Type v)}
    (hT : ∀ i, IsTerminal (T i)) {c : Cofan T} (hc : IsColimit c) :
    ∃ (C' : Type v) (_ : SmallCategory C') (J' : GrothendieckTopology C'),
      ∀ {E : Type w} [Category.{v} E], IsGiraudTopos E →
        Nonempty (InvIm (Sheaf J' (Type v)) E ≌ InvIm (Sheaf J (Type v)) E ×
          (Fin n → InvIm ((FPModel CommRingCat.{v})ᵒᵖᵒᵖ ⥤ Type v) E)) ∧
        ∀ F : InvIm (Sheaf J (Type v)) E,
          Nonempty (InvIm ((FPModel CommRingCat.{v})ᵒᵖᵒᵖ ⥤ Type v) (Over (F.obj.obj c.pt)) ≌
            (Fin n → InvIm ((FPModel CommRingCat.{v})ᵒᵖᵒᵖ ⥤ Type v) E)) := by
  obtain ⟨C', _, J', h⟩ := exists_power.{v, w} J (FPModel CommRingCat.{v})ᵒᵖ n
  refine ⟨C', inferInstance, J', fun {E} _ hE => ⟨h hE, fun F => ⟨?_⟩⟩⟩
  have := F.property.1
  have := F.property.2
  have hc' : IsColimit (Cofan.mk (F.obj.obj c.pt) fun i => F.obj.map (c.inj i)) :=
    isColimitCofanMkObjOfIsColimit F.obj _ _ (hc.ofIsoColimit (Cofan.ext (Iso.refl _)))
  exact (invImOverSum (FPModel CommRingCat.{v})ᵒᵖ hE
    (fun i => IsTerminal.isTerminalObj F.obj _ (hT i)) hc').trans
      (Pi.equivalenceOfEquiv (fun _ => InvIm ((FPModel CommRingCat.{v})ᵒᵖᵒᵖ ⥤ Type v) E)
        Equiv.ulift)

end Classifying

end Buffalo.Topos.Classify
