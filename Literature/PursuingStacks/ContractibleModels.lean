/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Literature.PursuingStacks.ModelCofibrations
public import LeanPool.GrothendieckElementaryExpansion.CutoffExpansion

/-!
# The categories of elements of contractible models of a coherator

Let `C` be a coherator and `W` a basic localizer. We prove Lemma 5.3 and Proposition 5.4 of
hexagon:2612.06611 on lean-pool's definitions:

* `hasFillers_of_sourceMaps`: a relative `J`-cellular map with cofibrant contractible source has a
  contractible target (part of Lemma 5.2 (a)), from lean-pool's `expansionContraction_all`;
* `isAsphericalPresheaf_of_isCofibrant`: `C/A` is aspheric for `A` cofibrant and contractible
  (Lemma 5.3);
* `isAsphericalPresheaf_of_hasFillers`: **`C/Z` is aspheric for every contractible model `Z`**
  (Proposition 5.4).

## Against the paper

* lean-pool's coherators are the bounded ones of the paper, over the globular sums. For these
  Proposition 5.4 applies to `C` itself and is Theorem 5.5 (a); the reduction of a general
  contractible theory to a bounded coherator (Theorem 5.5 (b)) is not needed and not proved.
* The paper works with classifying spaces. Here `W` is any basic localizer, and the step that the
  paper takes from its Theorem 4.3 (c) is `presheafWeq_of_sourceMaps`, whose proof is ours and uses
  no topological space.
* « Cofibrant » is the lifting property along the trivial fibrations, instead of « cellular ».

## References

* hexagon:2612.06611v1 (AI-produced, not checked by a human), Section 5
-/

@[expose] public section

namespace Literature.PursuingStacks.Coherators

open CategoryTheory CategoryTheory.Limits Opposite LeanPool.HomotopyTheoryOfCategories
open OAI.Grothendieck OAI.Grothendieck.GlobularTheory.Model

variable {W : MorphismProperty Cat.{0, 0}} {C : GlobularTheory.{0}}

attribute [local instance] Cardinal.fact_isRegular_aleph0 Cardinal.orderBotAleph0OrdToType

/-! ## Cofibrant models -/

variable (C) in
/-- The inclusions of the boundaries of the disks. -/
noncomputable def boundaryMaps : MorphismProperty C.Model :=
  MorphismProperty.ofHoms (GlobularTheory.Model.I C)

variable (C) in
/-- The small object argument applies to the inclusions of boundaries. -/
instance boundaryMaps_smallObject :
    (boundaryMaps C).IsCardinalForSmallObjectArgument Cardinal.aleph0.{0} where
  isSmall := by unfold boundaryMaps; infer_instance
  preservesColimit := by
    rintro _ _ _ _ _ ⟨i⟩ g hg
    have := boundaryDisk_finitelyPresentable C i
    infer_instance

/-- A model is cofibrant if maps from it lift along the trivial fibrations. -/
def IsCofibrant (A : C.Model) : Prop :=
  ∀ ⦃P Q : C.Model⦄ (p : P ⟶ Q), (boundaryMaps C).rlp p → ∀ f : A ⟶ Q, ∃ g : A ⟶ P, g ≫ p = f

theorem boundaryMaps_rlp_iff {X Y : C.Model} (p : X ⟶ Y) :
    (boundaryMaps C).rlp p ↔ ∀ n, HasLiftingProperty (I C n) p :=
  ⟨fun h n ↦ h _ (.mk n), by rintro h _ _ _ ⟨n⟩; exact h n⟩

theorem sourceMaps_rlp_iff {X Y : C.Model} (p : X ⟶ Y) :
    (sourceMaps C).rlp p ↔ ∀ n, HasLiftingProperty (J C n) p :=
  ⟨fun h n ↦ h _ (.mk n), by rintro h _ _ _ ⟨n⟩; exact h n⟩

theorem liftsBoundaries_of_rlp {X Y : C.Model} {p : X ⟶ Y} (hp : (boundaryMaps C).rlp p) :
    GlobularSet.LiftsBoundaries (underlyingMap p) :=
  (liftsBoundaries_iff p).2 ((boundaryMaps_rlp_iff p).1 hp)

/-- The free models on the globular sums are cofibrant. -/
theorem isCofibrant_freeShape (S : Shape) : IsCofibrant (freeShape C S) := by
  intro P Q p hp f
  obtain ⟨g, hg⟩ := GlobularPresheaf.liftsBoundaries_lift
    (X := (forgetGlobular C).obj P) (Y := (forgetGlobular C).obj Q)
    (p := (forgetGlobular C).map p) (liftsBoundaries_of_rlp hp) (shapeGlobularEquiv S Q f)
  refine ⟨(shapeGlobularEquiv S P).symm g, (shapeGlobularEquiv S Q).injective ?_⟩
  rw [shapeGlobularEquiv_natural, Equiv.apply_symm_apply]
  exact hg

theorem IsCofibrant.coprod {A B : C.Model} (hA : IsCofibrant A) (hB : IsCofibrant B) :
    IsCofibrant (A ⨿ B) := by
  intro P Q p hp f
  obtain ⟨a, ha⟩ := hA p hp (coprod.inl ≫ f)
  obtain ⟨b, hb⟩ := hB p hp (coprod.inr ≫ f)
  refine ⟨coprod.desc a b, coprod.hom_ext ?_ ?_⟩
  · rw [coprod.inl_desc_assoc, ha]
  · rw [coprod.inr_desc_assoc, hb]

theorem IsCofibrant.of_llp {A B : C.Model} (hA : IsCofibrant A) (i : A ⟶ B)
    (hi : (boundaryMaps C).rlp.llp i) : IsCofibrant B := by
  intro P Q p hp f
  obtain ⟨g, hg⟩ := hA p hp (i ≫ f)
  have := hi p hp
  have sq : CommSq g i p f := ⟨hg⟩
  exact ⟨sq.lift, sq.fac_right⟩

/-! ## Contractible models -/

/-- A model over a contractible model along a trivial fibration is contractible. -/
theorem hasFillers_of_rlp {X Y : C.Model} (p : X ⟶ Y) (hp : (boundaryMaps C).rlp p)
    (hY : Y.underlying.HasFillers) : X.underlying.HasFillers := by
  intro n b
  obtain ⟨y, hy⟩ := hY n ((underlyingMap p).boundaryMap n b)
  obtain ⟨x, hx, -⟩ := liftsBoundaries_of_rlp hp n b y hy
  exact ⟨x, hx⟩

/-- **Lemma 5.2 of the paper, for contractible models**: a relative `J`-cellular map carries the
contractibility of a cofibrant model to its target. It comes from the theorem of lean-pool on the
truncated models. -/
theorem hasFillers_of_sourceMaps (hC : C.IsCoherator) {X Y : C.Model} (i : X ⟶ Y)
    (hi : (sourceMaps C).rlp.llp i) (hXc : IsCofibrant X) (hX : X.underlying.HasFillers) :
    Y.underlying.HasFillers := by
  have low : ∀ (Z : C.Model) (q k : ℕ), k ≤ q → Function.Bijective
      ((underlyingMap (cutoffUnit hC q Z)).app k) :=
    fun Z q k hk ↦ cutoffUnit_low_bijective hC q Z k hk
  have hY : ∀ q, (chosenCutoff hC q Y).underlying.HasFillers := by
    intro q
    refine expansionContraction_all hC q 0 ((cutoffFunctor hC q).map i) ?_ ?_ ?_
    · intro P Q p hp
      refine ((cutoffAdjunction hC q).hasLiftingProperty_iff _ _).2 (hi _ ?_)
      exact (sourceMaps_rlp_iff _).2 fun n ↦ (sourceClass_rlp_iff hC q 0 p).1 hp n n.zero_le
    · intro P Q p hp f
      obtain ⟨g, hg⟩ := hXc p.hom ((boundaryMaps_rlp_iff _).2 fun n ↦
        (boundaryClass_rlp_iff hC q 0 p).1 hp n n.zero_le)
        ((cutoffAdjunction hC q).homEquiv X Q f)
      refine ⟨((cutoffAdjunction hC q).homEquiv X P).symm g,
        ((cutoffAdjunction hC q).homEquiv X Q).injective ?_⟩
      rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
      exact hg
    · exact hX.of_low_bijective (underlyingMap (cutoffUnit hC q X)) q (low X q)
        fun j hj ↦ (chosenCutoff_coskeletal hC q X j hj).2
  intro n b
  let u := underlyingMap (cutoffUnit hC n Y)
  obtain ⟨y, hy⟩ := hY n n (u.boundaryMap n b)
  obtain ⟨x, rfl⟩ := (low Y n n le_rfl).2 y
  refine ⟨x, (u.boundaryMap_bijective_of_low n fun k hk ↦ low Y n k hk.le).1 ?_⟩
  exact (u.boundary_app n x).trans hy

/-- **Lemma 5.3 of the paper**, for a coherator with a cellular presentation and a basic localizer:
if `A` is a cofibrant and contractible model, `C/A` is aspheric. -/
theorem isAsphericalPresheaf_of_isCofibrant (hW : IsBasicLocalizer W) (hC : C.IsCoherator)
    {A : C.Model} (hA : IsCofibrant A) (hAf : A.underlying.HasFillers) :
    IsAsphericalPresheaf W A.presheaf := by
  obtain ⟨P⟩ := hC.1
  obtain ⟨a, -⟩ := hAf 0 PUnit.unit
  obtain ⟨A', i, p, -, hi, hi', hp⟩ := exists_sourceFactorization
    (show freeShape C (Shape.globe 0) ⟶ A from ofCell a)
  have hA' := hasFillers_of_sourceMaps hC i hi' (isCofibrant_freeShape _)
    (freeShape_hasFillers C hC _)
  obtain ⟨s, hs⟩ := hA p ((boundaryMaps_rlp_iff p).2 ((liftsBoundaries_iff p).1 fun n ↦
    GlobularSet.liftsBoundary_of_contractible (underlyingMap p) hA' hAf n
      ((hasLiftingProperty_J_iff n p).1 ((sourceMaps_rlp_iff p).1 hp n)))) (𝟙 A)
  have hW' : IsAsphericalPresheaf W A'.presheaf :=
    (isAsphericalPresheaf_iff_of_mem hW _ (presheafWeq_of_sourceMaps hW P i hi)).1
      (isAsphericalPresheaf_yoneda hW _)
  let F := CostructuredArrow.map (S := yoneda) (show A.presheaf ⟶ A'.presheaf from s)
  let G := CostructuredArrow.map (S := yoneda) (show A'.presheaf ⟶ A.presheaf from p)
  have e : F.toCatHom ≫ G.toCatHom = 𝟙 _ :=
    ((iAFunctor C.Obj).map_comp (show A.presheaf ⟶ A'.presheaf from s)
      (show A'.presheaf ⟶ A.presheaf from p)).symm.trans
      ((congrArg (iAFunctor C.Obj).map hs).trans ((iAFunctor C.Obj).map_id _))
  have h₁ : W (G.toCatHom ≫ F.toCatHom) :=
    hW.of_postcomp _ (Functor.star (CostructuredArrow yoneda A'.presheaf)).toCatHom hW' hW'
  exact hW.comp_mem F.toCatHom (Functor.star (CostructuredArrow yoneda A'.presheaf)).toCatHom
    (hW.of_postcomp _ G.toCatHom (hW.retract _ _ e h₁) (e ▸ hW.id_mem _)) hW'

/-! ## All contractible models -/

section All

variable {Z : C.Model}

/-- The map from `A ⨿ D₀` given by a model over `Z` and a vertex of `Z`. -/
noncomputable def pointedArrow (z : disk C 0 ⟶ Z) : Over Z ⥤ Arrow C.Model where
  obj A := Arrow.mk (coprod.desc A.hom z)
  map f := Arrow.homMk (coprod.map f.left (𝟙 _)) (𝟙 Z) (by
    refine coprod.hom_ext ?_ ?_
    · simp [Over.w]
    · simp)
  map_id A := by ext <;> simp
  map_comp f g := by ext <;> simp

variable (C) in
/-- The functorial factorization into a cofibration and a trivial fibration. -/
noncomputable def cofibFactorization :
    MorphismProperty.FunctorialFactorizationData (boundaryMaps C).rlp.llp (boundaryMaps C).rlp :=
  SmallObject.functorialFactorizationData (boundaryMaps C) Cardinal.aleph0

/-- The functor `Φ` of the paper on the models over `Z`. -/
noncomputable def enlarge (z : disk C 0 ⟶ Z) : Over Z ⥤ Over Z where
  obj A := Over.mk (Y := (cofibFactorization C).Z.obj ((pointedArrow z).obj A))
    ((cofibFactorization C).p.app ((pointedArrow z).obj A))
  map f := Over.homMk ((cofibFactorization C).Z.map ((pointedArrow z).map f))
    (((cofibFactorization C).p.naturality ((pointedArrow z).map f)).trans (Category.comp_id _))
  map_id A := by
    ext
    exact (congrArg (cofibFactorization C).Z.map ((pointedArrow z).map_id A)).trans
      ((cofibFactorization C).Z.map_id _)
  map_comp f g := by
    ext
    exact (congrArg (cofibFactorization C).Z.map ((pointedArrow z).map_comp f g)).trans
      ((cofibFactorization C).Z.map_comp _ _)

/-- The natural map `A ⟶ Φ(A)`. -/
noncomputable def toEnlarge (z : disk C 0 ⟶ Z) (A : Over Z) : A ⟶ (enlarge z).obj A :=
  Over.homMk (coprod.inl ≫ (cofibFactorization C).i.app ((pointedArrow z).obj A)) (by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (coprod.inl ≫ ·) (cofibFactorization C).fac_app).trans ?_
    exact coprod.inl_desc _ _)

/-- The natural map `D₀ ⟶ Φ(A)`. -/
noncomputable def pointEnlarge (z : disk C 0 ⟶ Z) (A : Over Z) :
    Over.mk z ⟶ (enlarge z).obj A :=
  Over.homMk (coprod.inr ≫ (cofibFactorization C).i.app ((pointedArrow z).obj A)) (by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (coprod.inr ≫ ·) (cofibFactorization C).fac_app).trans ?_
    exact coprod.inr_desc _ _)

theorem toEnlarge_naturality (z : disk C 0 ⟶ Z) {A B : Over Z} (f : A ⟶ B) :
    f ≫ toEnlarge z B = toEnlarge z A ≫ (enlarge z).map f := by
  ext
  have h := (cofibFactorization C).i.naturality ((pointedArrow z).map f)
  refine Eq.trans ?_ ((congrArg (coprod.inl ≫ ·) h).trans (Category.assoc _ _ _).symm)
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
  exact congrArg (· ≫ _) (coprod.inl_map _ _).symm

theorem pointEnlarge_naturality (z : disk C 0 ⟶ Z) {A B : Over Z} (f : A ⟶ B) :
    pointEnlarge z B = pointEnlarge z A ≫ (enlarge z).map f := by
  ext
  have h := (cofibFactorization C).i.naturality ((pointedArrow z).map f)
  refine Eq.trans ?_ ((congrArg (coprod.inr ≫ ·) h).trans (Category.assoc _ _ _).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact congrArg (· ≫ _) ((coprod.inr_map _ _).trans (Category.id_comp _)).symm

/-- The models `Φⁿ(F(S), y)` of the paper. -/
noncomputable def iter (z : disk C 0 ⟶ Z) (t : CostructuredArrow yoneda Z.presheaf) :
    ℕ → Over Z
  | 0 => Over.mk (Y := freeShape C t.left.shape) t.hom
  | n + 1 => (enlarge z).obj (iter z t n)

theorem iter_isCofibrant (z : disk C 0 ⟶ Z) (t : CostructuredArrow yoneda Z.presheaf) (n : ℕ) :
    IsCofibrant (iter z t n).left := by
  induction n with
  | zero => exact isCofibrant_freeShape _
  | succ n ih =>
    exact (ih.coprod (isCofibrant_freeShape (Shape.globe 0))).of_llp
      ((cofibFactorization C).i.app ((pointedArrow z).obj (iter z t n)))
      ((cofibFactorization C).hi _)

theorem iter_hasFillers (hC : C.IsCoherator) (hZ : Z.underlying.HasFillers) (z : disk C 0 ⟶ Z)
    (t : CostructuredArrow yoneda Z.presheaf) (n : ℕ) :
    (iter z t n).left.underlying.HasFillers := by
  cases n with
  | zero => exact freeShape_hasFillers C hC _
  | succ n => exact hasFillers_of_rlp _ ((cofibFactorization C).hp _) hZ

/-- The small category `𝒵` of the paper. -/
abbrev SmallOver (z : disk C 0 ⟶ Z) :=
  InducedCategory (Over Z) fun a : ℕ × CostructuredArrow yoneda Z.presheaf ↦ iter z a.2 a.1

/-- A small category with an endofunctor connected to the identity and to a constant functor is
aspheric. -/
theorem isAspherical_of_contraction (hW : IsBasicLocalizer W) {A : Type} [SmallCategory A]
    (Φ : A ⥤ A) (a : A) (α : 𝟭 A ⟶ Φ) (β : (Functor.const A).obj a ⟶ Φ) : IsAspherical W A := by
  have h₁ : W Φ.toCatHom := (mem_iff_of_natTrans hW α).1 (hW.id_mem (Cat.of A))
  have h₂ : W ((Functor.const A).obj a).toCatHom := (mem_iff_of_natTrans hW β).2 h₁
  exact hW.retract ((Functor.const (Discrete PUnit.{1})).obj a).toCatHom (Functor.star A).toCatHom
    (congrArg Functor.toCatHom (Functor.punit_ext' _ _)) h₂

theorem smallOver_isAspherical (hW : IsBasicLocalizer W) (z : disk C 0 ⟶ Z) :
    IsAspherical W (SmallOver z) := by
  let Φ : SmallOver z ⥤ SmallOver z :=
    { obj := fun a ↦ (a.1 + 1, a.2)
      map := fun f ↦ InducedCategory.homMk ((enlarge z).map f.hom)
      map_id := fun a ↦ by ext1; exact (enlarge z).map_id _
      map_comp := fun f g ↦ by ext1; exact (enlarge z).map_comp _ _ }
  exact isAspherical_of_contraction hW Φ
    (0, CostructuredArrow.mk (Y := (⟨Shape.globe 0⟩ : C.Obj)) z)
    { app := fun a ↦ InducedCategory.homMk (toEnlarge z _)
      naturality := fun a b f ↦ by ext1; exact toEnlarge_naturality z f.hom }
    { app := fun a ↦ InducedCategory.homMk (pointEnlarge z _)
      naturality := fun a b f ↦ by
        ext1; exact (Category.id_comp _).trans (pointEnlarge_naturality z f.hom) }

/-- The functor `C/Z ⥤ 𝒵`. -/
noncomputable def toSmallOver (z : disk C 0 ⟶ Z) :
    CostructuredArrow yoneda Z.presheaf ⥤ SmallOver z where
  obj t := (0, t)
  map f := InducedCategory.homMk (Over.homMk (yoneda.map f.left) f.w)
  map_id t := by ext1; ext1; exact yoneda.map_id _
  map_comp f g := by ext1; ext1; exact yoneda.map_comp _ _

/-- The slices of `C/Z ⥤ 𝒵` are the categories of elements of the objects of `𝒵`. -/
noncomputable def sliceSmallOver (z : disk C 0 ⟶ Z) (b : SmallOver z) :
    CostructuredArrow (toSmallOver z) b ⥤
      CostructuredArrow yoneda (iter z b.2 b.1).left.presheaf where
  obj u := CostructuredArrow.mk (Y := u.left.left) u.hom.hom.left
  map f := CostructuredArrow.homMk f.left.left
    (congrArg (fun k ↦ k.hom.left) (CostructuredArrow.w f))
  map_id _ := rfl
  map_comp _ _ := rfl

theorem sliceSmallOver_isEquivalence (z : disk C 0 ⟶ Z) (b : SmallOver z) :
    (sliceSmallOver z b).IsEquivalence where
  faithful := ⟨fun {_ _ _ _} h ↦ by
    refine CostructuredArrow.hom_ext _ _ (CostructuredArrow.hom_ext _ _ ?_)
    exact congrArg (fun k ↦ k.left) h⟩
  full := ⟨fun {u v} f ↦ ⟨CostructuredArrow.homMk (CostructuredArrow.homMk f.left (by
      have h₁ := Over.w u.hom.hom
      have h₂ := Over.w v.hom.hom
      refine Eq.trans ?_ h₁
      refine (congrArg (yoneda.map f.left ≫ ·) h₂.symm).trans ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      have h₃ : yoneda.map f.left ≫ v.hom.hom.left = u.hom.hom.left := CostructuredArrow.w f
      exact congrArg (fun k : yoneda.obj u.left.left ⟶ (iter z b.2 b.1).left.presheaf ↦
        k ≫ (show (iter z b.2 b.1).left.presheaf ⟶ Z.presheaf from (iter z b.2 b.1).hom)) h₃)) (by
      ext1; ext1; exact CostructuredArrow.w f), rfl⟩⟩
  essSurj := ⟨fun t ↦ ⟨CostructuredArrow.mk (Y := CostructuredArrow.mk (Y := t.left)
    (show yoneda.obj t.left ⟶ Z.presheaf from t.hom ≫ (iter z b.2 b.1).hom))
    (InducedCategory.homMk (Over.homMk t.hom rfl)), ⟨Iso.refl _⟩⟩⟩

/-- **Proposition 5.4 of the paper**, for every coherator (with its cellular presentation, not only
the bounded one) and every basic localizer: `C/Z` is aspheric if `Z` is a contractible model. -/
theorem isAsphericalPresheaf_of_hasFillers (hW : IsBasicLocalizer W) (hC : C.IsCoherator)
    (Z : C.Model) (hZ : Z.underlying.HasFillers) : IsAsphericalPresheaf W Z.presheaf := by
  obtain ⟨a, -⟩ := hZ 0 PUnit.unit
  let z : disk C 0 ⟶ Z := ofCell a
  refine hW.comp_mem (toSmallOver z).toCatHom (Functor.star (SmallOver z)).toCatHom
    (mem_of_isAsphericalFunctor hW _ fun b ↦ ?_) (smallOver_isAspherical hW z)
  have := sliceSmallOver_isEquivalence z b
  exact (isAspherical_iff_of_isEquivalence hW (sliceSmallOver z b)).2
    (isAsphericalPresheaf_of_isCofibrant hW hC (iter_isCofibrant z _ _)
      (iter_hasFillers hC hZ z _ _))

end All

end Literature.PursuingStacks.Coherators
