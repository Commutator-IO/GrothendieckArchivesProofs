/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic

/-!
# Buffalo, topos theory: `Extⁿ(X, -)` is the right derived functor of `Hom(X, -)`

In Mathlib the groups `Extⁿ(X, Y)` of an abelian category are defined by the derived category. If
there are enough injectives, they are here identified, naturally in `Y`, with the values of the
right derived functors of `Hom(X, -)`, with values in the abelian groups.

## Main results

* `classHom`, `classHom_surjective`, `classHom_eq_zero_iff`: the classes of the cocycles of a
  complex of abelian groups;
* `homologyExtEquiv`: for an injective resolution `I` of `Y`, `Hⁿ(Hom(X, I)) ≃ Extⁿ(X, Y)`;
* `rightDerivedCoyonedaIso`: the natural isomorphism.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe w v u

open CategoryTheory Limits Opposite Abelian

namespace Buffalo.Topos.ExtDerived

noncomputable section

section Classes

variable (K : CochainComplex AddCommGrpCat.{w} ℕ) (n : ℕ)

/-- The group of the cocycles of degree `n`. -/
abbrev cocycleGroup : AddSubgroup (K.X n) := (K.d n (n + 1)).hom.ker

/-- The morphism from the group of the cocycles to the object of cycles. -/
def toCyclesHom : AddCommGrpCat.of (cocycleGroup K n) ⟶ K.cycles n :=
  K.liftCycles (AddCommGrpCat.ofHom (cocycleGroup K n).subtype) (n + 1) (by simp) (by
    ext z
    exact z.property)

lemma iCycles_toCyclesHom (z : cocycleGroup K n) :
    K.iCycles n (toCyclesHom K n z) = z.val :=
  ConcreteCategory.congr_hom (K.liftCycles_i
    (AddCommGrpCat.ofHom (cocycleGroup K n).subtype) (n + 1) (by simp) _) z

lemma iCycles_injective : Function.Injective (K.iCycles n) :=
  (AddCommGrpCat.mono_iff_injective _).1 inferInstance

/-- The class of a cocycle. -/
def classHom : cocycleGroup K n →+ K.homology n := (toCyclesHom K n ≫ K.homologyπ n).hom

lemma classHom_surjective : Function.Surjective (classHom K n) := fun x => by
  obtain ⟨c, rfl⟩ := (AddCommGrpCat.epi_iff_surjective (K.homologyπ n)).1 inferInstance x
  refine ⟨⟨K.iCycles n c, ConcreteCategory.congr_hom (K.iCycles_d n (n + 1)) c⟩, ?_⟩
  exact congrArg (K.homologyπ n) (iCycles_injective K n (iCycles_toCyclesHom K n _))

lemma classHom_eq_zero_iff (z : cocycleGroup K n) :
    classHom K n z = 0 ↔ ∃ y : K.X ((ComplexShape.up ℕ).prev n), K.d _ n y = z.val := by
  have h : (ShortComplex.mk _ _ (K.toCycles_comp_homologyπ
      ((ComplexShape.up ℕ).prev n) n)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel _ n rfl)
  have h1 : ∀ y, K.iCycles n (K.toCycles ((ComplexShape.up ℕ).prev n) n y) = K.d _ n y := fun y =>
    ConcreteCategory.congr_hom (K.toCycles_i _ n) y
  constructor
  · intro hz
    obtain ⟨y, hy⟩ := (ShortComplex.ab_exact_iff _).1 h (toCyclesHom K n z) hz
    exact ⟨y, (h1 y).symm.trans ((congrArg (K.iCycles n) hy).trans (iCycles_toCyclesHom K n z))⟩
  · rintro ⟨y, hy⟩
    have h2 : K.toCycles _ n y = toCyclesHom K n z :=
      iCycles_injective K n ((h1 y).trans (hy.trans (iCycles_toCyclesHom K n z).symm))
    exact (congrArg (K.homologyπ n) h2).symm.trans
      (ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ _ n) y)

variable {K} in
/-- The classes of the cocycles are compatible with the morphisms of complexes. -/
lemma homologyMap_classHom {L : CochainComplex AddCommGrpCat.{w} ℕ} (φ : K ⟶ L)
    (z : cocycleGroup K n) (z' : cocycleGroup L n) (h : φ.f n z.val = z'.val) :
    HomologicalComplex.homologyMap φ n (classHom K n z) = classHom L n z' := by
  have h1 : HomologicalComplex.cyclesMap φ n (toCyclesHom K n z) = toCyclesHom L n z' :=
    iCycles_injective L n <|
      (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i φ n) _).trans <|
        (congrArg (φ.f n) (iCycles_toCyclesHom K n z)).trans
          (h.trans (iCycles_toCyclesHom L n z').symm)
  exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality φ n) _).trans
    (congrArg (L.homologyπ n) h1)

end Classes

/-- Two surjective homomorphisms with the same kernel have isomorphic targets. -/
def equivOfKer {Z A B : Type*} [AddCommGroup Z] [AddCommGroup A] [AddCommGroup B] (a : Z →+ A)
    (b : Z →+ B) (ha : Function.Surjective a) (hb : Function.Surjective b)
    (h : a.ker = b.ker) : A ≃+ B :=
  (QuotientAddGroup.quotientKerEquivOfSurjective a ha).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq h).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective b hb))

lemma equivOfKer_apply {Z A B : Type*} [AddCommGroup Z] [AddCommGroup A] [AddCommGroup B]
    (a : Z →+ A) (b : Z →+ B) (ha : Function.Surjective a) (hb : Function.Surjective b)
    (h : a.ker = b.ker) (z : Z) : equivOfKer a b ha hb h (a z) = b z := by
  have h1 : (QuotientAddGroup.quotientKerEquivOfSurjective a ha).symm (a z) =
      QuotientAddGroup.mk z := (AddEquiv.symm_apply_eq _).2 rfl
  unfold equivOfKer
  rw [AddEquiv.trans_apply, h1]
  rfl

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{v} C] (X : C) {Y : C}

/-- A cocycle of degree `0` is trivial in `Ext⁰` only if it is zero. -/
lemma extMk_zero_iff (R : InjectiveResolution Y) (f : X ⟶ R.cocomplex.X 0) (m : ℕ) (hm : 0 + 1 = m)
    (hf : f ≫ R.cocomplex.d 0 m = 0) : R.extMk f m hm hf = 0 ↔ f = 0 := by
  constructor
  · intro h
    have h1 := congrArg R.extEquivCohomologyClass h
    rw [R.extEquivCohomologyClass_extMk, R.extEquivCohomologyClass_zero,
      CochainComplex.HomComplex.CohomologyClass.mk_eq_zero_iff,
      CochainComplex.HomComplex.Cocycle.fromSingleMk_mem_coboundaries_iff _ _ _ _ _ (-1)
        (by lia)] at h1
    obtain ⟨g, hg⟩ := h1
    have h2 : g = 0 := (R.cochainComplex.isZero_of_isStrictlyGE 0 (-1) (by lia)).eq_of_tgt _ _
    rw [h2, zero_comp] at hg
    exact (cancel_mono (R.cochainComplexXIso 0 0 rfl).inv).1 (hg.symm.trans zero_comp.symm)
  · rintro rfl
    exact R.extMk_zero m hm

/-- The complex `Hom(X, I)` for an injective resolution `I`. -/
abbrev homComplex (R : InjectiveResolution Y) : CochainComplex AddCommGrpCat.{v} ℕ :=
  ((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex _).obj R.cocomplex

/-- The class in `Extⁿ(X, Y)` of a cocycle of `Hom(X, I)`. -/
def extHom (R : InjectiveResolution Y) (n : ℕ) : cocycleGroup (homComplex X R) n →+ Ext X Y n :=
  AddMonoidHom.mk' (fun z => R.extMk (z.val : X ⟶ R.cocomplex.X n) (n + 1) rfl z.property)
    fun z z' => (R.add_extMk _ _ _ _ z.property z'.property).symm

lemma extHom_surjective (R : InjectiveResolution Y) (n : ℕ) :
    Function.Surjective (extHom X R n) := fun α => by
  obtain ⟨f, hf, h⟩ := R.extMk_surjective α (n + 1) rfl
  exact ⟨⟨f, hf⟩, h⟩

lemma ker_classHom_eq (R : InjectiveResolution Y) (n : ℕ) :
    (classHom (homComplex X R) n).ker = (extHom X R n).ker := by
  ext z
  refine (classHom_eq_zero_iff _ n z).trans ?_
  cases n with
  | zero =>
    refine Iff.trans ?_ (extMk_zero_iff X R (z.val : X ⟶ R.cocomplex.X 0) 1 rfl z.property).symm
    have h0 : (homComplex X R).d ((ComplexShape.up ℕ).prev 0) 0 = 0 :=
      (homComplex X R).shape _ _ (by simp)
    constructor
    · rintro ⟨y, hy⟩
      exact hy.symm.trans (ConcreteCategory.congr_hom h0 y)
    · intro h
      exact ⟨0, (map_zero _).trans h.symm⟩
  | succ p =>
    refine Iff.trans ?_ (R.extMk_eq_zero_iff (z.val : X ⟶ R.cocomplex.X (p + 1)) (p + 2) rfl
      z.property p rfl).symm
    have h : (ComplexShape.up ℕ).prev (p + 1) = p := (ComplexShape.up ℕ).prev_eq' rfl
    rw [h]
    rfl

/-- `Hⁿ(Hom(X, I)) ≃ Extⁿ(X, Y)` for an injective resolution `I` of `Y`. -/
def homologyExtEquiv (R : InjectiveResolution Y) (n : ℕ) :
    (homComplex X R).homology n ≃+ Ext X Y n :=
  equivOfKer (classHom (homComplex X R) n) (extHom X R n) (classHom_surjective _ n)
    (extHom_surjective X R n) (ker_classHom_eq X R n)

lemma homologyExtEquiv_classHom (R : InjectiveResolution Y) (n : ℕ)
    (z : cocycleGroup (homComplex X R) n) :
    homologyExtEquiv X R n (classHom _ n z) = extHom X R n z :=
  equivOfKer_apply _ _ _ _ _ z

lemma homologyExtEquiv_naturality {Y' : C} (R : InjectiveResolution Y) (R' : InjectiveResolution Y')
    {g : Y ⟶ Y'} (φ : InjectiveResolution.Hom R R' g) (n : ℕ) (x : (homComplex X R).homology n) :
    homologyExtEquiv X R' n (HomologicalComplex.homologyMap
        (((preadditiveCoyoneda.obj (op X)).mapHomologicalComplex _).map φ.hom) n x) =
      (homologyExtEquiv X R n x).comp (Ext.mk₀ g) (add_zero n) := by
  obtain ⟨z, rfl⟩ := classHom_surjective _ n x
  let f : X ⟶ R.cocomplex.X n := z.val
  have hf : f ≫ R.cocomplex.d n (n + 1) = 0 := z.property
  let z' : cocycleGroup (homComplex X R') n := ⟨(f ≫ φ.hom.f n : X ⟶ R'.cocomplex.X n), by
    change (f ≫ φ.hom.f n) ≫ R'.cocomplex.d n (n + 1) = 0
    rw [Category.assoc, φ.hom.comm, reassoc_of% hf, zero_comp]⟩
  rw [homologyMap_classHom n _ z z' rfl, homologyExtEquiv_classHom, homologyExtEquiv_classHom]
  exact (InjectiveResolution.extMk_comp_mk₀ f (n + 1) rfl hf φ).symm

variable [EnoughInjectives C]

/-- The functor `Extⁿ(X, -)` is the `n`-th right derived functor of `Hom(X, -)`, in an abelian
category with enough injectives. -/
def rightDerivedCoyonedaIso (n : ℕ) :
    (preadditiveCoyoneda.obj (op X)).rightDerived n ≅ (extFunctor.{v} n).obj (op X) :=
  NatIso.ofComponents (fun Y => (injectiveResolution Y).isoRightDerivedObj _ n ≪≫
    (homologyExtEquiv X (injectiveResolution Y) n).toAddCommGrpIso) fun {Y Y'} g => by
      let φ : InjectiveResolution.Hom (injectiveResolution Y) (injectiveResolution Y') g :=
        ⟨InjectiveResolution.desc g _ _, by
          simpa only [CochainComplex.single₀_map_f_zero] using
            InjectiveResolution.desc_commutes_zero g _ _⟩
      have h := InjectiveResolution.isoRightDerivedObj_hom_naturality g (injectiveResolution Y)
        (injectiveResolution Y') φ.hom (InjectiveResolution.desc_commutes_zero g _ _)
        (preadditiveCoyoneda.obj (op X)) n
      rw [Iso.trans_hom, Iso.trans_hom, reassoc_of% h, Category.assoc]
      congr 1
      ext x
      exact homologyExtEquiv_naturality X _ _ φ n x

end

end Buffalo.Topos.ExtDerived
