/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.Topology.ExtensionByZero
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Indization
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import Mathlib.CategoryTheory.Generator.Presheaf
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.RingTheory.Extension.Presentation.Core
public import Mathlib.Algebra.Category.Ring.FilteredColimits
import Grothendieck.Attr

/-!
# Buffalo, topos theory: cohomology of the presheaf topoi

## Main results

* `gammaIsoLim`, `presheafHIso`: the cohomology of `Ĉ` is given by the derived functors of the
  inverse limit;
* `presheafH_isZero`: if `C` has a final object, the topos `Ĉ` is acyclic;
* `ind_ab5`: the category of ind-objects of an abelian category has exact filtering colimits;
* `exists_model`: an algebra of finite presentation over a filtering colimit of rings comes from
  an algebra of finite presentation over one of the rings.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe v u

namespace Buffalo.Topos.PresheafCohomology

section Presheaf

variable (C : Type u) [SmallCategory C]

/-- The abelian presheaves on a small category form a Grothendieck abelian category. -/
instance : IsGrothendieckAbelian.{u} (Cᵒᵖ ⥤ AddCommGrpCat.{u}) where
  ab5OfSize := ⟨fun _ _ _ => inferInstance⟩

/-- The constant presheaf `ℤ` on `C`. -/
abbrev intConst : Cᵒᵖ ⥤ AddCommGrpCat.{u} :=
  (Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{u} ℤ))

/-- The functor of global sections of the abelian group objects of `Ĉ`:
`Γ(F) = Hom(1, F) = Hom(ℤ, F)`, with its structure of abelian group. -/
abbrev gamma : (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ AddCommGrpCat.{u} :=
  preadditiveCoyoneda.obj (op (intConst C))

/-- The value at `1` of the arrow `ℤ → lim F` defined by an arrow `ℤ → F`. -/
def gammaHom (F : Cᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (intConst C ⟶ F) →+ (limit F : AddCommGrpCat.{u}) :=
  AddMonoidHom.mk' (fun c => limit.lift F ⟨_, c⟩ (ULift.up 1)) fun a b => by
    refine Concrete.limit_ext F _ _ fun j => ?_
    have h (c : intConst C ⟶ F) : limit.π F j (limit.lift F ⟨_, c⟩ (ULift.up 1)) =
        c.app j (ULift.up 1) :=
      ConcreteCategory.congr_hom (limit.lift_π (⟨_, c⟩ : Cone F) j) (ULift.up 1)
    rw [map_add, h, h, h]
    rfl

lemma π_gammaHom {F : Cᵒᵖ ⥤ AddCommGrpCat.{u}} (c : intConst C ⟶ F) (j : Cᵒᵖ) :
    limit.π F j (gammaHom C F c) = c.app j (ULift.up 1) :=
  ConcreteCategory.congr_hom (limit.lift_π (⟨_, c⟩ : Cone F) j) (ULift.up 1)

lemma hom_ext_one {A : AddCommGrpCat.{u}} {f g : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ A}
    (h : f (ULift.up 1) = g (ULift.up 1)) : f = g := by
  ext ⟨n⟩
  have h1 : (ULift.up n : ULift.{u} ℤ) = n • ULift.up 1 :=
    ULift.down_injective (by simp)
  rw [h1, map_zsmul, map_zsmul, h]

lemma gammaHom_bijective (F : Cᵒᵖ ⥤ AddCommGrpCat.{u}) : Function.Bijective (gammaHom C F) := by
  constructor
  · intro a b h
    ext j : 2
    refine hom_ext_one ?_
    rw [← π_gammaHom, h, π_gammaHom]
  · intro z
    let f : AddCommGrpCat.of (ULift.{u} ℤ) ⟶ limit F :=
      AddCommGrpCat.ofHom (uliftZMultiplesHom (limit F : AddCommGrpCat.{u}) z)
    have hf : f (ULift.up 1) = z := by
      change uliftZMultiplesHom _ z (ULift.up 1) = z
      exact (uliftZMultiplesHom_apply_apply _ _ _).trans (one_zsmul z)
    refine ⟨{ app := fun j => f ≫ limit.π F j }, ?_⟩
    refine Concrete.limit_ext F _ _ fun j => ?_
    rw [π_gammaHom]
    exact congrArg (limit.π F j) hf

/-- The group `Γ(F) = Hom(ℤ, F)` is the inverse limit of `F`. -/
def gammaEquiv (F : Cᵒᵖ ⥤ AddCommGrpCat.{u}) : (intConst C ⟶ F) ≃+ (limit F : AddCommGrpCat.{u}) :=
  AddEquiv.ofBijective (gammaHom C F) (gammaHom_bijective C F)

/-- PqCQM3Pcl6Q-3328 (0:55:28) [prop] In `Ĉ`, for abelian presheaves, `Γ(F) = Hom(1, F) = lim F`. -/
@[buffalo "PqCQM3Pcl6Q-3328"]
def gammaIsoLim : gamma C ≅ (lim : (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ AddCommGrpCat.{u}) :=
  NatIso.ofComponents (fun F => (gammaEquiv C F).toAddCommGrpIso) fun {F G} φ => by
    ext c
    refine Concrete.limit_ext G _ _ fun j => ?_
    refine (π_gammaHom C (c ≫ φ) j).trans (Eq.symm ?_)
    refine (ConcreteCategory.congr_hom (limMap_π φ j) (gammaEquiv C F c)).trans ?_
    exact congrArg (φ.app j) (π_gammaHom C c j)

/-- The cohomology `H^n(Ĉ, F)`: the derived functors of the functor of global sections. -/
def presheafH (n : ℕ) : (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ AddCommGrpCat.{u} :=
  (gamma C).rightDerived n

instance : (lim : (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ AddCommGrpCat.{u}).Additive :=
  Functor.additive_of_iso (gammaIsoLim C)

/-- PqCQM3Pcl6Q-3328 (0:55:28) [prop] For an abelian presheaf `F`, the group `H^n(Ĉ, F)` is
`lim^n F`, the value at `F` of the `n`-th derived functor of the inverse limit. -/
@[buffalo "PqCQM3Pcl6Q-3328"]
def presheafHIso (n : ℕ) (F : Cᵒᵖ ⥤ AddCommGrpCat.{u}) :
    (presheafH C n).obj F ≅
      ((lim : (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ AddCommGrpCat.{u}).rightDerived n).obj F :=
  AbSheaf.rightDerivedCompIso (G := lim) (L := 𝟭 _) (gammaIsoLim C) n F

/-- The higher derived functors of an exact functor vanish. -/
lemma isZero_rightDerived_of_exact {A B : Type*} [Category* A] [Category* B] [Abelian A]
    [Abelian B] [HasInjectiveResolutions A] (F : A ⥤ B) [F.Additive] [F.PreservesHomology] (n : ℕ)
    (Z : A) : IsZero ((F.rightDerived (n + 1)).obj Z) := by
  let I := injectiveResolution Z
  have h : IsZero (((𝟭 A).rightDerived (n + 1)).obj Z) :=
    (I.cocomplex_exactAt_succ n).isZero_homology.of_iso (I.isoRightDerivedObj (𝟭 A) (n + 1))
  exact (F.map_isZero h).of_iso
    (AbSheaf.rightDerivedCompIso (G := 𝟭 A) (L := F) (Functor.leftUnitor F).symm (n + 1) Z)

/-- If `C` has a final object, the inverse limit of a presheaf is its value at this object. -/
def limIsoEvaluation [HasTerminal C] : (lim : (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ⥤ AddCommGrpCat.{u}) ≅
    (evaluation Cᵒᵖ AddCommGrpCat.{u}).obj (op (⊤_ C)) :=
  have (F : Cᵒᵖ ⥤ AddCommGrpCat.{u}) : IsIso (limit.π F (op (⊤_ C))) :=
    isIso_π_of_isInitial (initialOpOfTerminal terminalIsTerminal) F
  NatIso.ofComponents (fun F => asIso (limit.π F (op (⊤_ C)))) fun φ => limMap_π φ _

/-- ORG14LNb5gE-15494 (4:18:14) [prop] If `C` has a final object, and in particular for the
classifying topos `Ĉ` of a theory defined by finite limits (`C` has finite limits), the topos `Ĉ` is
acyclic: `H^n(Ĉ, F) = 0` for `n > 0`. -/
@[buffalo "ORG14LNb5gE-15494"]
theorem presheafH_isZero [HasTerminal C] (n : ℕ) (F : Cᵒᵖ ⥤ AddCommGrpCat.{u}) :
    IsZero ((presheafH C (n + 1)).obj F) := by
  let e : gamma C ≅ (evaluation Cᵒᵖ AddCommGrpCat.{u}).obj (op (⊤_ C)) :=
    gammaIsoLim C ≪≫ limIsoEvaluation C
  exact (isZero_rightDerived_of_exact _ n F).of_iso
    (AbSheaf.rightDerivedCompIso (G := (evaluation Cᵒᵖ AddCommGrpCat.{u}).obj (op (⊤_ C)))
      (L := 𝟭 _) e (n + 1) F)

end Presheaf

/-- PqCQM3Pcl6Q-26843 (7:27:23) [ex] For a small abelian category `A`, the category `Ind A` is an
abelian category whose filtering direct limits are exact. -/
@[buffalo "PqCQM3Pcl6Q-26843"]
theorem ind_ab5 (A : Type u) [SmallCategory A] [Abelian A] :
    Nonempty (Abelian (Ind A)) ∧ AB5 (Ind A) :=
  ⟨⟨inferInstance⟩, inferInstance⟩

section Algebra

open TensorProduct

/-- A finite subset of the colimit of a filtering system of rings lies in the image of one of the
rings. -/
lemma exists_subset_range {J : Type u} [SmallCategory J] [IsFiltered J] {D : J ⥤ CommRingCat.{u}}
    {c : Cocone D} (hc : IsColimit c) {s : Set c.pt} (hs : s.Finite) :
    ∃ j, s ⊆ Set.range (c.ι.app j).hom := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    exact ⟨Classical.choice IsFiltered.nonempty, Set.empty_subset _⟩
  | @insert a t _ _ ih =>
    obtain ⟨j, hj⟩ := ih
    obtain ⟨i, x, hx⟩ := Concrete.isColimit_exists_rep D hc a
    refine ⟨IsFiltered.max i j, Set.insert_subset ⟨D.map (IsFiltered.leftToMax i j) x, ?_⟩ ?_⟩
    · exact (ConcreteCategory.congr_hom (c.w (IsFiltered.leftToMax i j)) x).trans hx
    · intro b hb
      obtain ⟨y, rfl⟩ := hj hb
      exact ⟨D.map (IsFiltered.rightToMax i j) y,
        ConcreteCategory.congr_hom (c.w (IsFiltered.rightToMax i j)) y⟩

/-- PqCQM3Pcl6Q-8368 (2:19:28) [prop] Let `K` be the colimit of a filtering system of rings `K_j`
and let `A` be a `K`-algebra of finite presentation. Then there are an index `j` and a
`K_j`-algebra `A'` of finite presentation such that `K ⊗ A' ≃ A`. -/
@[buffalo "PqCQM3Pcl6Q-8368"]
theorem exists_model {J : Type u} [SmallCategory J] [IsFiltered J] {D : J ⥤ CommRingCat.{u}}
    {c : Cocone D} (hc : IsColimit c) (A : Type u) [CommRing A] [Algebra c.pt A]
    [Algebra.FinitePresentation c.pt A] :
    ∃ (j : J) (A' : Type u) (_ : CommRing A') (_ : Algebra (D.obj j) A'),
      Algebra.FinitePresentation (D.obj j) A' ∧
        letI : Algebra (D.obj j) c.pt := (c.ι.app j).hom.toAlgebra
        Nonempty (c.pt ⊗[D.obj j] A' ≃ₐ[c.pt] A) := by
  let P := Algebra.Presentation.ofFinitePresentation c.pt A
  obtain ⟨j, hj⟩ := exists_subset_range hc P.finite_coeffs
  let _ : Algebra (D.obj j) c.pt := (c.ι.app j).hom.toAlgebra
  let _ : Algebra (D.obj j) A := ((algebraMap c.pt A).comp (c.ι.app j).hom).toAlgebra
  have : IsScalarTower (D.obj j) c.pt A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : P.HasCoeffs (D.obj j) := ⟨hj⟩
  exact ⟨j, P.ModelOfHasCoeffs (D.obj j), inferInstance, inferInstance, inferInstance,
    ⟨P.tensorModelOfHasCoeffsEquiv (D.obj j)⟩⟩

end Algebra

end Buffalo.Topos.PresheafCohomology
