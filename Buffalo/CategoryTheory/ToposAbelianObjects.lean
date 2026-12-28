/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ExtDerived
public import Buffalo.CategoryTheory.ToposGiraudConverse
public import Buffalo.Topology.AbelianSheaves
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import StacksFrontier.CategoryTheory.Abelian.RightDerivedTransport
public import TauCeti.CategoryTheory.Monoidal.Cartesian.CommGrp
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the abelian group objects of a topos and their cohomology

Let `E` be a topos (Giraud's axioms) and `C` a small full generating subcategory, with the topology
of the epimorphic families. The sheaves of sets on `C` are the objects of `E`; here the sheaves of
abelian groups on `C` are compared with the abelian group objects of `E`.

## Main results

* `abSheaf`, `abSheaf_isEquivalence`: the category `Ab(E)` of the abelian group objects of `E` is
  equivalent to the category of the sheaves of abelian groups on `C`;
* `commGrpAbelian`, `commGrp_enoughInjectives`: `Ab(E)` is abelian with enough injectives;
* `pointsFunctor`: the functor `A ↦ Hom(e, A)` on `Ab(E)`;
* `rightDerivedPointsIso`: if `e` is terminal, its right derived functors are the cohomology of the
  sheaves on `C`.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe v u

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory MonObj

namespace Buffalo.Topos.Exactness

open Buffalo.Topos.Part02 Buffalo.Topos.AbSheaf

noncomputable section

variable {E : Type u} [Category.{v} E] [CartesianMonoidalCategory E] [BraidedCategory E]

/-- The functor `A ↦ Hom(Z, A)` from the abelian group objects of `E` to the abelian groups. -/
def pointsFunctor (Z : E) : CommGrp E ⥤ AddCommGrpCat.{v} where
  obj A := .of (Additive (Z ⟶ A.X))
  map f := AddCommGrpCat.ofHom
    { toFun := fun h => .ofMul (h.toMul ≫ f.hom.hom.hom)
      map_zero' := MonObj.one_comp f.hom.hom.hom
      map_add' := fun h k => MonObj.mul_comp h.toMul k.toMul f.hom.hom.hom }
  map_id A := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun h : Additive (Z ⟶ A.X) =>
    congrArg Additive.ofMul (Category.comp_id h.toMul)
  map_comp {A _ _} f g := AddCommGrpCat.hom_ext <| AddMonoidHom.ext
    fun h : Additive (Z ⟶ A.X) => congrArg Additive.ofMul
      (Category.assoc h.toMul f.hom.hom.hom g.hom.hom.hom).symm

lemma pointsFunctor_map_apply {Z : E} {A B : CommGrp E} (f : A ⟶ B) (h : Additive (Z ⟶ A.X)) :
    (pointsFunctor Z).map f h = Additive.ofMul (h.toMul ≫ f.hom.hom.hom) := rfl

instance (Z : E) : (pointsFunctor Z).Additive where
  map_add {A _ f g} := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun h : Additive (Z ⟶ A.X) =>
    congrArg Additive.ofMul (MonObj.comp_mul h.toMul f.hom.hom.hom g.hom.hom.hom)

/-- An isomorphism `Z ≅ Z'` gives an isomorphism between the functors `Hom(Z, -)`, `Hom(Z', -)`. -/
def pointsFunctorIso {Z Z' : E} (e : Z ≅ Z') : pointsFunctor Z ≅ pointsFunctor Z' :=
  NatIso.ofComponents (fun A => AddEquiv.toAddCommGrpIso
    (X := .of (Additive (Z ⟶ A.X))) (Y := .of (Additive (Z' ⟶ A.X)))
    { toFun := fun h => .ofMul (e.inv ≫ h.toMul)
      invFun := fun h => .ofMul (e.hom ≫ h.toMul)
      left_inv := fun h => congrArg Additive.ofMul (e.hom_inv_id_assoc h.toMul)
      right_inv := fun h => congrArg Additive.ofMul (e.inv_hom_id_assoc h.toMul)
      map_add' := fun h k => congrArg Additive.ofMul (MonObj.comp_mul e.inv h.toMul k.toMul) })
    fun {A _} f => AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun h : Additive (Z ⟶ A.X) =>
      congrArg Additive.ofMul (Category.assoc e.inv h.toMul f.hom.hom.hom).symm

variable [HasFiniteLimits E] (hE : GiraudAxioms E)
  {C : Type v} [SmallCategory C] {i : C ⥤ E} [i.Full] [i.Faithful] (hi : Generates i)

/-- The sheaf of abelian groups `c ↦ Hom(i(c), A)` attached to an abelian group object `A`. -/
def abSheafObj (A : CommGrp E) : Sheaf (giraudTopology hE hi) AddCommGrpCat.{v} where
  obj :=
    { obj := fun c => (pointsFunctor (i.obj c.unop)).obj A
      map := fun f => AddCommGrpCat.ofHom
        { toFun := fun h => .ofMul (i.map f.unop ≫ h.toMul)
          map_zero' := MonObj.comp_one (i.map f.unop)
          map_add' := fun h k => MonObj.comp_mul (i.map f.unop) h.toMul k.toMul }
      map_id := fun c => AddCommGrpCat.hom_ext <| AddMonoidHom.ext
        fun h : Additive (i.obj c.unop ⟶ A.X) => congrArg Additive.ofMul
          ((congrArg (· ≫ h.toMul) (i.map_id c.unop)).trans (Category.id_comp _))
      map_comp := fun {c _ _} f g => AddCommGrpCat.hom_ext <| AddMonoidHom.ext
        fun h : Additive (i.obj c.unop ⟶ A.X) => congrArg Additive.ofMul
          ((congrArg (· ≫ h.toMul) (i.map_comp g.unop f.unop)).trans (Category.assoc _ _ _)) }
  property := (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget AddCommGrpCat.{v})).2
    (isSheaf_hom hE hi A.X)

/-- The functor from the abelian group objects of `E` to the sheaves of abelian groups on `C`. -/
def abSheaf : CommGrp E ⥤ Sheaf (giraudTopology hE hi) AddCommGrpCat.{v} where
  obj := abSheafObj hE hi
  map {A _} f :=
    ⟨{ app := fun c => (pointsFunctor (i.obj c.unop)).map f
       naturality := fun c _ g => AddCommGrpCat.hom_ext <| AddMonoidHom.ext
        fun h : Additive (i.obj c.unop ⟶ A.X) => congrArg Additive.ofMul
          (Category.assoc (i.map g.unop) h.toMul f.hom.hom.hom) }⟩
  map_id A := Sheaf.hom_ext <| NatTrans.ext <| funext fun c =>
    (pointsFunctor (i.obj c.unop)).map_id A
  map_comp f g := Sheaf.hom_ext <| NatTrans.ext <| funext fun c =>
    (pointsFunctor (i.obj c.unop)).map_comp f g

instance : (abSheaf hE hi).Additive where
  map_add {_ _ f g} := Sheaf.hom_ext <| NatTrans.ext <| funext fun c =>
    (pointsFunctor (i.obj c.unop)).map_add (f := f) (g := g)

instance : (abSheaf hE hi).Faithful where
  map_injective {_ _ _ _} h := CommGrp.hom_ext _ _ <| hi _ _ _ _ fun c k =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun t => t.hom) h) (op c)) k

instance : (abSheaf hE hi).Full where
  map_surjective {A B} φ := by
    let ψ : (toSheaf hE hi).obj A.X ⟶ (toSheaf hE hi).obj B.X :=
      (sheafCompose _ (forget AddCommGrpCat.{v})).map φ
    obtain ⟨f, hf⟩ := (toSheaf hE hi).map_surjective ψ
    have key : ∀ {c : C} (h : i.obj c ⟶ A.X),
        h ≫ f = Additive.toMul (φ.hom.app (op c) (Additive.ofMul h)) := fun {c} h =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun t => t.hom) hf) (op c)) h
    have hmul : ∀ {c : C} (h k : i.obj c ⟶ A.X), (h * k) ≫ f = (h ≫ f) * (k ≫ f) := fun h k => by
      rw [key, key, key]
      exact map_add (φ.hom.app _).hom (Additive.ofMul h) (Additive.ofMul k)
    have hone : ∀ c : C, (1 : i.obj c ⟶ A.X) ≫ f = 1 := fun c => by
      rw [key]
      exact map_zero (φ.hom.app _).hom
    have : IsMonHom f :=
      { one_hom := hi _ _ _ _ fun c k => by
          have h1 : k ≫ η[A.X] = 1 := by
            rw [Hom.one_def, toUnit_unique k (toUnit _)]
          have h2 : k ≫ η[B.X] = 1 := by
            rw [Hom.one_def, toUnit_unique k (toUnit _)]
          rw [← Category.assoc, h1, h2, hone]
        mul_hom := hi _ _ _ _ fun c k => by
          have h1 : k = lift (k ≫ fst _ _) (k ≫ snd _ _) := by simp
          rw [h1, ← Category.assoc, ← Hom.mul_def, hmul, lift_map_assoc, ← Hom.mul_def] }
    refine ⟨InducedCategory.homMk (Grp.homMk f), Sheaf.hom_ext <| NatTrans.ext <| funext fun c =>
      AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun h : Additive (i.obj c.unop ⟶ A.X) =>
        congrArg Additive.ofMul (key h.toMul)⟩

section EssSurj

variable (F : Sheaf (giraudTopology hE hi) AddCommGrpCat.{v})

/-- The presheaf of groups `Z ↦ Hom(ℤ[Hom(i(-), Z)], F)` on `E`. -/
def homFree : Eᵒᵖ ⥤ CommGrpCat.{v} :=
  (toSheaf hE hi ⋙ freeAb _).op ⋙ preadditiveYoneda.obj F ⋙ AddCommGrpCat.toCommGrp

variable {F} {X : E}
  (e : (toSheaf hE hi).obj X ≅ (sheafCompose _ (forget AddCommGrpCat.{v})).obj F)

/-- If `X` represents the sheaf of sets underlying `F`, it represents `homFree F`. -/
def homFreeRepr : (homFree hE hi F ⋙ forget _).RepresentableBy X where
  homEquiv {Z} := ((Functor.FullyFaithful.ofFullyFaithful (toSheaf hE hi)).homEquiv.trans
    ((Iso.refl ((toSheaf hE hi).obj Z)).homCongr e)).trans
      (((freeAbAdj _).homEquiv _ _).symm.trans Multiplicative.ofAdd)
  homEquiv_comp {Z Z'} f g := by
    change Multiplicative.ofAdd (((freeAbAdj _).homEquiv _ _).symm
        ((toSheaf hE hi).map (f ≫ g) ≫ e.hom)) = Multiplicative.ofAdd
      ((freeAb _).map ((toSheaf hE hi).map f) ≫ ((freeAbAdj _).homEquiv _ _).symm
        ((toSheaf hE hi).map g ≫ e.hom))
    rw [← (freeAbAdj _).homEquiv_naturality_left_symm, CategoryTheory.Functor.map_comp,
      Category.assoc]

/-- The group law on `X` given by that of `F`. -/
def groupOfIso : CommGrp E :=
  letI := CommGrpObj.ofRepresentableBy X (homFree hE hi F) (homFreeRepr hE hi e)
  ⟨X⟩

/-- The section of `F` over `c` which corresponds to `h : i(c) → X`. -/
def sectionOf {c : C} (h : i.obj c ⟶ X) : F.obj.obj (op c) := e.hom.hom.app (op c) h

variable (F) in
/-- The value at the identity of the map `Hom(i(c), i(c)) → F(c)` given by a morphism from the free
abelian sheaf. -/
def evalId (c : C) (g : (freeAb _).obj ((toSheaf hE hi).obj (i.obj c)) ⟶ F) : F.obj.obj (op c) :=
  ((freeAbAdj _).homEquiv _ _ g).hom.app (op c) (𝟙 (i.obj c))

omit [CartesianMonoidalCategory E] [BraidedCategory E] in
variable (F) in
lemma evalId_add (c : C) (g g' : (freeAb _).obj ((toSheaf hE hi).obj (i.obj c)) ⟶ F) :
    evalId hE hi F c (g + g') = evalId hE hi F c g + evalId hE hi F c g' := by
  unfold evalId
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  rfl

omit [CartesianMonoidalCategory E] [BraidedCategory E] in
lemma evalId_homEquiv {c : C} (h : i.obj c ⟶ X) :
    evalId hE hi F c (((freeAbAdj _).homEquiv _ _).symm ((toSheaf hE hi).map h ≫ e.hom)) =
      sectionOf hE hi e h := by
  unfold evalId
  rw [Equiv.apply_symm_apply]
  exact congrArg (e.hom.hom.app (op c)) (Category.id_comp h)

lemma sectionOf_mul {c : C} (h k : i.obj c ⟶ (groupOfIso hE hi e).X) :
    sectionOf hE hi e (h * k : i.obj c ⟶ (groupOfIso hE hi e).X) =
      sectionOf hE hi e h + sectionOf hE hi e k := by
  let r := homFreeRepr hE hi e
  let := CommGrpObj.ofRepresentableBy X (homFree hE hi F) r
  have hm : r.homEquiv (h * k : i.obj c ⟶ X) =
      (r.homEquiv h * r.homEquiv k : (homFree hE hi F).obj (op (i.obj c))) :=
    ((yonedaGrpObjIsoOfRepresentableBy X
      (homFree hE hi F ⋙ forget₂ CommGrpCat GrpCat) r).hom.app (op (i.obj c))).hom.map_mul h k
  have hm' := congrArg (fun g => evalId hE hi F c (Multiplicative.toAdd g)) hm
  exact (evalId_homEquiv hE hi e (h * k : i.obj c ⟶ X)).symm.trans (hm'.trans
    ((evalId_add hE hi F c _ _).trans
      (congrArg₂ (· + ·) (evalId_homEquiv hE hi e h) (evalId_homEquiv hE hi e k))))

end EssSurj

instance : (abSheaf hE hi).EssSurj where
  mem_essImage F := by
    obtain ⟨X, ⟨e⟩⟩ := exists_iso_toSheaf hE hi ((sheafCompose _ (forget AddCommGrpCat.{v})).obj F)
    let e' := e.symm
    let φ : (abSheaf hE hi).obj (groupOfIso hE hi e') ⟶ F :=
      ⟨{ app := fun c => AddCommGrpCat.ofHom (AddMonoidHom.mk'
          (fun h : Additive (i.obj c.unop ⟶ (groupOfIso hE hi e').X) =>
            sectionOf hE hi e' (c := c.unop) h.toMul)
          fun h k => sectionOf_mul hE hi e' (c := c.unop) h.toMul k.toMul)
         naturality := fun c d f => AddCommGrpCat.hom_ext <| AddMonoidHom.ext
          fun h : Additive (i.obj c.unop ⟶ X) => NatTrans.naturality_apply e'.hom.hom f h.toMul }⟩
    have h1 : ∀ c, IsIso (φ.hom.app c) := fun c => by
      have h2 : IsIso (e'.hom.hom.app c) :=
        inferInstanceAs (IsIso (((sheafToPresheaf _ _).map e'.hom).app c))
      exact (ConcreteCategory.isIso_iff_bijective _).2 ((isIso_iff_bijective _).1 h2)
    have h2 : IsIso φ.hom := NatIso.isIso_of_isIso_app _
    have h3 : IsIso φ := (isIso_iff_of_reflects_iso φ (sheafToPresheaf _ _)).1 h2
    exact ⟨_, ⟨asIso φ⟩⟩

/-- The abelian group objects of a topos `E` are the sheaves of abelian groups on any small full
generating subcategory, for the topology of the epimorphic families. -/
instance abSheaf_isEquivalence : (abSheaf hE hi).IsEquivalence where

/-! ## The cohomology -/

include hE hi in
lemma hasFiniteProducts_commGrp : HasFiniteProducts (CommGrp E) :=
  ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (abSheaf hE hi)⟩

omit [CartesianMonoidalCategory E] [BraidedCategory E] [HasFiniteLimits E] in
include hE in
/-- A topos has a small full generating subcategory. -/
lemma exists_generates : ∃ (S : Type v) (G : S → E), Generates (inducedFunctor G) := by
  obtain ⟨S, G, hG⟩ := hE.generator
  exact ⟨S, G, generates_inducedFunctor hG⟩

/-- The abelian group objects of a topos form an abelian category. The sum of two morphisms is their
pointwise sum. -/
@[implicit_reducible]
def commGrpAbelian : Abelian (CommGrp E) :=
  haveI hG := (exists_generates hE).choose_spec.choose_spec
  haveI := hasFiniteProducts_commGrp hE hG
  abelianOfEquivalence (abSheaf hE hG)

include hE in
/-- The abelian category of the abelian group objects of a topos has enough injectives. -/
theorem commGrp_enoughInjectives : EnoughInjectives (CommGrp E) := by
  obtain ⟨S, G, hG⟩ := exists_generates hE
  exact EnoughInjectives.of_equivalence (abSheaf hE hG)

/-- The morphisms from the constant sheaf `ℤ` to `F` are the sections of `F` over a terminal
object. -/
def constHomIso {J : GrothendieckTopology C} {T : C} (hT : IsTerminal T) :
    preadditiveCoyoneda.obj (op ((constantSheaf J AddCommGrpCat.{v}).obj (.of (ULift ℤ)))) ≅
      (sheafSections J AddCommGrpCat.{v}).obj (op T) :=
  NatIso.ofComponents (fun F => AddEquiv.toAddCommGrpIso
    (((constantSheafAdj J AddCommGrpCat hT).homAddEquiv _ F).trans
      (AddCommGrpCat.uliftZMultiplesAddEquiv _))) fun f => by
    ext x
    exact congrArg (AddCommGrpCat.uliftZMultiplesAddEquiv _)
      ((constantSheafAdj J AddCommGrpCat hT).homEquiv_naturality_right x f)

/-- The derived functors of `Hom(ℤ, -)` are the cohomology of sheaves. -/
def rightDerivedConstHomIso (J : GrothendieckTopology C) (n : ℕ) :
    (preadditiveCoyoneda.obj
      (op ((constantSheaf J AddCommGrpCat.{v}).obj (.of (ULift ℤ))))).rightDerived n ≅
        Sheaf.functorH J n :=
  ExtDerived.rightDerivedCoyonedaIso _ n ≪≫
    NatIso.ofComponents (fun F => Iso.refl _) fun f => by
      ext x
      rfl

/-- Let `T` be an object of `C` whose image `e` in `E` is terminal. The right derived functors of
the functor `A ↦ Hom(e, A)` on `Ab(E)` are the cohomology groups of the sheaves of abelian groups on
`C`. -/
def rightDerivedPointsIso {T : C} (hT : IsTerminal (i.obj T)) (n : ℕ) :
    letI := commGrpAbelian hE
    haveI := commGrp_enoughInjectives hE
    (pointsFunctor (i.obj T)).rightDerived n ≅
      abSheaf hE hi ⋙ Sheaf.functorH (giraudTopology hE hi) n :=
  letI := commGrpAbelian hE
  haveI := commGrp_enoughInjectives hE
  let e : pointsFunctor (i.obj T) ≅ abSheaf hE hi ⋙ preadditiveCoyoneda.obj (op _) :=
    Functor.isoWhiskerLeft (abSheaf hE hi) (constHomIso (IsTerminal.isTerminalOfObj i T hT)).symm
  Functor.rightDerivedIsoOfNatIso e n ≪≫
    Functor.compRightDerivedIso (abSheaf hE hi) _ n ≪≫
    Functor.isoWhiskerLeft _ (rightDerivedConstHomIso _ n)

end

end Buffalo.Topos.Exactness
