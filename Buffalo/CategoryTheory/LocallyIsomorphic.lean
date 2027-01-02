/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.TorsorsStack
public import Mathlib.CategoryTheory.Core
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the objects of a stack which are locally isomorphic to a given one

Let `F` be a stack on a site `(C, J)` and `s` an object of `F(S)`. We prove that the category of the
objects of `F(S)` which are locally isomorphic to `s`, with their isomorphisms, is equivalent to the
category of the torsors under the sheaf of groups `Aut(s)` on `C/S`. The equivalence sends `x` to
the sheaf `Isom(s, x)`.

## Main results

* `isoSheaf`: the sheaf `Isom(x, y)` on `C/S`; `autPresheaf`: the sheaf of groups `Aut(s)`
  (`autPresheaf_isSheaf`);
* `Tors`: the category of the torsors under a presheaf of groups on `C/S`;
* `isomFunctor`: the functor `x ↦ Isom(s, x)`; `locallyIsoEquivTorsors`: it is an equivalence.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe w v u v' u'

open CategoryTheory Limits Opposite Bicategory Pseudofunctor LocallyDiscreteOpToCat

namespace Buffalo.Topos.Stack

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-! ## Sections of a sheaf on a covering sieve of the base -/

section Local

variable {S : C} {R : Sieve S} (hR : R ∈ J S) (M : Sheaf (J.over S) (Type w))
include hR

lemma ext_sieve {U : Over S} {x y : M.obj.obj (op U)}
    (h : ∀ (V : Over S) (m : V ⟶ U), R V.hom → M.obj.map m.op x = M.obj.map m.op y) : x = y :=
  ((isSheaf_iff_isSheaf_of_type _ _).1 M.property _ (coverOf_mem hR U)).isSeparatedFor.ext
    fun V m hm => h V m ((coverOf_iff m).1 hm)

lemma glue_sieve {U : Over S} (y : ∀ (V : Over S) (_ : V ⟶ U), R V.hom → M.obj.obj (op V))
    (hy : ∀ (V V' : Over S) (m : V ⟶ U) (n : V' ⟶ V) (hV : R V.hom) (hV' : R V'.hom),
      M.obj.map n.op (y V m hV) = y V' (n ≫ m) hV') :
    ∃ z : M.obj.obj (op U), ∀ V m hV, M.obj.map m.op z = y V m hV := by
  have hM := (isSheaf_iff_isSheaf_of_type _ _).1 M.property
  let x : Presieve.FamilyOfElements M.obj (coverOf R U).arrows := fun V m hm =>
    y V m ((coverOf_iff m).1 hm)
  have hx : x.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro V V' m n hm
    exact (hy V V' m n ((coverOf_iff m).1 hm) _).symm
  obtain ⟨z, hz, -⟩ := hM _ (coverOf_mem hR U) x hx
  exact ⟨z, fun V m hV => hz m ((coverOf_iff m).2 hV)⟩

end Local

/-! ## The torsors under a presheaf of groups -/

/-- A torsor under a presheaf of groups `A` on `C/S`: a sheaf of sets with an action of `A`, simply
transitive on the sections, and locally nonempty. -/
structure Tors (J : GrothendieckTopology C) {S : C} (A : (Over S)ᵒᵖ ⥤ GrpCat.{w}) where
  /-- The underlying sheaf of sets. -/
  sheaf : Sheaf (J.over S) (Type w)
  /-- The action of the sections. -/
  smul : ∀ U : Over S, A.obj (op U) → sheaf.obj.obj (op U) → sheaf.obj.obj (op U)
  one_smul : ∀ U x, smul U 1 x = x
  mul_smul : ∀ U g h x, smul U (g * h) x = smul U g (smul U h x)
  res : ∀ {U V : Over S} (m : V ⟶ U) (g : A.obj (op U)) (x : sheaf.obj.obj (op U)),
    sheaf.obj.map m.op (smul U g x) = smul V (A.map m.op g) (sheaf.obj.map m.op x)
  existsUnique : ∀ U (x y : sheaf.obj.obj (op U)), ∃! g, smul U g x = y
  nonempty : ∃ R ∈ J S, ∀ V : Over S, R V.hom → Nonempty (sheaf.obj.obj (op V))

namespace Tors

variable {S : C} {A : (Over S)ᵒᵖ ⥤ GrpCat.{w}}

/-- An equivariant morphism of torsors. -/
@[ext]
structure Hom (P Q : Tors J A) where
  /-- The underlying morphism of sheaves of sets. -/
  hom : P.sheaf ⟶ Q.sheaf
  equivariant : ∀ U g x, hom.hom.app (op U) (P.smul U g x) = Q.smul U g (hom.hom.app (op U) x)

instance : Category (Tors J A) where
  Hom := Hom
  id _ := ⟨𝟙 _, fun _ _ _ => rfl⟩
  comp a b := ⟨a.hom ≫ b.hom, fun U g x =>
    (congrArg (fun y => b.hom.hom.app (op U) y) (a.equivariant U g x)).trans (b.equivariant U g _)⟩
  id_comp a := Hom.ext (Category.id_comp a.hom)
  comp_id a := Hom.ext (Category.comp_id a.hom)
  assoc a b c := Hom.ext (Category.assoc a.hom b.hom c.hom)

/-- An equivariant morphism of torsors, from its values on the sections. -/
def homMk {P Q : Tors J A} (f : ∀ U : Over S, P.sheaf.obj.obj (op U) → Q.sheaf.obj.obj (op U))
    (hf : ∀ {U V : Over S} (m : V ⟶ U) x, Q.sheaf.obj.map m.op (f U x) =
      f V (P.sheaf.obj.map m.op x))
    (he : ∀ U g x, f U (P.smul U g x) = Q.smul U g (f U x)) : P ⟶ Q where
  hom := ⟨{ app := fun U => ↾(f U.unop)
            naturality := fun U V m => by
              ext x
              exact (hf m.unop x).symm }⟩
  equivariant := he

lemma hom_ext' {P Q : Tors J A} {a b : P ⟶ Q}
    (h : ∀ U x, a.hom.hom.app (op U) x = b.hom.hom.app (op U) x) : a = b := by
  refine Hom.ext (ObjectProperty.hom_ext _ (NatTrans.ext (funext fun U => ?_)))
  ext x
  exact h U.unop x

/-- An equivariant morphism of torsors is bijective on the sections. -/
lemma bijective {P Q : Tors J A} (a : P ⟶ Q) (U : Over S) :
    Function.Bijective (fun x => a.hom.hom.app (op U) x) := by
  have hinj : ∀ (U : Over S) (x x' : P.sheaf.obj.obj (op U)),
      a.hom.hom.app (op U) x = a.hom.hom.app (op U) x' → x = x' := fun U x x' h => by
    obtain ⟨g, rfl, -⟩ := P.existsUnique U x x'
    rw [a.equivariant] at h
    have h1 := (Q.existsUnique U (a.hom.hom.app (op U) x) (a.hom.hom.app (op U) x)).unique
      (Q.one_smul U _) h.symm
    rw [← h1, P.one_smul]
  refine ⟨hinj U, fun y => ?_⟩
  obtain ⟨R, hR, h⟩ := P.nonempty
  have h1 : ∀ (V : Over S) (m : V ⟶ U), R V.hom →
      ∃ x, a.hom.hom.app (op V) x = Q.sheaf.obj.map m.op y := fun V m hV => by
    obtain ⟨x⟩ := h V hV
    obtain ⟨g, hg, -⟩ := Q.existsUnique V (a.hom.hom.app (op V) x) (Q.sheaf.obj.map m.op y)
    exact ⟨P.smul V g x, (a.equivariant V g x).trans hg⟩
  choose x hx using h1
  obtain ⟨z, hz⟩ := glue_sieve hR P.sheaf (U := U) x fun V V' m n hV hV' => by
    refine hinj V' _ _ ?_
    rw [NatTrans.naturality_apply, hx, hx, map_map]
  refine ⟨z, ext_sieve hR Q.sheaf fun V m hV => ?_⟩
  refine (NatTrans.naturality_apply a.hom.hom m.op z).symm.trans ?_
  rw [hz V m hV, hx]

/-- An equivariant morphism of torsors is an isomorphism. -/
theorem isIso {P Q : Tors J A} (a : P ⟶ Q) : IsIso a := by
  have h := fun U => Function.bijective_iff_has_inverse.1 (bijective a U)
  choose b hb hb' using h
  refine ⟨homMk b (fun {U V} m x => ?_) (fun U g x => ?_), hom_ext' fun U x => hb U x,
    hom_ext' fun U x => hb' U x⟩
  · refine (bijective a V).injective ?_
    exact (NatTrans.naturality_apply a.hom.hom m.op (b U x)).trans
      ((congrArg (Q.sheaf.obj.map m.op) (hb' U x)).trans (hb' V _).symm)
  · refine (bijective a U).injective ?_
    exact (hb' U _).trans ((congrArg (Q.smul U g) (hb' U x)).symm.trans
      (a.equivariant U g (b U x)).symm)

end Tors

/-! ## The sheaf of isomorphisms -/

section Isom

variable {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}} {S : C}

/-- The restriction of an object of `F(S)` to an object of `C/S`. -/
abbrev rst (x : F.obj ⟨op S⟩) (T : Over S) : F.obj ⟨op T.left⟩ :=
  (F.map (.toLoc T.hom.op)).toFunctor.obj x

/-- The restriction of the morphisms along an arrow of `C/S`. -/
def rs {x y : F.obj ⟨op S⟩} {T V : Over S} (m : V ⟶ T) (φ : rst x T ⟶ rst y T) :
    rst x V ⟶ rst y V := pullHom φ m.left V.hom V.hom

lemma rs_id {x y : F.obj ⟨op S⟩} {T : Over S} (φ : rst x T ⟶ rst y T) : rs (𝟙 T) φ = φ :=
  pullHom_id φ

lemma rs_rs {x y : F.obj ⟨op S⟩} {T V W : Over S} (m : V ⟶ T) (n : W ⟶ V)
    (φ : rst x T ⟶ rst y T) : rs n (rs m φ) = rs (n ≫ m) φ :=
  pullHom_pullHom φ m.left V.hom V.hom n.left W.hom W.hom

lemma rs_one {x : F.obj ⟨op S⟩} {T V : Over S} (m : V ⟶ T) :
    rs m (𝟙 (rst x T)) = 𝟙 (rst x V) := by
  simp [rs, pullHom, ← Cat.Hom₂.comp_app]

lemma rs_comp {x y z : F.obj ⟨op S⟩} {T V : Over S} (m : V ⟶ T) (φ : rst x T ⟶ rst y T)
    (ψ : rst y T ⟶ rst z T) : rs m (φ ≫ ψ) = rs m φ ≫ rs m ψ := by
  simp [rs, pullHom]

/-- The restriction of the isomorphisms along an arrow of `C/S`. -/
@[simps]
def resI {x y : F.obj ⟨op S⟩} {T V : Over S} (m : V ⟶ T) (φ : rst x T ≅ rst y T) :
    rst x V ≅ rst y V where
  hom := rs m φ.hom
  inv := rs m φ.inv
  hom_inv_id := by rw [← rs_comp, φ.hom_inv_id, rs_one]
  inv_hom_id := by rw [← rs_comp, φ.inv_hom_id, rs_one]

lemma resI_trans {x y z : F.obj ⟨op S⟩} {T V : Over S} (m : V ⟶ T) (φ : rst x T ≅ rst y T)
    (ψ : rst y T ≅ rst z T) : resI m (φ ≪≫ ψ) = resI m φ ≪≫ resI m ψ :=
  Iso.ext (rs_comp m _ _)

lemma resI_symm {x y : F.obj ⟨op S⟩} {T V : Over S} (m : V ⟶ T) (φ : rst x T ≅ rst y T) :
    resI m φ.symm = (resI m φ).symm := rfl

lemma resI_id {x y : F.obj ⟨op S⟩} {T : Over S} (φ : rst x T ≅ rst y T) : resI (𝟙 T) φ = φ :=
  Iso.ext (rs_id φ.hom)

lemma resI_resI {x y : F.obj ⟨op S⟩} {T V W : Over S} (m : V ⟶ T) (n : W ⟶ V)
    (φ : rst x T ≅ rst y T) : resI n (resI m φ) = resI (n ≫ m) φ :=
  Iso.ext (rs_rs m n φ.hom)

/-- The restriction of a morphism of `F(S)`. -/
def glob {x y : F.obj ⟨op S⟩} (φ : x ⟶ y) (T : Over S) : rst x T ⟶ rst y T :=
  (F.map (.toLoc T.hom.op)).toFunctor.map φ

lemma rs_glob {x y : F.obj ⟨op S⟩} (φ : x ⟶ y) {T V : Over S} (m : V ⟶ T) :
    rs m (glob φ T) = glob φ V := by
  simp [rs, glob, pullHom]

/-- The restriction of an isomorphism of `F(S)`. -/
def globI {x y : F.obj ⟨op S⟩} (e : x ≅ y) (T : Over S) : rst x T ≅ rst y T :=
  (F.map (.toLoc T.hom.op)).toFunctor.mapIso e

lemma resI_globI {x y : F.obj ⟨op S⟩} (e : x ≅ y) {T V : Over S} (m : V ⟶ T) :
    resI m (globI e T) = globI e V := Iso.ext (rs_glob e.hom m)

/-- The presheaf `Isom(x, y)` on `C/S`. -/
def isoPresheaf (x y : F.obj ⟨op S⟩) : (Over S)ᵒᵖ ⥤ Type v' where
  obj T := rst x T.unop ≅ rst y T.unop
  map m := ↾(resI m.unop)
  map_id T := ConcreteCategory.hom_ext _ _ fun φ => resI_id (T := T.unop) φ
  map_comp m n := ConcreteCategory.hom_ext _ _ fun φ => (resI_resI m.unop n.unop φ).symm

variable (J) [F.IsPrestack J]

lemma isoPresheaf_isSheaf (x y : F.obj ⟨op S⟩) :
    Presheaf.IsSheaf (J.over S) (isoPresheaf x y) := by
  rw [isSheaf_iff_isSheaf_of_type]
  have H : ∀ x y : F.obj ⟨op S⟩, Presieve.IsSheaf (J.over S) (F.presheafHom x y) := fun x y =>
    (isSheaf_iff_isSheaf_of_type _ _).1 (IsPrestack.isSheaf J x y)
  intro T R hR a ha
  let b : Presieve.FamilyOfElements (F.presheafHom x y) R.arrows := fun V m hm => (a m hm).hom
  let c : Presieve.FamilyOfElements (F.presheafHom y x) R.arrows := fun V m hm => (a m hm).inv
  have hb : b.Compatible := fun V V' W g g' m m' h h' e => congrArg Iso.hom (ha g g' h h' e)
  have hc : c.Compatible := fun V V' W g g' m m' h h' e => congrArg Iso.inv (ha g g' h h' e)
  obtain ⟨φ, hφ, -⟩ := H x y R hR b hb
  obtain ⟨ψ, hψ, -⟩ := H y x R hR c hc
  have hφ' : ∀ {V : Over S} (m : V ⟶ T) (hm : R m), rs m φ = (a m hm).hom :=
    fun m hm => hφ m hm
  have hψ' : ∀ {V : Over S} (m : V ⟶ T) (hm : R m), rs m ψ = (a m hm).inv :=
    fun m hm => hψ m hm
  refine ⟨⟨φ, ψ, ?_, ?_⟩, fun V m hm => Iso.ext (hφ' m hm), fun e he => Iso.ext ?_⟩
  · refine (H x x R hR).isSeparatedFor.ext fun V m hm => ?_
    change rs m (φ ≫ ψ) = rs m (𝟙 _)
    rw [rs_comp, hφ' m hm, hψ' m hm, rs_one]
    exact Iso.hom_inv_id (a m hm : rst x V ≅ rst y V)
  · refine (H y y R hR).isSeparatedFor.ext fun V m hm => ?_
    change rs m (ψ ≫ φ) = rs m (𝟙 _)
    rw [rs_comp, hφ' m hm, hψ' m hm, rs_one]
    exact Iso.inv_hom_id (a m hm : rst x V ≅ rst y V)
  · refine (H x y R hR).isSeparatedFor.ext fun V m hm => ?_
    exact (congrArg Iso.hom (he m hm)).trans (hφ' m hm).symm

/-- The sheaf `Isom(x, y)` on `C/S`, for two objects `x` and `y` of `F(S)`. -/
def isoSheaf (x y : F.obj ⟨op S⟩) : Sheaf (J.over S) (Type v') :=
  ⟨isoPresheaf x y, isoPresheaf_isSheaf J x y⟩

/-- A compatible family of isomorphisms over the objects of a covering sieve comes from a unique
isomorphism over `S`. -/
lemma exists_glob {R : Sieve S} (hR : R ∈ J S) {x y : F.obj ⟨op S⟩}
    (t : ∀ V : Over S, R V.hom → (rst x V ≅ rst y V))
    (ht : ∀ (V V' : Over S) (n : V' ⟶ V) (h : R V.hom) (h' : R V'.hom),
      resI n (t V h) = t V' h') :
    ∃ e : x ≅ y, ∀ V h, glob e.hom V = (t V h).hom := by
  obtain ⟨z, hz⟩ := glue_sieve hR (isoSheaf J x y) (U := Over.mk (𝟙 S)) (fun V _ h => t V h)
    fun V V' _ n h h' => ht V V' n h h'
  let a : ∀ x : F.obj ⟨op S⟩, x ≅ rst x (Over.mk (𝟙 S)) := fun x =>
    (Cat.Hom.toNatIso (F.mapId ⟨op S⟩)).symm.app x
  have ha : ∀ {x y : F.obj ⟨op S⟩} (φ : x ⟶ y), φ ≫ (a y).hom = (a x).hom ≫ glob φ _ :=
    fun {x y} φ => (F.mapId ⟨op S⟩).inv.toNatTrans.naturality φ
  let z' : rst x (Over.mk (𝟙 S)) ≅ rst y (Over.mk (𝟙 S)) := z
  let e : x ≅ y := a x ≪≫ z' ≪≫ (a y).symm
  have he : glob e.hom (Over.mk (𝟙 S)) = z'.hom := by
    have h1 := ha e.hom
    simp only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Iso.cancel_iso_hom_left] at h1
    exact h1.symm
  refine ⟨e, fun V h => ?_⟩
  have h2 := congrArg Iso.hom (hz V (Over.mkIdTerminal.from V) h)
  rw [← rs_glob e.hom (Over.mkIdTerminal.from V), he]
  exact h2

include J in
lemma glob_injective {R : Sieve S} (hR : R ∈ J S) {x y : F.obj ⟨op S⟩} {φ ψ : x ⟶ y}
    (h : ∀ V : Over S, R V.hom → glob φ V = glob ψ V) : φ = ψ := by
  have h1 : glob φ (Over.mk (𝟙 S)) = glob ψ (Over.mk (𝟙 S)) :=
    ext_sieve hR (F.sheafHom J x y) (U := Over.mk (𝟙 S)) fun V m hV => by
      change rs m _ = rs m _
      rw [rs_glob, rs_glob, h V hV]
  have h2 := (F.mapId ⟨op S⟩).inv.toNatTrans.naturality
  refine (cancel_mono ((Cat.Hom.toNatIso (F.mapId ⟨op S⟩)).symm.app y).hom).1 ?_
  exact (h2 φ).trans ((congrArg (_ ≫ ·) h1).trans (h2 ψ).symm)

end Isom

/-! ## The equivalence -/

section Equivalence

variable {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}} {S : C}

/-- The presheaf of groups `Aut(s)` on `C/S`. -/
def autPresheaf (s : F.obj ⟨op S⟩) : (Over S)ᵒᵖ ⥤ GrpCat.{v'} where
  obj T := GrpCat.of (Aut (rst s T.unop))
  map m := GrpCat.ofHom
    { toFun := fun g => .of (resI m.unop g.asIso)
      map_one' := congrArg Aut.of (Iso.ext (rs_one _))
      map_mul' := fun g h => congrArg Aut.of (resI_trans m.unop h.asIso g.asIso) }
  map_id T := GrpCat.hom_ext (MonoidHom.ext fun φ : Aut (rst s T.unop) =>
    congrArg Aut.of (resI_id φ.asIso))
  map_comp {T _ _} m n := GrpCat.hom_ext (MonoidHom.ext fun φ : Aut (rst s T.unop) =>
    congrArg Aut.of (resI_resI m.unop n.unop φ.asIso).symm)

/-- For a prestack `F`, the presheaf of groups `Aut(s)` is a sheaf. -/
theorem autPresheaf_isSheaf (J : GrothendieckTopology C) [F.IsPrestack J] (s : F.obj ⟨op S⟩) :
    Presheaf.IsSheaf (J.over S) (autPresheaf s ⋙ forget GrpCat.{v'}) :=
  (Presheaf.isSheaf_of_iso_iff (NatIso.ofComponents (F := isoPresheaf s s)
    (G := autPresheaf s ⋙ forget GrpCat.{v'})
    (fun T => Equiv.toIso (Aut.isoEquiv (X := rst s T.unop)).symm) fun _ => rfl)).1
      (isoPresheaf_isSheaf J s s)

variable (J) in
/-- The objects of `F(S)` which are locally isomorphic to `s`. -/
def locallyIso (s : F.obj ⟨op S⟩) : ObjectProperty (F.obj ⟨op S⟩) := fun x =>
  ∃ R ∈ J S, ∀ V : Over S, R V.hom → Nonempty (rst s V ≅ rst x V)

/-- A section of `Aut(s)`, as an isomorphism. -/
def autIso {s : F.obj ⟨op S⟩} {U : Over S} (g : (autPresheaf s).obj (op U)) : rst s U ≅ rst s U :=
  Aut.asIso (X := rst s U) g

/-- An isomorphism, as a section of `Aut(s)`. -/
def isoAut {s : F.obj ⟨op S⟩} {U : Over S} (g : rst s U ≅ rst s U) : (autPresheaf s).obj (op U) :=
  Aut.of (X := rst s U) g

lemma isoAut_autIso {s : F.obj ⟨op S⟩} {U : Over S} (g : (autPresheaf s).obj (op U)) :
    isoAut (autIso g) = g := rfl

lemma autIso_isoAut {s : F.obj ⟨op S⟩} {U : Over S} (g : rst s U ≅ rst s U) :
    autIso (isoAut g) = g := rfl

lemma autIso_mul {s : F.obj ⟨op S⟩} {U : Over S} (g h : (autPresheaf s).obj (op U)) :
    autIso (g * h) = autIso h ≪≫ autIso g := rfl

lemma autIso_map {s : F.obj ⟨op S⟩} {U V : Over S} (m : V ⟶ U) (g : (autPresheaf s).obj (op U)) :
    autIso ((autPresheaf s).map m.op g) = resI m (autIso g) := rfl

variable [F.IsPrestack J] (s : F.obj ⟨op S⟩)

/-- The torsor `Isom(s, x)` under `Aut(s)`, for an object `x` which is locally isomorphic to `s`:
an automorphism `g` sends `φ` to `φ ∘ g⁻¹`. -/
def isomTors (x : F.obj ⟨op S⟩) (hx : locallyIso J s x) : Tors J (autPresheaf s) where
  sheaf := isoSheaf J s x
  smul U g (φ : rst s U ≅ rst x U) := (autIso g).symm ≪≫ φ
  one_smul U φ := Iso.ext (Category.id_comp _)
  mul_smul U g h φ := by
    rw [autIso_mul]
    exact Iso.ext (Category.assoc _ _ _)
  res m g φ := resI_trans m _ _
  existsUnique U (φ : rst s U ≅ rst x U) (ψ : rst s U ≅ rst x U) := by
    refine ⟨isoAut (φ ≪≫ ψ.symm), ?_, fun g (hg : (autIso g).symm ≪≫ φ = ψ) => ?_⟩
    · change (autIso (isoAut (φ ≪≫ ψ.symm))).symm ≪≫ φ = ψ
      rw [autIso_isoAut]
      ext
      simp
    · rw [← hg, ← isoAut_autIso g]
      congr 1
      ext
      simp [autIso_isoAut]
  nonempty := hx

/-- The sections of `Isom(s, x)`, as isomorphisms. -/
def secIso {s x : F.obj ⟨op S⟩} {hx : locallyIso J s x} {U : Over S}
    (φ : (isomTors s x hx).sheaf.obj.obj (op U)) : rst s U ≅ rst x U := φ

/-- An isomorphism, as a section of `Isom(s, x)`. -/
def isoSec {s x : F.obj ⟨op S⟩} (hx : locallyIso J s x) {U : Over S} (φ : rst s U ≅ rst x U) :
    (isomTors s x hx).sheaf.obj.obj (op U) := φ

/-- The functor `x ↦ Isom(s, x)`, on the category of the objects locally isomorphic to `s`, with
their isomorphisms. -/
def isomFunctor : Core (locallyIso J s).FullSubcategory ⥤ Tors J (autPresheaf s) where
  obj x := isomTors s x.of.obj x.of.property
  map {x y} e := Tors.homMk (P := isomTors s x.of.obj x.of.property)
    (Q := isomTors s y.of.obj y.of.property)
    (fun U φ => isoSec y.of.property
      (secIso φ ≪≫ globI (y := y.of.obj) ((locallyIso J s).ι.mapIso e.iso) U))
    (fun {U V} m φ => (resI_trans m _ _).trans (congrArg (_ ≪≫ ·) (resI_globI _ m)))
    (fun U g φ => Iso.ext (Category.assoc _ _ _))
  map_id x := Tors.hom_ext' fun U φ => Iso.ext <| by
    change (secIso φ).hom ≫ (F.map _).toFunctor.map (𝟙 x.of.obj) = (secIso φ).hom
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  map_comp {x y z} e e' := Tors.hom_ext' fun U φ => Iso.ext <| by
    change (secIso φ).hom ≫ (F.map _).toFunctor.map (e.iso.hom.hom ≫ e'.iso.hom.hom) =
      ((secIso φ).hom ≫ (F.map _).toFunctor.map e.iso.hom.hom) ≫
        (F.map _).toFunctor.map e'.iso.hom.hom
    rw [CategoryTheory.Functor.map_comp, Category.assoc]

instance isomFunctor_faithful : (isomFunctor (J := J) s).Faithful where
  map_injective {x y e e'} h := by
    obtain ⟨R, hR, hx⟩ := x.of.property
    have h1 : e.iso.hom.hom = e'.iso.hom.hom := glob_injective J hR fun V hV => by
      obtain ⟨φ⟩ := hx V hV
      have h2 := congrArg (fun k : (isomFunctor (J := J) s).obj x ⟶ (isomFunctor s).obj y =>
        (secIso (k.hom.hom.app (op V) (isoSec x.of.property φ))).hom) h
      exact (cancel_epi φ.hom).1 h2
    refine CoreHom.ext (Iso.ext (ObjectProperty.hom_ext _ h1))

instance isomFunctor_full : (isomFunctor (J := J) s).Full where
  map_surjective {x y} Θ := by
    obtain ⟨R, hR, hx⟩ := x.of.property
    let θ : ∀ V : Over S, (rst s V ≅ rst x.of.obj V) → (rst s V ≅ rst y.of.obj V) := fun V φ =>
      secIso (Θ.hom.hom.app (op V) (isoSec x.of.property φ))
    have hθ : ∀ {U V : Over S} (m : V ⟶ U) φ, resI m (θ U φ) = θ V (resI m φ) := fun {U V} m φ =>
      (NatTrans.naturality_apply Θ.hom.hom m.op (isoSec x.of.property φ)).symm
    have hind : ∀ (V : Over S) (φ ψ : rst s V ≅ rst x.of.obj V),
        φ.symm ≪≫ θ V φ = ψ.symm ≪≫ θ V ψ := fun V φ ψ => by
      let g : rst s V ≅ rst s V := φ ≪≫ ψ.symm
      have h1 : g.symm ≪≫ φ = ψ := by ext; simp [g]
      have h2 : θ V (g.symm ≪≫ φ) = g.symm ≪≫ θ V φ :=
        Θ.equivariant V (isoAut g) (isoSec x.of.property φ)
      rw [← h1, h2]
      ext
      simp
    obtain ⟨e, he⟩ := exists_glob J hR (x := x.of.obj) (y := y.of.obj)
      (fun V h => (hx V h).some.symm ≪≫ θ V (hx V h).some) fun V V' n h h' => by
        rw [resI_trans, hθ, resI_symm]
        exact hind V' _ _
    refine ⟨CoreHom.mk ((locallyIso J s).isoMk e), ?_⟩
    refine Tors.hom_ext' fun U (φ : rst s U ≅ rst x.of.obj U) => ?_
    refine ext_sieve hR (isoSheaf J s y.of.obj) fun V m hV => ?_
    change resI m (φ ≪≫ globI e U) = resI m (θ U φ)
    rw [hθ, resI_trans, resI_globI]
    have h3 : globI e V = (resI m φ).symm ≪≫ θ V (resI m φ) :=
      (Iso.ext (he V hV)).trans (hind V _ _)
    rw [h3]
    ext
    simp

end Equivalence

section EssSurj

variable {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}} {S : C} {s : F.obj ⟨op S⟩}
  (P : Tors J (autPresheaf s)) {R : Sieve S}
  (p : ∀ V : Over S, R V.hom → P.sheaf.obj.obj (op V))

/-- The restriction of the chosen section `p i` along `a`. -/
def secAt {Y : C} (q : Y ⟶ S) (i : Arr R) (a : Y ⟶ i.obj.left) (ha : a ≫ i.obj.hom = q) :
    P.sheaf.obj.obj (op (Over.mk q)) :=
  P.sheaf.obj.map (Over.homMk a ha : Over.mk q ⟶ i.obj).op (p i.obj i.property)

/-- The section of `Aut(s)` which sends a point of a torsor to another one. -/
noncomputable def trans {U : Over S} (x y : P.sheaf.obj.obj (op U)) : (autPresheaf s).obj (op U) :=
  (P.existsUnique U x y).choose

lemma trans_smul {U : Over S} (x y : P.sheaf.obj.obj (op U)) : P.smul U (trans P x y) x = y :=
  (P.existsUnique U x y).choose_spec.1

lemma eq_trans {U : Over S} {x y : P.sheaf.obj.obj (op U)} {g : (autPresheaf s).obj (op U)}
    (h : P.smul U g x = y) : g = trans P x y := (P.existsUnique U x y).choose_spec.2 g h

lemma trans_self {U : Over S} (x : P.sheaf.obj.obj (op U)) : trans P x x = 1 :=
  (eq_trans P (P.one_smul U x)).symm

lemma trans_mul {U : Over S} (x y z : P.sheaf.obj.obj (op U)) :
    trans P y z * trans P x y = trans P x z :=
  eq_trans P (by rw [P.mul_smul, trans_smul, trans_smul])

lemma map_trans {U V : Over S} (m : V ⟶ U) (x y : P.sheaf.obj.obj (op U)) :
    (autPresheaf s).map m.op (trans P x y) =
      trans P (P.sheaf.obj.map m.op x) (P.sheaf.obj.map m.op y) :=
  eq_trans P (by rw [← P.res, trans_smul])

/-- The descent datum obtained from the restrictions of `s` by twisting the comparison isomorphisms
with the transition sections of the torsor `P`. -/
noncomputable def twistedDatum : F.DescentData (fun i : Arr R => i.obj.hom) where
  obj i := rst s i.obj
  hom _ q i j a b ha hb :=
    (F.mapComp' i.obj.hom.op.toLoc a.op.toLoc q.op.toLoc (by grind)).inv.toNatTrans.app s ≫
      (autIso (trans P (secAt P p q i a ha) (secAt P p q j b hb))).hom ≫
        (F.mapComp' j.obj.hom.op.toLoc b.op.toLoc q.op.toLoc (by grind)).hom.toNatTrans.app s
  pullHom_hom Y' Y g q q' hq i j a b ha hb ga gb hga hgb := by
    have h1 : ∀ (i : Arr R) (a : Y ⟶ i.obj.left) (ha : a ≫ i.obj.hom = q) (ga : Y' ⟶ i.obj.left)
        (hga : g ≫ a = ga), P.sheaf.obj.map (Over.homMk g hq : Over.mk q' ⟶ Over.mk q).op
          (secAt P p q i a ha) = secAt P p q' i ga (by rw [← hga, Category.assoc, ha, hq]) :=
      fun i a ha ga hga => by
        subst hga
        exact map_map _ _ _ _
    have h2 := congrArg (fun k => (autIso k).hom) (map_trans P
      (Over.homMk g hq : Over.mk q' ⟶ Over.mk q) (secAt P p q i a ha) (secAt P p q j b hb))
    rw [h1 i a ha ga hga, h1 j b hb gb hgb] at h2
    have h3 : ∀ t : rst s (Over.mk q) ≅ rst s (Over.mk q),
        (resI (Over.homMk g hq : Over.mk q' ⟶ Over.mk q) t).hom =
          (F.mapComp' q.op.toLoc g.op.toLoc q'.op.toLoc (by grind)).hom.toNatTrans.app s ≫
            (F.map g.op.toLoc).toFunctor.map t.hom ≫
              (F.mapComp' q.op.toLoc g.op.toLoc q'.op.toLoc (by grind)).inv.toNatTrans.app s :=
      fun _ => rfl
    rw [← h2, autIso_map, h3]
    simp only [pullHom, Functor.map_comp, Category.assoc,
      F.mapComp'₀₁₃_inv_app i.obj.hom.op.toLoc a.op.toLoc g.op.toLoc q.op.toLoc
        ga.op.toLoc q'.op.toLoc (by grind) (by grind) (by grind),
      F.mapComp'₀₂₃_inv_comp_mapComp'₀₁₃_hom_app j.obj.hom.op.toLoc b.op.toLoc g.op.toLoc
        q.op.toLoc gb.op.toLoc q'.op.toLoc (by grind) (by grind) (by grind)]
    simp
  hom_self Y q i a ha := by
    rw [trans_self]
    change _ ≫ 𝟙 _ ≫ _ = _
    rw [Category.id_comp]
    simp
  hom_comp Y q i j k a b c ha hb hc := by
    rw [← trans_mul P (secAt P p q i a ha) (secAt P p q j b hb) (secAt P p q k c hc), autIso_mul]
    simp

private lemma toNatTrans_hom_inv {A B : Cat.{v', u'}} {G H : A ⟶ B} (α : G ≅ H) (y : A) :
    α.hom.toNatTrans.app y ≫ α.inv.toNatTrans.app y = 𝟙 _ := by simp

private lemma cancel_twist {K : Type*} [Category* K] {x₁ x₂ x₃ s₁ s₂ s₃ : K} (a : x₁ ⟶ x₂)
    (φ : x₂ ⟶ s₂) (b : s₂ ⟶ s₁) (b' : s₁ ⟶ s₂) (t : s₂ ⟶ s₂) (c : s₂ ⟶ s₃) (d : x₂ ⟶ x₃)
    (d' : x₃ ⟶ x₂) (ψ : x₂ ⟶ s₂) {a' : x₂ ⟶ x₁} {c' : s₃ ⟶ s₂} (ha : a' ≫ a = 𝟙 _)
    (hc : c ≫ c' = 𝟙 _) (hb : b ≫ b' = 𝟙 _) (hd : d ≫ d' = 𝟙 _)
    (h : (a ≫ φ ≫ b) ≫ b' ≫ t ≫ c = (a ≫ d) ≫ d' ≫ ψ ≫ c) : φ ≫ t = ψ := by
  have h1 := congrArg (fun k => a' ≫ k ≫ c') h
  simpa [reassoc_of% hb, reassoc_of% hd, reassoc_of% ha, hc] using h1

/-- A solution of the twisted descent datum: an object `x` with isomorphisms `E V` between its
restrictions and those of `s`, which differ by the transition sections of the torsor. -/
lemma exists_twist [F.IsStack J] (hR : R ∈ J S) : ∃ (x : F.obj ⟨op S⟩)
    (E : ∀ V : Over S, R V.hom → (rst x V ≅ rst s V)),
    ∀ (V V' : Over S) (n : V' ⟶ V) (h : R V.hom) (h' : R V'.hom),
      resI n (E V h) ≪≫ autIso (trans P (P.sheaf.obj.map n.op (p V h)) (p V' h')) = E V' h' := by
  have h1 : (F.toDescentData (fun i : Arr R => i.obj.hom)).EssSurj :=
    IsStack.essSurj_of_sieve F R hR
  let x := (F.toDescentData (fun i : Arr R => i.obj.hom)).objPreimage (twistedDatum P p)
  let e : (F.toDescentData (fun i : Arr R => i.obj.hom)).obj x ≅ twistedDatum P p :=
    (F.toDescentData _).objObjPreimageIso _
  let E : ∀ V : Over S, R V.hom → (rst x V ≅ rst s V) := fun V h =>
    { hom := e.hom.hom ⟨V, h⟩
      inv := e.inv.hom ⟨V, h⟩
      hom_inv_id := congrArg (fun k => k.hom ⟨V, h⟩) e.hom_inv_id
      inv_hom_id := congrArg (fun k => k.hom ⟨V, h⟩) e.inv_hom_id }
  refine ⟨x, E, fun V V' n h h' => Iso.ext ?_⟩
  let i : Arr R := ⟨V, h⟩
  let j : Arr R := ⟨V', h'⟩
  have ha : n.left ≫ i.obj.hom = V'.hom := Over.w n
  have hb : 𝟙 _ ≫ j.obj.hom = V'.hom := Category.id_comp _
  have h2 := (congrArg (· ≫ _) (map_eq_pullHom (e.hom.hom i) n.left V'.hom V'.hom ha ha)).symm.trans
    ((e.hom.comm V'.hom (i₁ := i) (i₂ := j) n.left (𝟙 _) ha hb).trans
      (congrArg (_ ≫ ·) (map_eq_pullHom (e.hom.hom j) (𝟙 _) V'.hom V'.hom hb hb)))
  have h3 : secAt P p V'.hom i n.left ha = P.sheaf.obj.map n.op (p V h) := rfl
  have h4 : secAt P p V'.hom j (𝟙 _) hb = p V' h' := map_one _ _
  have h5 : pullHom (e.hom.hom j) (𝟙 _) V'.hom V'.hom hb hb = (E V' h').hom := pullHom_id _
  have h6 : (twistedDatum P p).hom V'.hom (i₁ := i) (i₂ := j) n.left (𝟙 _) ha hb =
    (F.mapComp' i.obj.hom.op.toLoc n.left.op.toLoc V'.hom.op.toLoc
      (by grind)).inv.toNatTrans.app s ≫
      (autIso (trans P (secAt P p V'.hom i n.left ha) (secAt P p V'.hom j (𝟙 _) hb))).hom ≫
        (F.mapComp' j.obj.hom.op.toLoc (𝟙 V'.left).op.toLoc V'.hom.op.toLoc
          (by grind)).hom.toNatTrans.app s := rfl
  rw [h6, h3, h4, h5] at h2
  exact cancel_twist _ _ _ _ _ _ _ _ _ (toNatTrans_hom_inv _ _) (toNatTrans_hom_inv _ _)
    (toNatTrans_hom_inv _ _) (toNatTrans_hom_inv _ _) h2

/-- Every torsor under `Aut(s)` is of the form `Isom(s, x)`. -/
instance isomFunctor_essSurj [F.IsStack J] (s : F.obj ⟨op S⟩) :
    (isomFunctor (J := J) s).EssSurj where
  mem_essImage P := by
    obtain ⟨R, hR, hP⟩ := P.nonempty
    let p : ∀ V : Over S, R V.hom → P.sheaf.obj.obj (op V) := fun V h => (hP V h).some
    obtain ⟨x, E, hE⟩ := exists_twist P p hR
    have hx : locallyIso J s x := ⟨R, hR, fun V h => ⟨(E V h).symm⟩⟩
    let φ : ∀ V : Over S, R V.hom → P.sheaf.obj.obj (op V) → (rst s V ≅ rst x V) := fun V h y =>
      (autIso (trans P (p V h) y)).symm ≪≫ (E V h).symm
    have hφ : ∀ (V V' : Over S) (n : V' ⟶ V) (h : R V.hom) (h' : R V'.hom) (y),
        resI n (φ V h y) = φ V' h' (P.sheaf.obj.map n.op y) := fun V V' n h h' y => by
      have h1 : resI n (φ V h y) = (autIso (trans P (P.sheaf.obj.map n.op (p V h))
          (P.sheaf.obj.map n.op y))).symm ≪≫ (resI n (E V h)).symm := by
        rw [← map_trans, autIso_map]
        exact resI_trans n _ _
      have h2 : φ V' h' (P.sheaf.obj.map n.op y) =
          (autIso (trans P (p V' h') (P.sheaf.obj.map n.op y))).symm ≪≫ (E V' h').symm := rfl
      rw [h1, h2, ← hE V V' n h h', ← trans_mul P (P.sheaf.obj.map n.op (p V h)) (p V' h')
        (P.sheaf.obj.map n.op y), autIso_mul]
      ext
      simp
    have H : ∀ (U : Over S) (y : P.sheaf.obj.obj (op U)), ∃ z : rst s U ≅ rst x U,
        ∀ (V : Over S) (m : V ⟶ U) (h : R V.hom), resI m z = φ V h (P.sheaf.obj.map m.op y) :=
      fun U y => glue_sieve hR (isoSheaf J s x) (U := U)
        (fun V m h => φ V h (P.sheaf.obj.map m.op y)) fun V V' m n h h' =>
          (hφ V V' n h h' _).trans (congrArg (φ V' h') (map_map _ _ _ _))
    choose Φ hΦ using H
    let a : P ⟶ isomTors s x hx := Tors.homMk (fun U y => isoSec hx (Φ U y))
      (fun {U V} m y => ext_sieve hR (isoSheaf J s x) fun W n hW => by
        refine ((resI_resI m n (Φ U y)).trans (hΦ U y W (n ≫ m) hW)).trans ?_
        refine Eq.trans ?_ (hΦ V (P.sheaf.obj.map m.op y) W n hW).symm
        exact congrArg (φ W hW) (map_map _ _ _ _).symm)
      (fun U g y => ext_sieve hR (isoSheaf J s x) fun W n hW => by
        have h1 : ∀ (g : (autPresheaf s).obj (op W)) (y : P.sheaf.obj.obj (op W)),
            φ W hW (P.smul W g y) = (autIso g).symm ≪≫ φ W hW y := fun g y => by
          have h2 : trans P (p W hW) (P.smul W g y) = g * trans P (p W hW) y :=
            (eq_trans P (by rw [P.mul_smul, trans_smul])).symm
          change (autIso (trans P (p W hW) (P.smul W g y))).symm ≪≫ _ = _
          rw [h2, autIso_mul]
          exact Iso.ext (Category.assoc _ _ _)
        refine (hΦ U _ W n hW).trans ?_
        rw [P.res, h1, ← hΦ U y W n hW, autIso_map]
        exact (resI_trans n (autIso g).symm (Φ U y)).symm)
    have := Tors.isIso a
    exact ⟨Core.mk ⟨x, hx⟩, ⟨(asIso a).symm⟩⟩

/-- ORG14LNb5gE-13187 (3:39:47) [prop] Let `F` be a stack on a site `(C, J)` and `s` an object of
`F(S)`. The category of the objects of `F(S)` which are locally isomorphic to `s`, with their
isomorphisms, is equivalent to the category of the torsors under the sheaf of groups `Aut(s)` on
`C/S`, by `x ↦ Isom(s, x)`. -/
@[buffalo "ORG14LNb5gE-13187"]
noncomputable def locallyIsoEquivTorsors (J : GrothendieckTopology C) [F.IsStack J]
    (s : F.obj ⟨op S⟩) : Core (locallyIso J s).FullSubcategory ≌ Tors J (autPresheaf s) :=
  have : (isomFunctor (J := J) s).IsEquivalence := { }
  (isomFunctor (J := J) s).asEquivalence

end EssSurj

end Buffalo.Topos.Stack
