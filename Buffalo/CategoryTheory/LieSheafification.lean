/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.LieRingCentralSeries
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Sheafification
import Grothendieck.Attr

/-!
# The sheaf of Lie rings associated with a presheaf of Lie rings

Let `P` be a presheaf of Lie rings on a site and `Q` the associated sheaf of the underlying presheaf
of abelian groups. The bracket of `P` extends in a unique way to `Q`, and we obtain a left adjoint
to the inclusion of the sheaves of Lie rings into the presheaves of Lie rings.

## Main definitions

* `toAb`: the underlying abelian group of a Lie ring;
* `LieSh J`: the category of the sheaves of Lie rings;
* `lieSheafify`: the associated sheaf, as a functor.

## Main results

* `existsUnique_bracket`: the bracket on the associated sheaf;
* `lieAdjunction`: the adjunction.

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 9:19:11
-/

@[expose] public section

universe w v u

open CategoryTheory Opposite

namespace Buffalo.Topos.LieSeries

/-- The homomorphism of Lie rings underlying an arrow. -/
abbrev LieRng.ap {L L' : LieRng.{w}} (f : L ⟶ L') : L.carrier →ₗ⁅ℤ⁆ L'.carrier := f

lemma LieRng.hom_ext {L L' : LieRng.{w}} {f g : L ⟶ L'} (h : ∀ x, LieRng.ap f x = LieRng.ap g x) :
    f = g := LieHom.ext h

/-- The underlying abelian group of a Lie ring. -/
def toAb : LieRng.{w} ⥤ AddCommGrpCat.{w} where
  obj L := .of L.carrier
  map f := AddCommGrpCat.ofHom (LieRng.ap f).toLinearMap.toAddMonoidHom

variable {C : Type u} [Category.{v} C]

section Bracket

variable (J : GrothendieckTopology C) {P : Cᵒᵖ ⥤ LieRng.{w}} {Q : Cᵒᵖ ⥤ AddCommGrpCat.{w}}

/-- The restriction in a presheaf of Lie rings. -/
abbrev rP (P : Cᵒᵖ ⥤ LieRng.{w}) {U V : C} (f : V ⟶ U) :
    (P.obj (op U)).carrier →ₗ⁅ℤ⁆ (P.obj (op V)).carrier := LieRng.ap (P.map f.op)

/-- The restriction in a presheaf of abelian groups. -/
abbrev rQ (Q : Cᵒᵖ ⥤ AddCommGrpCat.{w}) {U V : C} (f : V ⟶ U) :
    Q.obj (op U) →+ Q.obj (op V) := (Q.map f.op).hom

lemma rQ_comp {U V W : C} (f : V ⟶ U) (g : W ⟶ V) (s : Q.obj (op U)) :
    rQ Q g (rQ Q f s) = rQ Q (g ≫ f) s := by
  rw [rQ, rQ, rQ, op_comp, Q.map_comp]
  rfl

lemma rQ_id {U : C} (s : Q.obj (op U)) : rQ Q (𝟙 U) s = s := by
  rw [rQ, op_id, Q.map_id]
  rfl

variable (η : P ⋙ toAb ⟶ Q)

/-- The homomorphism on the sections over `U`. -/
abbrev ι (U : C) : (P.obj (op U)).carrier →+ Q.obj (op U) := (η.app (op U)).hom

lemma ι_res {U V : C} (f : V ⟶ U) (x : (P.obj (op U)).carrier) :
    ι η V (rP P f x) = rQ Q f (ι η U x) := NatTrans.naturality_apply η f.op x

/-- The morphism `η` makes of `Q` the associated sheaf of `P`. -/
structure IsAssociated : Prop where
  sheaf : Presieve.IsSheaf J (Q ⋙ CategoryTheory.forget _)
  inj {U : C} (x y : (P.obj (op U)).carrier) (h : ι η U x = ι η U y) :
    ∃ R ∈ J U, ∀ (V : C) (f : V ⟶ U), R f → rP P f x = rP P f y
  surj {U : C} (s : Q.obj (op U)) :
    ∃ R ∈ J U, ∀ (V : C) (f : V ⟶ U), R f → ∃ x, ι η V x = rQ Q f s

/-- The homomorphism on the sections over `U` of a morphism from `Q` to a presheaf of Lie rings. -/
abbrev apQ {M : Cᵒᵖ ⥤ LieRng.{w}} (ψ : Q ⟶ M ⋙ toAb) (U : C) :
    Q.obj (op U) →+ (M.obj (op U)).carrier := (ψ.app (op U)).hom

variable {J η}

lemma sheaf_ext (hQ : Presieve.IsSheaf J (Q ⋙ CategoryTheory.forget _)) {U : C} {R : Sieve U}
    (hR : R ∈ J U) {s t : Q.obj (op U)}
    (h : ∀ (V : C) (f : V ⟶ U), R f → rQ Q f s = rQ Q f t) : s = t :=
  (hQ R hR).isSeparatedFor.ext h

lemma sheaf_glue (hQ : Presieve.IsSheaf J (Q ⋙ CategoryTheory.forget _)) {U : C} {R : Sieve U}
    (hR : R ∈ J U) (s : ∀ (V : C) (f : V ⟶ U), R f → Q.obj (op V))
    (hs : ∀ (V W : C) (f : V ⟶ U) (g : W ⟶ V) (hf : R f),
      rQ Q g (s V f hf) = s W (g ≫ f) (R.downward_closed hf g)) :
    ∃ t : Q.obj (op U), ∀ (V : C) (f : V ⟶ U) (hf : R f), rQ Q f t = s V f hf := by
  obtain ⟨t, ht, -⟩ := hQ R hR (fun V f hf => s V f hf)
    ((Presieve.compatible_iff_sieveCompatible _).2 fun V W f g hf => (hs V W f g hf).symm)
  exact ⟨t, ht⟩

namespace IsAssociated

variable (h : IsAssociated J η)

include h in
lemma ι_bracket_congr {U : C} {x x' y y' : (P.obj (op U)).carrier} (hx : ι η U x = ι η U x')
    (hy : ι η U y = ι η U y') : ι η U ⁅x, y⁆ = ι η U ⁅x', y'⁆ := by
  obtain ⟨R, hR, h₁⟩ := h.inj x x' hx
  obtain ⟨R', hR', h₂⟩ := h.inj y y' hy
  refine sheaf_ext h.sheaf (J.intersection_covering hR hR') fun V f hf => ?_
  rw [← ι_res, ← ι_res, LieHom.map_lie, LieHom.map_lie, h₁ V f hf.1, h₂ V f hf.2]

include h in
/-- The bracket of two sections of the associated sheaf: it is the only section which is
given by the bracket of `P` where the two sections come from `P`. -/
theorem existsUnique_bracket {U : C} (s t : Q.obj (op U)) :
    ∃! b : Q.obj (op U), ∀ (V : C) (f : V ⟶ U) (x y : (P.obj (op V)).carrier),
      ι η V x = rQ Q f s → ι η V y = rQ Q f t → rQ Q f b = ι η V ⁅x, y⁆ := by
  obtain ⟨R, hR, h₁⟩ := h.surj s
  obtain ⟨R', hR', h₂⟩ := h.surj t
  choose x hx using h₁
  choose y hy using h₂
  have hRR := J.intersection_covering hR hR'
  obtain ⟨b, hb⟩ := sheaf_glue h.sheaf hRR
    (fun V f hf => ι η V ⁅x V f hf.1, y V f hf.2⁆) fun V W f g hf => by
      rw [← ι_res, LieHom.map_lie]
      refine h.ι_bracket_congr ?_ ?_
      · rw [ι_res, hx, hx, rQ_comp]
      · rw [ι_res, hy, hy, rQ_comp]
  refine ⟨b, fun V f x' y' hx' hy' => ?_, fun b' hb' => ?_⟩
  · refine sheaf_ext h.sheaf (J.pullback_stable f hRR) fun W g hg => ?_
    rw [rQ_comp, hb W (g ≫ f) hg, ← ι_res, LieHom.map_lie]
    refine h.ι_bracket_congr ?_ ?_
    · rw [ι_res, hx, hx', rQ_comp]
    · rw [ι_res, hy, hy', rQ_comp]
  · refine sheaf_ext h.sheaf hRR fun V f hf => ?_
    rw [hb V f hf, hb' V f _ _ (hx V f hf.1) (hy V f hf.2)]

/-- The bracket on the associated sheaf. -/
noncomputable def br {U : C} (s t : Q.obj (op U)) : Q.obj (op U) :=
  (h.existsUnique_bracket s t).choose

lemma br_ι {U : C} (x y : (P.obj (op U)).carrier) : h.br (ι η U x) (ι η U y) = ι η U ⁅x, y⁆ := by
  have h₁ := (h.existsUnique_bracket (ι η U x) (ι η U y)).choose_spec.1 U (𝟙 U) x y
    (rQ_id _).symm (rQ_id _).symm
  rwa [rQ_id] at h₁

lemma res_br {U V : C} (f : V ⟶ U) (s t : Q.obj (op U)) :
    rQ Q f (h.br s t) = h.br (rQ Q f s) (rQ Q f t) := by
  refine (h.existsUnique_bracket _ _).unique (fun W g x y hx hy => ?_)
    (h.existsUnique_bracket _ _).choose_spec.1
  rw [rQ_comp] at hx hy ⊢
  exact (h.existsUnique_bracket s t).choose_spec.1 W (g ≫ f) x y hx hy

include h in
/-- To prove an equality between sections defined from three sections `s`, `t`, `r`, we can suppose
that these come from `P`. -/
lemma local_eq {U : C} (s t r a b : Q.obj (op U))
    (H : ∀ (V : C) (f : V ⟶ U) (x y z : (P.obj (op V)).carrier), ι η V x = rQ Q f s →
      ι η V y = rQ Q f t → ι η V z = rQ Q f r → rQ Q f a = rQ Q f b) : a = b := by
  obtain ⟨R, hR, h₁⟩ := h.surj s
  obtain ⟨R', hR', h₂⟩ := h.surj t
  obtain ⟨R'', hR'', h₃⟩ := h.surj r
  refine sheaf_ext h.sheaf (J.intersection_covering hR (J.intersection_covering hR' hR''))
    fun V f hf => ?_
  obtain ⟨x, hx⟩ := h₁ V f hf.1
  obtain ⟨y, hy⟩ := h₂ V f hf.2.1
  obtain ⟨z, hz⟩ := h₃ V f hf.2.2
  exact H V f x y z hx hy hz

/-- The structure of Lie ring on the sections of the associated sheaf. -/
@[instance_reducible]
noncomputable def lieRing (U : C) : LieRing (Q.obj (op U)) where
  bracket s t := h.br s t
  add_lie s t r := h.local_eq s t r _ _ fun V f x y z hx hy hz => by
    rw [map_add, res_br, res_br, res_br, map_add, ← hx, ← hy, ← hz, ← map_add, br_ι, br_ι, br_ι,
      ← map_add, add_lie]
  lie_add s t r := h.local_eq s t r _ _ fun V f x y z hx hy hz => by
    rw [map_add, res_br, res_br, res_br, map_add, ← hx, ← hy, ← hz, ← map_add, br_ι, br_ι, br_ι,
      ← map_add, lie_add]
  lie_self s := h.local_eq s s s _ _ fun V f x y z hx hy hz => by
    rw [res_br, ← hx, br_ι, lie_self, map_zero, map_zero]
  leibniz_lie s t r := h.local_eq s t r _ _ fun V f x y z hx hy hz => by
    rw [map_add, res_br, res_br, res_br, res_br, res_br, res_br, ← hx, ← hy, ← hz, br_ι, br_ι,
      br_ι, br_ι, br_ι, br_ι, ← map_add, leibniz_lie]

/-- The Lie ring of the sections over `U` of the associated sheaf. -/
noncomputable def lieObj (U : Cᵒᵖ) : LieRng.{w} := @LieRng.mk (Q.obj U) (h.lieRing U.unop)

/-- The restriction, as a homomorphism of Lie rings. -/
noncomputable def lieRes {U V : Cᵒᵖ} (f : U ⟶ V) : h.lieObj U ⟶ h.lieObj V :=
  ({ (Q.map f).hom.toIntLinearMap with
    map_lie' := fun {s t} => h.res_br f.unop s t } :
      (h.lieObj U).carrier →ₗ⁅ℤ⁆ (h.lieObj V).carrier)

/-- The associated sheaf as a presheaf of Lie rings. -/
noncomputable def lie : Cᵒᵖ ⥤ LieRng.{w} where
  obj U := h.lieObj U
  map f := h.lieRes f
  map_id U := LieRng.hom_ext fun s => rQ_id (Q := Q) (U := U.unop) s
  map_comp f g := LieRng.hom_ext fun s => (rQ_comp (Q := Q) f.unop g.unop s).symm

/-- The morphism from `P` to the associated sheaf. -/
noncomputable def unit : P ⟶ h.lie where
  app U := ({ (ι η U.unop).toIntLinearMap with
    map_lie' := fun {x y} => (h.br_ι (U := U.unop) x y).symm } :
      (P.obj U).carrier →ₗ⁅ℤ⁆ (h.lieObj U).carrier)
  naturality _ _ f := LieRng.hom_ext fun x => ι_res η f.unop x

/-- A morphism of presheaves of abelian groups between presheaves of Lie rings is a morphism of
Lie rings on `Q` as soon as its restriction to `P` is one. -/
lemma map_br {M : Cᵒᵖ ⥤ LieRng.{w}} (hM : Presieve.IsSheaf J ((M ⋙ toAb) ⋙ CategoryTheory.forget _))
    (φ : P ⟶ M) (ψ : Q ⟶ M ⋙ toAb) (hψ : η ≫ ψ = Functor.whiskerRight φ toAb) {U : C}
    (s t : Q.obj (op U)) :
    apQ ψ U (h.br s t) = ⁅apQ ψ U s, apQ ψ U t⁆ := by
  have hφ (V : C) (x : (P.obj (op V)).carrier) :
      apQ ψ V (ι η V x) = LieRng.ap (φ.app (op V)) x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hψ (op V)) x
  obtain ⟨R, hR, h₁⟩ := h.surj s
  obtain ⟨R', hR', h₂⟩ := h.surj t
  refine sheaf_ext (Q := M ⋙ toAb) hM (J.intersection_covering hR hR') fun V f hf => ?_
  obtain ⟨x, hx⟩ := h₁ V f hf.1
  obtain ⟨y, hy⟩ := h₂ V f hf.2
  have nat (r : Q.obj (op U)) : rP M f (apQ ψ U r) = apQ ψ V (rQ Q f r) :=
    (NatTrans.naturality_apply ψ f.op r).symm
  change rP M f (apQ ψ U (h.br s t)) = rP M f ⁅apQ ψ U s, apQ ψ U t⁆
  rw [LieHom.map_lie, nat, nat, nat, res_br, ← hx, ← hy, br_ι, hφ, hφ, hφ]
  exact LieHom.map_lie _ _ _

/-- The universal property: the morphisms to a sheaf of Lie rings factor through the associated
sheaf in exactly one way. -/
theorem existsUnique_lift (hu : ∀ (M : Cᵒᵖ ⥤ AddCommGrpCat.{w}),
      Presieve.IsSheaf J (M ⋙ CategoryTheory.forget _) → ∀ φ : P ⋙ toAb ⟶ M, ∃ ψ, η ≫ ψ = φ)
    {M : Cᵒᵖ ⥤ LieRng.{w}} (hM : Presieve.IsSheaf J ((M ⋙ toAb) ⋙ CategoryTheory.forget _))
    (φ : P ⟶ M) : ∃! ψ : h.lie ⟶ M, h.unit ≫ ψ = φ := by
  obtain ⟨ψ, hψ⟩ := hu _ hM (Functor.whiskerRight φ toAb)
  refine ⟨{ app := fun U => ?_, naturality := fun U V f => ?_ }, ?_, fun ψ' hψ' => ?_⟩
  · exact ({ (apQ ψ U.unop).toIntLinearMap with
      map_lie' := fun {s t} => h.map_br hM φ ψ hψ (U := U.unop) s t } :
        (h.lieObj U).carrier →ₗ⁅ℤ⁆ (M.obj U).carrier)
  · exact LieRng.hom_ext fun s => NatTrans.naturality_apply ψ f s
  · refine NatTrans.ext (funext fun U => LieRng.hom_ext fun x => ?_)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hψ U) x
  · refine NatTrans.ext (funext fun U => LieRng.hom_ext fun s => ?_)
    obtain ⟨R, hR, h₁⟩ := h.surj (U := U.unop) s
    refine sheaf_ext (Q := M ⋙ toAb) hM hR fun V f hf => ?_
    obtain ⟨x, hx⟩ := h₁ V f hf
    have n₁ : rQ (M ⋙ toAb) f (LieRng.ap (ψ'.app U) s) =
        LieRng.ap (ψ'.app (op V)) (rQ Q f s) :=
      (congrArg (fun k => LieRng.ap k s) (ψ'.naturality f.op)).symm
    have n₂ : rQ (M ⋙ toAb) f ((ψ.app U).hom s) = (ψ.app (op V)).hom (rQ Q f s) :=
      (NatTrans.naturality_apply ψ f.op s).symm
    refine n₁.trans (Eq.trans ?_ n₂.symm)
    rw [← hx]
    refine (congrArg (fun k => LieRng.ap k x) (NatTrans.congr_app hψ' (op V))).trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hψ (op V)) x).symm

end IsAssociated

end Bracket

section Adjunction

variable (J : GrothendieckTopology C)

/-- The presheaves of Lie rings which are sheaves (of sets, or of abelian groups: it is the
same). -/
def isLieSheaf : ObjectProperty (Cᵒᵖ ⥤ LieRng.{w}) := fun M =>
  Presieve.IsSheaf J ((M ⋙ toAb) ⋙ CategoryTheory.forget _)

/-- The category of the sheaves of Lie rings. -/
abbrev LieSh := (isLieSheaf.{w} J).FullSubcategory

variable {J}

lemma isSheaf_forget_iff (M : Cᵒᵖ ⥤ AddCommGrpCat.{max u v}) :
    Presheaf.IsSheaf J M ↔ Presieve.IsSheaf J (M ⋙ CategoryTheory.forget _) :=
  (Presheaf.isSheaf_iff_isSheaf_forget J M (CategoryTheory.forget _)).trans
    (isSheaf_iff_isSheaf_of_type _ _)

variable (J) in
/-- The associated sheaf of abelian groups satisfies the conditions of `IsAssociated`. -/
theorem isAssociated_toSheafify (P : Cᵒᵖ ⥤ LieRng.{max u v}) :
    IsAssociated J (toSheafify J (P ⋙ toAb)) where
  sheaf := (isSheaf_forget_iff _).1 ((presheafToSheaf J _).obj _).property
  inj {U} x y hxy := ⟨_,
    Presheaf.equalizerSieve_mem J (toSheafify J (P ⋙ toAb)) (X := op U) x y hxy,
    fun _ _ hf => by exact hf⟩
  surj {U} s := ⟨_, Presheaf.imageSieve_mem J (toSheafify J (P ⋙ toAb)) (U := op U) s,
    fun _ _ hf => hf⟩

variable (J) in
/-- The associated sheaf of a presheaf of Lie rings. -/
noncomputable def lieSheafifyObj (P : Cᵒᵖ ⥤ LieRng.{max u v}) : LieSh.{max u v} J :=
  ⟨(isAssociated_toSheafify J P).lie, (isAssociated_toSheafify J P).sheaf⟩

variable (J) in
/-- The morphism to the associated sheaf. -/
noncomputable def toLieSheafify (P : Cᵒᵖ ⥤ LieRng.{max u v}) : P ⟶ (lieSheafifyObj J P).obj :=
  (isAssociated_toSheafify J P).unit

theorem existsUnique_lift (P : Cᵒᵖ ⥤ LieRng.{max u v}) (M : LieSh.{max u v} J) (φ : P ⟶ M.obj) :
    ∃! ψ : (lieSheafifyObj J P).obj ⟶ M.obj, toLieSheafify J P ≫ ψ = φ :=
  (isAssociated_toSheafify J P).existsUnique_lift (fun N hN χ =>
    ⟨sheafifyLift J χ ((isSheaf_forget_iff N).2 hN), toSheafify_sheafifyLift J _ _⟩) M.property φ

/-- The morphisms from the associated sheaf to a sheaf of Lie rings. -/
noncomputable def lieHomEquiv (P : Cᵒᵖ ⥤ LieRng.{max u v}) (M : LieSh.{max u v} J) :
    (lieSheafifyObj J P ⟶ M) ≃ (P ⟶ M.obj) :=
  Equiv.ofBijective (fun ψ => toLieSheafify J P ≫ ψ.hom)
    ⟨fun _ b hab => ObjectProperty.hom_ext _
      ((existsUnique_lift P M (toLieSheafify J P ≫ b.hom)).unique hab rfl),
      fun φ => ⟨ObjectProperty.homMk (existsUnique_lift P M φ).choose,
        (existsUnique_lift P M φ).choose_spec.1⟩⟩

variable (J) in
/-- The associated sheaf of Lie rings, as a functor. -/
noncomputable def lieSheafify : (Cᵒᵖ ⥤ LieRng.{max u v}) ⥤ LieSh.{max u v} J :=
  Adjunction.leftAdjointOfEquiv (G := (isLieSheaf J).ι) lieHomEquiv
    fun P _ _ b a => (Category.assoc (toLieSheafify J P) a.hom b.hom).symm

variable (J) in
/-- The functor `lieSheafify` is left adjoint to the inclusion of the sheaves of Lie rings. -/
noncomputable def lieAdjunction : lieSheafify.{v, u} J ⊣ (isLieSheaf J).ι :=
  Adjunction.adjunctionOfEquivLeft (G := (isLieSheaf J).ι) lieHomEquiv _

end Adjunction

end Buffalo.Topos.LieSeries
