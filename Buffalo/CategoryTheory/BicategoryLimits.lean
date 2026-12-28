/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.BicategoryYoneda
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Limits and colimits of strong transformations

Let `F, G : B → Cat` be pseudofunctors such that the categories `G(C)` have the limits of shape `J`
and the functors `G(f)` preserve them. Then the category of the strong transformations `F ⟶ G` has
the limits of shape `J`, and they are computed objectwise; the same for colimits. These results,
which are ours, are used for the entries `PqCQM3Pcl6Q-25333`, `28164` and `28467` of
`docs/buffalo-topos/index.tex`.

## Main results

* `hasLimitsOfShape`, `preservesLimitsOfShape_evalAt`: the limits;
* `hasColimitsOfShape`, `preservesColimitsOfShape_evalAt`: the colimits.

## References

* the Buffalo lectures on topos theory (1973), video `PqCQM3Pcl6Q`, 7:02:13–7:54:27
-/

@[expose] public section

universe w v u v₁ u₁

open CategoryTheory Limits Bicategory Pseudofunctor StrongTrans

namespace Buffalo.Bicat

variable {B : Type u} [Bicategory.{w, v} B] {F G : B ⥤ᵖ Cat.{w, v}}

/-- The component of a morphism of strong transformations. -/
def modApp {η θ : F ⟶ G} (Γ : η ⟶ θ) (C : B) (x : F.obj C) :
    (η.app C).toFunctor.obj x ⟶ (θ.app C).toFunctor.obj x :=
  (Γ.as.app C).toNatTrans.app x

lemma modApp_nat {η θ : F ⟶ G} (Γ : η ⟶ θ) {C D : B} (f : C ⟶ D) (x : F.obj C) :
    modApp Γ D ((F.map f).toFunctor.obj x) ≫ (nat θ f x).hom =
      (nat η f x).hom ≫ (G.map f).toFunctor.map (modApp Γ C x) :=
  congrArg (fun k => k.toNatTrans.app x) (Γ.as.naturality f)

lemma modApp_nat_inv {η θ : F ⟶ G} (Γ : η ⟶ θ) {C D : B} (f : C ⟶ D) (x : F.obj C) :
    (nat η f x).inv ≫ modApp Γ D ((F.map f).toFunctor.obj x) =
      (G.map f).toFunctor.map (modApp Γ C x) ≫ (nat θ f x).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, modApp_nat]

lemma modApp_naturality {η θ : F ⟶ G} (Γ : η ⟶ θ) (C : B) {x y : F.obj C} (a : x ⟶ y) :
    (η.app C).toFunctor.map a ≫ modApp Γ C y = modApp Γ C x ≫ (θ.app C).toFunctor.map a :=
  (Γ.as.app C).toNatTrans.naturality a

lemma mod_ext {η θ : F ⟶ G} {Γ Δ : η ⟶ θ} (h : ∀ C x, modApp Γ C x = modApp Δ C x) : Γ = Δ := by
  ext C x
  exact h C x

variable (F G) in
/-- The functor `η ↦ η_C(x)`. -/
def evalAt (C : B) (x : F.obj C) : (F ⟶ G) ⥤ G.obj C where
  obj η := (η.app C).toFunctor.obj x
  map Γ := modApp Γ C x

/-- The functor `η ↦ η_C`. -/
lemma evalAt_map {η θ : F ⟶ G} (Γ : η ⟶ θ) (C : B) (x : F.obj C) :
    (evalAt F G C x).map Γ = modApp Γ C x := rfl

variable {J : Type u₁} [Category.{v₁} J] (K : J ⥤ (F ⟶ G))

/-! ## Limits -/

section Lim

variable [∀ C, HasLimitsOfShape J (G.obj C)]

/-- The value at `x` of the limit. -/
noncomputable def limObj (C : B) (x : F.obj C) : G.obj C := limit (K ⋙ evalAt F G C x)

/-- The projections. -/
noncomputable def limProj (j : J) (C : B) (x : F.obj C) :
    limObj K C x ⟶ ((K.obj j).app C).toFunctor.obj x := limit.π (K ⋙ evalAt F G C x) j

lemma limProj_w {i j : J} (a : i ⟶ j) (C : B) (x : F.obj C) :
    limProj K i C x ≫ modApp (K.map a) C x = limProj K j C x :=
  limit.w (K ⋙ evalAt F G C x) a

lemma limObj_ext {C : B} {x : F.obj C} {z : G.obj C} {a b : z ⟶ limObj K C x}
    (h : ∀ j, a ≫ limProj K j C x = b ≫ limProj K j C x) : a = b :=
  limit.hom_ext h

lemma exists_lift {C : B} {x : F.obj C} {z : G.obj C}
    (p : ∀ j, z ⟶ ((K.obj j).app C).toFunctor.obj x)
    (hp : ∀ {i j : J} (a : i ⟶ j), p i ≫ modApp (K.map a) C x = p j) :
    ∃ l : z ⟶ limObj K C x, ∀ j, l ≫ limProj K j C x = p j :=
  ⟨limit.lift (K ⋙ evalAt F G C x) ⟨z, ⟨p, fun {_ _} a => (Category.id_comp _).trans (hp a).symm⟩⟩,
    fun j => limit.lift_π _ j⟩

/-- The action of the limit on the arrows. -/
noncomputable def limMap {C : B} {x y : F.obj C} (a : x ⟶ y) : limObj K C x ⟶ limObj K C y :=
  (exists_lift K (x := y) (fun j => limProj K j C x ≫ ((K.obj j).app C).toFunctor.map a)
    fun {i j} b => by rw [Category.assoc, modApp_naturality, ← Category.assoc, limProj_w]).choose

lemma limMap_proj {C : B} {x y : F.obj C} (a : x ⟶ y) (j : J) :
    limMap K a ≫ limProj K j C y = limProj K j C x ≫ ((K.obj j).app C).toFunctor.map a :=
  (exists_lift K (x := y) (fun j => limProj K j C x ≫ ((K.obj j).app C).toFunctor.map a)
    fun {i j} b => by
      rw [Category.assoc, modApp_naturality, ← Category.assoc, limProj_w]).choose_spec j

/-- The limit of the strong transformations, at `C`. -/
noncomputable def limFunctor (C : B) : F.obj C ⥤ G.obj C where
  obj := limObj K C
  map := limMap K
  map_id x := limObj_ext K fun j => by
    rw [limMap_proj, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  map_comp a b := limObj_ext K fun j => by
    rw [limMap_proj, Functor.map_comp, Category.assoc, limMap_proj,
      reassoc_of% limMap_proj K a j]

variable [∀ {C D : B} (f : C ⟶ D), PreservesLimitsOfShape J (G.map f).toFunctor]

lemma mapLim_ext {C D : B} (f : C ⟶ D) {x : F.obj C} {z : G.obj D}
    {a b : z ⟶ (G.map f).toFunctor.obj (limObj K C x)}
    (h : ∀ j, a ≫ (G.map f).toFunctor.map (limProj K j C x) =
      b ≫ (G.map f).toFunctor.map (limProj K j C x)) : a = b :=
  (isLimitOfPreserves (G.map f).toFunctor (limit.isLimit (K ⋙ evalAt F G C x))).hom_ext h

lemma exists_mapLift {C D : B} (f : C ⟶ D) {x : F.obj C} {z : G.obj D}
    (p : ∀ j, z ⟶ (G.map f).toFunctor.obj (((K.obj j).app C).toFunctor.obj x))
    (hp : ∀ {i j : J} (a : i ⟶ j), p i ≫ (G.map f).toFunctor.map (modApp (K.map a) C x) = p j) :
    ∃ l : z ⟶ (G.map f).toFunctor.obj (limObj K C x),
      ∀ j, l ≫ (G.map f).toFunctor.map (limProj K j C x) = p j :=
  ⟨(isLimitOfPreserves (G.map f).toFunctor (limit.isLimit (K ⋙ evalAt F G C x))).lift
    ⟨z, ⟨p, fun {_ _} a => (Category.id_comp _).trans (hp a).symm⟩⟩,
    fun j => (isLimitOfPreserves (G.map f).toFunctor
      (limit.isLimit (K ⋙ evalAt F G C x))).fac _ j⟩

lemma exists_limNat {C D : B} (f : C ⟶ D) (x : F.obj C) :
    ∃ e : limObj K D ((F.map f).toFunctor.obj x) ≅ (G.map f).toFunctor.obj (limObj K C x),
      ∀ j, e.hom ≫ (G.map f).toFunctor.map (limProj K j C x) =
        limProj K j D _ ≫ (nat (K.obj j) f x).hom := by
  obtain ⟨l, hl⟩ := exists_mapLift K f (x := x)
    (fun j => limProj K j D _ ≫ (nat (K.obj j) f x).hom) fun {i j} a => by
      rw [Category.assoc, ← modApp_nat, ← Category.assoc, limProj_w]
  obtain ⟨m, hm⟩ := exists_lift K (x := (F.map f).toFunctor.obj x)
    (fun j => (G.map f).toFunctor.map (limProj K j C x) ≫ (nat (K.obj j) f x).inv)
    fun {i j} a => by
      rw [Category.assoc, modApp_nat_inv, ← Category.assoc, ← Functor.map_comp, limProj_w]
  refine ⟨⟨l, m, limObj_ext K fun j => ?_, mapLim_ext K f fun j => ?_⟩, hl⟩
  · rw [Category.assoc, hm, ← Category.assoc, hl, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Category.id_comp]
  · rw [Category.assoc, hl, ← Category.assoc, hm, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.id_comp]

/-- The naturality isomorphism of the limit. -/
noncomputable def limNat {C D : B} (f : C ⟶ D) (x : F.obj C) :
    limObj K D ((F.map f).toFunctor.obj x) ≅ (G.map f).toFunctor.obj (limObj K C x) :=
  (exists_limNat K f x).choose

lemma limNat_proj {C D : B} (f : C ⟶ D) (x : F.obj C) (j : J) :
    (limNat K f x).hom ≫ (G.map f).toFunctor.map (limProj K j C x) =
      limProj K j D _ ≫ (nat (K.obj j) f x).hom :=
  (exists_limNat K f x).choose_spec j

lemma limNat_naturality {C D : B} (f : C ⟶ D) {x y : F.obj C} (a : x ⟶ y) :
    limMap K ((F.map f).toFunctor.map a) ≫ (limNat K f y).hom =
      (limNat K f x).hom ≫ (G.map f).toFunctor.map (limMap K a) := by
  refine mapLim_ext K f fun j => ?_
  rw [Category.assoc, limNat_proj, ← Category.assoc, limMap_proj, Category.assoc, nat_naturality,
    Category.assoc, ← Functor.map_comp, limMap_proj, Functor.map_comp, ← Category.assoc,
    ← Category.assoc, limNat_proj]

lemma limNat_map₂ {C D : B} {f g : C ⟶ D} (α : f ⟶ g) (x : F.obj C) :
    limMap K ((F.map₂ α).toNatTrans.app x) ≫ (limNat K g x).hom =
      (limNat K f x).hom ≫ (G.map₂ α).toNatTrans.app (limObj K C x) := by
  refine mapLim_ext K g fun j => ?_
  rw [Category.assoc, limNat_proj, ← Category.assoc, limMap_proj, Category.assoc, nat_map₂,
    ← Category.assoc, ← limNat_proj, Category.assoc, Category.assoc]
  exact congrArg _ ((G.map₂ α).toNatTrans.naturality (limProj K j C x))

lemma limNat_id (C : B) (x : F.obj C) :
    (limNat K (𝟙 C) x).hom ≫ (G.mapId C).hom.toNatTrans.app (limObj K C x) =
      limMap K ((F.mapId C).hom.toNatTrans.app x) := by
  refine limObj_ext K fun j => ?_
  have h : (G.map (𝟙 C)).toFunctor.map (limProj K j C x) ≫ (G.mapId C).hom.toNatTrans.app _ =
      (G.mapId C).hom.toNatTrans.app _ ≫ limProj K j C x :=
    (G.mapId C).hom.toNatTrans.naturality (limProj K j C x)
  refine (Category.assoc _ _ _).trans ((congrArg _ h.symm).trans ?_)
  rw [← Category.assoc, limNat_proj, Category.assoc, nat_id]
  exact (limMap_proj K _ j).symm

lemma limNat_comp {C D E : B} (f : C ⟶ D) (g : D ⟶ E) (x : F.obj C) :
    (limNat K (f ≫ g) x).hom ≫ (G.mapComp f g).hom.toNatTrans.app (limObj K C x) =
      limMap K ((F.mapComp f g).hom.toNatTrans.app x) ≫
        (limNat K g ((F.map f).toFunctor.obj x)).hom ≫
          (G.map g).toFunctor.map (limNat K f x).hom := by
  have hext : ∀ {z : G.obj E}
      {a b : z ⟶ (G.map g).toFunctor.obj ((G.map f).toFunctor.obj (limObj K C x))},
      (∀ j, a ≫ (G.map g).toFunctor.map ((G.map f).toFunctor.map (limProj K j C x)) =
        b ≫ (G.map g).toFunctor.map ((G.map f).toFunctor.map (limProj K j C x))) → a = b :=
    fun h => (isLimitOfPreserves ((G.map f).toFunctor ⋙ (G.map g).toFunctor)
      (limit.isLimit (K ⋙ evalAt F G C x))).hom_ext h
  refine hext fun j => ?_
  have h : (G.map (f ≫ g)).toFunctor.map (limProj K j C x) ≫
      (G.mapComp f g).hom.toNatTrans.app _ = (G.mapComp f g).hom.toNatTrans.app _ ≫
        (G.map g).toFunctor.map ((G.map f).toFunctor.map (limProj K j C x)) :=
    (G.mapComp f g).hom.toNatTrans.naturality (limProj K j C x)
  rw [Category.assoc, ← h, ← Category.assoc, limNat_proj, Category.assoc, nat_comp,
    Category.assoc, Category.assoc, ← Functor.map_comp, limNat_proj, Functor.map_comp,
    ← Category.assoc (limNat K g _).hom, limNat_proj, ← Category.assoc, ← limMap_proj]
  simp only [Category.assoc]
  rfl

/-- The limit of a diagram of strong transformations. -/
noncomputable def limTrans : F ⟶ G where
  app C := (limFunctor K C).toCatHom
  naturality {C D} f := Cat.Hom.isoMk (NatIso.ofComponents
    (fun x : F.obj C => show (limFunctor K D).obj _ ≅
      (G.map f).toFunctor.obj ((limFunctor K C).obj x) from limNat K f x)
    fun {_ _} a => limNat_naturality K f a)
  naturality_naturality {C _ _ _} α := cat_ext fun (x : F.obj C) => limNat_map₂ K α x
  naturality_id C := cat_ext fun (x : F.obj C) => by
    change (limNat K (𝟙 C) x).hom ≫ (G.mapId C).hom.toNatTrans.app (limObj K C x) =
      limMap K ((F.mapId C).hom.toNatTrans.app x) ≫ 𝟙 _ ≫ 𝟙 _
    rw [limNat_id]
    erw [Category.comp_id, Category.comp_id]
  naturality_comp {C D E} f g := cat_ext fun (x : F.obj C) => by
    change (limNat K (f ≫ g) x).hom ≫ (G.mapComp f g).hom.toNatTrans.app (limObj K C x) =
      limMap K ((F.mapComp f g).hom.toNatTrans.app x) ≫ 𝟙 _ ≫
        (limNat K g ((F.map f).toFunctor.obj x)).hom ≫ 𝟙 _ ≫
          (G.map g).toFunctor.map (limNat K f x).hom ≫ 𝟙 _
    rw [limNat_comp]
    erw [Category.comp_id, Category.id_comp, Category.id_comp]

/-- The limit cone. -/
noncomputable def limCone : Cone K where
  pt := limTrans K
  π :=
    { app := fun j => ⟨{ app := fun C => NatTrans.toCatHom₂
                            { app := fun x : F.obj C => limProj K j C x
                              naturality := fun _ _ a => limMap_proj K a j }
                         naturality := fun {C _} f => cat_ext fun (x : F.obj C) =>
                            (limNat_proj K f x j).symm }⟩
      naturality := fun _ _ a => mod_ext fun C x =>
        (Category.id_comp _).trans (limProj_w K a C x).symm }

omit [∀ {C D : B} (f : C ⟶ D), PreservesLimitsOfShape J (G.map f).toFunctor] in
lemma exists_limLift (s : Cone K) (C : B) (x : F.obj C) :
    ∃ l : (s.pt.app C).toFunctor.obj x ⟶ limObj K C x,
      ∀ j, l ≫ limProj K j C x = modApp (η := s.pt) (s.π.app j) C x :=
  exists_lift K (x := x) (z := (s.pt.app C).toFunctor.obj x)
    (fun j => modApp (η := s.pt) (s.π.app j) C x) fun {_ _} a =>
    congrArg (fun k => modApp k C x) (s.w a)

/-- The component of the arrow to the limit. -/
noncomputable def limLift (s : Cone K) (C : B) (x : F.obj C) :
    (s.pt.app C).toFunctor.obj x ⟶ limObj K C x := (exists_limLift K s C x).choose

omit [∀ {C D : B} (f : C ⟶ D), PreservesLimitsOfShape J (G.map f).toFunctor] in
lemma limLift_proj (s : Cone K) (C : B) (x : F.obj C) (j : J) :
    limLift K s C x ≫ limProj K j C x = modApp (η := s.pt) (s.π.app j) C x :=
  (exists_limLift K s C x).choose_spec j

/-- The cone `limCone` is a limit cone. -/
noncomputable def isLimitLimCone : IsLimit (limCone K) where
  lift s := ⟨{ app := fun C => NatTrans.toCatHom₂
                { app := fun x : F.obj C => limLift K s C x
                  naturality := fun x y a => limObj_ext K fun j => by
                    refine (Category.assoc _ _ _).trans ?_
                    rw [limLift_proj, modApp_naturality, ← limLift_proj, Category.assoc,
                      ← limMap_proj]
                    exact (Category.assoc _ _ _).symm }
               naturality := fun {C D} f => cat_ext fun (x : F.obj C) => by
                change limLift K s D _ ≫ (limNat K f x).hom =
                  (nat s.pt f x).hom ≫ (G.map f).toFunctor.map (limLift K s C x)
                refine mapLim_ext K f fun j => ?_
                rw [Category.assoc, limNat_proj, ← Category.assoc, limLift_proj, modApp_nat,
                  Category.assoc, ← Functor.map_comp, limLift_proj] }⟩
  fac s j := mod_ext fun C x => limLift_proj K s C x j
  uniq s m h := mod_ext fun C x => limObj_ext K fun j =>
    (congrArg (fun k => modApp k C x) (h j)).trans (limLift_proj K s C x j).symm

variable (F G J) in
/-- If the `G(C)` have the limits of shape `J` and the `G(f)` preserve them, the category of the
strong transformations `F ⟶ G` has the limits of shape `J`. -/
theorem hasLimitsOfShape : HasLimitsOfShape J (F ⟶ G) :=
  ⟨fun K => ⟨⟨⟨limCone K, isLimitLimCone K⟩⟩⟩⟩

variable (F G J) in
/-- The limits of strong transformations are computed objectwise. -/
theorem preservesLimitsOfShape_evalAt (C : B) (x : F.obj C) :
    PreservesLimitsOfShape J (evalAt F G C x) :=
  ⟨fun {K} => preservesLimit_of_preserves_limit_cone (isLimitLimCone K)
    (IsLimit.ofIsoLimit (limit.isLimit (K ⋙ evalAt F G C x))
      (Cone.ext (Iso.refl _) fun _ => (Category.id_comp _).symm))⟩

end Lim

/-! ## Colimits -/

section Colim

variable [∀ C, HasColimitsOfShape J (G.obj C)]

/-- The value at `x` of the colimit. -/
noncomputable def colimObj (C : B) (x : F.obj C) : G.obj C := colimit (K ⋙ evalAt F G C x)

/-- The coprojections. -/
noncomputable def colimIncl (j : J) (C : B) (x : F.obj C) :
    ((K.obj j).app C).toFunctor.obj x ⟶ colimObj K C x := colimit.ι (K ⋙ evalAt F G C x) j

lemma colimIncl_w {i j : J} (a : i ⟶ j) (C : B) (x : F.obj C) :
    modApp (K.map a) C x ≫ colimIncl K j C x = colimIncl K i C x :=
  colimit.w (K ⋙ evalAt F G C x) a

lemma colimObj_ext {C : B} {x : F.obj C} {z : G.obj C} {a b : colimObj K C x ⟶ z}
    (h : ∀ j, colimIncl K j C x ≫ a = colimIncl K j C x ≫ b) : a = b :=
  colimit.hom_ext h

lemma exists_desc {C : B} {x : F.obj C} {z : G.obj C}
    (p : ∀ j, ((K.obj j).app C).toFunctor.obj x ⟶ z)
    (hp : ∀ {i j : J} (a : i ⟶ j), modApp (K.map a) C x ≫ p j = p i) :
    ∃ l : colimObj K C x ⟶ z, ∀ j, colimIncl K j C x ≫ l = p j :=
  ⟨colimit.desc (K ⋙ evalAt F G C x)
    ⟨z, ⟨p, fun {_ _} a => (hp a).trans (Category.comp_id _).symm⟩⟩,
    fun j => colimit.ι_desc _ j⟩

/-- The action of the colimit on the arrows. -/
noncomputable def colimMap {C : B} {x y : F.obj C} (a : x ⟶ y) :
    colimObj K C x ⟶ colimObj K C y :=
  (exists_desc K (x := x) (fun j => ((K.obj j).app C).toFunctor.map a ≫ colimIncl K j C y)
    fun {i j} b => by
      rw [← Category.assoc, ← modApp_naturality, Category.assoc, colimIncl_w]).choose

lemma colimIncl_map {C : B} {x y : F.obj C} (a : x ⟶ y) (j : J) :
    colimIncl K j C x ≫ colimMap K a = ((K.obj j).app C).toFunctor.map a ≫ colimIncl K j C y :=
  (exists_desc K (x := x) (fun j => ((K.obj j).app C).toFunctor.map a ≫ colimIncl K j C y)
    fun {i j} b => by
      rw [← Category.assoc, ← modApp_naturality, Category.assoc, colimIncl_w]).choose_spec j

/-- The colimit of the strong transformations, at `C`. -/
noncomputable def colimFunctor (C : B) : F.obj C ⥤ G.obj C where
  obj := colimObj K C
  map := colimMap K
  map_id x := colimObj_ext K fun j => by
    rw [colimIncl_map, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
  map_comp a b := colimObj_ext K fun j => by
    rw [colimIncl_map, Functor.map_comp, Category.assoc, ← colimIncl_map,
      reassoc_of% colimIncl_map K a j]

variable [∀ {C D : B} (f : C ⟶ D), PreservesColimitsOfShape J (G.map f).toFunctor]

lemma mapColim_ext {C D : B} (f : C ⟶ D) {x : F.obj C} {z : G.obj D}
    {a b : (G.map f).toFunctor.obj (colimObj K C x) ⟶ z}
    (h : ∀ j, (G.map f).toFunctor.map (colimIncl K j C x) ≫ a =
      (G.map f).toFunctor.map (colimIncl K j C x) ≫ b) : a = b :=
  (isColimitOfPreserves (G.map f).toFunctor (colimit.isColimit (K ⋙ evalAt F G C x))).hom_ext h

lemma exists_mapDesc {C D : B} (f : C ⟶ D) {x : F.obj C} {z : G.obj D}
    (p : ∀ j, (G.map f).toFunctor.obj (((K.obj j).app C).toFunctor.obj x) ⟶ z)
    (hp : ∀ {i j : J} (a : i ⟶ j), (G.map f).toFunctor.map (modApp (K.map a) C x) ≫ p j = p i) :
    ∃ l : (G.map f).toFunctor.obj (colimObj K C x) ⟶ z,
      ∀ j, (G.map f).toFunctor.map (colimIncl K j C x) ≫ l = p j :=
  ⟨(isColimitOfPreserves (G.map f).toFunctor (colimit.isColimit (K ⋙ evalAt F G C x))).desc
    ⟨z, ⟨p, fun {_ _} a => (hp a).trans (Category.comp_id _).symm⟩⟩,
    fun j => (isColimitOfPreserves (G.map f).toFunctor
      (colimit.isColimit (K ⋙ evalAt F G C x))).fac _ j⟩

lemma exists_colimNat {C D : B} (f : C ⟶ D) (x : F.obj C) :
    ∃ e : colimObj K D ((F.map f).toFunctor.obj x) ≅ (G.map f).toFunctor.obj (colimObj K C x),
      ∀ j, colimIncl K j D _ ≫ e.hom =
        (nat (K.obj j) f x).hom ≫ (G.map f).toFunctor.map (colimIncl K j C x) := by
  obtain ⟨l, hl⟩ := exists_desc K (x := (F.map f).toFunctor.obj x)
    (fun j => (nat (K.obj j) f x).hom ≫ (G.map f).toFunctor.map (colimIncl K j C x))
    fun {i j} a => by
      rw [← Category.assoc, modApp_nat, Category.assoc, ← Functor.map_comp, colimIncl_w]
  obtain ⟨m, hm⟩ := exists_mapDesc K f (x := x)
    (fun j => (nat (K.obj j) f x).inv ≫ colimIncl K j D _) fun {i j} a => by
      rw [← Category.assoc, ← modApp_nat_inv, Category.assoc, colimIncl_w]
  refine ⟨⟨l, m, colimObj_ext K fun j => ?_, mapColim_ext K f fun j => ?_⟩, hl⟩
  · rw [← Category.assoc, hl, Category.assoc, hm, Iso.hom_inv_id_assoc, Category.comp_id]
  · rw [← Category.assoc, hm, Category.assoc, hl, Iso.inv_hom_id_assoc, Category.comp_id]

/-- The naturality isomorphism of the colimit. -/
noncomputable def colimNat {C D : B} (f : C ⟶ D) (x : F.obj C) :
    colimObj K D ((F.map f).toFunctor.obj x) ≅ (G.map f).toFunctor.obj (colimObj K C x) :=
  (exists_colimNat K f x).choose

lemma incl_colimNat {C D : B} (f : C ⟶ D) (x : F.obj C) (j : J) :
    colimIncl K j D _ ≫ (colimNat K f x).hom =
      (nat (K.obj j) f x).hom ≫ (G.map f).toFunctor.map (colimIncl K j C x) :=
  (exists_colimNat K f x).choose_spec j

lemma colimNat_naturality {C D : B} (f : C ⟶ D) {x y : F.obj C} (a : x ⟶ y) :
    colimMap K ((F.map f).toFunctor.map a) ≫ (colimNat K f y).hom =
      (colimNat K f x).hom ≫ (G.map f).toFunctor.map (colimMap K a) := by
  refine colimObj_ext K fun j => ?_
  rw [reassoc_of% colimIncl_map K ((F.map f).toFunctor.map a) j, incl_colimNat,
    reassoc_of% nat_naturality (K.obj j) f a, reassoc_of% incl_colimNat K f x j,
    ← Functor.map_comp, ← Functor.map_comp, colimIncl_map]

lemma colimNat_map₂ {C D : B} {f g : C ⟶ D} (α : f ⟶ g) (x : F.obj C) :
    colimMap K ((F.map₂ α).toNatTrans.app x) ≫ (colimNat K g x).hom =
      (colimNat K f x).hom ≫ (G.map₂ α).toNatTrans.app (colimObj K C x) := by
  refine colimObj_ext K fun j => ?_
  rw [reassoc_of% colimIncl_map K ((F.map₂ α).toNatTrans.app x) j, incl_colimNat,
    reassoc_of% nat_map₂ (K.obj j) α x, reassoc_of% incl_colimNat K f x j]
  exact congrArg _ ((G.map₂ α).toNatTrans.naturality (colimIncl K j C x)).symm

lemma colimNat_id (C : B) (x : F.obj C) :
    (colimNat K (𝟙 C) x).hom ≫ (G.mapId C).hom.toNatTrans.app (colimObj K C x) =
      colimMap K ((F.mapId C).hom.toNatTrans.app x) := by
  refine colimObj_ext K fun j => ?_
  have h : (G.map (𝟙 C)).toFunctor.map (colimIncl K j C x) ≫ (G.mapId C).hom.toNatTrans.app _ =
      (G.mapId C).hom.toNatTrans.app _ ≫ colimIncl K j C x :=
    (G.mapId C).hom.toNatTrans.naturality (colimIncl K j C x)
  rw [reassoc_of% incl_colimNat K (𝟙 C) x j, h, ← Category.assoc, nat_id]
  exact (colimIncl_map K _ j).symm

lemma colimNat_comp {C D E : B} (f : C ⟶ D) (g : D ⟶ E) (x : F.obj C) :
    (colimNat K (f ≫ g) x).hom ≫ (G.mapComp f g).hom.toNatTrans.app (colimObj K C x) =
      colimMap K ((F.mapComp f g).hom.toNatTrans.app x) ≫
        (colimNat K g ((F.map f).toFunctor.obj x)).hom ≫
          (G.map g).toFunctor.map (colimNat K f x).hom := by
  refine colimObj_ext K fun j => ?_
  have h : (G.map (f ≫ g)).toFunctor.map (colimIncl K j C x) ≫
      (G.mapComp f g).hom.toNatTrans.app _ = (G.mapComp f g).hom.toNatTrans.app _ ≫
        (G.map g).toFunctor.map ((G.map f).toFunctor.map (colimIncl K j C x)) :=
    (G.mapComp f g).hom.toNatTrans.naturality (colimIncl K j C x)
  have h1 : colimIncl K j E _ ≫ colimMap K ((F.mapComp f g).hom.toNatTrans.app x) =
      ((K.obj j).app E).toFunctor.map ((F.mapComp f g).hom.toNatTrans.app x) ≫
        colimIncl K j E ((F.map g).toFunctor.obj ((F.map f).toFunctor.obj x)) :=
    colimIncl_map K _ j
  rw [reassoc_of% incl_colimNat K (f ≫ g) x j, h, ← Category.assoc, nat_comp, reassoc_of% h1]
  simp only [Category.assoc]
  rw [reassoc_of% incl_colimNat K g _ j, ← Functor.map_comp, ← Functor.map_comp, incl_colimNat]

/-- The colimit of a diagram of strong transformations. -/
noncomputable def colimTrans : F ⟶ G where
  app C := (colimFunctor K C).toCatHom
  naturality {C D} f := Cat.Hom.isoMk (NatIso.ofComponents
    (fun x : F.obj C => show (colimFunctor K D).obj _ ≅
      (G.map f).toFunctor.obj ((colimFunctor K C).obj x) from colimNat K f x)
    fun {_ _} a => colimNat_naturality K f a)
  naturality_naturality {C _ _ _} α := cat_ext fun (x : F.obj C) => colimNat_map₂ K α x
  naturality_id C := cat_ext fun (x : F.obj C) => by
    change (colimNat K (𝟙 C) x).hom ≫ (G.mapId C).hom.toNatTrans.app (colimObj K C x) =
      colimMap K ((F.mapId C).hom.toNatTrans.app x) ≫ 𝟙 _ ≫ 𝟙 _
    rw [colimNat_id]
    erw [Category.comp_id, Category.comp_id]
  naturality_comp {C D E} f g := cat_ext fun (x : F.obj C) => by
    change (colimNat K (f ≫ g) x).hom ≫ (G.mapComp f g).hom.toNatTrans.app (colimObj K C x) =
      colimMap K ((F.mapComp f g).hom.toNatTrans.app x) ≫ 𝟙 _ ≫
        (colimNat K g ((F.map f).toFunctor.obj x)).hom ≫ 𝟙 _ ≫
          (G.map g).toFunctor.map (colimNat K f x).hom ≫ 𝟙 _
    rw [colimNat_comp]
    erw [Category.comp_id, Category.id_comp, Category.id_comp]

/-- The colimit cocone. -/
noncomputable def colimCocone : Cocone K where
  pt := colimTrans K
  ι :=
    { app := fun j => ⟨{ app := fun C => NatTrans.toCatHom₂
                            { app := fun x : F.obj C => colimIncl K j C x
                              naturality := fun _ _ a => (colimIncl_map K a j).symm }
                         naturality := fun {C _} f => cat_ext fun (x : F.obj C) =>
                            incl_colimNat K f x j }⟩
      naturality := fun _ _ a => mod_ext fun C x =>
        (colimIncl_w K a C x).trans (Category.comp_id _).symm }

omit [∀ {C D : B} (f : C ⟶ D), PreservesColimitsOfShape J (G.map f).toFunctor] in
lemma exists_colimDesc (s : Cocone K) (C : B) (x : F.obj C) :
    ∃ l : colimObj K C x ⟶ (s.pt.app C).toFunctor.obj x,
      ∀ j, colimIncl K j C x ≫ l = modApp (θ := s.pt) (s.ι.app j) C x :=
  exists_desc K (x := x) (z := (s.pt.app C).toFunctor.obj x)
    (fun j => modApp (θ := s.pt) (s.ι.app j) C x) fun {_ _} a =>
    congrArg (fun k => modApp k C x) (s.w a)

/-- The component of the arrow from the colimit. -/
noncomputable def colimDesc (s : Cocone K) (C : B) (x : F.obj C) :
    colimObj K C x ⟶ (s.pt.app C).toFunctor.obj x := (exists_colimDesc K s C x).choose

omit [∀ {C D : B} (f : C ⟶ D), PreservesColimitsOfShape J (G.map f).toFunctor] in
lemma incl_colimDesc (s : Cocone K) (C : B) (x : F.obj C) (j : J) :
    colimIncl K j C x ≫ colimDesc K s C x = modApp (θ := s.pt) (s.ι.app j) C x :=
  (exists_colimDesc K s C x).choose_spec j

/-- The cocone `colimCocone` is a colimit cocone. -/
noncomputable def isColimitColimCocone : IsColimit (colimCocone K) where
  desc s := ⟨{ app := fun C => NatTrans.toCatHom₂
                { app := fun x : F.obj C => colimDesc K s C x
                  naturality := fun x y a => colimObj_ext K fun j => by
                    change colimIncl K j C x ≫ colimMap K a ≫ colimDesc K s C y =
                      colimIncl K j C x ≫ colimDesc K s C x ≫ (s.pt.app C).toFunctor.map a
                    rw [reassoc_of% colimIncl_map K a j, incl_colimDesc,
                      reassoc_of% incl_colimDesc K s C x j]
                    exact modApp_naturality (s.ι.app j) C a }
               naturality := fun {C D} f => cat_ext fun (x : F.obj C) => by
                change colimDesc K s D _ ≫ (nat s.pt f x).hom =
                  (colimNat K f x).hom ≫ (G.map f).toFunctor.map (colimDesc K s C x)
                refine colimObj_ext K fun j => ?_
                rw [reassoc_of% incl_colimDesc K s D _ j, reassoc_of% incl_colimNat K f x j,
                  ← Functor.map_comp, incl_colimDesc]
                exact modApp_nat (s.ι.app j) f x }⟩
  fac s j := mod_ext fun C x => incl_colimDesc K s C x j
  uniq s m h := mod_ext fun C x => colimObj_ext K fun j =>
    (congrArg (fun k => modApp k C x) (h j)).trans (incl_colimDesc K s C x j).symm

variable (F G J) in
/-- If the `G(C)` have the colimits of shape `J` and the `G(f)` preserve them, the category of the
strong transformations `F ⟶ G` has the colimits of shape `J`. -/
theorem hasColimitsOfShape : HasColimitsOfShape J (F ⟶ G) :=
  ⟨fun K => ⟨⟨⟨colimCocone K, isColimitColimCocone K⟩⟩⟩⟩

variable (F G J) in
/-- The colimits of strong transformations are computed objectwise. -/
theorem preservesColimitsOfShape_evalAt (C : B) (x : F.obj C) :
    PreservesColimitsOfShape J (evalAt F G C x) :=
  ⟨fun {K} => preservesColimit_of_preserves_colimit_cocone (isColimitColimCocone K)
    (IsColimit.ofIsoColimit (colimit.isColimit (K ⋙ evalAt F G C x))
      (Cocone.ext (Iso.refl _) fun _ => Category.comp_id _))⟩

end Colim

end Buffalo.Bicat
