/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.AlgebraicGeometry.SchemeDescentAction
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equifibered
import Grothendieck.Attr

/-!
# Buffalo course, algebraic geometry, part 09: descent data and cartesian sections

Let `g : S' ⟶ S` be a morphism of schemes and `𝒞` the full subcategory of the `S`-schemes `T` which
have a morphism `T ⟶ S'` over `S`. A cartesian section over `𝒞` of the fibred category of relative
schemes attaches to every `T` in `𝒞` a `T`-scheme `E(T)`, and to every morphism `T' ⟶ T` of `𝒞` a
morphism `E(T') ⟶ E(T)`, functorially, in such a way that `E(T') = E(T) ×_T T'`. In other words, it
is a functor `E` from `𝒞` to schemes with a morphism `E ⟶ T` of functors, all the naturality squares
of which are cartesian.

The category of the `S'`-schemes with a descent datum relative to `g` is equivalent to the category
of these cartesian sections. No hypothesis is made on `g`.

## Main definitions

* `Buffalo.AG.Part09.FactorCat g`: the category `𝒞`.
* `Buffalo.AG.Part09.CartesianSection g`: the category of the cartesian sections.
* `Buffalo.AG.Part09.cartesianSectionFunctor g`: the functor from the descent data to the cartesian
  sections. It attaches to `X'` the fibre products `X' ×_{S'} T` for a chosen morphism `T ⟶ S'`, the
  transition morphisms being given by the gluing isomorphism of `X'`.

## Main results

* `Buffalo.AG.Part09.prop_21346_sections`: this functor is an equivalence of categories.

## References

* the Buffalo lectures on algebraic geometry (1973), video `3ULFIl_2Wis` (5:55:46)
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace Buffalo.AG.Part09

variable {S S' : Scheme.{u}} (g : S' ⟶ S)

/-- The `S`-schemes `T` which have a morphism `T ⟶ S'` over `S`. -/
def Factors : ObjectProperty (Over S) := fun T => Nonempty (T ⟶ Over.mk g)

/-- The full subcategory of the `S`-schemes which have a morphism to `S'`. -/
abbrev FactorCat := (Factors g).FullSubcategory

/-- The category of the cartesian sections over `FactorCat g` of the fibred category of relative
schemes: the functors `E` from `FactorCat g` to the `S`-schemes, with a morphism to the inclusion
functor, all the naturality squares of which are cartesian. -/
abbrev CartesianSection := ObjectProperty.FullSubcategory (C := Over (Factors g).ι)
  fun E => NatTrans.Equifibered E.hom

variable {g}

/-- An `S`-scheme with a morphism to `S'`, as an object of `FactorCat g`. -/
abbrev factorObj {T : Over S} (x : T ⟶ Over.mk g) : FactorCat g := ⟨T, ⟨x⟩⟩

/-- A morphism of `S`-schemes, as a morphism of `FactorCat g`. -/
abbrev arr {T T' : FactorCat g} (k : T.obj ⟶ T'.obj) : T ⟶ T' := ObjectProperty.homMk k

/-- A chosen morphism `T ⟶ S'`. -/
noncomputable def chosen (T : FactorCat g) : T.obj ⟶ Over.mk g := T.property.some

/-! ### The cartesian section of a descent datum -/

section Functor

variable (D : DescentDatum g)

/-- The scheme of a descent datum, as an `S`-scheme. -/
abbrev total : Over S := (Over.map g).obj D.over

/-- The structure morphism of the scheme of a descent datum, as a morphism of `S`-schemes. -/
abbrev proj : total D ⟶ Over.mk g := structureMap g D.over

theorem act_eq_self {T : Over S} (v : T ⟶ total D) (x : T ⟶ Over.mk g) (h : v ≫ proj D = x) :
    D.act v x = v := by
  subst h
  exact D.act_self v

/-- The fibre product `X' ×_{S'} T`, for the chosen morphism `T ⟶ S'`. -/
noncomputable abbrev fib (T : FactorCat g) : Over S := pullback (proj D) (chosen T)

/-- The transition morphism `X' ×_{S'} T ⟶ X' ×_{S'} T'` defined by the gluing isomorphism. -/
noncomputable def fibMap {T T' : FactorCat g} (k : T ⟶ T') : fib D T ⟶ fib D T' :=
  pullback.lift (D.act (pullback.fst _ _) (pullback.snd _ _ ≫ k.hom ≫ chosen T'))
    (pullback.snd _ _ ≫ k.hom) (by rw [D.act_comp_structureMap, Category.assoc])

theorem fibMap_fst {T T' : FactorCat g} (k : T ⟶ T') : fibMap D k ≫ pullback.fst _ _ =
    D.act (pullback.fst _ _) (pullback.snd _ _ ≫ k.hom ≫ chosen T') :=
  pullback.lift_fst _ _ _

theorem fibMap_snd {T T' : FactorCat g} (k : T ⟶ T') :
    fibMap D k ≫ pullback.snd _ _ = pullback.snd _ _ ≫ k.hom :=
  pullback.lift_snd _ _ _

theorem comp_fibMap_fst {T T' : FactorCat g} (k : T ⟶ T') {U : Over S} (a : U ⟶ fib D T) :
    a ≫ fibMap D k ≫ pullback.fst _ _ =
      D.act (a ≫ pullback.fst _ _) (a ≫ pullback.snd _ _ ≫ k.hom ≫ chosen T') := by
  rw [fibMap_fst, D.comp_act]

/-- The functor `T ↦ X' ×_{S'} T`. -/
noncomputable def sectionFunctor : FactorCat g ⥤ Over S where
  obj T := fib D T
  map k := fibMap D k
  map_id T := by
    apply pullback.hom_ext
    · rw [fibMap_fst, Category.id_comp]
      exact act_eq_self D _ _ (pullback.condition.trans (congrArg _ (Category.id_comp _).symm))
    · rw [fibMap_snd, Category.id_comp]
      exact Category.comp_id _
  map_comp k l := by
    apply pullback.hom_ext
    · rw [Category.assoc, comp_fibMap_fst, fibMap_fst, fibMap_fst, D.act_act,
        reassoc_of% fibMap_snd D k, ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
    · rw [Category.assoc, fibMap_snd, fibMap_snd, reassoc_of% fibMap_snd D k,
        ObjectProperty.FullSubcategory.comp_hom]

/-- The morphisms `X' ×_{S'} T ⟶ T`. -/
noncomputable def sectionπ : sectionFunctor D ⟶ (Factors g).ι where
  app _ := pullback.snd _ _
  naturality _ _ k := fibMap_snd D k

theorem equifibered_sectionπ : NatTrans.Equifibered (sectionπ D) := by
  intro T T' k
  change IsPullback (fibMap D k) (pullback.snd _ _) (pullback.snd _ _) k.hom
  refine ⟨⟨fibMap_snd D k⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => pullback.lift (D.act (s.fst ≫ pullback.fst _ _) (s.snd ≫ chosen T)) s.snd
      (D.act_comp_structureMap _ _)) (fun s => ?_) (fun s => pullback.lift_snd _ _ _)
    (fun s m h₁ h₂ => ?_)⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, comp_fibMap_fst, pullback.lift_fst, pullback.lift_snd_assoc, D.act_act]
      refine act_eq_self D _ _ ?_
      rw [Category.assoc, pullback.condition, reassoc_of% s.condition]
    · rw [Category.assoc, fibMap_snd, pullback.lift_snd_assoc, s.condition]
  · apply pullback.hom_ext
    · rw [pullback.lift_fst, ← h₁, Category.assoc, comp_fibMap_fst, D.act_act]
      refine (act_eq_self D _ _ ?_).symm
      rw [Category.assoc, pullback.condition, reassoc_of% h₂]
    · rw [pullback.lift_snd, h₂]

variable {D} {D' D'' : DescentDatum g}

/-- A morphism of descent data, as a morphism of `S`-schemes. -/
abbrev tot (h : D ⟶ D') : total D ⟶ total D' := (Over.map g).map (h.hom ())

theorem tot_proj (h : D ⟶ D') : tot h ≫ proj D' = proj D :=
  Over.OverMorphism.ext (Over.w (h.hom ()))

theorem act_tot (h : D ⟶ D') {T : Over S} (v : T ⟶ total D) (x : T ⟶ Over.mk g) :
    D.act v x ≫ tot h = D'.act (v ≫ tot h) x :=
  (DescentDatum.hom_comm_iff D D' (h.hom ())).1 (h.comm () ()) v x

/-- The morphism `X' ×_{S'} T ⟶ Y' ×_{S'} T` defined by a morphism of descent data. -/
noncomputable def fibHom (h : D ⟶ D') (T : FactorCat g) : fib D T ⟶ fib D' T :=
  pullback.lift (pullback.fst _ _ ≫ tot h) (pullback.snd _ _)
    (by rw [Category.assoc, tot_proj, pullback.condition])

theorem fibHom_fst (h : D ⟶ D') (T : FactorCat g) :
    fibHom h T ≫ pullback.fst _ _ = pullback.fst _ _ ≫ tot h := pullback.lift_fst _ _ _

theorem fibHom_snd (h : D ⟶ D') (T : FactorCat g) :
    fibHom h T ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _

theorem fibHom_naturality (h : D ⟶ D') {T T' : FactorCat g} (k : T ⟶ T') :
    fibMap D k ≫ fibHom h T' = fibHom h T ≫ fibMap D' k := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, comp_fibMap_fst, fibHom_fst, fibHom_fst,
      reassoc_of% fibMap_fst D k, act_tot, reassoc_of% fibHom_snd h T]
  · rw [Category.assoc, Category.assoc, fibMap_snd, fibHom_snd, fibMap_snd,
      reassoc_of% fibHom_snd h T]

theorem fibHom_id (D : DescentDatum g) (T : FactorCat g) : fibHom (𝟙 D) T = 𝟙 _ := by
  have h : tot (𝟙 D) = 𝟙 (total D) := (Over.map g).map_id _
  apply pullback.hom_ext
  · rw [fibHom_fst, h, Category.comp_id, Category.id_comp]
  · rw [fibHom_snd, Category.id_comp]

theorem fibHom_comp (h : D ⟶ D') (h' : D' ⟶ D'') (T : FactorCat g) :
    fibHom (h ≫ h') T = fibHom h T ≫ fibHom h' T := by
  have e : tot (h ≫ h') = tot h ≫ tot h' := (Over.map g).map_comp _ _
  apply pullback.hom_ext
  · rw [fibHom_fst, e, Category.assoc, fibHom_fst, reassoc_of% fibHom_fst h T]
  · rw [fibHom_snd, Category.assoc, fibHom_snd, fibHom_snd]

variable (g) in
/-- The functor from the `S'`-schemes with a descent datum to the cartesian sections. -/
noncomputable def cartesianSectionFunctor : DescentDatum g ⥤ CartesianSection g where
  obj D := ⟨Over.mk (sectionπ D), equifibered_sectionπ D⟩
  map h := ObjectProperty.homMk (Over.homMk
    { app := fun T => fibHom h T
      naturality := fun _ _ k => fibHom_naturality h k }
    (NatTrans.ext (funext fun T => fibHom_snd h T)))
  map_id D := ObjectProperty.hom_ext _ (Over.OverMorphism.ext (NatTrans.ext (funext fun T =>
    fibHom_id D T)))
  map_comp h h' := ObjectProperty.hom_ext _ (Over.OverMorphism.ext (NatTrans.ext (funext fun T =>
    fibHom_comp h h' T)))

end Functor

/-! ### Full faithfulness -/

section FullyFaithful

variable {D D' : DescentDatum g}

/-- The section of `X' ×_{S'} T` over `T` attached to a point `v` of `X'` with values in `T`. -/
noncomputable def ptSection (T : FactorCat g) (v : T.obj ⟶ total D) : T.obj ⟶ fib D T :=
  pullback.lift (D.act v (chosen T)) (𝟙 _)
    (by rw [D.act_comp_structureMap, Category.id_comp])

theorem ptSection_fst (T : FactorCat g) (v : T.obj ⟶ total D) :
    ptSection T v ≫ pullback.fst _ _ = D.act v (chosen T) := pullback.lift_fst _ _ _

theorem ptSection_snd (T : FactorCat g) (v : T.obj ⟶ total D) :
    ptSection T v ≫ pullback.snd _ _ = 𝟙 _ := pullback.lift_snd _ _ _

theorem ptSection_fibMap {U T : FactorCat g} (k : U ⟶ T) (v : T.obj ⟶ total D) :
    ptSection U (k.hom ≫ v) ≫ fibMap D k = k.hom ≫ ptSection T v := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, comp_fibMap_fst, ptSection_fst, ptSection_fst,
      reassoc_of% ptSection_snd U (k.hom ≫ v), D.act_act, D.comp_act]
  · rw [Category.assoc, Category.assoc, fibMap_snd, ptSection_snd,
      reassoc_of% ptSection_snd U (k.hom ≫ v), Category.comp_id]

instance faithful_cartesianSectionFunctor : (cartesianSectionFunctor g).Faithful where
  map_injective {D D'} h h' e := by
    let T : FactorCat g := factorObj (proj D)
    have key (l : D ⟶ D') : D'.act (ptSection T (𝟙 _) ≫ fibHom l T ≫ pullback.fst _ _) (proj D) =
        tot l := by
      rw [fibHom_fst, reassoc_of% ptSection_fst T (𝟙 (total D)), act_tot, D'.act_act,
        Category.id_comp]
      exact act_eq_self D' _ _ (tot_proj l)
    have e' : fibHom h T = fibHom h' T :=
      congrArg (fun k : (cartesianSectionFunctor g).obj D ⟶ (cartesianSectionFunctor g).obj D' =>
        k.hom.left.app T) e
    have e'' : tot h = tot h' := by rw [← key h, ← key h', e']
    refine DescentData.Hom.ext (funext fun _ => Over.OverMorphism.ext ?_)
    exact congrArg (fun k : total D ⟶ total D' => k.left) e''

variable (a : ∀ T : FactorCat g, fib D T ⟶ fib D' T)

/-- The point of `Y'` attached to a point of `X'` by a morphism of cartesian sections. -/
noncomputable def recon (T : FactorCat g) (v : T.obj ⟶ total D) : T.obj ⟶ total D' :=
  D'.act (ptSection T v ≫ a T ≫ pullback.fst _ _) (v ≫ proj D)

variable (ha : ∀ T, a T ≫ pullback.snd _ _ = pullback.snd _ _)
  (hn : ∀ {T T' : FactorCat g} (k : T ⟶ T'), fibMap D k ≫ a T' = a T ≫ fibMap D' k)

include hn in
theorem comp_recon {U T : FactorCat g} (k : U ⟶ T) (v : T.obj ⟶ total D) :
    k.hom ≫ recon a T v = recon a U (k.hom ≫ v) := by
  have h : k.hom ≫ ptSection T v ≫ a T ≫ pullback.fst _ _ =
      (ptSection U (k.hom ≫ v) ≫ a U) ≫ fibMap D' k ≫ pullback.fst _ _ := by
    rw [← reassoc_of% ptSection_fibMap k v, reassoc_of% hn k, Category.assoc]
  rw [recon, D'.comp_act, h, comp_fibMap_fst, D'.act_act, recon, Category.assoc, Category.assoc]

theorem recon_act (T : FactorCat g) (v : T.obj ⟶ total D) (x : T.obj ⟶ Over.mk g) :
    recon a T (D.act v x) = D'.act (recon a T v) x := by
  have h : ptSection T (D.act v x) = ptSection T v := by
    apply pullback.hom_ext
    · rw [ptSection_fst, ptSection_fst, D.act_act]
    · rw [ptSection_snd, ptSection_snd]
  rw [recon, recon, h, D'.act_act, D.act_comp_structureMap]

include ha hn in
theorem fst_recon (T : FactorCat g) :
    recon a (factorObj (pullback.snd (proj D) (chosen T) ≫ chosen T)) (pullback.fst _ _) =
      a T ≫ pullback.fst _ _ := by
  let U : FactorCat g := factorObj (pullback.snd (proj D) (chosen T) ≫ chosen T)
  let k : U ⟶ T := arr (pullback.snd (proj D) (chosen T))
  let s : fib D T ⟶ fib D U := ptSection U (pullback.fst _ _)
  have hs₂ : s ≫ pullback.snd _ _ = 𝟙 _ := ptSection_snd U _
  have hs : s ≫ fibMap D k = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, comp_fibMap_fst, reassoc_of% hs₂, Category.id_comp]
      refine (congrArg (fun z => D.act z _) (ptSection_fst U _)).trans ?_
      rw [D.act_act]
      exact act_eq_self D _ _ pullback.condition
    · rw [Category.assoc, fibMap_snd, reassoc_of% hs₂, Category.id_comp]
      rfl
  have h₁ : a T ≫ pullback.fst _ _ = (s ≫ a U) ≫ fibMap D' k ≫ pullback.fst _ _ := by
    rw [Category.assoc, ← reassoc_of% hn k, reassoc_of% hs]
  rw [h₁, comp_fibMap_fst, Category.assoc, Category.assoc, reassoc_of% ha U, reassoc_of% hs₂]
  exact congrArg (D'.act _) pullback.condition

instance full_cartesianSectionFunctor : (cartesianSectionFunctor g).Full where
  map_surjective {D D'} α := by
    let a (T : FactorCat g) : fib D T ⟶ fib D' T := α.hom.left.app T
    have ha (T : FactorCat g) : a T ≫ pullback.snd _ _ = pullback.snd _ _ :=
      NatTrans.congr_app (Over.w α.hom) T
    have hn {T T' : FactorCat g} (k : T ⟶ T') : fibMap D k ≫ a T' = a T ≫ fibMap D' k :=
      α.hom.left.naturality k
    let H : total D ⟶ total D' := recon a (factorObj (proj D)) (𝟙 _)
    have hH (T : FactorCat g) (v : T.obj ⟶ total D) : v ≫ H = recon a T v :=
      (comp_recon a hn (arr v : T ⟶ factorObj (proj D)) (𝟙 _)).trans
        (congrArg (recon a T) (Category.comp_id v))
    have hp : H ≫ proj D' = proj D := by
      refine (D'.act_comp_structureMap _ _).trans (Category.id_comp _)
    let h₀ : D.over ⟶ D'.over := Over.homMk H.left (congrArg (fun k => k.left) hp)
    have h₀H : (Over.map g).map h₀ = H := Over.OverMorphism.ext rfl
    have hc : ∀ {T : Over S} (v : T ⟶ total D) (x : T ⟶ Over.mk g),
        D.act v x ≫ (Over.map g).map h₀ = D'.act (v ≫ (Over.map g).map h₀) x := fun {T} v x => by
      rw [h₀H, hH (factorObj x), hH (factorObj x)]
      exact recon_act a (factorObj x) v x
    let h : D ⟶ D' :=
      { hom := fun _ => h₀
        comm := fun _ _ => (DescentDatum.hom_comm_iff D D' h₀).2 hc }
    have htot : tot h = H := h₀H
    refine ⟨h, ObjectProperty.hom_ext _ (Over.OverMorphism.ext (NatTrans.ext (funext fun T => ?_)))⟩
    change fibHom h T = a T
    apply pullback.hom_ext
    · rw [fibHom_fst, htot, ← fst_recon a ha hn T]
      exact hH (factorObj (pullback.snd (proj D) (chosen T) ≫ chosen T)) _
    · rw [fibHom_snd, ha]

end FullyFaithful

/-! ### Essential surjectivity -/

section EssSurj

variable {F : FactorCat g ⥤ Over S} {p : F ⟶ (Factors g).ι} (hE : NatTrans.Equifibered p)

/-- The scheme `S'`, as an object of `FactorCat g`. -/
abbrev baseObj (g : S' ⟶ S) : FactorCat g := factorObj (𝟙 (Over.mk g))

/-- The section over `T` of `E(T)` attached to a point `v` of `E(S')` with values in `T`. -/
noncomputable def liftSection {T : Over S} (v : T ⟶ F.obj (baseObj g)) :
    T ⟶ F.obj (factorObj (v ≫ p.app (baseObj g))) :=
  (hE (arr (v ≫ p.app (baseObj g)) : factorObj (v ≫ p.app (baseObj g)) ⟶ baseObj g)).lift
    v (𝟙 T) (Category.id_comp _).symm

/-- The point of `E(S')` over `x` glued to the point `v`. -/
noncomputable def sectionAct {T : Over S} (v : T ⟶ F.obj (baseObj g)) (x : T ⟶ Over.mk g) :
    T ⟶ F.obj (baseObj g) :=
  liftSection hE v ≫ F.map (arr x : factorObj (v ≫ p.app (baseObj g)) ⟶ baseObj g)

theorem app_naturality {T T' : FactorCat g} (k : T ⟶ T') :
    F.map k ≫ p.app T' = p.app T ≫ k.hom := p.naturality k

theorem sectionAct_eq (T : FactorCat g) (t : T.obj ⟶ F.obj T) (ht : t ≫ p.app T = 𝟙 _)
    (y : T.obj ⟶ Over.mk g) (v : T.obj ⟶ F.obj (baseObj g))
    (hv : t ≫ F.map (arr y : T ⟶ baseObj g) = v) (x : T.obj ⟶ Over.mk g) :
    sectionAct hE v x = t ≫ F.map (arr x : T ⟶ baseObj g) := by
  have hy : v ≫ p.app (baseObj g) = y := by
    rw [← hv, Category.assoc, app_naturality, reassoc_of% ht]
    rfl
  subst hy
  have h : liftSection hE v = t := by
    refine (hE (arr (v ≫ p.app (baseObj g)) : T ⟶ baseObj g)).hom_ext ?_ ?_
    · exact ((hE _).lift_fst _ _ _).trans hv.symm
    · exact ((hE _).lift_snd _ _ _).trans ht.symm
  exact congrArg (· ≫ F.map (arr x : T ⟶ baseObj g)) h

theorem liftSection_map {T : Over S} (v : T ⟶ F.obj (baseObj g)) :
    liftSection hE v ≫
      F.map (arr (v ≫ p.app (baseObj g)) : factorObj (v ≫ p.app (baseObj g)) ⟶ baseObj g) = v :=
  (hE _).lift_fst _ _ _

theorem liftSection_app {T : Over S} (v : T ⟶ F.obj (baseObj g)) :
    liftSection hE v ≫ p.app _ = 𝟙 T :=
  (hE _).lift_snd _ _ _

theorem map_arr_comp {T U : FactorCat g} (k : T.obj ⟶ U.obj) (x : U.obj ⟶ Over.mk g) :
    F.map (arr k : T ⟶ U) ≫ F.map (arr x : U ⟶ baseObj g) = F.map (arr (k ≫ x)) :=
  (F.map_comp _ _).symm

theorem comp_sectionAct {T U : Over S} (k : U ⟶ T) (v : T ⟶ F.obj (baseObj g))
    (x : T ⟶ Over.mk g) : k ≫ sectionAct hE v x = sectionAct hE (k ≫ v) (k ≫ x) := by
  let T' : FactorCat g := factorObj (v ≫ p.app (baseObj g))
  let U' : FactorCat g := factorObj (k ≫ v ≫ p.app (baseObj g))
  let k' : U' ⟶ T' := arr k
  have hw : (k ≫ liftSection hE v) ≫ p.app T' = 𝟙 U ≫ k := by
    rw [Category.assoc, liftSection_app, Category.comp_id, Category.id_comp]
  let t : U ⟶ F.obj U' := (hE k').lift (k ≫ liftSection hE v) (𝟙 U) hw
  have ht₁ : t ≫ F.map k' = k ≫ liftSection hE v := (hE k').lift_fst _ _ _
  have ht₂ : t ≫ p.app U' = 𝟙 U := (hE k').lift_snd _ _ _
  have key (z : T ⟶ Over.mk g) : t ≫ F.map (arr (k ≫ z) : U' ⟶ baseObj g) =
      k ≫ liftSection hE v ≫ F.map (arr z : T' ⟶ baseObj g) := by
    rw [← Category.assoc k, ← ht₁, Category.assoc]
    exact congrArg (t ≫ ·) (map_arr_comp (T := U') (U := T') k z).symm
  refine Eq.trans (key x).symm (sectionAct_eq hE U' t ht₂ (k ≫ v ≫ p.app (baseObj g)) (k ≫ v) ?_
    (k ≫ x)).symm
  rw [key, liftSection_map]

theorem sectionAct_app {T : Over S} (v : T ⟶ F.obj (baseObj g)) (x : T ⟶ Over.mk g) :
    sectionAct hE v x ≫ p.app (baseObj g) = x := by
  rw [sectionAct, Category.assoc, app_naturality, reassoc_of% liftSection_app hE v]
  rfl

theorem sectionAct_sectionAct {T : Over S} (v : T ⟶ F.obj (baseObj g)) (x y : T ⟶ Over.mk g) :
    sectionAct hE (sectionAct hE v x) y = sectionAct hE v y :=
  sectionAct_eq hE (factorObj (v ≫ p.app (baseObj g))) (liftSection hE v) (liftSection_app hE v)
    x _ rfl y

theorem sectionAct_self {T : Over S} (v : T ⟶ F.obj (baseObj g)) :
    sectionAct hE v (v ≫ p.app (baseObj g)) = v :=
  liftSection_map hE v

/-- The value at `S'` of a cartesian section, as an `S'`-scheme. -/
abbrev baseValue (p : F ⟶ (Factors g).ι) : Over S' := Over.mk (p.app (baseObj g)).left

/-- The `S`-scheme defined by the value at `S'` of a cartesian section. -/
def baseIso (p : F ⟶ (Factors g).ι) : (Over.map g).obj (baseValue p) ≅ F.obj (baseObj g) :=
  Over.isoMk (Iso.refl _) ((Category.id_comp _).trans (Over.w (p.app (baseObj g))).symm)

theorem baseIso_hom_app (p : F ⟶ (Factors g).ι) :
    (baseIso p).hom ≫ p.app (baseObj g) = structureMap g (baseValue p) :=
  Over.OverMorphism.ext (Category.id_comp _)

theorem baseIso_inv_structureMap (p : F ⟶ (Factors g).ι) :
    (baseIso p).inv ≫ structureMap g (baseValue p) = p.app (baseObj g) := by
  rw [← baseIso_hom_app, Iso.inv_hom_id_assoc]

/-- The descent datum on the value at `S'` of a cartesian section. -/
noncomputable def sectionDescent : DescentStructure (g := g) (baseValue p) :=
  DescentStructure.ofAct
    (fun v x => sectionAct hE (v ≫ (baseIso p).hom) x ≫ (baseIso p).inv)
    (fun k v x => by rw [← Category.assoc, comp_sectionAct, Category.assoc])
    (fun v x => by rw [Category.assoc, baseIso_inv_structureMap, sectionAct_app])
    (fun v x y => by
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, sectionAct_sectionAct])
    (fun v => by
      rw [← baseIso_hom_app, ← Category.assoc, sectionAct_self, Category.assoc, Iso.hom_inv_id,
        Category.comp_id])

theorem sectionDescent_act {T : Over S} (v : T ⟶ (Over.map g).obj (baseValue p))
    (x : T ⟶ Over.mk g) : (sectionDescent hE).datum.act v x =
      sectionAct hE (v ≫ (baseIso p).hom) x ≫ (baseIso p).inv :=
  DescentStructure.ofAct_act _ _ _ _ _ v x

/-- The cartesian section `E` is the one defined by its value at `S'`. -/
noncomputable def sectionIso (T : FactorCat g) : F.obj T ≅ fib (sectionDescent hE).datum T where
  hom := pullback.lift (F.map (arr (chosen T) : T ⟶ baseObj g) ≫ (baseIso p).inv) (p.app T) (by
    refine (Category.assoc _ _ _).trans
      ((congrArg _ (baseIso_inv_structureMap p)).trans (app_naturality _)))
  inv := (hE (arr (chosen T) : T ⟶ baseObj g)).lift (pullback.fst _ _ ≫ (baseIso p).hom)
    (pullback.snd _ _) (by
      refine (Category.assoc _ _ _).trans ((congrArg _ (baseIso_hom_app p)).trans ?_)
      exact pullback.condition)
  hom_inv_id := by
    refine (hE (arr (chosen T) : T ⟶ baseObj g)).hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg _ (IsPullback.lift_fst _ _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (baseIso p).hom) (pullback.lift_fst _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg _ (baseIso p).inv_hom_id).trans ?_)
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · rw [Category.assoc, IsPullback.lift_snd, pullback.lift_snd, Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg _ (pullback.lift_fst _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (baseIso p).inv) (IsPullback.lift_fst _ _ _ _)).trans ?_)
      refine (Category.assoc _ _ _).trans ((congrArg _ (baseIso p).hom_inv_id).trans ?_)
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · rw [Category.assoc, pullback.lift_snd, IsPullback.lift_snd, Category.id_comp]

theorem sectionIso_naturality {T T' : FactorCat g} (k : T ⟶ T') :
    F.map k ≫ (sectionIso hE T').hom =
      (sectionIso hE T).hom ≫ fibMap (sectionDescent hE).datum k := by
  have h₁ (T : FactorCat g) : (sectionIso hE T).hom ≫ pullback.fst _ _ =
      F.map (arr (chosen T) : T ⟶ baseObj g) ≫ (baseIso p).inv := pullback.lift_fst _ _ _
  have h₂ (T : FactorCat g) : (sectionIso hE T).hom ≫ pullback.snd _ _ = p.app T :=
    pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, comp_fibMap_fst, h₁, h₁, reassoc_of% h₂ T]
    refine Eq.trans ?_ (sectionDescent_act hE _ _).symm
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (baseIso p).inv) ?_)
    let U : FactorCat g := factorObj (p.app T ≫ chosen T)
    let l : U ⟶ T := arr (p.app T)
    let t : F.obj T ⟶ F.obj U := (hE l).lift (𝟙 _) (𝟙 _) rfl
    have ht₁ : t ≫ F.map l = 𝟙 _ := (hE l).lift_fst _ _ _
    have ht₂ : t ≫ p.app U = 𝟙 _ := (hE l).lift_snd _ _ _
    have key (z : T.obj ⟶ Over.mk g) : t ≫ F.map (arr (p.app T ≫ z) : U ⟶ baseObj g) =
        F.map (arr z : T ⟶ baseObj g) :=
      (congrArg (t ≫ ·) (map_arr_comp (T := U) (U := T) (p.app T) z).symm).trans
        ((reassoc_of% ht₁) _)
    refine Eq.trans ?_ (sectionAct_eq hE U t ht₂ _ _ (key (chosen T)) _).symm
    exact (map_arr_comp k.hom (chosen T')).trans (key (k.hom ≫ chosen T')).symm
  · rw [Category.assoc, Category.assoc, fibMap_snd, h₂, reassoc_of% h₂ T, app_naturality]

end EssSurj

instance essSurj_cartesianSectionFunctor : (cartesianSectionFunctor g).EssSurj where
  mem_essImage E := by
    have hE : NatTrans.Equifibered E.obj.hom := E.property
    refine ⟨(sectionDescent hE).datum, ⟨(ObjectProperty.isoMk _ (Over.isoMk
      (NatIso.ofComponents (fun T => sectionIso hE T) fun k => sectionIso_naturality hE k)
      (NatTrans.ext (funext fun T => ?_)))).symm⟩⟩
    exact pullback.lift_snd _ _ _

variable (g) in
/-- 3ULFIl_2Wis-21346 (5:55:46) [prop] Let `g : S' ⟶ S` be a morphism of schemes. The category of
the `S'`-schemes with a descent datum relative to `g` is equivalent to the category of the cartesian
sections of the fibred category of relative schemes over the full subcategory of the `S`-schemes `T`
which factor through `S'`. -/
@[buffalo "3ULFIl_2Wis-21346"]
theorem prop_21346_sections : (cartesianSectionFunctor g).IsEquivalence where

end Buffalo.AG.Part09
