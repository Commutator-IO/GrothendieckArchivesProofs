/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.AssociatedModules
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the tensor product of modules in a topos

Let `O` be a commutative ring of a topos `E`, and `N`, `M` two `O`-modules. The tensor product
`N ⊗ M` (`tens`) is the module associated to the presheaf `c ↦ N(c) ⊗ M(c)` on a small full
generating subcategory `C` of `E`. The bilinear map `N × M → N ⊗ M` is given on the points of `E`
(`tmulPt`, `isBilinear_tmulPt`), and it is universal (`existsUnique_tens_desc`): so the tensor
product does not depend on `C`. A linear morphism `N → P` defines `N ⊗ M → P ⊗ M` (`tensMap`).

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 4:47:21
-/

@[expose] public section

universe v u

open CategoryTheory Limits Opposite TensorProduct

namespace Buffalo.Topos.FlatObj

open Buffalo.Topos.Exactness

attribute [local instance] RingStr.ring AbStr.grp ModStr.mod PMod.grp PMod.mod

variable {E : Type u} [Category.{v} E] {C : Type v} [SmallCategory C] {i : C ⥤ E}

variable {O : E} [RingStr O] (N M : E) [AbStr N] [ModStr O N] [AbStr M] [ModStr O M]

lemma tRes_smul {S T : E} (s : S ⟶ T) (a : T ⟶ O) (z : (T ⟶ N) ⊗[T ⟶ O] (T ⟶ M)) :
    tRes O M N s (a • z) = (s ≫ a) • tRes O M N s z := by
  induction z with
  | tmul x m => simp only [TensorProduct.smul_tmul', tRes_tmul, ModStr.comp_smul]
  | add z z' h h' => rw [smul_add, map_add, map_add, smul_add, h, h']

lemma tRes_id {T : E} (z : (T ⟶ N) ⊗[T ⟶ O] (T ⟶ M)) : tRes O M N (𝟙 T) z = z := by
  induction z with
  | tmul x m => simp only [tRes_tmul, Category.id_comp]
  | add z z' h h' => rw [map_add, h, h']

variable (i O) in
/-- The presheaf of the tensor products of the modules of points. -/
noncomputable def tensPMod : PMod i O where
  val :=
    { obj := fun c => (i.obj c.unop ⟶ N) ⊗[i.obj c.unop ⟶ O] (i.obj c.unop ⟶ M)
      map := fun f => ↾tRes O M N (i.map f.unop)
      map_id := fun c => ConcreteCategory.hom_ext _ _ fun z =>
        (congrArg (fun k => tRes O M N k z) (i.map_id c.unop)).trans (tRes_id N M z)
      map_comp := fun f g => ConcreteCategory.hom_ext _ _ fun z =>
        (congrArg (fun k => tRes O M N k z) (i.map_comp g.unop f.unop)).trans
          (tRes_tRes _ _ z).symm }
  grp c := inferInstanceAs (AddCommGroup ((i.obj c ⟶ N) ⊗[i.obj c ⟶ O] (i.obj c ⟶ M)))
  mod c := inferInstanceAs (Module (i.obj c ⟶ O) ((i.obj c ⟶ N) ⊗[i.obj c ⟶ O] (i.obj c ⟶ M)))
  map_add f x y := (tRes O M N (i.map f)).map_add x y
  map_smul f a x := tRes_smul N M (i.map f) a x

variable (O) in
/-- The bilinear maps `N × M → Y`, given on the points. -/
structure IsBilinear {Y : E} [AbStr Y] [ModStr O Y]
    (b : ∀ {T : E}, (T ⟶ N) → (T ⟶ M) → (T ⟶ Y)) : Prop where
  /-- compatibility with the change of `T` -/
  comp : ∀ {S T : E} (s : S ⟶ T) (x : T ⟶ N) (m : T ⟶ M), b (s ≫ x) (s ≫ m) = s ≫ b x m
  add_left : ∀ {T : E} (x x' : T ⟶ N) (m : T ⟶ M), b (x + x') m = b x m + b x' m
  add_right : ∀ {T : E} (x : T ⟶ N) (m m' : T ⟶ M), b x (m + m') = b x m + b x m'
  smul_left : ∀ {T : E} (a : T ⟶ O) (x : T ⟶ N) (m : T ⟶ M), b (a • x) m = a • b x m
  smul_right : ∀ {T : E} (a : T ⟶ O) (x : T ⟶ N) (m : T ⟶ M), b x (a • m) = a • b x m

variable [i.Full] (hi : Generates i) [HasFiniteLimits E] [i.Faithful] (hE : GiraudAxioms E)

variable (O) in
/-- The tensor product of two modules of a topos. -/
noncomputable def tens : E := (tensPMod i O N M).assoc hi hE

noncomputable instance : AbStr (tens O N M hi hE) :=
  inferInstanceAs (AbStr ((tensPMod i O N M).assoc hi hE))

noncomputable instance : ModStr O (tens O N M hi hE) :=
  inferInstanceAs (ModStr O ((tensPMod i O N M).assoc hi hE))

variable (O) in
/-- The linear map from the tensor products of the modules of points to the points of the tensor
product. -/
noncomputable def tensPt (c : C) : (i.obj c ⟶ N) ⊗[i.obj c ⟶ O] (i.obj c ⟶ M) →ₗ[(i.obj c ⟶ O)]
    (i.obj c ⟶ tens O N M hi hE) := (tensPMod i O N M).unit hi hE c

lemma tensPt_map {c d : C} (f : d ⟶ c) (z : (i.obj c ⟶ N) ⊗[i.obj c ⟶ O] (i.obj c ⟶ M)) :
    tensPt O N M hi hE d (tRes O M N (i.map f) z) = i.map f ≫ tensPt O N M hi hE c z :=
  (tensPMod i O N M).unit_map hi hE f z

lemma tensPt_locInj {c : C} (z : (i.obj c ⟶ N) ⊗[i.obj c ⟶ O] (i.obj c ⟶ M))
    (h : tensPt O N M hi hE c z = 0) : LocC i fun _ f => tRes O M N (i.map f) z = 0 :=
  (tensPMod i O N M).unit_locInj hi hE z h

lemma tensPt_locSurj {c : C} (y : i.obj c ⟶ tens O N M hi hE) :
    LocC i fun d f => ∃ z, tensPt O N M hi hE d z = i.map f ≫ y :=
  (tensPMod i O N M).unit_locSurj hi hE y

include hi hE in
/-- A compatible family of points on the generators comes from a point. -/
lemma exists_of_family {T X : E} (h : ∀ c : C, (i.obj c ⟶ T) → (i.obj c ⟶ X))
    (hh : ∀ {c d : C} (f : d ⟶ c) (k : i.obj c ⟶ T), h d (i.map f ≫ k) = i.map f ≫ h c k) :
    ∃ t : T ⟶ X, ∀ (c : C) (k : i.obj c ⟶ T), k ≫ t = h c k := by
  let φ : (toSheaf hE hi).obj T ⟶ (toSheaf hE hi).obj X :=
    ⟨{ app := fun c => ↾h c.unop
       naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ fun k => hh f.unop k }⟩
  obtain ⟨t, ht⟩ := (toSheaf hE hi).map_surjective φ
  exact ⟨t, fun c k => ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun k => k.hom) ht) (op c)) k⟩

section Tmul

variable {N M}

lemma exists_tmulPt {T : E} (x : T ⟶ N) (m : T ⟶ M) : ∃ t : T ⟶ tens O N M hi hE,
    ∀ (c : C) (k : i.obj c ⟶ T), k ≫ t = tensPt O N M hi hE c ((k ≫ x) ⊗ₜ (k ≫ m)) :=
  exists_of_family hi hE (fun c k => tensPt O N M hi hE c ((k ≫ x) ⊗ₜ (k ≫ m))) fun f k => by
    rw [← tensPt_map, tRes_tmul, Category.assoc, Category.assoc]

variable (O) in
/-- The point `x ⊗ m` of the tensor product. -/
noncomputable def tmulPt {T : E} (x : T ⟶ N) (m : T ⟶ M) : T ⟶ tens O N M hi hE :=
  (exists_tmulPt hi hE x m).choose

lemma comp_tmulPt {T : E} (x : T ⟶ N) (m : T ⟶ M) {c : C} (k : i.obj c ⟶ T) :
    k ≫ tmulPt O hi hE x m = tensPt O N M hi hE c ((k ≫ x) ⊗ₜ (k ≫ m)) :=
  (exists_tmulPt hi hE x m).choose_spec c k

lemma tensPt_tmul {c : C} (x : i.obj c ⟶ N) (m : i.obj c ⟶ M) :
    tensPt O N M hi hE c (x ⊗ₜ m) = tmulPt O hi hE x m := by
  have h := comp_tmulPt (O := O) hi hE x m (𝟙 _)
  rw [Category.id_comp, Category.id_comp, Category.id_comp] at h
  exact h.symm

variable (O N M) in
/-- The map `(x, m) ↦ x ⊗ m` is bilinear. -/
theorem isBilinear_tmulPt : IsBilinear O N M fun x m => tmulPt O hi hE x m where
  comp s x m := hi _ _ _ _ fun c k => by
    rw [comp_tmulPt, ← Category.assoc k s, ← Category.assoc k s, ← Category.assoc k s, comp_tmulPt]
  add_left x x' m := hi _ _ _ _ fun c k => by
    rw [comp_tmulPt, AbStr.comp_add, AbStr.comp_add, comp_tmulPt, comp_tmulPt,
      TensorProduct.add_tmul, map_add]
  add_right x m m' := hi _ _ _ _ fun c k => by
    rw [comp_tmulPt, AbStr.comp_add, AbStr.comp_add, comp_tmulPt, comp_tmulPt,
      TensorProduct.tmul_add, map_add]
  smul_left a x m := hi _ _ _ _ fun c k => by
    rw [comp_tmulPt, ModStr.comp_smul, ModStr.comp_smul, comp_tmulPt, ← TensorProduct.smul_tmul',
      map_smul]
  smul_right a x m := hi _ _ _ _ fun c k => by
    rw [comp_tmulPt, ModStr.comp_smul, ModStr.comp_smul, comp_tmulPt, TensorProduct.tmul_smul,
      map_smul]

/-- Two linear morphisms out of the tensor product are equal if they agree on the `x ⊗ m`. -/
lemma tens_ext {Y : E} [AbStr Y] [ModStr O Y] {t t' : tens O N M hi hE ⟶ Y} (ht : IsLinear O t)
    (ht' : IsLinear O t') (h : ∀ {c : C} (x : i.obj c ⟶ N) (m : i.obj c ⟶ M),
      tmulPt O hi hE x m ≫ t = tmulPt O hi hE x m ≫ t') : t = t' :=
  (tensPMod i O N M).assoc_ext hi hE fun {c} z => by
    have h1 : (ht.app _).comp (tensPt O N M hi hE c) = (ht'.app _).comp (tensPt O N M hi hE c) :=
      TensorProduct.ext' fun x m => by
        change tensPt O N M hi hE c _ ≫ t = tensPt O N M hi hE c _ ≫ t'
        rw [tensPt_tmul, h]
    exact LinearMap.congr_fun h1 z

/-- The tensor product `N ⊗ M` of two modules of a topos is universal for the bilinear maps out of
`N × M`. -/
theorem existsUnique_tens_desc {Y : E} [AbStr Y] [ModStr O Y]
    {b : ∀ {T : E}, (T ⟶ N) → (T ⟶ M) → (T ⟶ Y)} (hb : IsBilinear O N M b) :
    ∃! t : tens O N M hi hE ⟶ Y, IsLinear O t ∧
      ∀ {T : E} (x : T ⟶ N) (m : T ⟶ M), tmulPt O hi hE x m ≫ t = b x m := by
  let g : ∀ c : C, (i.obj c ⟶ N) ⊗[i.obj c ⟶ O] (i.obj c ⟶ M) →ₗ[(i.obj c ⟶ O)] (i.obj c ⟶ Y) :=
    fun c => TensorProduct.lift (LinearMap.mk₂ (i.obj c ⟶ O) (fun x m => b x m) hb.add_left
      hb.smul_left hb.add_right hb.smul_right)
  have hg : ∀ {c d : C} (f : d ⟶ c) (z : (i.obj c ⟶ N) ⊗[i.obj c ⟶ O] (i.obj c ⟶ M)),
      g d (tRes O M N (i.map f) z) = i.map f ≫ g c z := fun {c d} f z => by
    induction z with
    | tmul x m => exact hb.comp _ x m
    | add z z' h h' => rw [map_add, map_add, map_add, AbStr.comp_add, h, h']
  obtain ⟨t, ht, ht'⟩ := (tensPMod i O N M).exists_desc hi hE g hg
  have h1 : ∀ {T : E} (x : T ⟶ N) (m : T ⟶ M), tmulPt O hi hE x m ≫ t = b x m := fun x m =>
    hi _ _ _ _ fun c k => by
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t)
        (comp_tmulPt hi hE x m k)).trans ?_)
      exact (ht' c _).trans (hb.comp k x m)
  refine ⟨t, ⟨ht, h1⟩, fun t' ⟨h2, h3⟩ => tens_ext hi hE h2 ht fun x m => ?_⟩
  rw [h1, h3]

end Tmul

/-! ## The morphism defined by a linear morphism -/

section Map

variable {N} {P : E} [AbStr P] [ModStr O P] {j : N ⟶ P} (hj : IsLinear O j)

include hj in
lemma isBilinear_map : IsBilinear O N M fun x m => tmulPt O hi hE (x ≫ j) m where
  comp s x m := by
    rw [Category.assoc]
    exact (isBilinear_tmulPt O P M hi hE).comp s _ m
  add_left x x' m := by rw [hj.add]; exact (isBilinear_tmulPt O P M hi hE).add_left _ _ m
  add_right x m m' := (isBilinear_tmulPt O P M hi hE).add_right _ m m'
  smul_left a x m := by rw [hj.smul]; exact (isBilinear_tmulPt O P M hi hE).smul_left a _ m
  smul_right a x m := (isBilinear_tmulPt O P M hi hE).smul_right a _ m

/-- The linear morphism `N ⊗ M ⟶ P ⊗ M` defined by a linear morphism `j : N ⟶ P`. -/
noncomputable def tensMap : tens O N M hi hE ⟶ tens O P M hi hE :=
  (existsUnique_tens_desc hi hE (isBilinear_map M hi hE hj)).choose

lemma isLinear_tensMap : IsLinear O (tensMap M hi hE hj) :=
  (existsUnique_tens_desc hi hE (isBilinear_map M hi hE hj)).choose_spec.1.1

@[reassoc]
lemma tmulPt_tensMap {T : E} (x : T ⟶ N) (m : T ⟶ M) :
    tmulPt O hi hE x m ≫ tensMap M hi hE hj = tmulPt O hi hE (x ≫ j) m :=
  (existsUnique_tens_desc hi hE (isBilinear_map M hi hE hj)).choose_spec.1.2 x m

lemma tensPt_tensMap {c : C} (z : (i.obj c ⟶ N) ⊗[i.obj c ⟶ O] (i.obj c ⟶ M)) :
    tensPt O N M hi hE c z ≫ tensMap M hi hE hj =
      tensPt O P M hi hE c ((hj.app _).rTensor (i.obj c ⟶ M) z) := by
  have h1 : ((isLinear_tensMap M hi hE hj).app _).comp (tensPt O N M hi hE c) =
      (tensPt O P M hi hE c).comp ((hj.app _).rTensor (i.obj c ⟶ M)) :=
    TensorProduct.ext' fun x m => by
      change tensPt O N M hi hE c _ ≫ _ = tensPt O P M hi hE c _
      rw [tensPt_tmul, tmulPt_tensMap]
      exact (tensPt_tmul hi hE _ m).symm
  exact LinearMap.congr_fun h1 z

lemma tensMap_id (h : IsLinear O (𝟙 N)) : tensMap M hi hE h = 𝟙 _ :=
  tens_ext hi hE (isLinear_tensMap M hi hE h)
    ⟨fun _ _ => by simp only [Category.comp_id], fun _ _ => by simp only [Category.comp_id]⟩
    fun x m => by rw [tmulPt_tensMap, Category.comp_id, Category.comp_id]

lemma tensMap_comp {P' : E} [AbStr P'] [ModStr O P'] {j' : P ⟶ P'} (hj' : IsLinear O j')
    (h : IsLinear O (j ≫ j')) :
    tensMap M hi hE h = tensMap M hi hE hj ≫ tensMap M hi hE hj' :=
  tens_ext hi hE (isLinear_tensMap M hi hE h)
    ⟨fun _ _ => by
        rw [← Category.assoc, (isLinear_tensMap M hi hE hj).add, (isLinear_tensMap M hi hE hj').add]
        simp only [Category.assoc],
      fun _ _ => by
        rw [← Category.assoc, (isLinear_tensMap M hi hE hj).smul,
          (isLinear_tensMap M hi hE hj').smul]
        simp only [Category.assoc]⟩
    fun x m => by rw [tmulPt_tensMap, tmulPt_tensMap_assoc, tmulPt_tensMap, Category.assoc]

end Map

end Buffalo.Topos.FlatObj
