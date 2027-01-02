/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposContractedProduct
public import Buffalo.CategoryTheory.ToposClassifiedPoints
public import Buffalo.CategoryTheory.ToposDiaconescu
import Grothendieck.Attr

/-!
# Buffalo, topos theory: torsors under a group object of a base topos are classified

Let `G` be a group object of a topos `S` and `B_G` the topos of the objects of `S` with an action
of `G`. Let `f : X → S` be a morphism of topoi, given by its inverse image `F : S ⥤ X`. We prove
that the category of the morphisms `X → B_G` over `S` is equivalent to the category of the torsors
of `X` under the group object `F(G)`. A morphism over `S` is given by an inverse image
`u : B_G ⥤ X` with an isomorphism between `F` and the restriction of `u` to the objects with trivial
action. The torsor attached to `u` is the image of `G` acting on itself by left translations, and
the morphism attached to a torsor `P` is `A ↦ P ×^{F(G)} F(A)`, the contracted product.

## Main results

* `mapAct`: the functor `B_G ⥤ B_{F(G)}` induced by `F`;
* `OverInvIm`: the category of the morphisms `X → B_G` over `S`, by their inverse images;
* `torsorOf`: the functor to the torsors; `torsorsClassifiedOver`: it is an equivalence;
* `torsorsClassifiedOver_inverse`: the quasi-inverse is given by the contracted product.

## References

* Alexander Grothendieck, *Topos theory*, course at SUNY Buffalo, 1973.
-/

@[expose] public section

universe v w w'

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Obj

namespace Buffalo.Topos.Classify

open Buffalo.Topos.Part02 Buffalo.Topos.Exactness

noncomputable section

variable {S : Type w} [Category.{v} S] [CartesianMonoidalCategory S]
variable {X : Type w'} [Category.{v} X] [CartesianMonoidalCategory X]
variable (F : S ⥤ X) [F.Monoidal] {G : S} [GrpObj G]

/-! ## The image of an object with an action -/

section MapAct

omit [GrpObj G] in
lemma exists_tensor {Y Z : S} {T : X} (y : T ⟶ F.obj Y) (z : T ⟶ F.obj Z) :
    ∃ t : T ⟶ F.obj (Y ⊗ Z), t ≫ F.map (fst Y Z) = y ∧ t ≫ F.map (snd Y Z) = z :=
  ⟨lift y z ≫ Functor.LaxMonoidal.μ F Y Z, by simp, by simp⟩

/-- The morphism `F(G) × F(A) ⟶ F(A)` induced by an action of `G` on `A`. -/
def mapActMap (A : ActObj G) : F.obj G ⊗ F.obj A.A ⟶ F.obj A.A :=
  Functor.LaxMonoidal.μ F G A.A ≫ F.map (actMap A)

lemma pt_mapActMap (A : ActObj G) {T' : S} {T : X} (z : T ⟶ F.obj T') (t : T' ⟶ G)
    (x : T' ⟶ A.A) : lift (z ≫ F.map t) (z ≫ F.map x) ≫ mapActMap F A = z ≫ F.map (sm A t x) := by
  rw [mapActMap, ← comp_lift, Category.assoc, Functor.Monoidal.lift_μ_assoc, ← F.map_comp]
  rfl

/-- The image by `F` of an object with an action of `G`, with the induced action of `F(G)`. -/
def mapActObj (A : ActObj G) : ActObj (F.obj G) :=
  ActObj.ofPoints (F.obj A.A) (mapActMap F A)
    (fun {T} x => by
      have h := pt_mapActMap F A x 1 (𝟙 _)
      rwa [Functor.map_one, MonObj.comp_one, F.map_id, Category.comp_id, one_sm, F.map_id,
        Category.comp_id] at h)
    (fun {T} s t x => by
      obtain ⟨y, rfl, rfl⟩ := exists_tensor F t x
      obtain ⟨z, rfl, rfl⟩ := exists_tensor F s y
      simp only [Category.assoc, ← F.map_comp]
      rw [← MonObj.comp_mul, ← Functor.map_mul, pt_mapActMap, pt_mapActMap, pt_mapActMap, mul_sm])

lemma sm_mapActObj (A : ActObj G) {T' : S} {T : X} (z : T ⟶ F.obj T') (t : T' ⟶ G)
    (x : T' ⟶ A.A) :
    sm (mapActObj F A) (z ≫ F.map t) (z ≫ F.map x) = z ≫ F.map (sm A t x) :=
  pt_mapActMap F A z t x

lemma sm_mapActObj_comp {A B : ActObj G} (f : A ⟶ B) {T : X} (t : T ⟶ F.obj G)
    (x : T ⟶ F.obj A.A) :
    sm (mapActObj F A) t x ≫ F.map f.f = sm (mapActObj F B) t (x ≫ F.map f.f) := by
  obtain ⟨z, rfl, rfl⟩ := exists_tensor F t x
  refine (congrArg (· ≫ F.map f.f) (sm_mapActObj F A z _ _)).trans ?_
  refine Eq.trans ?_ ((sm_mapActObj F B z (fst G A.A) (snd G A.A ≫ f.f)).symm.trans ?_)
  · rw [← sm_comp, F.map_comp, Category.assoc]
  · exact congrArg (sm (mapActObj F B) _) ((congrArg (z ≫ ·) (F.map_comp _ _)).trans
      (Category.assoc _ _ _).symm)

variable (G) in
/-- The functor from the objects with an action of `G` to the objects with an action of `F(G)`. -/
def mapAct : ActObj G ⥤ ActObj (F.obj G) where
  obj := mapActObj F
  map {A B} f := ActObj.homMk (X := mapActObj F A) (Y := mapActObj F B) (F.map f.f)
    (sm_mapActObj_comp F f)
  map_id A := Monad.Algebra.Hom.ext (F.map_id A.A)
  map_comp f g := Monad.Algebra.Hom.ext (F.map_comp f.f g.f)

/-- The object underlying the image is the image of the underlying object. -/
def mapActForget : mapAct F G ⋙ (actMonad (F.obj G)).forget ≅ (actMonad G).forget ⋙ F :=
  Iso.refl _

lemma sm_mapAct_trivial {Y : S} {T : X} (t : T ⟶ F.obj G) (x : T ⟶ F.obj Y) :
    sm (mapActObj F ((trivialAct G).obj Y)) t x = x := by
  obtain ⟨z, rfl, rfl⟩ := exists_tensor F t x
  refine (sm_mapActObj F ((trivialAct G).obj Y) z _ _).trans ?_
  exact congrArg (fun k => z ≫ F.map k) (lift_snd _ _)

/-- The image of an object with trivial action has trivial action. -/
def mapActTrivial : trivialAct G ⋙ mapAct F G ≅ F ⋙ trivialAct (F.obj G) :=
  NatIso.ofComponents (fun Y =>
    { hom := ActObj.homMk (X := (mapAct F G).obj ((trivialAct G).obj Y))
        (Y := (trivialAct (F.obj G)).obj (F.obj Y)) (𝟙 (F.obj Y)) fun t x =>
          (Category.comp_id _).trans ((sm_mapAct_trivial F t x).trans
            ((Category.comp_id x).symm.trans (lift_snd _ _).symm))
      inv := ActObj.homMk (X := (trivialAct (F.obj G)).obj (F.obj Y))
        (Y := (mapAct F G).obj ((trivialAct G).obj Y)) (𝟙 (F.obj Y)) fun t x =>
          (Category.comp_id _).trans ((lift_snd t x).trans ((Category.comp_id x).symm.trans
            (sm_mapAct_trivial F t _).symm))
      hom_inv_id := Monad.Algebra.Hom.ext (Category.comp_id (𝟙 (F.obj Y)))
      inv_hom_id := Monad.Algebra.Hom.ext (Category.comp_id (𝟙 (F.obj Y))) })
    fun f => by ext; exact (Category.comp_id _).trans (Category.id_comp _).symm

theorem mapAct_preservesColimits (hS : IsGiraudTopos S) (hX : IsGiraudTopos X)
    [PreservesColimitsOfSize.{v, v} F] :
    PreservesColimitsOfSize.{v, v} (mapAct F G) := by
  have := forget_preservesColimits G hS
  have h : PreservesColimitsOfSize.{v, v} (mapAct F G ⋙ (actMonad (F.obj G)).forget) :=
    inferInstanceAs (PreservesColimitsOfSize.{v, v} ((actMonad G).forget ⋙ F))
  have := actMonad_preservesColimits (F.obj G) hX
  exact preservesColimits_of_reflects_of_preserves _ (actMonad (F.obj G)).forget

theorem mapAct_preservesFiniteLimits (hS : IsGiraudTopos S) [PreservesFiniteLimits F] :
    PreservesFiniteLimits (mapAct F G) := by
  have := (forget_faithful_preserves G hS).2.1
  have : PreservesLimitsOfSize.{0, 0} (actMonad G).forget :=
    preservesLimitsOfSize_shrink.{0, v, 0, v} _
  refine ⟨fun J _ _ => ?_⟩
  have h : PreservesLimitsOfShape J (mapAct F G ⋙ (actMonad (F.obj G)).forget) :=
    inferInstanceAs (PreservesLimitsOfShape J ((actMonad G).forget ⋙ F))
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (actMonad (F.obj G)).forget

end MapAct

/-! ## The universal torsor -/

section Universal

/-- The product `G × Y`, where `G` acts by left translations on the first factor. -/
def transl (Y : S) : ActObj G :=
  ActObj.ofPoints (G ⊗ Y) (lift (fst _ _ * (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _))
    (fun x => by rw [comp_lift, MonObj.comp_mul]; ext <;> simp)
    (fun s t x => by simp only [comp_lift, MonObj.comp_mul]; ext <;> simp [mul_assoc])

lemma sm_transl {Y T : S} (t g : T ⟶ G) (y : T ⟶ Y) :
    sm (transl (G := G) Y) t (lift g y) = lift (t * g) y := by
  have h : lift t (lift g y) ≫ lift (fst G (G ⊗ Y) * (snd G (G ⊗ Y) ≫ fst G Y))
      (snd G (G ⊗ Y) ≫ snd G Y) = lift (t * g) y := by
    rw [comp_lift, MonObj.comp_mul]
    simp
  exact h

variable (G) in
/-- The group object `G` acting on itself by left translations: the universal torsor. -/
def univ : ActObj G := ActObj.ofPoints G μ[G]
  (fun x => (Hom.mul_def 1 x).symm.trans (one_mul x))
  (fun s t x => (Hom.mul_def _ x).symm.trans ((mul_assoc s t x).trans
    ((Hom.mul_def s _).trans (congrArg (fun k => lift s k ≫ μ[G]) (Hom.mul_def t x)))))

lemma sm_univ {T : S} (t g : T ⟶ G) : sm (univ G) t g = t * g := (Hom.mul_def t g).symm

lemma sm_trivial {Y T : S} (t : T ⟶ G) (y : T ⟶ Y) : sm ((trivialAct G).obj Y) t y = y :=
  lift_snd t y

variable (G) in
/-- The projection of `G × Y` to `G`. -/
def translFst (Y : S) : transl (G := G) Y ⟶ univ G :=
  ActObj.homMk (X := transl Y) (Y := univ G) (fst G Y) fun {T} t (x : T ⟶ G ⊗ Y) => by
    obtain ⟨g, y, rfl⟩ : ∃ g y, x = lift g y := ⟨_, _, lift_eta x⟩
    exact (congrArg (· ≫ fst G Y) (sm_transl t g y)).trans ((lift_fst _ _).trans
      ((congrArg (sm (univ G) t) (lift_fst g y)).trans (sm_univ t g)).symm)

variable (G) in
/-- The projection of `G × Y` to `Y`, with trivial action. -/
def translSnd (Y : S) : transl (G := G) Y ⟶ (trivialAct G).obj Y :=
  ActObj.homMk (X := transl Y) (Y := (trivialAct G).obj Y) (snd G Y)
    fun {T} t (x : T ⟶ G ⊗ Y) => by
    obtain ⟨g, y, rfl⟩ : ∃ g y, x = lift g y := ⟨_, _, lift_eta x⟩
    exact (congrArg (· ≫ snd G Y) (sm_transl t g y)).trans ((lift_snd _ _).trans
      ((congrArg (sm ((trivialAct G).obj Y) t) (lift_snd g y)).trans (sm_trivial t y)).symm)

/-- The action of `G` on `A`, as an equivariant morphism `G × A ⟶ A`. -/
def translAct (A : ActObj G) : transl (G := G) A.A ⟶ A :=
  ActObj.homMk (X := transl A.A) (Y := A) (actMap A) fun {T} t (x : T ⟶ G ⊗ A.A) => by
    obtain ⟨g, y, rfl⟩ : ∃ g y, x = lift g y := ⟨_, _, lift_eta x⟩
    exact (congrArg (· ≫ actMap A) (sm_transl t g y)).trans (mul_sm A t g y)

/-- An equivariant morphism to `G × Y`, from its two components. -/
def translMk {B : ActObj G} {Y : S} (e : B.A ⟶ G) (y : B.A ⟶ Y)
    (he : ∀ {T : S} (t : T ⟶ G) (x : T ⟶ B.A), sm B t x ≫ e = t * (x ≫ e))
    (hy : ∀ {T : S} (t : T ⟶ G) (x : T ⟶ B.A), sm B t x ≫ y = x ≫ y) : B ⟶ transl (G := G) Y :=
  ActObj.homMk (X := B) (Y := transl Y) (lift e y) fun t x =>
    ((comp_lift _ _ _).trans (congrArg₂ lift (he t x) (hy t x))).trans
      ((sm_transl _ _ _).symm.trans (congrArg (sm (transl Y) t) (comp_lift _ _ _).symm))

/-- An equivariant morphism to `G`, as a morphism of the base topos. -/
def grade {B : ActObj G} (e : B ⟶ univ G) : B.A ⟶ G := e.f

lemma sm_grade {B : ActObj G} (e : B ⟶ univ G) {T : S} (t : T ⟶ G) (x : T ⟶ B.A) :
    sm B t x ≫ grade e = t * (x ≫ grade e) := (sm_comp e t x).trans (sm_univ _ _)

lemma act_inv_invariant {A B : ActObj G} (e : B ⟶ univ G) (f : B ⟶ A) {T : S} (t : T ⟶ G)
    (x : T ⟶ B.A) : sm B t x ≫ sm A (grade e)⁻¹ f.f = x ≫ sm A (grade e)⁻¹ f.f := by
  rw [comp_sm, comp_sm, GrpObj.comp_inv, GrpObj.comp_inv, sm_grade, sm_comp, ← mul_sm, mul_inv_rev,
    inv_mul_cancel_right]

/-- `G × Y` is the product of `G` and `Y` in `B_G`. -/
def isLimitTransl (Y : S) : IsLimit (BinaryFan.mk (translFst G Y) (translSnd G Y)) :=
  BinaryFan.isLimitMk
    (fun s => translMk (B := s.pt) (grade s.fst) s.snd.f
      (sm_grade s.fst)
      (fun t x => (sm_comp s.snd t x).trans (sm_trivial _ _)))
    (fun s => by ext; exact lift_fst _ _) (fun s => by ext; exact lift_snd _ _)
    (fun s m h1 h2 => by
      refine Monad.Algebra.Hom.ext ?_
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · exact (congrArg Monad.Algebra.Hom.f h1).trans (lift_fst _ _).symm
      · exact (congrArg Monad.Algebra.Hom.f h2).trans (lift_snd _ _).symm)

/-- `G × A`, with the projection and the action, is also the product of `G` and `A` in `B_G`. -/
def isLimitTranslAct (A : ActObj G) :
    IsLimit (BinaryFan.mk (translFst G A.A) (translAct A)) :=
  BinaryFan.isLimitMk
    (fun s => translMk (B := s.pt) (grade s.fst) (sm A (grade s.fst)⁻¹ s.snd.f)
      (sm_grade s.fst) (act_inv_invariant s.fst s.snd))
    (fun s => by ext; exact lift_fst _ _)
    (fun s => by
      ext
      change sm A (grade s.fst) (sm A (grade s.fst)⁻¹ s.snd.f) = s.snd.f
      rw [← mul_sm, mul_inv_cancel, one_sm])
    (fun s m h1 h2 => by
      refine Monad.Algebra.Hom.ext ?_
      obtain ⟨g, a, hm⟩ : ∃ (g : s.pt.A ⟶ G) (a : s.pt.A ⟶ A.A), m.f = lift g a :=
        ⟨_, _, lift_eta m.f⟩
      have h3 : g = grade s.fst :=
        ((lift_fst g a).symm.trans (congrArg (· ≫ fst G A.A) hm.symm)).trans
          (congrArg Monad.Algebra.Hom.f h1)
      have h4 : sm A g a = s.snd.f :=
        (congrArg (· ≫ actMap A) hm.symm).trans (congrArg Monad.Algebra.Hom.f h2)
      have h5 : lift g a = lift (grade s.fst) (sm A (grade s.fst)⁻¹ s.snd.f) := by
        rw [← h3, ← h4, ← mul_sm, inv_mul_cancel, one_sm]
      exact hm.trans h5)

/-- The universal torsor covers the terminal object. -/
lemma epi_univ : Epi (ActObj.homMk (X := univ G) (Y := (trivialAct G).obj (𝟙_ S)) (toUnit G)
    fun _ _ => toUnit_unique _ _) := by
  have h1 : IsSplitEpi (toUnit G) := ⟨⟨η[G], toUnit_unique _ _⟩⟩
  refine (actMonad G).forget.epi_of_epi_map (f := ActObj.homMk _ _) ?_
  exact inferInstanceAs (Epi (toUnit G))

end Universal

/-! ## The torsor attached to a morphism over the base -/

section TorsorOf

omit [CartesianMonoidalCategory X] in
lemma exists_pair {B : Type*} [Category* B] {u : B ⥤ X} [PreservesLimitsOfShape
    (Discrete WalkingPair) u] {P Y Z : B} {a : P ⟶ Y} {b : P ⟶ Z} (h : IsLimit (BinaryFan.mk a b))
    {T : X} (y : T ⟶ u.obj Y) (z : T ⟶ u.obj Z) :
    ∃ t : T ⟶ u.obj P, t ≫ u.map a = y ∧ t ≫ u.map b = z := by
  have h1 := mapIsLimitOfPreservesOfIsLimit u a b h
  exact ⟨h1.lift (BinaryFan.mk y z), h1.fac (BinaryFan.mk y z) ⟨.left⟩,
    h1.fac (BinaryFan.mk y z) ⟨.right⟩⟩

omit [CartesianMonoidalCategory X] in
lemma pair_ext {B : Type*} [Category* B] {u : B ⥤ X} [PreservesLimitsOfShape
    (Discrete WalkingPair) u] {P Y Z : B} {a : P ⟶ Y} {b : P ⟶ Z} (h : IsLimit (BinaryFan.mk a b))
    {T : X} {t t' : T ⟶ u.obj P} (h1 : t ≫ u.map a = t' ≫ u.map a)
    (h2 : t ≫ u.map b = t' ≫ u.map b) : t = t' :=
  BinaryFan.IsLimit.hom_ext (mapIsLimitOfPreservesOfIsLimit u a b h) h1 h2

variable {F}
variable {u : ActObj G ⥤ X} [PreservesLimitsOfShape (Discrete WalkingPair) u]
  (θ : trivialAct G ⋙ u ≅ F)

/-- The isomorphism `θ` at an object of the base. -/
def baseHom (Y : S) : u.obj ((trivialAct G).obj Y) ⟶ F.obj Y := θ.hom.app Y

omit [CartesianMonoidalCategory X] [F.Monoidal] [PreservesLimitsOfShape
    (Discrete WalkingPair) u] in
lemma baseHom_naturality {Y Z : S} (f : Y ⟶ Z) :
    u.map ((trivialAct G).map f) ≫ baseHom θ Z = baseHom θ Y ≫ F.map f := θ.hom.naturality f

instance (Y : S) : IsIso (baseHom θ Y) := inferInstanceAs (IsIso (θ.hom.app Y))

omit [CartesianMonoidalCategory X] [F.Monoidal] in
lemma exists_univ {Y : S} {T : X} (q : T ⟶ u.obj (univ G)) (y : T ⟶ F.obj Y) :
    ∃ w : T ⟶ u.obj (transl Y), w ≫ u.map (translFst G Y) = q ∧
      w ≫ u.map (translSnd G Y) ≫ baseHom θ Y = y := by
  obtain ⟨w, h1, h2⟩ := exists_pair (u := u) (isLimitTransl (G := G) Y) q (y ≫ inv (baseHom θ Y))
  exact ⟨w, h1, by rw [← Category.assoc, h2, Category.assoc, IsIso.inv_hom_id, Category.comp_id]⟩

omit [CartesianMonoidalCategory X] [F.Monoidal] in
lemma univ_ext {Y : S} {T : X} {w w' : T ⟶ u.obj (transl Y)}
    (h1 : w ≫ u.map (translFst G Y) = w' ≫ u.map (translFst G Y))
    (h2 : w ≫ u.map (translSnd G Y) ≫ baseHom θ Y = w' ≫ u.map (translSnd G Y) ≫ baseHom θ Y) :
    w = w' :=
  pair_ext (isLimitTransl Y) h1 ((cancel_mono (baseHom θ Y)).1 (by simpa using h2))

/-- The morphism `u(G) × F(A) ⟶ u(A)`, `(q, a) ↦ q a`, induced by the action `G × A ⟶ A`. -/
def univMap (A : ActObj G) : u.obj (univ G) ⊗ F.obj A.A ⟶ u.obj A :=
  (exists_univ θ (fst (u.obj (univ G)) (F.obj A.A)) (snd _ _)).choose ≫ u.map (translAct A)

omit [F.Monoidal] in
lemma pt_univMap (A : ActObj G) {T : X} (w : T ⟶ u.obj (transl A.A)) :
    lift (w ≫ u.map (translFst G A.A)) (w ≫ u.map (translSnd G A.A) ≫ baseHom θ A.A) ≫
      univMap θ A = w ≫ u.map (translAct A) := by
  obtain ⟨h1, h2⟩ := (exists_univ θ (fst (u.obj (univ G)) (F.obj A.A)) (snd _ _)).choose_spec
  rw [univMap, ← Category.assoc]
  congr 1
  refine univ_ext θ ?_ ?_
  · rw [Category.assoc, h1, lift_fst]
  · rw [Category.assoc, h2, lift_snd]

/-- The product of `e : B ⟶ G` and of `y : B ⟶ A`, as an equivariant morphism, if `y` is
invariant. -/
def actBy {A B : ActObj G} (e : B ⟶ univ G) (y : B ⟶ (trivialAct G).obj A.A) : B ⟶ A :=
  (isLimitTransl A.A).lift (BinaryFan.mk e y) ≫ translAct A

omit [F.Monoidal] in
/-- The computation of `univMap` on the points coming from `B_G`. -/
lemma lift_univMap {A B : ActObj G} (e : B ⟶ univ G) (y : B ⟶ (trivialAct G).obj A.A) {T : X}
    (w : T ⟶ u.obj B) :
    lift (w ≫ u.map e) (w ≫ u.map y ≫ baseHom θ A.A) ≫ univMap θ A = w ≫ u.map (actBy e y) := by
  let l : B ⟶ transl A.A := (isLimitTransl A.A).lift (BinaryFan.mk e y)
  have h1 : l ≫ translFst G A.A = e := (isLimitTransl A.A).fac (BinaryFan.mk e y) ⟨.left⟩
  have h2 : l ≫ translSnd G A.A = y := (isLimitTransl A.A).fac (BinaryFan.mk e y) ⟨.right⟩
  have h3 : l ≫ translAct A = actBy e y := rfl
  have h := pt_univMap θ A (w ≫ u.map l)
  simp only [Category.assoc, ← u.map_comp] at h
  simp only [← Category.assoc, ← u.map_comp] at h
  simp only [h1, h2, h3] at h
  simpa only [Category.assoc] using h

omit [CartesianMonoidalCategory X] [F.Monoidal] [PreservesLimitsOfShape
    (Discrete WalkingPair) u] in
lemma base_pt {B : ActObj G} {Y Z : S} (y : B ⟶ (trivialAct G).obj Y) (f : Y ⟶ Z) {T : X}
    (w : T ⟶ u.obj B) : (w ≫ u.map y ≫ baseHom θ Y) ≫ F.map f =
      w ≫ u.map (y ≫ (trivialAct G).map f) ≫ baseHom θ Z := by
  rw [u.map_comp, Category.assoc, Category.assoc, Category.assoc, baseHom_naturality]

lemma sm_fst_snd (A : ActObj G) : sm A (fst G A.A) (snd G A.A) = actMap A := by
  rw [sm, lift_fst_snd, Category.id_comp]

omit [F.Monoidal] in
lemma univMap_naturality {A B : ActObj G} (f : A ⟶ B) {T : X} (q : T ⟶ u.obj (univ G))
    (a : T ⟶ F.obj A.A) :
    (lift q a ≫ univMap θ A) ≫ u.map f = lift q (a ≫ F.map f.f) ≫ univMap θ B := by
  obtain ⟨w, rfl, rfl⟩ := exists_univ θ q a
  have hk : actBy (translFst G A.A) (translSnd G A.A ≫ (trivialAct G).map f.f) =
      translAct A ≫ f := by
    refine Monad.Algebra.Hom.ext ?_
    change sm B (fst G A.A) (snd G A.A ≫ f.f) = actMap A ≫ f.f
    rw [← sm_comp, sm_fst_snd]
  rw [pt_univMap, base_pt, lift_univMap, hk, Category.assoc, u.map_comp]

/-- The action on the right of `F(G)` on `u(G)`. -/
def univAct : u.obj (univ G) ⊗ F.obj G ⟶ u.obj (univ G) := univMap θ (univ G)

lemma univMap_assoc (A : ActObj G) {T : X} (q : T ⟶ u.obj (univ G)) (g : T ⟶ F.obj G)
    (a : T ⟶ F.obj A.A) : lift (lift q g ≫ univAct θ) a ≫ univMap θ A =
      lift q (lift g a ≫ mapActMap F A) ≫ univMap θ A := by
  obtain ⟨z, rfl, rfl⟩ := exists_tensor F g a
  obtain ⟨w, rfl, rfl⟩ := exists_univ θ q z
  let e : transl (G := G) (G ⊗ A.A) ⟶ univ G := translFst G (G ⊗ A.A)
  let y := translSnd G (G ⊗ A.A)
  let k := actBy (A := univ G) e (y ≫ (trivialAct G).map (fst G A.A))
  have h1 : lift (w ≫ u.map e) ((w ≫ u.map y ≫ baseHom θ _) ≫ F.map (fst G A.A)) ≫ univAct θ =
      w ≫ u.map k := by
    rw [base_pt]
    exact lift_univMap θ (A := univ G) e _ w
  have h2 := pt_mapActMap F A (w ≫ u.map y ≫ baseHom θ _) (fst G A.A) (snd G A.A)
  rw [sm_fst_snd] at h2
  rw [h1, h2, base_pt, base_pt, lift_univMap, lift_univMap]
  congr 2
  refine Monad.Algebra.Hom.ext ?_
  change sm A (sm (univ G) (fst G (G ⊗ A.A)) (snd G (G ⊗ A.A) ≫ fst G A.A))
    (snd G (G ⊗ A.A) ≫ snd G A.A) = sm A (fst G (G ⊗ A.A)) (snd G (G ⊗ A.A) ≫ actMap A)
  have h3 : snd G (G ⊗ A.A) ≫ actMap A =
      sm A (snd G (G ⊗ A.A) ≫ fst G A.A) (snd G (G ⊗ A.A) ≫ snd G A.A) := by
    rw [← sm_fst_snd, comp_sm]
  rw [h3, ← mul_sm]
  exact congrArg (sm A · _) (sm_univ _ _)

lemma univAct_mul {T : X} (q : T ⟶ u.obj (univ G)) (g h : T ⟶ F.obj G) :
    lift (lift q g ≫ univAct θ) h ≫ univAct θ = lift q (g * h) ≫ univAct θ :=
  (univMap_assoc θ (univ G) q g h).trans
    (congrArg (fun k => lift q k ≫ univAct θ) (Hom.mul_def g h).symm)

lemma univAct_one {T : X} (q : T ⟶ u.obj (univ G)) :
    lift q 1 ≫ univAct θ = q := by
  let y₀ : univ G ⟶ (trivialAct G).obj (𝟙_ S) := ActObj.homMk (X := univ G) (Y := (trivialAct G).obj
    (𝟙_ S)) (toUnit G) fun _ _ => toUnit_unique _ _
  have h1 : (q ≫ u.map y₀ ≫ baseHom θ _) ≫ F.map η[G] = 1 := by
    rw [Hom.one_def, Functor.obj.η_def]
    refine Eq.trans (congrArg (· ≫ F.map η[G]) ?_) (Category.assoc _ _ _)
    exact (cancel_mono (Functor.Monoidal.εIso F).inv).1 (toUnit_unique _ _)
  have h2 := lift_univMap θ (A := univ G) (𝟙 _) (y₀ ≫ (trivialAct G).map η[G]) q
  have h3 : actBy (A := univ G) (𝟙 (univ G)) (y₀ ≫ (trivialAct G).map η[G]) = 𝟙 _ := by
    refine Monad.Algebra.Hom.ext ?_
    exact (sm_univ _ _).trans ((congrArg (𝟙 G * ·) (Hom.one_def : (1 : G ⟶ G) = _).symm).trans
      (mul_one (𝟙 G)))
  rw [h3, u.map_id, Category.comp_id] at h2
  rw [← h1, base_pt]
  exact h2

omit [F.Monoidal] in
/-- For a fixed `q`, the map `a ↦ q a` is bijective: surjectivity. -/
lemma univMap_surj (A : ActObj G) {T : X} (q : T ⟶ u.obj (univ G)) (b : T ⟶ u.obj A) :
    ∃ a : T ⟶ F.obj A.A, lift q a ≫ univMap θ A = b := by
  obtain ⟨w, rfl, rfl⟩ := exists_pair (u := u) (isLimitTranslAct A) q b
  exact ⟨_, pt_univMap θ A w⟩

omit [F.Monoidal] in
/-- For a fixed `q`, the map `a ↦ q a` is bijective: injectivity. -/
lemma univMap_inj (A : ActObj G) {T : X} (q : T ⟶ u.obj (univ G)) {a a' : T ⟶ F.obj A.A}
    (h : lift q a ≫ univMap θ A = lift q a' ≫ univMap θ A) : a = a' := by
  obtain ⟨w, h1, rfl⟩ := exists_univ θ q a
  obtain ⟨w', h2, rfl⟩ := exists_univ θ q a'
  have h3 := pt_univMap θ A w
  have h4 := pt_univMap θ A w'
  rw [h1] at h3
  rw [h2] at h4
  rw [pair_ext (isLimitTranslAct A) (h1.trans h2.symm) (h3.symm.trans (h.trans h4))]

omit [F.Monoidal] in
/-- The map `univMap` for an object with trivial action is the second projection. -/
lemma univMap_trivial (Y : S) {T : X} (q : T ⟶ u.obj (univ G)) (y : T ⟶ F.obj Y) :
    (lift q y ≫ univMap θ ((trivialAct G).obj Y)) ≫ baseHom θ Y = y := by
  obtain ⟨w, rfl, rfl⟩ := exists_univ θ q y
  exact (congrArg (· ≫ baseHom θ Y) (pt_univMap θ ((trivialAct G).obj Y) w)).trans
    (Category.assoc _ _ _)

omit [F.Monoidal] in
/-- The naturality of `univMap` in the morphism of topoi. -/
lemma univMap_app {u' : ActObj G ⥤ X} [PreservesLimitsOfShape (Discrete WalkingPair) u']
    (θ' : trivialAct G ⋙ u' ≅ F) (α : u ⟶ u')
    (hα : Functor.whiskerLeft (trivialAct G) α ≫ θ'.hom = θ.hom) (A : ActObj G) {T : X}
    (q : T ⟶ u.obj (univ G)) (a : T ⟶ F.obj A.A) :
    (lift q a ≫ univMap θ A) ≫ α.app A = lift (q ≫ α.app _) a ≫ univMap θ' A := by
  have h1 : ∀ Y, α.app ((trivialAct G).obj Y) ≫ baseHom θ' Y = baseHom θ Y := fun Y =>
    congrArg (fun β => β.app Y) hα
  obtain ⟨w, rfl, rfl⟩ := exists_univ θ q a
  have h2 := pt_univMap θ' A (w ≫ α.app _)
  simp only [Category.assoc, ← α.naturality_assoc, ← α.naturality, h1] at h2
  rw [pt_univMap]
  simpa only [Category.assoc] using h2.symm

/-- The image `u(G)` of the universal torsor, with its action of `F(G)` on the left. -/
def torsorObj : ActObj (F.obj G) :=
  ActObj.ofPoints (u.obj (univ G)) (lift (snd _ _) (fst (F.obj G) (u.obj (univ G)))⁻¹ ≫ univAct θ)
    (fun x => by
      rw [← Category.assoc, comp_lift, lift_snd, GrpObj.comp_inv, lift_fst, inv_one, univAct_one])
    (fun s t x => by
      have h : ∀ {T' : X} (g : T' ⟶ F.obj G) (y : T' ⟶ u.obj (univ G)), lift g y ≫
          lift (snd _ _) (fst (F.obj G) (u.obj (univ G)))⁻¹ ≫ univAct θ =
            lift y g⁻¹ ≫ univAct θ := fun g y => by
        rw [← Category.assoc, comp_lift, lift_snd, GrpObj.comp_inv, lift_fst]
      rw [h, h, h, univAct_mul, mul_inv_rev])

lemma sm_torsorObj {T : X} (g : T ⟶ F.obj G) (q : T ⟶ u.obj (univ G)) :
    sm (torsorObj θ) g q = lift q g⁻¹ ≫ univAct θ := by
  refine (sm_ofPoints g q).trans ?_
  rw [← Category.assoc, comp_lift, lift_snd, GrpObj.comp_inv, lift_fst]

/-- The image of the universal torsor is a torsor. -/
theorem isTorsor_torsorObj [u.PreservesEpimorphisms] : IsTorsor (torsorObj θ) where
  epi := by
    have h1 := epi_univ (G := G)
    have h2 : toUnit (u.obj (univ G)) = u.map (ActObj.homMk (X := univ G)
        (Y := (trivialAct G).obj (𝟙_ S)) (toUnit G) fun _ _ => toUnit_unique _ _) ≫ baseHom θ _ ≫
          (Functor.Monoidal.εIso F).inv := toUnit_unique _ _
    change Epi (toUnit (u.obj (univ G)))
    rw [h2]
    infer_instance
  trans {T} p p' := by
    obtain ⟨(g : T ⟶ F.obj G), hg⟩ := univMap_surj θ (univ G) p p'
    refine ⟨g⁻¹, (Eq.trans (sm_torsorObj θ _ p) ?_).symm⟩
    exact (congrArg (fun k => lift p k ≫ univAct θ) (inv_inv g)).trans hg
  free {T} g g' p h := by
    have h1 := (sm_torsorObj θ g p).symm.trans (h.trans (sm_torsorObj θ g' p))
    exact inv_injective (univMap_inj θ (univ G) p h1)

/-- `u(A)` is the contracted product of `u(G)` and `F(A)`. -/
theorem isTwist_univMap [u.PreservesEpimorphisms] (hX : IsGiraudTopos X) (A : ActObj G) :
    IsTwist (torsorObj θ) ((mapAct F G).obj A) (u.obj A) (univMap θ A) := by
  have hT := isTorsor_torsorObj θ
  have h0 : ∀ {T : X} (g : T ⟶ F.obj G) (q : T ⟶ u.obj (univ G)) (a : T ⟶ F.obj A.A),
      lift (sm (torsorObj θ) g q) (sm (mapActObj F A) g a) ≫ univMap θ A =
        lift q a ≫ univMap θ A := fun {T} g q a => by
    refine (congrArg (fun k => lift k _ ≫ univMap θ A) (sm_torsorObj θ g q)).trans ?_
    refine (univMap_assoc θ A q g⁻¹ _).trans ?_
    refine congrArg (fun k => lift q k ≫ univMap θ A) ?_
    exact (mul_sm (mapActObj F A) g⁻¹ g a).symm.trans
      ((congrArg (sm (mapActObj F A) · a) (inv_mul_cancel g)).trans (one_sm (mapActObj F A) a))
  refine ⟨⟨fun {Z} v v' h => ?_⟩, fun {T} p p' a a' => ⟨fun h => ?_, ?_⟩⟩
  · have := hT.epi
    refine eq_of_local hX (toUnit (torsorObj θ).A) (toUnit (u.obj A)) fun k k' _ => ?_
    obtain ⟨a, ha⟩ := univMap_surj θ A k' k
    rw [← ha, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) h
  · obtain ⟨g, rfl⟩ := hT.trans p p'
    exact ⟨g, rfl, (univMap_inj θ A _ ((h0 g p a).trans h)).symm⟩
  · rintro ⟨g, rfl, rfl⟩
    exact (h0 g p a).symm

end TorsorOf

/-! ## The morphism over the base attached to a torsor -/

section OfTorsor

/-- An equivariant morphism of torsors is an isomorphism. -/
theorem isIso_of_isTorsor (hS : IsGiraudTopos S) {P Q : ActObj G} (hP : IsTorsor P)
    (hQ : IsTorsor Q) (φ : P ⟶ Q) : IsIso φ := by
  have hinj : ∀ {T : S} (x x' : T ⟶ P.A), x ≫ φ.f = x' ≫ φ.f → x = x' := fun {T} x x' h => by
    obtain ⟨g, rfl⟩ := hP.trans x x'
    rw [sm_comp] at h
    rw [← hQ.free 1 g (x ≫ φ.f) (by rw [one_sm, ← h]), one_sm]
  have hm : Mono φ.f := ⟨fun x x' => hinj x x'⟩
  have := hP.epi
  have h : IsIso φ.f := isIso_of_tPoints _ (fun {T} y => by
    obtain ⟨T', k, p, _, -⟩ := exists_epi_lift hS (toUnit P.A) (toUnit T)
    obtain ⟨g, hg⟩ := hQ.trans (p ≫ φ.f) (k ≫ y)
    exact exists_of_local hS φ.f y k (sm P g p) (by rw [sm_comp, hg])) hinj
  have : IsIso ((actMonad G).forget.map φ) := h
  exact isIso_of_reflects_iso φ (actMonad G).forget

lemma twistTrivial_app (hS : IsGiraudTopos S) {P : ActObj G} (hP : IsTorsor P) (Z : S) {T : S}
    (p : T ⟶ P.A) (z : T ⟶ Z) :
    (lift p z ≫ twistMk hS hP ((trivialAct G).obj Z)) ≫ (twistTrivial hS hP).hom.app Z = z :=
  (IsTwist.mk_iso_hom hS (isTwist_twistMk hS hP _) (isTwist_trivial hS hP Z) p z).trans
    (lift_snd _ _)

variable (hX : IsGiraudTopos X) {P : ActObj (F.obj G)} (hP : IsTorsor P)

/-- The functor `A ↦ P ×^{F(G)} F(A)` attached to a torsor `P`. -/
def ofTorsor : ActObj G ⥤ X := mapAct F G ⋙ twist hX hP

/-- For an object with trivial action, the contracted product `P ×^{F(G)} F(Y)` is `F(Y)`. -/
def ofTorsorIso : trivialAct G ⋙ ofTorsor F hX hP ≅ F :=
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (mapActTrivial F) (twist hX hP) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F (twistTrivial hX hP) ≪≫ F.rightUnitor

theorem ofTorsor_isInverseImage (hS : IsGiraudTopos S) (hF : IsInverseImage S X F) :
    IsInverseImage (ActObj G) X (ofTorsor F hX hP) := by
  have := hF.1
  have := hF.2
  have := mapAct_preservesColimits F (G := G) hS hX
  have := mapAct_preservesFiniteLimits F (G := G) hS
  have := twist_preservesColimits hX hP
  have := twist_preservesFiniteLimits hX hP
  have : PreservesColimitsOfSize.{v, v} (ofTorsor F hX hP) := comp_preservesColimits _ _
  exact ⟨comp_preservesFiniteLimits _ _, isLeftAdjoint_of_cocontinuous
    (actObj_isGiraudTopos G hS) _⟩

/-- The point `[p, a]` of the contracted product. -/
def mkT (A : ActObj G) {T : X} (p : T ⟶ P.A) (a : T ⟶ F.obj A.A) : T ⟶ (ofTorsor F hX hP).obj A :=
  lift p a ≫ twistMk hX hP ((mapAct F G).obj A)

lemma mkT_map {A B : ActObj G} (f : A ⟶ B) {T : X} (p : T ⟶ P.A) (a : T ⟶ F.obj A.A) :
    mkT F hX hP A p a ≫ (ofTorsor F hX hP).map f = mkT F hX hP B p (a ≫ F.map f.f) :=
  mk_twistMap hX hP ((mapAct F G).map f) p a

lemma mkT_baseHom {Y : S} {T : X} (p : T ⟶ P.A) (y : T ⟶ F.obj Y) :
    mkT F hX hP ((trivialAct G).obj Y) p y ≫ baseHom (ofTorsorIso F hX hP) Y = y := by
  have h : baseHom (ofTorsorIso F hX hP) Y = (twist hX hP).map ((mapActTrivial F).hom.app Y) ≫
      (twistTrivial hX hP).hom.app (F.obj Y) := by
    change 𝟙 _ ≫ (twist hX hP).map _ ≫ 𝟙 _ ≫ (twistTrivial hX hP).hom.app (F.obj Y) ≫ 𝟙 _ = _
    rw [Category.id_comp, Category.id_comp, Category.comp_id]
  rw [h]
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (mk_twistMap hX hP ((mapActTrivial F).hom.app Y) p y)).trans ?_
  refine (twistTrivial_app hX hP (F.obj Y) p _).trans ?_
  exact Category.comp_id y

lemma mkT_univMap [PreservesLimitsOfShape (Discrete WalkingPair) (ofTorsor F hX hP (G := G))]
    (A : ActObj G) {T : X} (p : T ⟶ P.A) (g : T ⟶ F.obj G) (a : T ⟶ F.obj A.A) :
    lift (mkT F hX hP (univ G) p g) a ≫ univMap (ofTorsorIso F hX hP) A =
      mkT F hX hP A p (lift g a ≫ mapActMap F A) := by
  obtain ⟨z, rfl, rfl⟩ := exists_tensor F g a
  have h := pt_univMap (ofTorsorIso F hX hP) A (mkT F hX hP (transl A.A) p z)
  have h1 := mkT_map F hX hP (translFst G A.A) p z
  have h2 : mkT F hX hP (transl A.A) p z ≫ (ofTorsor F hX hP).map (translSnd G A.A) ≫
      baseHom (ofTorsorIso F hX hP) A.A = z ≫ F.map (snd G A.A) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (mkT_map F hX hP (translSnd G A.A) p z)).trans (mkT_baseHom F hX hP p _))
  rw [h1, h2] at h
  refine h.trans ((mkT_map F hX hP (translAct A) p z).trans (congrArg (mkT F hX hP A p) ?_))
  exact ((pt_mapActMap F A z (fst G A.A) (snd G A.A)).trans
    (congrArg (fun k => z ≫ F.map k) (sm_fst_snd A))).symm

lemma exists_backMap : ∃ t : (ofTorsor F hX hP).obj (univ G) ⟶ P.A, ∀ {T : X} (p : T ⟶ P.A)
    (g : T ⟶ F.obj G), mkT F hX hP (univ G) p g ≫ t = sm P g⁻¹ p := by
  have h0 : ∀ {T : X} (p : T ⟶ P.A) (g : T ⟶ F.obj G),
      lift p g ≫ sm P (snd P.A (F.obj G))⁻¹ (fst P.A (F.obj G)) = sm P g⁻¹ p := fun p g => by
    rw [comp_sm, GrpObj.comp_inv, lift_snd, lift_fst]
  obtain ⟨t, ht⟩ := (isTwist_twistMk hX hP ((mapAct F G).obj (univ G))).exists_desc hX
    (sm P (snd P.A (F.obj G))⁻¹ (fst P.A (F.obj G))) fun {T} h p (g : T ⟶ F.obj G) => by
      refine Eq.trans ?_ (h0 p g).symm
      refine (h0 (sm P h p) (h * g)).trans ?_
      rw [← mul_sm, mul_inv_rev, inv_mul_cancel_right]
  exact ⟨t, fun p g => (Category.assoc _ _ _).trans ((congrArg (lift p g ≫ ·) ht).trans (h0 p g))⟩

/-- The torsor attached to the morphism given by a torsor `P` is `P`. -/
theorem exists_torsorObj_iso [PreservesLimitsOfShape (Discrete WalkingPair)
    (ofTorsor F hX hP (G := G))] [(ofTorsor F hX hP (G := G)).PreservesEpimorphisms] :
    Nonempty (torsorObj (ofTorsorIso F hX hP) ≅ P) := by
  obtain ⟨t, ht⟩ := exists_backMap F (G := G) hX hP
  have hepi : Epi (twistMk hX hP ((mapAct F G).obj (univ G))) := (isTwist_twistMk hX hP _).epi
  let ψ : torsorObj (ofTorsorIso F hX hP) ⟶ P :=
    ActObj.homMk (X := torsorObj (ofTorsorIso F hX hP)) (Y := P) t
      fun {T} h (x : T ⟶ (ofTorsor F hX hP).obj (univ G)) => by
        obtain ⟨T', k, y, _, hk⟩ := exists_epi_lift hX
          (twistMk hX hP ((mapAct F G).obj (univ G))) x
        obtain ⟨p, g, rfl⟩ : ∃ (p : T' ⟶ P.A) (g : T' ⟶ F.obj G), y = lift p g :=
          ⟨_, _, lift_eta y⟩
        have hk' : k ≫ x = mkT F hX hP (univ G) p g := hk
        have h1 : k ≫ sm (torsorObj (ofTorsorIso F hX hP)) h x =
            mkT F hX hP (univ G) p (g * (k ≫ h)⁻¹) := by
          refine (comp_sm _ _ _ _).trans ?_
          refine (congrArg (sm (torsorObj (ofTorsorIso F hX hP)) (k ≫ h)) hk').trans ?_
          refine (sm_torsorObj (ofTorsorIso F hX hP) _ _).trans ?_
          refine (mkT_univMap F hX hP (univ G) p g _).trans ?_
          exact congrArg (mkT F hX hP (univ G) p) (Hom.mul_def g (k ≫ h)⁻¹).symm
        refine (cancel_epi k).1 ?_
        refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ t) h1)).trans ?_
        refine (ht p _).trans (Eq.trans ?_ (comp_sm P k h (x ≫ t)).symm)
        have h2 : k ≫ x ≫ t = sm P g⁻¹ p :=
          (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t) hk').trans (ht p g))
        rw [h2, ← mul_sm, mul_inv_rev, inv_inv]
  have := isIso_of_isTorsor hX (isTorsor_torsorObj (ofTorsorIso F hX hP)) hP ψ
  exact ⟨asIso ψ⟩

end OfTorsor

/-! ## The classification -/

section Classification

variable (G) in
/-- A morphism of topoi `X → B_G` over `S`, given by its inverse image `B_G ⥤ X` and by an
isomorphism between `F` and the restriction of this inverse image to `S`. -/
structure OverInvIm where
  /-- The inverse image. -/
  inv : ActObj G ⥤ X
  /-- It is left exact and it has a right adjoint. -/
  isInv : IsInverseImage (ActObj G) X inv
  /-- The compatibility with the morphisms to the base topos. -/
  iso : trivialAct G ⋙ inv ≅ F

variable {F} in
/-- The morphisms are the natural transformations of the inverse images over the base. -/
@[ext]
structure OverInvIm.Hom (u v : OverInvIm F G) where
  /-- The natural transformation. -/
  nat : u.inv ⟶ v.inv
  /-- The compatibility with the base topos. -/
  comm : Functor.whiskerLeft (trivialAct G) nat ≫ v.iso.hom = u.iso.hom

instance : Category (OverInvIm F G) where
  Hom := OverInvIm.Hom
  id u := ⟨𝟙 _, by rw [Functor.whiskerLeft_id', Category.id_comp]⟩
  comp a b := ⟨a.nat ≫ b.nat, by rw [Functor.whiskerLeft_comp, Category.assoc, b.comm, a.comm]⟩
  id_comp a := OverInvIm.Hom.ext (Category.id_comp a.nat)
  comp_id a := OverInvIm.Hom.ext (Category.comp_id a.nat)
  assoc a b c := OverInvIm.Hom.ext (Category.assoc a.nat b.nat c.nat)

variable (G) in
/-- The torsors under a group object, as a property of the objects with an action. -/
def Torsors : ObjectProperty (ActObj G) := fun P => IsTorsor P

variable {F} in
instance (u : OverInvIm F G) : PreservesFiniteLimits u.inv := u.isInv.1

variable {F} in
instance (u : OverInvIm F G) : u.inv.PreservesEpimorphisms :=
  have := u.isInv.2
  inferInstance

variable (G) in
/-- The functor sending a morphism `X → B_G` over `S`, of inverse image `u`, to the torsor
`u(G)`. -/
def torsorOf : OverInvIm F G ⥤ (Torsors (F.obj G)).FullSubcategory where
  obj u := ⟨torsorObj u.iso, isTorsor_torsorObj u.iso⟩
  map {u v} α := ObjectProperty.homMk <|
    ActObj.homMk (X := torsorObj u.iso) (Y := torsorObj v.iso) (α.nat.app (univ G))
      fun {T} (g : T ⟶ F.obj G) (q : T ⟶ u.inv.obj (univ G)) =>
        (congrArg (· ≫ α.nat.app (univ G)) (sm_torsorObj u.iso g q)).trans
          ((univMap_app u.iso v.iso α.nat α.comm (univ G) q
            (Inv.inv (α := T ⟶ F.obj G) g)).trans
            (sm_torsorObj v.iso g (q ≫ α.nat.app (univ G))).symm)
  map_id u := by ext; rfl
  map_comp α β := by ext; rfl

lemma torsorOf_faithful (hX : IsGiraudTopos X) : (torsorOf F G).Faithful where
  map_injective {u v α β} h := by
    have h1 : α.nat.app (univ G) = β.nat.app (univ G) :=
      congrArg (fun k => Monad.Algebra.Hom.f ((Torsors (F.obj G)).ι.map k)) h
    refine OverInvIm.Hom.ext (NatTrans.ext (funext fun A => ?_))
    refine (isTwist_univMap u.iso hX A).hom_ext fun p a => ?_
    refine (univMap_app u.iso v.iso α.nat α.comm A p a).trans (Eq.trans ?_
      (univMap_app u.iso v.iso β.nat β.comm A p a).symm)
    rw [h1]

lemma torsorOf_full (hX : IsGiraudTopos X) : (torsorOf F G).Full where
  map_surjective {u v} φ := by
    let φ' : torsorObj u.iso ⟶ torsorObj v.iso := φ.hom
    let φ₀ : u.inv.obj (univ G) ⟶ v.inv.obj (univ G) := φ'.f
    have H : ∀ A : ActObj G, ∃ t : u.inv.obj A ⟶ v.inv.obj A, ∀ {T : X}
        (q : T ⟶ u.inv.obj (univ G)) (a : T ⟶ F.obj A.A),
        (lift q a ≫ univMap u.iso A) ≫ t = lift (q ≫ φ₀) a ≫ univMap v.iso A := fun A => by
      obtain ⟨t, ht⟩ := (isTwist_univMap u.iso hX A).exists_map hX (isTwist_univMap v.iso hX A) φ'
        (𝟙 _)
      exact ⟨t, fun q a => (ht q a).trans (congrArg (fun k => lift (q ≫ φ₀) k ≫ univMap v.iso A)
        (Category.comp_id a))⟩
    choose t ht using H
    have hext : ∀ {A : ActObj G} {Y : X} {k k' : u.inv.obj A ⟶ Y},
        (∀ {T : X} (q : T ⟶ u.inv.obj (univ G)) (a : T ⟶ F.obj A.A),
          (lift q a ≫ univMap u.iso A) ≫ k = (lift q a ≫ univMap u.iso A) ≫ k') → k = k' :=
      fun {A Y k k'} h => (isTwist_univMap u.iso hX A).hom_ext h
    let α : u.inv ⟶ v.inv :=
      { app := t
        naturality := fun A B f => hext fun q a => by
          rw [← Category.assoc, univMap_naturality, ht, ← Category.assoc, ht, univMap_naturality] }
    have hα : Functor.whiskerLeft (trivialAct G) α ≫ v.iso.hom = u.iso.hom := by
      refine NatTrans.ext (funext fun Y => ?_)
      change t ((trivialAct G).obj Y) ≫ baseHom v.iso Y = baseHom u.iso Y
      refine hext fun {T} q (a : T ⟶ F.obj Y) => ?_
      refine Eq.trans ?_ (univMap_trivial u.iso Y q a).symm
      refine ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ baseHom v.iso Y) (ht _ q a))).trans ?_
      exact univMap_trivial v.iso Y _ a
    refine ⟨⟨α, hα⟩, ?_⟩
    refine ObjectProperty.hom_ext _ (Monad.Algebra.Hom.ext ?_)
    change t (univ G) = φ₀
    refine hext fun {T} q (g : T ⟶ F.obj G) => Eq.trans (ht (univ G) q g) ?_
    have h1 : ∀ (w : OverInvIm F G) (q : T ⟶ w.inv.obj (univ G)),
        lift q g ≫ univMap w.iso (univ G) = sm (torsorObj w.iso) g⁻¹ q := fun w q =>
      ((sm_torsorObj w.iso g⁻¹ q).trans
        (congrArg (fun k => lift q k ≫ univAct w.iso) (inv_inv g))).symm
    exact (h1 v _).trans ((sm_comp φ' g⁻¹ q).symm.trans (congrArg (· ≫ φ₀) (h1 u q)).symm)

variable {F} in
/-- The morphism `X → B_G` over `S` attached to a torsor `P`: its inverse image is the contracted
product `A ↦ P ×^{F(G)} F(A)`. -/
def overOfTorsor (hS : IsGiraudTopos S) (hX : IsGiraudTopos X) (hF : IsInverseImage S X F)
    {P : ActObj (F.obj G)} (hP : IsTorsor P) : OverInvIm F G :=
  ⟨ofTorsor F hX hP, ofTorsor_isInverseImage F hX hP hS hF, ofTorsorIso F hX hP⟩

/-- The torsor attached to the morphism attached to `P` is isomorphic to `P`. -/
theorem torsorOf_overOfTorsor (hS : IsGiraudTopos S) (hX : IsGiraudTopos X)
    (hF : IsInverseImage S X F) {P : ActObj (F.obj G)} (hP : IsTorsor P) :
    Nonempty ((torsorOf F G).obj (overOfTorsor hS hX hF hP) ≅ ⟨P, hP⟩) := by
  have : PreservesFiniteLimits (ofTorsor F hX hP (G := G)) := (overOfTorsor hS hX hF hP).isInv.1
  have : (ofTorsor F hX hP (G := G)).IsLeftAdjoint := (overOfTorsor hS hX hF hP).isInv.2
  obtain ⟨e⟩ := exists_torsorObj_iso F (G := G) hX hP
  exact ⟨(Torsors (F.obj G)).isoMk e⟩

lemma torsorOf_essSurj (hS : IsGiraudTopos S) (hX : IsGiraudTopos X) (hF : IsInverseImage S X F) :
    (torsorOf F G).EssSurj where
  mem_essImage := fun ⟨_, hP⟩ => ⟨overOfTorsor hS hX hF hP, torsorOf_overOfTorsor F hS hX hF hP⟩

variable (G) in
/-- ORG14LNb5gE-12798 (3:33:18) [prop] and URU5jgTvjhU-37271 (10:21:11) [thm] The topos `B_G` of the
objects with an action of a group object `G` of a topos `S` classifies the `G`-torsors: for a
morphism of topoi `X → S`, of inverse image `F`, the category of the morphisms `X → B_G` over `S`
is equivalent to the category of the torsors of `X` under `F(G)`. The equivalence sends the inverse
image `u` to `u(G)`, and its quasi-inverse sends a torsor `P` to the contracted product
`A ↦ P ×^{F(G)} F(A)` (`overOfTorsor`, `torsorsClassifiedOver_inverse`). The morphisms over `S` are
given by their inverse images, with the natural transformations of these. The monoidal structure of
`F`, which exists and is unique since `F` commutes with finite products, only serves to define the
group object `F(G)`. -/
@[buffalo "ORG14LNb5gE-12798", buffalo "URU5jgTvjhU-37271"]
def torsorsClassifiedOver (hS : IsGiraudTopos S) (hX : IsGiraudTopos X)
    (hF : IsInverseImage S X F) : OverInvIm F G ≌ (Torsors (F.obj G)).FullSubcategory :=
  have := torsorOf_faithful F (G := G) hX
  have := torsorOf_full F (G := G) hX
  have := torsorOf_essSurj F (G := G) hS hX hF
  have : (torsorOf F G).IsEquivalence := { }
  (torsorOf F G).asEquivalence

/-- The quasi-inverse of the classification is given by the contracted product. -/
theorem torsorsClassifiedOver_inverse (hS : IsGiraudTopos S) (hX : IsGiraudTopos X)
    (hF : IsInverseImage S X F) {P : ActObj (F.obj G)} (hP : IsTorsor P) :
    Nonempty ((torsorsClassifiedOver F G hS hX hF).inverse.obj ⟨P, hP⟩ ≅
      overOfTorsor hS hX hF hP) := by
  obtain ⟨e⟩ := torsorOf_overOfTorsor F hS hX hF hP
  exact ⟨(torsorsClassifiedOver F G hS hX hF).inverse.mapIso e.symm ≪≫
    ((torsorsClassifiedOver F G hS hX hF).unitIso.app _).symm⟩

end Classification

end

end Buffalo.Topos.Classify
