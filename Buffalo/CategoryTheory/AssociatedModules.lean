/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.FlatExactness
public import Buffalo.CategoryTheory.ToposGiraudConverse
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the module associated to a presheaf of modules

Let `E` be a topos, `C` a small full generating subcategory of `E` and `O` a commutative ring of
`E`. A presheaf of modules on `C` (`PMod`) consists of a module `Q(c)` over the ring of the points
of `O` on `c`, for every object `c` of `C`, with restrictions. We construct the associated module
of `E` (`PMod.assoc`), with the linear maps `Q(c) → Hom(c, assoc Q)` (`PMod.unit`), which are
locally injective and locally surjective (`PMod.unit_locInj`, `PMod.unit_locSurj`), and its
universal property (`PMod.exists_desc`).

## References

* the Buffalo lectures on topos theory (1973), video `ORG14LNb5gE`, 4:47:21
-/

@[expose] public section

universe v u

open CategoryTheory Limits Opposite

namespace Buffalo.Topos.FlatObj

open Buffalo.Topos.Exactness

attribute [local instance] RingStr.ring AbStr.grp ModStr.mod

variable {E : Type u} [Category.{v} E] {C : Type v} [SmallCategory C] {i : C ⥤ E}

/-! ## Local properties on the generators -/

variable (i) in
/-- A property of the morphisms to an object `c` of `C` is true locally if the morphisms which have
it form an epimorphic family of `E`. -/
def LocC {c : C} (p : ∀ d : C, (d ⟶ c) → Prop) : Prop :=
  ∀ {W : E} (u w : i.obj c ⟶ W), (∀ {d : C} (f : d ⟶ c), p d f → i.map f ≫ u = i.map f ≫ w) → u = w

lemma LocC.of_all {c : C} {p : ∀ d : C, (d ⟶ c) → Prop} (h : p c (𝟙 c)) : LocC i p :=
  fun u w huw => by simpa using huw (𝟙 c) h

lemma LocC.mono {c : C} {p q : ∀ d : C, (d ⟶ c) → Prop} (h : LocC i p)
    (h' : ∀ {d : C} (f : d ⟶ c), p d f → q d f) : LocC i q :=
  fun u w huw => h u w fun f hf => huw f (h' f hf)

lemma LocC.trans {c : C} {p q : ∀ d : C, (d ⟶ c) → Prop} (h : LocC i p)
    (h' : ∀ {d : C} (f : d ⟶ c), p d f → LocC i fun d' (f' : d' ⟶ d) => q d' (f' ≫ f)) :
    LocC i q :=
  fun u w huw => h u w fun f hf => h' f hf _ _ fun f' hf' => by
    rw [← Category.assoc, ← Category.assoc, ← i.map_comp]
    exact huw _ hf'

variable [i.Full] (hi : Generates i)

include hi in
/-- A local property on `i(c)` is local on `c`. -/
lemma LocC.of_loc {c : C} {p : ∀ S : E, (S ⟶ i.obj c) → Prop} (h : Loc p)
    (hp : ∀ {S S' : E} (t : S' ⟶ S) (s : S ⟶ i.obj c), p S s → p S' (t ≫ s)) :
    LocC i fun d f => p (i.obj d) (i.map f) :=
  fun u w huw => h u w fun s hs => hi _ _ _ _ fun d k => by
    obtain ⟨f, hf⟩ := i.map_surjective (k ≫ s)
    rw [← Category.assoc, ← Category.assoc, ← hf]
    have h1 := hp k s hs
    rw [← hf] at h1
    exact huw f h1

variable [HasFiniteLimits E] [i.Faithful] (hE : GiraudAxioms E)

/-! ## The associated object -/

/-- The object of `E` associated to a presheaf on `C`. -/
noncomputable def assocF : (Cᵒᵖ ⥤ Type v) ⥤ E :=
  presheafToSheaf (giraudTopology hE hi) (Type v) ⋙ (giraudEquivalence hE hi).inverse

noncomputable instance : PreservesFiniteLimits (assocF hi hE) := by
  unfold assocF
  exact comp_preservesFiniteLimits _ _

/-- The associated object is given by a left adjoint. -/
noncomputable def assocAdj : assocF hi hE ⊣ restrictedYoneda i :=
  (sheafificationAdjunction (giraudTopology hE hi) (Type v)).comp
    (giraudEquivalence hE hi).symm.toAdjunction

/-- The point of the associated object defined by a section of the presheaf. -/
noncomputable def toPt (P : Cᵒᵖ ⥤ Type v) {c : C} (x : P.obj (op c)) :
    i.obj c ⟶ (assocF hi hE).obj P :=
  ((assocAdj hi hE).unit.app P).app (op c) x

lemma toPt_map (P : Cᵒᵖ ⥤ Type v) {c d : C} (f : d ⟶ c) (x : P.obj (op c)) :
    toPt hi hE P (P.map f.op x) = i.map f ≫ toPt hi hE P x :=
  ConcreteCategory.congr_hom (((assocAdj hi hE).unit.app P).naturality f.op) x

lemma toPt_nat {P P' : Cᵒᵖ ⥤ Type v} (g : P ⟶ P') {c : C} (x : P.obj (op c)) :
    toPt hi hE P' (g.app (op c) x) = toPt hi hE P x ≫ (assocF hi hE).map g :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app ((assocAdj hi hE).unit.naturality g) (op c)) x

lemma toPt_homEquiv {P : Cᵒᵖ ⥤ Type v} {X : E} (g : (assocF hi hE).obj P ⟶ X) {c : C}
    (x : P.obj (op c)) :
    (((assocAdj hi hE).homEquiv P X) g).app (op c) x = toPt hi hE P x ≫ g :=
  ConcreteCategory.congr_hom (NatTrans.congr_app ((assocAdj hi hE).homEquiv_unit P X g) (op c)) x

lemma toPt_symm {P : Cᵒᵖ ⥤ Type v} {X : E} (g : P ⟶ (restrictedYoneda i).obj X) {c : C}
    (x : P.obj (op c)) :
    toPt hi hE P x ≫ ((assocAdj hi hE).homEquiv P X).symm g = g.app (op c) x := by
  rw [← toPt_homEquiv, Equiv.apply_symm_apply]

lemma assoc_hom_ext {P : Cᵒᵖ ⥤ Type v} {X : E} {f g : (assocF hi hE).obj P ⟶ X}
    (h : ∀ {c : C} (x : P.obj (op c)), toPt hi hE P x ≫ f = toPt hi hE P x ≫ g) : f = g :=
  ((assocAdj hi hE).homEquiv P X).injective (NatTrans.ext (funext fun _ =>
    ConcreteCategory.hom_ext _ _ fun x => (toPt_homEquiv hi hE f x).trans
      ((h x).trans (toPt_homEquiv hi hE g x).symm)))

lemma locInj_unit (P : Cᵒᵖ ⥤ Type v) :
    Presheaf.IsLocallyInjective (giraudTopology hE hi) ((assocAdj hi hE).unit.app P) ∧
      Presheaf.IsLocallySurjective (giraudTopology hE hi) ((assocAdj hi hE).unit.app P) := by
  have h : (assocAdj hi hE).unit.app P =
      CategoryTheory.toSheafify (giraudTopology hE hi) P ≫
        (sheafToPresheaf _ (Type v)).map ((giraudEquivalence hE hi).symm.toAdjunction.unit.app
          ((presheafToSheaf (giraudTopology hE hi) (Type v)).obj P)) :=
    Adjunction.comp_unit_app _ _ P
  rw [h]
  have h1 : IsIso ((sheafToPresheaf _ (Type v)).map
      ((giraudEquivalence hE hi).symm.toAdjunction.unit.app
        ((presheafToSheaf (giraudTopology hE hi) (Type v)).obj P))) := inferInstance
  have h2 : (giraudTopology hE hi).W ((sheafToPresheaf _ (Type v)).map
      ((giraudEquivalence hE hi).symm.toAdjunction.unit.app
        ((presheafToSheaf (giraudTopology hE hi) (Type v)).obj P))) :=
    (giraudTopology hE hi).W.of_isIso _
  exact (GrothendieckTopology.W_iff_isLocallyBijective _ _).1
    (MorphismProperty.comp_mem _ _ _ ((giraudTopology hE hi).W_toSheafify P) h2)

lemma toPt_locInj (P : Cᵒᵖ ⥤ Type v) {c : C} (x y : P.obj (op c))
    (h : toPt hi hE P x = toPt hi hE P y) : LocC i fun _ f => P.map f.op x = P.map f.op y := by
  have h1 := (locInj_unit hi hE P).1.equalizerSieve_mem x y h
  exact fun {W} u w huw => h1 W u w fun f hf => huw f hf

lemma toPt_locSurj (P : Cᵒᵖ ⥤ Type v) {c : C} (y : i.obj c ⟶ (assocF hi hE).obj P) :
    LocC i fun _ f => ∃ x, toPt hi hE P x = i.map f ≫ y := by
  have h1 := (locInj_unit hi hE P).2.imageSieve_mem y
  exact fun {W} u w huw => h1 W u w fun f hf => huw f hf

/-! ## The ring -/

section Ring

variable (O : E) [RingStr O]

variable (i) in
/-- The families of points of `O` on the objects of `C` which are compatible with the
restrictions. -/
def ptsSubring (P : Cᵒᵖ ⥤ Type v) :
    Subring (∀ x : (Σ c : C, P.obj (op c)), (i.obj x.fst ⟶ O)) where
  carrier := {g | ∀ {c d : C} (f : d ⟶ c) (x : P.obj (op c)),
    g ⟨d, P.map f.op x⟩ = i.map f ≫ g ⟨c, x⟩}
  mul_mem' ha hb _ _ f x :=
    (congrArg₂ (· * ·) (ha f x) (hb f x)).trans (RingStr.comp_mul _ _ _).symm
  one_mem' _ _ := (RingStr.comp_one _).symm
  add_mem' ha hb _ _ f x :=
    (congrArg₂ (· + ·) (ha f x) (hb f x)).trans (RingStr.comp_add _ _ _).symm
  zero_mem' f _ := (map_zero (RingStr.pre (i.map f))).symm
  neg_mem' ha _ _ f x := (congrArg (- ·) (ha f x)).trans
    (map_neg (RingStr.pre (i.map f)) _).symm

variable (i) in
/-- These families are the morphisms of presheaves to the presheaf of the points of `O`. -/
def ptsEquiv (P : Cᵒᵖ ⥤ Type v) : (P ⟶ (restrictedYoneda i).obj O) ≃ ptsSubring i O P where
  toFun a := ⟨fun x => a.app (op x.fst) x.snd, fun f x =>
    ConcreteCategory.congr_hom (a.naturality f.op) x⟩
  invFun g := { app := fun c => ↾fun x => g.val ⟨c.unop, x⟩
                naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ fun x =>
                  g.property f.unop x }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The presheaf of the points of `O` on the objects of `C` is a ring. -/
@[instance_reducible]
def ptsRing : RingStr ((restrictedYoneda i).obj O) where
  ring P := (ptsEquiv i O P).commRing
  comp_add _ _ _ := rfl
  comp_mul _ _ _ := rfl
  comp_one _ := rfl

attribute [local instance] ptsRing

/-- The value of a morphism of presheaves at a section, as a point of `O`. -/
def ptsVal {P : Cᵒᵖ ⥤ Type v} (a : P ⟶ (restrictedYoneda i).obj O) {c : C}
    (x : P.obj (op c)) : i.obj c ⟶ O := a.app (op c) x

/-- The morphism of rings from the morphisms of presheaves to those of `E`. -/
noncomputable def ptsHom (P : Cᵒᵖ ⥤ Type v) :
    (P ⟶ (restrictedYoneda i).obj O) →+* ((assocF hi hE).obj P ⟶ O) :=
  RingHom.mk' ⟨⟨((assocAdj hi hE).homEquiv P O).symm, assoc_hom_ext hi hE fun x =>
      (toPt_symm hi hE _ x).trans (RingStr.comp_one _).symm⟩, fun a b =>
    assoc_hom_ext hi hE fun x => (toPt_symm hi hE _ x).trans (Eq.trans
      (congrArg₂ (fun k l : _ ⟶ O => k * l) (toPt_symm hi hE a x).symm (toPt_symm hi hE b x).symm)
      (RingStr.comp_mul _ _ _).symm)⟩ fun a b =>
    assoc_hom_ext hi hE fun x => (toPt_symm hi hE _ x).trans (Eq.trans
      (congrArg₂ (fun k l : _ ⟶ O => k + l) (toPt_symm hi hE a x).symm (toPt_symm hi hE b x).symm)
      (RingStr.comp_add _ _ _).symm)

lemma toPt_ptsHom {P : Cᵒᵖ ⥤ Type v} (a : P ⟶ (restrictedYoneda i).obj O) {c : C}
    (x : P.obj (op c)) : toPt hi hE P x ≫ ptsHom hi hE O P a = ptsVal O a x :=
  toPt_symm hi hE a x

/-- The object associated to the presheaf of the points of `O` is `O`. -/
noncomputable def ptsCounit : (assocF hi hE).obj ((restrictedYoneda i).obj O) ⟶ O :=
  (assocAdj hi hE).counit.app O

instance : IsIso (ptsCounit hi hE O) := by
  have h : (restrictedYoneda i).FullyFaithful :=
    (giraudEquivalence hE hi).fullyFaithfulFunctor.comp
      (fullyFaithfulSheafToPresheaf (giraudTopology hE hi) (Type v))
  have := h.full
  have := h.faithful
  exact inferInstanceAs (IsIso ((assocAdj hi hE).counit.app O))

lemma map_ptsCounit {P : Cᵒᵖ ⥤ Type v} (a : P ⟶ (restrictedYoneda i).obj O) :
    (assocF hi hE).map a ≫ ptsCounit hi hE O = ptsHom hi hE O P a :=
  ((assocAdj hi hE).homEquiv_counit _ _ a).symm

/-- The points of the ring associated to the presheaf of the points of `O` are those of `O`. -/
noncomputable def ptsCounitHom (T : E) :
    (T ⟶ (assocF hi hE).obj ((restrictedYoneda i).obj O)) →+* (T ⟶ O) :=
  RingHom.mk' ⟨⟨(· ≫ ptsCounit hi hE O), by
      rw [← ring_map_one (F := assocF hi hE) (O := (restrictedYoneda i).obj O) (S := ⊤_ _)
        (terminal.from T ≫ inv (terminalComparison (assocF hi hE)))]
      rw [Category.assoc, map_ptsCounit, map_one, RingStr.comp_one]⟩, fun x y => by
    obtain ⟨S, t, a, b, rfl, rfl⟩ := exists_generic₂ x y
    change (_ * _) ≫ _ = (_ ≫ _) * (_ ≫ _)
    rw [← ring_map_mul, Category.assoc, Category.assoc, Category.assoc, map_ptsCounit,
      map_ptsCounit, map_ptsCounit, map_mul, RingStr.comp_mul]⟩ fun x y => by
    obtain ⟨S, t, a, b, rfl, rfl⟩ := exists_generic₂ x y
    change (_ + _) ≫ _ = (_ ≫ _) + (_ ≫ _)
    rw [← ring_map_add, Category.assoc, Category.assoc, Category.assoc, map_ptsCounit,
      map_ptsCounit, map_ptsCounit, map_add, RingStr.comp_add]

/-- The same as an isomorphism. -/
noncomputable def ptsIso (T : E) :
    (T ⟶ O) ≃+* (T ⟶ (assocF hi hE).obj ((restrictedYoneda i).obj O)) :=
  (RingEquiv.ofBijective (ptsCounitHom hi hE O T)
    ⟨fun _ _ h => (cancel_mono (ptsCounit hi hE O)).1 h, fun a =>
      ⟨a ≫ inv (ptsCounit hi hE O), (Category.assoc _ _ _).trans
        ((congrArg (a ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _))⟩⟩).symm

lemma ptsIso_eq {T : E} (a : T ⟶ O) (b : T ⟶ (assocF hi hE).obj ((restrictedYoneda i).obj O))
    (h : b ≫ ptsCounit hi hE O = a) : ptsIso hi hE O T a = b :=
  (RingEquiv.symm_apply_eq _).2 h.symm

lemma ptsIso_comp {S T : E} (s : S ⟶ T) (a : T ⟶ O) :
    ptsIso hi hE O S (s ≫ a) = s ≫ ptsIso hi hE O T a :=
  ptsIso_eq _ _ _ _ _ ((Category.assoc _ _ _).trans (congrArg (s ≫ ·)
    ((ptsIso hi hE O T).symm_apply_apply a)))

end Ring

/-! ## Presheaves of modules on the generators -/

variable (i) in
/-- A presheaf of modules on `C`: for every object `c`, a module over the ring of the points of `O`
on `c`, with restrictions. -/
structure PMod (O : E) [RingStr O] where
  /-- The presheaf of sets. -/
  val : Cᵒᵖ ⥤ Type v
  /-- The groups. -/
  grp : ∀ c : C, AddCommGroup (val.obj (op c))
  /-- The operation of the points of `O`. -/
  mod : ∀ c : C, Module (i.obj c ⟶ O) (val.obj (op c))
  map_add : ∀ {c d : C} (f : d ⟶ c) (x y : val.obj (op c)),
    val.map f.op (x + y) = val.map f.op x + val.map f.op y
  map_smul : ∀ {c d : C} (f : d ⟶ c) (a : i.obj c ⟶ O) (x : val.obj (op c)),
    val.map f.op (a • x) = (i.map f ≫ a) • val.map f.op x

namespace PMod

attribute [local instance] ptsRing PMod.grp PMod.mod

variable {O : E} [RingStr O] (Q : PMod i O)

/-- The restrictions are morphisms of groups. -/
def res {c d : C} (f : d ⟶ c) : Q.val.obj (op c) →+ Q.val.obj (op d) :=
  AddMonoidHom.mk' (Q.val.map f.op) (Q.map_add f)

/-- The compatible families of sections. -/
def sections (P : Cᵒᵖ ⥤ Type v) :
    AddSubgroup (∀ x : (Σ c : C, P.obj (op c)), Q.val.obj (op x.fst)) where
  carrier := {g | ∀ {c d : C} (f : d ⟶ c) (x : P.obj (op c)),
    g ⟨d, P.map f.op x⟩ = Q.val.map f.op (g ⟨c, x⟩)}
  add_mem' ha hb _ _ f x := (congrArg₂ (· + ·) (ha f x) (hb f x)).trans (Q.map_add _ _ _).symm
  zero_mem' f _ := (map_zero (Q.res f)).symm
  neg_mem' ha _ _ f x := (congrArg (- ·) (ha f x)).trans (map_neg (Q.res f) _).symm

/-- These families are the morphisms of presheaves. -/
def sectionsEquiv (P : Cᵒᵖ ⥤ Type v) : (P ⟶ Q.val) ≃ Q.sections P where
  toFun a := ⟨fun x => a.app (op x.fst) x.snd, fun f x =>
    ConcreteCategory.congr_hom (a.naturality f.op) x⟩
  invFun g := { app := fun c => ↾fun x => g.val ⟨c.unop, x⟩
                naturality := fun _ _ f => ConcreteCategory.hom_ext _ _ fun x =>
                  g.property f.unop x }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The presheaf is a group. -/
@[instance_reducible]
def abStr : AbStr Q.val where
  grp P := (Q.sectionsEquiv P).addCommGroup
  comp_add _ _ _ := rfl

attribute [local instance] abStr

/-- The operation of the presheaf of the points of `O`. -/
def act {P : Cᵒᵖ ⥤ Type v} (a : P ⟶ (restrictedYoneda i).obj O) (m : P ⟶ Q.val) : P ⟶ Q.val :=
  (Q.sectionsEquiv P).symm ⟨fun x => ptsVal O a x.snd • (m.app (op x.fst) x.snd :
    Q.val.obj (op x.fst)), fun f x => by
      refine Eq.trans ?_ (Q.map_smul f _ _).symm
      exact congrArg₂ (· • ·) (ConcreteCategory.congr_hom (a.naturality f.op) x)
        (ConcreteCategory.congr_hom (m.naturality f.op) x)⟩

/-- The presheaf is a module. -/
@[instance_reducible]
def modStr : ModStr ((restrictedYoneda i).obj O) Q.val where
  mod P :=
    letI : SMul (P ⟶ (restrictedYoneda i).obj O) (P ⟶ Q.val) := ⟨Q.act⟩
    { one_smul := fun _ => (Q.sectionsEquiv P).injective (Subtype.ext (funext fun _ =>
        one_smul _ _))
      mul_smul := fun _ _ _ => (Q.sectionsEquiv P).injective (Subtype.ext (funext fun _ =>
        mul_smul _ _ _))
      smul_zero := fun _ => (Q.sectionsEquiv P).injective (Subtype.ext (funext fun _ =>
        smul_zero _))
      smul_add := fun _ _ _ => (Q.sectionsEquiv P).injective (Subtype.ext (funext fun _ =>
        smul_add _ _ _))
      add_smul := fun _ _ _ => (Q.sectionsEquiv P).injective (Subtype.ext (funext fun _ =>
        add_smul _ _ _))
      zero_smul := fun _ => (Q.sectionsEquiv P).injective (Subtype.ext (funext fun _ =>
        zero_smul _ _)) }
  comp_smul _ _ _ := rfl

attribute [local instance] modStr

/-! ## The associated module -/

/-- The object of `E` associated to a presheaf of modules. -/
noncomputable def assoc : E := (assocF hi hE).obj Q.val

/-- A point of the associated module, as a point of the associated object. -/
noncomputable def assocPt {T : E} (m : T ⟶ Q.assoc hi hE) : T ⟶ (assocF hi hE).obj Q.val := m

noncomputable instance : AbStr (Q.assoc hi hE) := AbStr.map (assocF hi hE) Q.val

noncomputable instance : ModStr O (Q.assoc hi hE) where
  mod T := Module.compHom (T ⟶ (assocF hi hE).obj Q.val) (ptsIso hi hE O T).toRingHom
  comp_smul {S T} s a m := by
    change s ≫ (ptsIso hi hE O T a • Q.assocPt hi hE m) =
      ptsIso hi hE O S (s ≫ a) • (s ≫ Q.assocPt hi hE m)
    rw [ModStr.comp_smul, ptsIso_comp]

lemma assoc_smul {T : E} (a : T ⟶ O) (m : T ⟶ Q.assoc hi hE) :
    Q.assocPt hi hE (a • m) = ptsIso hi hE O T a • Q.assocPt hi hE m := rfl

/-- The morphism from a representable presheaf which corresponds to a section. -/
def hat {P : Cᵒᵖ ⥤ Type v} {c : C} (x : P.obj (op c)) : yoneda.obj c ⟶ P := yonedaEquiv.symm x

lemma toPt_hat {P : Cᵒᵖ ⥤ Type v} {c : C} (x : P.obj (op c)) :
    toPt hi hE P x = toPt hi hE (yoneda.obj c) (𝟙 c) ≫ (assocF hi hE).map (hat x) := by
  refine Eq.trans (congrArg _ ?_) (toPt_nat hi hE (hat x) (𝟙 c))
  exact (yonedaEquiv.apply_symm_apply x).symm

/-- The linear map from the sections of the presheaf to the points of the associated module. -/
noncomputable def unit (c : C) : Q.val.obj (op c) →ₗ[(i.obj c ⟶ O)] (i.obj c ⟶ Q.assoc hi hE) where
  toFun := toPt hi hE Q.val
  map_add' x y := by
    rw [toPt_hat, toPt_hat hi hE x, toPt_hat hi hE y]
    have h1 : hat (x + y) = hat x + hat y := by
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun f => ?_)
      exact Q.map_add f x y
    rw [h1]
    exact grp_map_add _ _ _
  map_smul' a x := by
    rw [toPt_hat, toPt_hat hi hE x]
    let a' : yoneda.obj c ⟶ (restrictedYoneda i).obj O := hat (P := (restrictedYoneda i).obj O) a
    have h1 : hat (a • x) = a' • hat x := by
      refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun f => ?_)
      exact Q.map_smul f a x
    rw [h1, mod_map_smul]
    refine Eq.trans (congrArg (· • (toPt hi hE (yoneda.obj c) (𝟙 c) ≫
      (assocF hi hE).map (hat x))) (ptsIso_eq hi hE O a _ ?_).symm)
        (Q.assoc_smul hi hE a _).symm
    rw [Category.assoc, map_ptsCounit, toPt_ptsHom]
    exact (congrArg (· ≫ a) (i.map_id c)).trans (Category.id_comp a)

lemma unit_map {c d : C} (f : d ⟶ c) (x : Q.val.obj (op c)) :
    Q.unit hi hE d (Q.val.map f.op x) = i.map f ≫ Q.unit hi hE c x := toPt_map hi hE Q.val f x

lemma unit_locInj {c : C} (x : Q.val.obj (op c)) (h : Q.unit hi hE c x = 0) :
    LocC i fun d f => (Q.val.map f.op x : Q.val.obj (op d)) = 0 :=
  LocC.mono (toPt_locInj hi hE Q.val x 0 (h.trans (map_zero (Q.unit hi hE c)).symm))
    fun f hf => hf.trans (map_zero (Q.res f))

lemma unit_locSurj {c : C} (y : i.obj c ⟶ Q.assoc hi hE) :
    LocC i fun d f => ∃ x, Q.unit hi hE d x = i.map f ≫ y := toPt_locSurj hi hE Q.val y

/-- Two morphisms out of the associated module are equal if they agree on the sections. -/
lemma assoc_ext {X : E} {f g : Q.assoc hi hE ⟶ X}
    (h : ∀ {c : C} (x : Q.val.obj (op c)), Q.unit hi hE c x ≫ f = Q.unit hi hE c x ≫ g) : f = g :=
  assoc_hom_ext hi hE h

/-- The universal property of the associated module. -/
theorem exists_desc {Y : E} [AbStr Y] [ModStr O Y]
    (g : ∀ c : C, Q.val.obj (op c) →ₗ[(i.obj c ⟶ O)] (i.obj c ⟶ Y))
    (hg : ∀ {c d : C} (f : d ⟶ c) (x : Q.val.obj (op c)),
      g d (Q.val.map f.op x) = i.map f ≫ g c x) :
    ∃ t : Q.assoc hi hE ⟶ Y, IsLinear O t ∧ ∀ (c : C) (x : Q.val.obj (op c)),
      Q.unit hi hE c x ≫ t = g c x := by
  let g' : Q.val ⟶ (restrictedYoneda i).obj Y :=
    { app := fun c => ↾fun x => g c.unop x
      naturality := fun c d f => ConcreteCategory.hom_ext _ _ fun x => hg f.unop x }
  let t : Q.assoc hi hE ⟶ Y := ((assocAdj hi hE).homEquiv _ _).symm g'
  have ht : ∀ (c : C) (x : Q.val.obj (op c)), Q.unit hi hE c x ≫ t = g c x :=
    fun c x => toPt_symm hi hE g' x
  refine ⟨t, ⟨fun {T} x y => hi _ _ _ _ fun c k => ?_, fun {T} a x => hi _ _ _ _ fun c k => ?_⟩, ht⟩
  · refine LocC.trans (Q.unit_locSurj hi hE (k ≫ x)) (q := fun _ f => i.map f ≫ k ≫ (x + y) ≫ t =
      i.map f ≫ k ≫ (x ≫ t + y ≫ t)) (fun {d} f ⟨x', hx'⟩ => LocC.mono
        (Q.unit_locSurj hi hE (i.map f ≫ k ≫ y)) fun {d'} f' ⟨y', hy'⟩ => ?_) _ _
          fun _ hf => hf
    have hx : i.map (f' ≫ f) ≫ k ≫ x = Q.unit hi hE d' (Q.val.map f'.op x') := by
      rw [unit_map, hx', i.map_comp, Category.assoc]
    have hy : i.map (f' ≫ f) ≫ k ≫ y = Q.unit hi hE d' y' := by
      rw [hy', i.map_comp, Category.assoc]
    have h1 : i.map (f' ≫ f) ≫ k ≫ (x + y) = Q.unit hi hE d' (Q.val.map f'.op x' + y') := by
      rw [AbStr.comp_add, AbStr.comp_add, hx, hy, _root_.map_add]
    calc i.map (f' ≫ f) ≫ k ≫ (x + y) ≫ t = (i.map (f' ≫ f) ≫ k ≫ (x + y)) ≫ t := by
          simp only [Category.assoc]
      _ = (i.map (f' ≫ f) ≫ k ≫ x) ≫ t + (i.map (f' ≫ f) ≫ k ≫ y) ≫ t := by
          rw [h1, hx, hy, ht, ht, ht, _root_.map_add]
      _ = i.map (f' ≫ f) ≫ k ≫ (x ≫ t + y ≫ t) := by
          simp only [AbStr.comp_add, Category.assoc]
  · refine LocC.mono (Q.unit_locSurj hi hE (k ≫ x)) (q := fun _ f => i.map f ≫ k ≫ (a • x) ≫ t =
      i.map f ≫ k ≫ (a • (x ≫ t))) (fun {d} f ⟨x', hx'⟩ => ?_) _ _ fun _ hf => hf
    have h1 : i.map f ≫ k ≫ (a • x) = Q.unit hi hE d ((i.map f ≫ k ≫ a) • x') := by
      rw [ModStr.comp_smul, ModStr.comp_smul, ← hx', _root_.map_smul]
    calc i.map f ≫ k ≫ (a • x) ≫ t = (i.map f ≫ k ≫ (a • x)) ≫ t := by
          simp only [Category.assoc]
      _ = (i.map f ≫ k ≫ a) • (i.map f ≫ k ≫ x) ≫ t := by
          rw [h1, ht, _root_.map_smul, ← ht, hx']
      _ = i.map f ≫ k ≫ (a • (x ≫ t)) := by
          simp only [ModStr.comp_smul, Category.assoc]

end PMod

end Buffalo.Topos.FlatObj
