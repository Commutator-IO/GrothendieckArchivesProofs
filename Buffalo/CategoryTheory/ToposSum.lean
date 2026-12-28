/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Buffalo.CategoryTheory.ToposInduced
public import Buffalo.CategoryTheory.ToposPart03b
public import Mathlib.CategoryTheory.Sites.GlobalSections
import Grothendieck.Attr

/-!
# Buffalo, topos theory: the final topos and the sums of topoi

## Main results

* `uniqueHomToSet`, `uniqueIsoToSet`: between two morphisms from a category to `Set` there is
  exactly one 2-cell, and it is an isomorphism;
* `toSet`, `toSetInvIso`: the morphism `Sh(C, J) → Set`, of inverse image `I ↦ ∐_I 1`;
* `equivSet_iff`: a topos is equivalent to `Set` if and only if `I ↦ I_E` is an equivalence;
* `pi_isGiraudTopos`: the product category of a small family of topoi is a topos;
* `sumEquiv`: `Homtop(∏ E_i, F) ≌ ∏ Homtop(E_i, F)`.

## References

* the Buffalo lectures on topos theory (1973), video `URU5jgTvjhU`, 9:17:23, and video
  `PqCQM3Pcl6Q`, 1:15:41, 1:40:43
-/

@[expose] public section

universe w v u u₁ v₁ u₂ v₂

open CategoryTheory Limits Opposite TypeCat

namespace Buffalo.Topos.Sum

open Buffalo.Topos.Part02 Buffalo.Topos.Part03 Buffalo.Topos.Exactness

noncomputable section

/-! ## The final topos -/

section Final

variable {E : Type u₁} [Category.{w} E]

/-- The inverse image of the point is final. -/
def invPointIsTerminal (f : TopMor E (Type w)) : IsTerminal (f.inv.obj PUnit.{w + 1}) := by
  have := f.lex
  exact Types.isTerminalPUnit.isTerminalObj f.inv _

/-- The elements of `f_* X` are the morphisms `f^*(pt) → X`. -/
def dirElt (f : TopMor E (Type w)) (X : E) : (f.inv.obj PUnit.{w + 1} ⟶ X) ≃ f.dir.obj X :=
  (f.adj.homEquiv _ _).trans
    ⟨fun k => k PUnit.unit, fun x => ↾fun _ => x, fun _ => rfl, fun _ => rfl⟩

lemma dirElt_comp (f : TopMor E (Type w)) {X Y : E} (a : f.inv.obj PUnit.{w + 1} ⟶ X)
    (k : X ⟶ Y) : dirElt f Y (a ≫ k) = f.dir.map k (dirElt f X a) :=
  ConcreteCategory.congr_hom (f.adj.homEquiv_naturality_right a k) PUnit.unit

/-- The 2-cell between two morphisms to `Set`. -/
def homToSet (f g : TopMor E (Type w)) : f.dir ⟶ g.dir where
  app X := ↾fun x => dirElt g X ((invPointIsTerminal f).from _ ≫ (dirElt f X).symm x)
  naturality X Y k := by
    ext x
    obtain ⟨a, rfl⟩ := (dirElt f X).surjective x
    change dirElt g Y (_ ≫ (dirElt f Y).symm (f.dir.map k (dirElt f X a))) =
      g.dir.map k (dirElt g X (_ ≫ (dirElt f X).symm (dirElt f X a)))
    rw [← dirElt_comp, ← dirElt_comp, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      Category.assoc]

/-- PqCQM3Pcl6Q-4541 (1:15:41) [prop], uniqueness: between two morphisms of topoi `f, g : E → Set`
there is exactly one 2-cell. -/
@[buffalo "PqCQM3Pcl6Q-4541"]
instance uniqueHomToSet (f g : TopMor E (Type w)) : Unique (f ⟶ g) where
  default := homToSet f g
  uniq η := by
    refine NatTrans.ext (funext fun X => ?_)
    ext x
    obtain ⟨a, rfl⟩ := (dirElt f X).surjective x
    have h1 (θ : f.dir ⟶ g.dir) : θ.app X (dirElt f X a) =
        g.dir.map a (θ.app _ (dirElt f _ (𝟙 _))) := by
      rw [← NatTrans.naturality_apply θ a, ← dirElt_comp, Category.id_comp]
    refine (h1 η).trans (Eq.trans (congrArg (g.dir.map a) ?_) (h1 (homToSet f g)).symm)
    exact (dirElt g _).symm.injective ((invPointIsTerminal f).hom_ext _ _)

/-- PqCQM3Pcl6Q-4541 (1:15:41) [prop], uniqueness: two morphisms of topoi `E → Set` are isomorphic,
by a unique isomorphism. -/
@[buffalo "PqCQM3Pcl6Q-4541"]
instance uniqueIsoToSet (f g : TopMor E (Type w)) : Unique (f ≅ g) where
  default := ⟨default, default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  uniq _ := Iso.ext (Subsingleton.elim _ _)

/-- `f^*(I)` is the coproduct of the `f^*(pt)`, `i ∈ I`. -/
def invIsColimit (f : TopMor E (Type w)) (I : Type w) : IsColimit
    (Cofan.mk (f.inv.obj I) fun i : I => f.inv.map (↾fun _ : PUnit.{w + 1} => i)) := by
  have := f.adj.leftAdjoint_preservesColimits
  let c : Cofan fun _ : I => PUnit.{w + 1} := Cofan.mk I fun i => ↾fun _ => i
  have hc : IsColimit c := Cofan.IsColimit.mk _ (fun s => ↾fun i => s.inj i PUnit.unit)
    (fun s i => by ext; rfl) fun s m hm => by
      ext i
      exact ConcreteCategory.congr_hom (hm i) PUnit.unit
  exact isColimitCofanMkObjOfIsColimit f.inv _ _ hc

variable {C : Type w} [SmallCategory C] (J : GrothendieckTopology C)

/-- PqCQM3Pcl6Q-4541 (1:15:41) [prop], existence: the morphism of topoi `Sh(C, J) → Set`, for any
small site: its inverse image is the constant sheaf functor and its direct image the functor of
global sections. -/
@[buffalo "PqCQM3Pcl6Q-4541"]
def toSet : TopMor (Sheaf J (Type w)) (Type w) where
  inv := constantSheaf J (Type w)
  dir := Sheaf.Γ J (Type w)
  adj := constantSheafΓAdj J (Type w)
  lex := by
    have h1 : PreservesFiniteLimits (Functor.const Cᵒᵖ : Type w ⥤ Cᵒᵖ ⥤ Type w) := by
      have : PreservesLimitsOfSize.{0, 0} (Functor.const Cᵒᵖ : Type w ⥤ Cᵒᵖ ⥤ Type w) :=
        (colimConstAdj (J := Cᵒᵖ) (C := Type w)).rightAdjoint_preservesLimits
      exact PreservesLimitsOfSize.preservesFiniteLimits _
    exact comp_preservesFiniteLimits _ _

/-- The inverse image of `E → Set` is `I ↦ ∐_I 1`. -/
def toSetInvIso [HasTerminal E] [HasCoproducts.{w} E] (f : TopMor E (Type w)) (I : Type w) :
    f.inv.obj I ≅ ∐ fun _ : I => ⊤_ E :=
  (invIsColimit f I).coconePointUniqueUpToIso (colimit.isColimit _) ≪≫
    Sigma.mapIso fun _ => (invPointIsTerminal f).uniqueUpToIso terminalIsTerminal

/-- URU5jgTvjhU-33443 (9:17:23) [prop] A topos `E` is a point, that is equivalent to `Set`, if and
only if the functor `I ↦ I_E` from `Set` to `E` (the inverse image of the morphism `E → Set`) is an
equivalence. -/
@[buffalo "URU5jgTvjhU-33443"]
theorem equivSet_iff (f : TopMor E (Type w)) : Nonempty (E ≌ Type w) ↔ f.inv.IsEquivalence := by
  constructor
  · rintro ⟨e⟩
    let g : TopMor E (Type w) := ⟨e.inverse, e.functor, e.symm.toAdjunction, inferInstance⟩
    let α : f ≅ g := default
    have h1 : g.dir.IsEquivalence := inferInstanceAs e.functor.IsEquivalence
    have h2 : f.dir.IsEquivalence := Functor.isEquivalence_of_iso
      (⟨α.inv, α.hom, α.inv_hom_id, α.hom_inv_id⟩ : g.dir ≅ f.dir)
    exact (TopMor.dir_isEquivalence_iff_inv f).1 h2
  · intro h
    exact ⟨f.inv.asEquivalence.symm⟩

end Final

/-! ## Products of categories -/

section Products

variable {I : Type w} {E : I → Type u₁} [∀ i, Category.{v₁} (E i)]

section Adjoints

variable (i : I)

open Classical in
/-- The object of `∏ E_i` equal to `X` at `i` and final elsewhere. -/
def inclObj [∀ i, HasTerminal (E i)] (X : E i) (j : I) : E j :=
  if h : i = j then (h ▸ X : E j) else ⊤_ E j

open Classical in
/-- The object of `∏ E_i` equal to `X` at `i` and initial elsewhere. -/
def inclObj' [∀ i, HasInitial (E i)] (X : E i) (j : I) : E j :=
  if h : i = j then (h ▸ X : E j) else ⊥_ E j

/-- The value at `i`. -/
def inclIso [∀ i, HasTerminal (E i)] (X : E i) : inclObj i X i ≅ X :=
  eqToIso (by simp [inclObj])

/-- The value at `i`. -/
def inclIso' [∀ i, HasInitial (E i)] (X : E i) : inclObj' i X i ≅ X :=
  eqToIso (by simp [inclObj'])

/-- The value elsewhere. -/
def inclTerminal [∀ i, HasTerminal (E i)] (X : E i) {j : I} (h : i ≠ j) :
    IsTerminal (inclObj i X j) :=
  terminalIsTerminal.ofIso (eqToIso (by simp [inclObj, h]))

/-- The value elsewhere. -/
def inclInitial [∀ i, HasInitial (E i)] (X : E i) {j : I} (h : i ≠ j) :
    IsInitial (inclObj' i X j) :=
  initialIsInitial.ofIso (eqToIso (by simp [inclObj', h]))

open Classical in
/-- The morphisms to `inclObj i X` are the morphisms `Z i → X`. -/
def inclHomEquiv [∀ i, HasTerminal (E i)] (Z : ∀ i, E i) (X : E i) :
    (Z i ⟶ X) ≃ (Z ⟶ (fun j => inclObj i X j : ∀ i, E i)) where
  toFun f j := if h : i = j then by subst h; exact f ≫ (inclIso i X).inv
    else (inclTerminal i X h).from _
  invFun g := g i ≫ (inclIso i X).hom
  left_inv f := by simp
  right_inv g := by
    funext j
    by_cases h : i = j
    · subst h
      simp
    · exact (inclTerminal i X h).hom_ext _ _

open Classical in
/-- The morphisms from `inclObj' i X` are the morphisms `X → Z i`. -/
def inclHomEquiv' [∀ i, HasInitial (E i)] (X : E i) (Z : ∀ i, E i) :
    ((fun j => inclObj' i X j : ∀ i, E i) ⟶ Z) ≃ (X ⟶ Z i) where
  toFun g := (inclIso' i X).inv ≫ g i
  invFun f j := if h : i = j then by subst h; exact (inclIso' i X).hom ≫ f
    else (inclInitial i X h).to _
  left_inv g := by
    funext j
    by_cases h : i = j
    · subst h
      simp
    · exact (inclInitial i X h).hom_ext _ _
  right_inv f := by simp

instance [∀ i, HasTerminal (E i)] : (Pi.eval E i).IsLeftAdjoint :=
  (Adjunction.adjunctionOfEquivRight (F := Pi.eval E i) (fun Z X => inclHomEquiv i Z X)
    fun Z' Z X f g => by
      apply (inclHomEquiv i Z' X).symm.injective
      refine ((inclHomEquiv i Z' X).symm_apply_apply (f i ≫ g)).trans ?_
      change f i ≫ g = (f i ≫ inclHomEquiv i Z X g i) ≫ (inclIso i X).hom
      rw [Category.assoc]
      exact congrArg (f i ≫ ·) ((inclHomEquiv i Z X).symm_apply_apply g).symm).isLeftAdjoint

instance [∀ i, HasInitial (E i)] : (Pi.eval E i).IsRightAdjoint :=
  (Adjunction.adjunctionOfEquivLeft (G := Pi.eval E i) (fun X Z => inclHomEquiv' i X Z)
    fun X Z Z' f g => by
      exact (Category.assoc _ _ _).symm).isRightAdjoint

end Adjoints

/-- A cone in `∏ E_i` is a limit if its components are. -/
def isLimitPi {K : Type*} [Category* K] {D : K ⥤ ∀ i, E i} {c : Cone D}
    (h : ∀ i, IsLimit ((Pi.eval E i).mapCone c)) : IsLimit c where
  lift s i := (h i).lift ((Pi.eval E i).mapCone s)
  fac s j := funext fun i => (h i).fac ((Pi.eval E i).mapCone s) j
  uniq s m hm := funext fun i => (h i).uniq ((Pi.eval E i).mapCone s) (m i) fun j =>
    congrFun (hm j) i

/-- A cocone in `∏ E_i` is a colimit if its components are. -/
def isColimitPi {K : Type*} [Category* K] {D : K ⥤ ∀ i, E i} {c : Cocone D}
    (h : ∀ i, IsColimit ((Pi.eval E i).mapCocone c)) : IsColimit c where
  desc s i := (h i).desc ((Pi.eval E i).mapCocone s)
  fac s j := funext fun i => (h i).fac ((Pi.eval E i).mapCocone s) j
  uniq s m hm := funext fun i => (h i).uniq ((Pi.eval E i).mapCocone s) (m i) fun j =>
    congrFun (hm j) i

lemma hasLimitPi {K : Type*} [Category* K] (D : K ⥤ ∀ i, E i)
    [∀ i, HasLimit (D ⋙ Pi.eval E i)] : HasLimit D :=
  ⟨⟨⟨fun i => limit (D ⋙ Pi.eval E i),
    { app := fun j i => limit.π (D ⋙ Pi.eval E i) j
      naturality := fun _ _ f => funext fun i =>
        (limit.cone (D ⋙ Pi.eval E i)).π.naturality f }⟩,
    isLimitPi fun i => (limit.isLimit (D ⋙ Pi.eval E i)).ofIsoLimit
      (Cone.ext (Iso.refl _) fun _ => (Category.id_comp _).symm)⟩⟩

lemma hasColimitPi {K : Type*} [Category* K] (D : K ⥤ ∀ i, E i)
    [∀ i, HasColimit (D ⋙ Pi.eval E i)] : HasColimit D :=
  ⟨⟨⟨fun i => colimit (D ⋙ Pi.eval E i),
    { app := fun j i => colimit.ι (D ⋙ Pi.eval E i) j
      naturality := fun _ _ f => funext fun i =>
        (colimit.cocone (D ⋙ Pi.eval E i)).ι.naturality f }⟩,
    isColimitPi fun i => (colimit.isColimit (D ⋙ Pi.eval E i)).ofIsoColimit
      (Cocone.ext (Iso.refl _) fun _ => Category.comp_id _)⟩⟩

lemma pi_lift_π {F : Type*} [Category* F] {Z : F} {G : I → F} [HasProduct G]
    (f : ∀ i, Z ⟶ G i) (i : I) : Limits.Pi.lift f ≫ Limits.Pi.π G i = f i := by simp

/-- `f^* ⊣ f_*` for the functor `F → ∏ E_i` of components `f_i^*`. -/
def piAdj {F : Type u₂} [Category.{v₂} F] [HasProductsOfShape I F] (L : ∀ i, F ⥤ E i)
    (R : ∀ i, E i ⥤ F) (adj : ∀ i, L i ⊣ R i) :
    Functor.pi' L ⊣ ({ obj := fun X => ∏ᶜ fun i => (R i).obj (X i)
                       map := fun f => Limits.Pi.map fun i => (R i).map (f i) } : (∀ i, E i) ⥤ F) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Y X =>
        { toFun := fun g => Pi.lift fun i => (adj i).homEquiv _ _ (g i)
          invFun := fun g i => ((adj i).homEquiv _ _).symm (g ≫ Pi.π _ i)
          left_inv := fun g => by
            funext i
            refine (congrArg _ (pi_lift_π _ i)).trans ?_
            exact ((adj i).homEquiv Y (X i)).symm_apply_apply (g i)
          right_inv := fun g => by
            ext i
            simp }
      homEquiv_naturality_left_symm := fun f g => by
        funext i
        change ((adj i).homEquiv _ _).symm ((f ≫ g) ≫ Pi.π _ i) = (L i).map f ≫ _
        rw [Category.assoc, Adjunction.homEquiv_naturality_left_symm]
        rfl
      homEquiv_naturality_right := fun {Y X X'} f g => by
        ext i
        change Pi.lift (fun i => (adj i).homEquiv _ _ (f i ≫ g i)) ≫ _ =
          (Pi.lift (fun i => (adj i).homEquiv _ _ (f i)) ≫
            Limits.Pi.map fun i => (R i).map (g i)) ≫ _
        refine (pi_lift_π _ i).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        rw [Limits.Pi.map_π]
        refine Eq.trans ?_ (Category.assoc _ _ _)
        refine ((adj i).homEquiv_naturality_right (f i) (g i)).trans ?_
        exact congrArg (· ≫ (R i).map (g i))
          (pi_lift_π (fun i => (adj i).homEquiv Y (X i) (f i)) i).symm }

/-! ## The sum of a family of topoi -/

/-- PqCQM3Pcl6Q-6043 (1:40:43) [prop] The inclusion `E_i → ∏ E_i`, a morphism of topoi whose
inverse image is the projection. -/
@[buffalo "PqCQM3Pcl6Q-6043"]
def inclusion [∀ i, HasTerminal (E i)] [∀ i, HasInitial (E i)] (i : I) :
    TopMor (E i) (∀ i, E i) where
  inv := Pi.eval E i
  dir := (Pi.eval E i).rightAdjoint
  adj := Adjunction.ofIsLeftAdjoint _
  lex := by
    have : PreservesLimitsOfSize.{0, 0} (Pi.eval E i) :=
      (Adjunction.ofIsRightAdjoint (Pi.eval E i)).rightAdjoint_preservesLimits
    exact PreservesLimitsOfSize.preservesFiniteLimits _

variable {F : Type u₂} [Category.{v₂} F]

variable (E F) in
/-- The composition with the inclusions: `Homtop(∏ E_i, F) ⥤ ∏ Homtop(E_i, F)`. -/
def sumFunctor [∀ i, HasTerminal (E i)] [∀ i, HasInitial (E i)] :
    TopMor (∀ i, E i) F ⥤ ∀ i, TopMor (E i) F where
  obj M i := (inclusion i).comp M
  map {M M'} η i := Functor.whiskerLeft (inclusion i).dir (η : M.dir ⟶ M'.dir)
  map_id _ := funext fun _ => rfl
  map_comp _ _ := funext fun _ => rfl

section Equivalence

variable [∀ i, HasTerminal (E i)] [∀ i, HasInitial (E i)]

lemma homEquivInv_sumFunctor {M M' : TopMor (∀ i, E i) F} (η : M ⟶ M') (i : I) :
    TopMor.homEquivInv _ _ ((sumFunctor E F).map η i) =
      Functor.whiskerRight (TopMor.homEquivInv _ _ η) (Pi.eval E i) := by
  obtain ⟨τ, rfl⟩ := (TopMor.homEquivInv M M').symm.surjective η
  rw [Equiv.apply_symm_apply]
  apply (TopMor.homEquivInv _ _).symm.injective
  rw [Equiv.symm_apply_apply]
  exact (conjugateEquiv_whiskerRight M.adj M'.adj (inclusion i).adj τ).symm

instance : (sumFunctor E F).Faithful where
  map_injective {M M'} η η' h := by
    apply (TopMor.homEquivInv M M').injective
    refine NatTrans.ext (funext fun Y => funext fun i => ?_)
    have h1 := congrArg (TopMor.homEquivInv _ _) (congrFun h i)
    rw [homEquivInv_sumFunctor, homEquivInv_sumFunctor] at h1
    exact NatTrans.congr_app h1 Y

instance : (sumFunctor E F).Full where
  map_surjective {M M'} θ := by
    let σ (i : I) : M'.inv ⋙ Pi.eval E i ⟶ M.inv ⋙ Pi.eval E i := TopMor.homEquivInv _ _ (θ i)
    let τ : M'.inv ⟶ M.inv := { app := fun Y i => (σ i).app Y
                                naturality := fun Y Y' f => funext fun i => (σ i).naturality f }
    refine ⟨(TopMor.homEquivInv M M').symm τ, funext fun i => ?_⟩
    apply (TopMor.homEquivInv _ _).injective
    rw [homEquivInv_sumFunctor, Equiv.apply_symm_apply]
    rfl

/-- The morphism `∏ E_i → F` defined by a family of morphisms `E_i → F`. -/
def sumDesc [HasProductsOfShape I F] (N : ∀ i, TopMor (E i) F) : TopMor (∀ i, E i) F where
  inv := Functor.pi' fun i => (N i).inv
  dir := _
  adj := piAdj (fun i => (N i).inv) (fun i => (N i).dir) fun i => (N i).adj
  lex := ⟨fun J _ _ => ⟨fun {K} => ⟨fun {c} hc => by
    refine ⟨isLimitPi fun i => ?_⟩
    have := (N i).lex
    exact isLimitOfPreserves (N i).inv hc⟩⟩⟩

instance [HasProductsOfShape I F] : (sumFunctor E F).EssSurj where
  mem_essImage N := ⟨sumDesc N, ⟨CategoryTheory.Pi.isoMk fun i => TopMor.isoMk
    (conjugateIsoEquiv ((inclusion i).comp (sumDesc N)).adj (N i).adj (Iso.refl _))⟩⟩

variable (E F) in
/-- PqCQM3Pcl6Q-6043 (1:40:43) [prop] `∏ E_i` is the sum of the `E_i` in the 2-category of topoi:
the composition with the inclusions `E_i → ∏ E_i` is an equivalence of categories
`Homtop(∏ E_i, F) ≌ ∏ Homtop(E_i, F)`. (Only the initial and final objects of the `E_i` and the
products of `F` are used.) -/
@[buffalo "PqCQM3Pcl6Q-6043"]
def sumEquiv [HasProductsOfShape I F] : TopMor (∀ i, E i) F ≌ ∀ i, TopMor (E i) F :=
  have : (sumFunctor E F).IsEquivalence := { }
  (sumFunctor E F).asEquivalence

end Equivalence

end Products

/-! ## The product of a family of topoi is a topos -/

/-- A functor with a left adjoint preserves the equivalence relations. -/
lemma IsEquivRel.map {D : Type u₁} [Category.{v₁} D] {D' : Type u₂} [Category.{v₂} D']
    {G : D ⥤ D'} {L : D' ⥤ D} (adj : L ⊣ G) {R Y : D} {r₁ r₂ : R ⟶ Y} (h : IsEquivRel r₁ r₂) :
    IsEquivRel (G.map r₁) (G.map r₂) := by
  have key {Z : D'} (a : L.obj Z ⟶ R) (r : R ⟶ Y) :
      adj.homEquiv _ _ a ≫ G.map r = adj.homEquiv _ _ (a ≫ r) :=
    (adj.homEquiv_naturality_right _ _).symm
  refine ⟨fun {Z} a b h₁ h₂ => ?_, fun {Z} y => ?_, fun {Z} a => ?_, fun {Z} a b hab => ?_⟩
  · obtain ⟨a, rfl⟩ := (adj.homEquiv _ _).surjective a
    obtain ⟨b, rfl⟩ := (adj.homEquiv _ _).surjective b
    rw [key, key] at h₁ h₂
    exact congrArg _ (h.mono a b ((adj.homEquiv _ _).injective h₁)
      ((adj.homEquiv _ _).injective h₂))
  · obtain ⟨y, rfl⟩ := (adj.homEquiv _ _).surjective y
    obtain ⟨a, rfl, h₂⟩ := h.refl y
    exact ⟨adj.homEquiv _ _ a, key _ _, by rw [key, h₂]⟩
  · obtain ⟨a, rfl⟩ := (adj.homEquiv _ _).surjective a
    obtain ⟨b, h₁, h₂⟩ := h.symm a
    exact ⟨adj.homEquiv _ _ b, by rw [key, key, h₁], by rw [key, key, h₂]⟩
  · obtain ⟨a, rfl⟩ := (adj.homEquiv _ _).surjective a
    obtain ⟨b, rfl⟩ := (adj.homEquiv _ _).surjective b
    rw [key, key] at hab
    obtain ⟨c, h₁, h₂⟩ := h.trans a b ((adj.homEquiv _ _).injective hab)
    exact ⟨adj.homEquiv _ _ c, by rw [key, key, h₁], by rw [key, key, h₂]⟩

section PiTopos

variable {I : Type v} {E : I → Type u} [∀ i, Category.{v} (E i)]

/-- A cocone in `∏ E_i` is a universal colimit if its components are. -/
lemma isUniversalColimit_pi [∀ i, HasInitial (E i)] {K : Type*} [Category* K] {D : K ⥤ ∀ i, E i}
    (c : Cocone D) (h : ∀ i, IsUniversalColimit ((Pi.eval E i).mapCocone c)) :
    IsUniversalColimit c := by
  intro D' c' α f hα hα' hp
  have h1 (i : I) : IsColimit ((Pi.eval E i).mapCocone c') := by
    refine (h i ((Pi.eval E i).mapCocone c') (Functor.whiskerRight α (Pi.eval E i)) (f i) ?_
      (hα'.whiskerRight _) fun j => ?_).some
    · ext j
      exact congrFun (NatTrans.congr_app hα j) i
    · exact (hp j).map (Pi.eval E i)
  exact ⟨isColimitPi h1⟩

/-- PqCQM3Pcl6Q-6043 (1:40:43) [prop] The product category of a small family of topoi is a topos
(it satisfies Giraud's axioms). -/
@[buffalo "PqCQM3Pcl6Q-6043"]
theorem pi_isGiraudTopos (hE : ∀ i, IsGiraudTopos (E i)) : IsGiraudTopos (∀ i, E i) := by
  simp only [isGiraudTopos_iff] at hE ⊢
  have h1 (i) := (hE i).finiteLimits
  have h2 (i) := (hE i).coproducts
  have h3 (i) : HasInitial (E i) := inferInstance
  have h4 (i) : PreservesColimitsOfSize.{v, v} (Pi.eval E i) :=
    (Adjunction.ofIsLeftAdjoint (Pi.eval E i)).leftAdjoint_preservesColimits
  have h4' (i) : PreservesColimitsOfSize.{0, 0} (Pi.eval E i) :=
    (Adjunction.ofIsLeftAdjoint (Pi.eval E i)).leftAdjoint_preservesColimits
  have huc {ι : Type v} {Xs : ι → ∀ i, E i} (c : Cofan Xs) (hc : IsColimit c) (i : I) :
      IsColimit (Cofan.mk (c.pt i) fun j => c.inj j i) :=
    isColimitCofanMkObjOfIsColimit (Pi.eval E i) _ _ hc
  have hcop : HasCoproducts.{v} (∀ i, E i) := ⟨fun ι => ⟨fun D => hasColimitPi D⟩⟩
  refine ⟨⟨fun K _ _ => ⟨fun D => hasLimitPi D⟩⟩,
    hcop, fun {ι Xs} c hc => ?_,
    fun {ι Xs} c hc j => ?_, fun {ι Xs} c hc j k hjk P a b hab => ?_, fun {R Y} r₁ r₂ hr => ?_, ?_⟩
  · refine isUniversalColimit_pi c fun i => ?_
    exact universal_transport (F := Discrete.functor Xs ⋙ Pi.eval E i)
      (G := Discrete.functor fun j => Xs j i) (Discrete.natIso fun _ => Iso.refl _)
      ((hE i).universal_coproduct _ (huc c hc i)) (isColimitOfPreserves (Pi.eval E i) hc)
  · refine ⟨fun a b h => funext fun i => ?_⟩
    have : Mono (c.inj j i) := (hE i).mono_inj _ (huc c hc i) j
    exact (cancel_mono (c.inj j i)).1 (congrFun h i)
  · have h5 (i) : Nonempty (IsInitial (P i)) :=
      (hE i).disjoint _ (huc c hc i) j k hjk (a i) (b i) (congrFun hab i)
    exact ⟨IsInitial.ofUniqueHom (fun Y i => (h5 i).some.to _)
      fun Y m => funext fun i => (h5 i).some.hom_ext _ _⟩
  · have hr' (i) : IsEquivRel (r₁ i) (r₂ i) :=
      IsEquivRel.map (Adjunction.ofIsRightAdjoint (Pi.eval E i)) hr
    choose c hc hp hu using fun i => (hE i).quotient _ _ (hr' i)
    let π : Y ⟶ (fun i => (c i).pt : ∀ i, E i) := fun i => (c i).π
    have hπ : r₁ ≫ π = r₂ ≫ π := funext fun i => (c i).condition
    have h5 (i) : IsColimit ((Pi.eval E i).mapCocone (Cofork.ofπ π hπ)) :=
      (isColimitMapCoconeCoforkEquiv (Pi.eval E i) hπ).symm
        ((hc i).some.ofIsoColimit (Cofork.isoCoforkOfπ (c i)))
    refine ⟨Cofork.ofπ π hπ, ⟨isColimitPi h5⟩, ⟨⟨hπ⟩, ⟨?_⟩⟩, ?_⟩
    · refine PullbackCone.IsLimit.mk _ (fun s i => (hp i).lift (s.fst i) (s.snd i)
        (congrFun s.condition i)) (fun s => funext fun i => (hp i).lift_fst _ _ _)
        (fun s => funext fun i => (hp i).lift_snd _ _ _) fun s m h₁ h₂ => funext fun i => ?_
      exact (hp i).hom_ext ((congrFun h₁ i).trans ((hp i).lift_fst _ _ _).symm)
        ((congrFun h₂ i).trans ((hp i).lift_snd _ _ _).symm)
    · exact isUniversalColimit_pi _ fun i =>
        universal_transport (diagramIsoParallelPair _) (hu i) (h5 i)
  · choose ι G hG using fun i => (hE i).generator
    let L (i) := (Pi.eval E i).leftAdjoint
    let adj (i) : L i ⊣ Pi.eval E i := Adjunction.ofIsRightAdjoint _
    refine ⟨Σ i, ι i, fun p => (L p.1).obj (G p.1 p.2), fun {A B} f g h => funext fun i => ?_⟩
    refine hG i _ _ fun j a => ?_
    have h5 := h ⟨i, j⟩ (((adj i).homEquiv (G i j) A).symm a)
    have h6 (k : A ⟶ B) : (adj i).homEquiv (G i j) B (((adj i).homEquiv (G i j) A).symm a ≫ k) =
        a ≫ k i := by
      refine ((adj i).homEquiv_naturality_right _ k).trans ?_
      exact congrArg (· ≫ k i) (((adj i).homEquiv (G i j) A).apply_symm_apply a)
    rw [← h6 f, ← h6 g]
    exact congrArg _ h5

end PiTopos

end

end Buffalo.Topos.Sum
